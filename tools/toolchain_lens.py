#!/usr/bin/env python3
"""toolchain_lens.py - Single-HEAD + Stepped Toolchain Back-Lenses across Lean 4 minor releases. Standard library only.

  toolchain_lens.py check-tracks [--tracks tracks.toml] [--toolchain lean-toolchain]
  toolchain_lens.py diff --from-sigs HI.tsv --to-sigs LO.tsv --out LENS.json
  toolchain_lens.py adapt EXPORT.ndjson --lens LENS.json --out ADAPTED.ndjson [--prefix _bf]

`tengai-init-sigs` dumps structural kernel AST digests for every constant in `Init` (both public declarations and
internal `_private.Init.*` / `*._proof_N` subproofs whose numbering shifts between Lean minors). `diff` records which
shared `Init` constants changed kernel signature (`shifted`) and which constants exist only in the source toolchain
(`backfill`). `adapt` rewrites a format-3 `lean4export` NDJSON stream so any `thm`, `def` or `opaque` in `shifted` is
relocated under `<prefix>_<leaf>`, letting `tengai-replay` verify its kernel proof via `addDecl` on the target
toolchain without colliding with the target toolchain's differently-typed `Init` helper.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from pathlib import Path

TC_RE = re.compile(r"^leanprover/lean4:v4\.(\d+)\.(\d+)(?:-rc\d+)?$")


def parse_version(tc: str) -> tuple[int, int, str]:
    m = TC_RE.fullmatch(tc.strip())
    if not m:
        raise ValueError(f"invalid Lean 4 toolchain {tc!r}")
    return int(m.group(1)), int(m.group(2)), tc.strip()


def check_tracks(tracks_path: Path, toolchain_path: Path) -> list[str]:
    problems: list[str] = []
    if not tracks_path.is_file():
        return [f"tracks: {tracks_path} does not exist"]
    cfg = tomllib.loads(tracks_path.read_text(encoding="utf-8"))
    rolling = cfg.get("rolling_minors")
    head = cfg.get("head")
    backs = cfg.get("back_lenses")
    if not isinstance(rolling, int) or rolling < 2:
        problems.append("tracks: rolling_minors must be an integer >= 2")
        return problems
    if not isinstance(head, str) or not isinstance(backs, list) or not all(isinstance(x, str) for x in backs):
        problems.append("tracks: head must be a string and back_lenses a list of strings")
        return problems
    if len(backs) != rolling - 1:
        problems.append(f"tracks: rolling_minors={rolling} requires {rolling - 1} back_lenses, found {len(backs)}")
    if toolchain_path.is_file():
        live = toolchain_path.read_text(encoding="utf-8").strip()
        if live != head.strip():
            problems.append(f"tracks: lean-toolchain is {live!r}, tracks.toml head is {head.strip()!r}")
    chain = [head, *backs]
    parsed: list[tuple[int, int, str]] = []
    for tc in chain:
        try:
            parsed.append(parse_version(tc))
        except ValueError as exc:
            problems.append(f"tracks: {exc}")
    if len(parsed) == len(chain):
        for (m1, _, t1), (m2, _, t2) in zip(parsed, parsed[1:], strict=False):
            if m2 >= m1:
                problems.append(f"tracks: back_lenses must step strictly downward by minor version ({t1} -> {t2})")
    return problems


def read_sigs(path: Path) -> dict[str, tuple[str, str, str, str]]:
    out: dict[str, tuple[str, str, str, str]] = {}
    for ln in path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t")
        if len(parts) >= 4:
            vis = parts[4] if len(parts) >= 5 else ("internal" if parts[0].startswith("_") else "public")
            out[parts[0]] = (parts[1], parts[2], parts[3], vis)
    return out


def diff_sigs(hi: dict[str, tuple[str, str, str, str]], lo: dict[str, tuple[str, str, str, str]], src_tc: str = "", dst_tc: str = "") -> dict:
    exact_all, exact_pub = 0, 0
    shared_all, shared_pub = 0, 0
    shifted: list[str] = []
    shifted_pub: list[str] = []
    backfill: list[str] = []
    for name, (k, u, sig, vis) in sorted(hi.items()):
        if name not in lo:
            backfill.append(name)
            continue
        shared_all += 1
        if vis == "public":
            shared_pub += 1
        k2, u2, sig2, _ = lo[name]
        if (k, u, sig) == (k2, u2, sig2):
            exact_all += 1
            if vis == "public":
                exact_pub += 1
        else:
            shifted.append(name)
            if vis == "public":
                shifted_pub.append(name)
    return {
        "from_toolchain": src_tc,
        "to_toolchain": dst_tc,
        "source_total": len(hi),
        "target_total": len(lo),
        "shared_total": shared_all,
        "shared_public": shared_pub,
        "exact_total": exact_all,
        "exact_public": exact_pub,
        "exact_public_pct": round(100.0 * exact_pub / max(1, shared_pub), 2),
        "backfill_count": len(backfill),
        "shifted_count": len(shifted),
        "shifted_public_count": len(shifted_pub),
        "shifted": shifted,
    }


def adapt_ndjson(lines: list[str], shifted_names: set[str], prefix: str = "_bf", protected_prefixes: tuple[str, ...] = ("Tengai",)) -> tuple[list[str], list[str]]:
    """Relocate format-3 lean4export `thm`/`def`/`opaque` declarations in `shifted_names` to `<prefix>_<leaf>`."""
    if not shifted_names:
        return list(lines), []
    names: dict[int, str] = {0: ""}
    name_line: dict[int, int] = {}
    parsed: dict[int, dict] = {}
    decl_name_idxs: set[int] = set()

    for li, ln in enumerate(lines):
        if not ln.strip():
            continue
        o = json.loads(ln)
        if "in" in o:
            idx = int(o["in"])
            if "str" in o:
                pre = int(o["str"]["pre"])
                s = str(o["str"]["str"])
                names[idx] = s if pre == 0 else f"{names[pre]}.{s}"
            elif "num" in o:
                pre = int(o["num"]["pre"])
                k = int(o["num"]["i"])
                names[idx] = str(k) if pre == 0 else f"{names[pre]}.{k}"
            name_line[idx] = li
            parsed[li] = o
        else:
            for kind in ("thm", "def", "opaque"):
                if kind in o:
                    decl_name_idxs.add(int(o[kind]["name"]))

    out = list(lines)
    relocated: list[str] = []
    for idx in sorted(decl_name_idxs):
        full = names.get(idx, "")
        if not full or full not in shifted_names or idx not in name_line:
            continue
        if any(full == p or full.startswith(p + ".") for p in protected_prefixes):
            continue
        li = name_line[idx]
        o = parsed[li]
        if "str" in o:
            o["str"]["str"] = f"{prefix}_{o['str']['str']}"
        elif "num" in o:
            pre = o["num"]["pre"]
            k = o["num"]["i"]
            del o["num"]
            o["str"] = {"pre": pre, "str": f"{prefix}_{k}"}
        out[li] = json.dumps(o, separators=(",", ":"))
        relocated.append(full)
    return out, relocated


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    ct = sub.add_parser("check-tracks")
    ct.add_argument("--tracks", type=Path, default=Path("tracks.toml"))
    ct.add_argument("--toolchain", type=Path, default=Path("lean-toolchain"))

    df = sub.add_parser("diff")
    df.add_argument("--from-sigs", type=Path, required=True)
    df.add_argument("--to-sigs", type=Path, required=True)
    df.add_argument("--from-tc", default="")
    df.add_argument("--to-tc", default="")
    df.add_argument("--out", type=Path, required=True)

    ad = sub.add_parser("adapt")
    ad.add_argument("export", type=Path)
    ad.add_argument("--lens", type=Path, required=True)
    ad.add_argument("--out", type=Path, required=True)
    ad.add_argument("--prefix", default="_bf")

    a = ap.parse_args(argv)
    if a.cmd == "check-tracks":
        probs = check_tracks(a.tracks, a.toolchain)
        for p in probs:
            print(p)
        print(f"tracks: {len(probs)} problem(s)" if probs else "tracks: ok")
        return 1 if probs else 0

    if a.cmd == "diff":
        lens = diff_sigs(read_sigs(a.from_sigs), read_sigs(a.to_sigs), a.from_tc, a.to_tc)
        a.out.write_text(json.dumps(lens, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(
            json.dumps(
                {k: v for k, v in lens.items() if k != "shifted"},
                sort_keys=True,
            )
        )
        return 0

    lens = json.loads(a.lens.read_text(encoding="utf-8"))
    lines = a.export.read_text(encoding="utf-8").splitlines()
    adapted, relocated = adapt_ndjson(lines, set(lens.get("shifted", [])), prefix=a.prefix)
    a.out.write_text("\n".join(adapted) + "\n", encoding="utf-8")
    print(json.dumps({"relocated": len(relocated), "sample": relocated[:10]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

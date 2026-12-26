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


def read_sigs(path: Path) -> dict[str, tuple[str, str, str, str, str]]:
    out: dict[str, tuple[str, str, str, str, str]] = {}
    for ln in path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t")
        if len(parts) >= 4:
            vis = parts[4] if len(parts) >= 5 else ("internal" if parts[0].startswith("_") else "public")
            val_sig = parts[5] if len(parts) >= 6 else ""
            out[parts[0]] = (parts[1], parts[2], parts[3], vis, val_sig)
    return out


def diff_sigs(
    hi: dict[str, tuple[str, str, str, str, str]],
    lo: dict[str, tuple[str, str, str, str, str]],
    src_tc: str = "",
    dst_tc: str = "",
) -> dict:
    exact_all, exact_pub = 0, 0
    shared_all, shared_pub = 0, 0
    shifted: list[str] = []
    shifted_pub: list[str] = []
    backfill: list[str] = []
    for name, (k, u, sig, vis, val_sig) in sorted(hi.items()):
        if name not in lo:
            backfill.append(name)
            continue
        shared_all += 1
        if vis == "public":
            shared_pub += 1
        k2, u2, sig2, _, val_sig2 = lo[name]
        if (k, u, sig, val_sig) == (k2, u2, sig2, val_sig2):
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


def adapt_ndjson(
    lines: list[str],
    shifted_names: set[str],
    prefix: str = "_bf",
    protected_prefixes: tuple[str, ...] = ("Tengai",),
) -> tuple[list[str], list[str]]:
    """Relocate format-3 lean4export `thm`/`def`/`opaque` declarations in `shifted_names` (and their transitive
    `def`-value / `thm`-type dependents) to `<prefix>_<leaf>` so kernel `isDefEq` holds across Lean minors."""
    if not shifted_names:
        return list(lines), []
    names: dict[int, str] = {0: ""}
    parent_of: dict[int, int] = {}
    name_line: dict[int, int] = {}
    parsed: dict[int, dict] = {}
    expr_refs_names: dict[int, list[int]] = {}
    expr_refs_exprs: dict[int, list[int]] = {}
    expr_order: list[int] = []
    decls: list[tuple[str, int, int, int]] = []  # (kind, name_idx, type_eid, val_eid)
    non_reloc_nids: set[int] = set()
    non_reloc_type_eids: list[int] = []

    def is_protected(full: str) -> bool:
        return any(full == p or full.startswith(p + ".") for p in protected_prefixes)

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
                parent_of[idx] = pre
            elif "num" in o:
                pre = int(o["num"]["pre"])
                k = int(o["num"]["i"])
                names[idx] = str(k) if pre == 0 else f"{names[pre]}.{k}"
                parent_of[idx] = pre
            name_line[idx] = li
            parsed[li] = o
        elif "ie" in o:
            eid = int(o["ie"])
            expr_order.append(eid)
            if "const" in o:
                expr_refs_names[eid] = [int(o["const"]["name"])]
            elif "app" in o:
                expr_refs_exprs[eid] = [int(o["app"]["fn"]), int(o["app"]["arg"])]
            elif "lam" in o:
                expr_refs_exprs[eid] = [int(o["lam"]["type"]), int(o["lam"]["body"])]
            elif "forallE" in o:
                expr_refs_exprs[eid] = [int(o["forallE"]["type"]), int(o["forallE"]["body"])]
            elif "letE" in o:
                expr_refs_exprs[eid] = [int(o["letE"]["type"]), int(o["letE"]["value"]), int(o["letE"]["body"])]
            elif "proj" in o:
                expr_refs_names[eid] = [int(o["proj"]["typeName"])]
                expr_refs_exprs[eid] = [int(o["proj"]["struct"])]
            elif "mdata" in o:
                expr_refs_exprs[eid] = [int(o["mdata"]["expr"])]
        else:
            for kind in ("thm", "def", "opaque"):
                if kind in o:
                    d = o[kind]
                    nid = int(d["name"])
                    tid = int(d.get("type", -1))
                    vid = int(d.get("value", -1))
                    decls.append((kind, nid, tid, vid))
                    if is_protected(names.get(nid, "")) and tid >= 0:
                        non_reloc_type_eids.append(tid)
                    break
            else:
                for nk in ("axiom", "inductive", "quot"):
                    if nk in o:
                        if nk == "inductive":
                            for t in o[nk].get("types", []):
                                non_reloc_nids.add(int(t["name"]))
                                if "type" in t:
                                    non_reloc_type_eids.append(int(t["type"]))
                                for c in t.get("ctors", []):
                                    non_reloc_nids.add(int(c["name"]) if isinstance(c, dict) else int(c))
                            for c in o[nk].get("ctors", []):
                                non_reloc_nids.add(int(c["name"]) if isinstance(c, dict) else int(c))
                                if isinstance(c, dict) and "type" in c:
                                    non_reloc_type_eids.append(int(c["type"]))
                            for r in o[nk].get("recs", []):
                                non_reloc_nids.add(int(r["name"]) if isinstance(r, dict) else int(r))
                                if isinstance(r, dict) and "type" in r:
                                    non_reloc_type_eids.append(int(r["type"]))
                        elif "name" in o[nk]:
                            non_reloc_nids.add(int(o[nk]["name"]))
                            if "type" in o[nk]:
                                non_reloc_type_eids.append(int(o[nk]["type"]))

    # Any constant appearing inside the TYPE of an inductive, constructor, recursor, axiom, or protected decl
    # is pinned to the target toolchain's name (relocating it would break constructor/recursor type matching).
    seen_eids: set[int] = set()
    stack = list(non_reloc_type_eids)
    while stack:
        eid = stack.pop()
        if eid in seen_eids or eid < 0:
            continue
        seen_eids.add(eid)
        for n in expr_refs_names.get(eid, ()):
            non_reloc_nids.add(n)
        for sub in expr_refs_exprs.get(eid, ()):
            if sub not in seen_eids:
                stack.append(sub)

    # Names that are namespace prefixes of non-relocatable constants (inductives/axioms/protected/pinned) cannot be mutated in-place
    blocked_prefixes: set[int] = set()
    children_of: dict[int, list[int]] = {}
    for nid, pre in parent_of.items():
        children_of.setdefault(pre, []).append(nid)
    for nid, full in names.items():
        if nid in non_reloc_nids or (full and is_protected(full)):
            cur = nid
            while cur:
                blocked_prefixes.add(cur)
                cur = parent_of.get(cur, 0)

    def expand_descendants(roots: set[int]) -> set[int]:
        eff = set(roots)
        st = list(roots)
        while st:
            cur = st.pop()
            for ch in children_of.get(cur, ()):
                if ch not in eff:
                    eff.add(ch)
                    st.append(ch)
        return eff

    # Fixed-point propagation: seed with shifted_names, then propagate through def values/types and thm/opaque types,
    # accounting for all namespace descendants implicitly renamed when a parent name entry is mutated in-place.
    reloc_nids: set[int] = set()
    for _, nid, _, _ in decls:
        full = names.get(nid, "")
        if full and full in shifted_names and nid in name_line and nid not in blocked_prefixes and not is_protected(full):
            reloc_nids.add(nid)

    changed = True
    while changed:
        changed = False
        effective_renamed = expand_descendants(reloc_nids)
        dirty_expr: set[int] = set()
        for eid in expr_order:
            nrefs = expr_refs_names.get(eid)
            if nrefs and any(n in effective_renamed for n in nrefs):
                dirty_expr.add(eid)
                continue
            erefs = expr_refs_exprs.get(eid)
            if erefs and any(e in dirty_expr for e in erefs):
                dirty_expr.add(eid)
        for kind, nid, tid, vid in decls:
            if nid in effective_renamed or nid not in name_line or nid in blocked_prefixes:
                continue
            full = names.get(nid, "")
            if not full or is_protected(full):
                continue
            if tid in dirty_expr or (kind == "def" and vid in dirty_expr):
                reloc_nids.add(nid)
                changed = True

    # Only mutate the highest relocated ancestor (descendants are already renamed via their parent prefix)
    minimal_roots: list[int] = []
    for idx in sorted(reloc_nids):
        cur = parent_of.get(idx, 0)
        has_reloc_anc = False
        while cur:
            if cur in reloc_nids:
                has_reloc_anc = True
                break
            cur = parent_of.get(cur, 0)
        if not has_reloc_anc:
            minimal_roots.append(idx)

    out = list(lines)
    relocated: list[str] = []
    for idx in minimal_roots:
        full = names.get(idx, "")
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

#!/usr/bin/env python3
"""tengai_forge.py - Infra-first authoring, deterministic kernel Isnad ID sync, footprint diagnostics, and pre-flight doctor.

Eliminates manual pitfalls when scaling Tengai cones and Tawatur routes:
  - `tengai_forge.py isnad [--module Tengai]`
      Dumps deterministic kernel-derived isnad IDs (`<head>.<H>h<V>v.s<S>.<12hex>`) for every theorem in `<module>`.
  - `tengai_forge.py register --theorem <FullName> --tier {pillar,landmark} [--route1 FILE:THM] [--route2 FILE:THM]`
      Reads the compiled theorem's kernel isnad ID & module, writes a clean `data/<id>.json` (strictly WITHOUT
      `promoted_from` so Tengai stays provenance-free), and creates/updates `tawatur/<id>/route.json`.
  - `tengai_forge.py inspect <id_or_theorem>`
      Prints reduced dependency footprints of `primary`, `route-1`, `route-2`, pairwise Jaccard distances, and
      exact overlapping constants so route divergence issues are resolved in seconds.
  - `tengai_forge.py doctor [--fix]`
      Runs `check_layout.py`, `tengai-normalise` (`--write` if `--fix`, else `--check`), `tengai-canon --module`
      and `--source`, `tengai-audit --module Tengai`, and `tawatur_policy.py check` in one summary report.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def _base_env(root: Path) -> dict[str, str]:
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    return {**os.environ, "LEAN_PATH": lp}


def _audit_cmd(root: Path) -> list[str]:
    b = root / ".lake" / "build" / "bin" / "tengai-audit"
    return [str(b)] if b.is_file() else ["lake", "exe", "tengai-audit"]


def fetch_kernel_stats_and_isnad(root: Path, module: str = "Tengai") -> dict:
    r = subprocess.run(
        [*_audit_cmd(root), "--stats", "--isnad", "--module", module],
        cwd=root,
        env=_base_env(root),
        capture_output=True,
        text=True,
        check=False,
    )
    if r.returncode != 0:
        raise RuntimeError(f"tengai-audit --stats --isnad failed:\n{r.stdout}\n{r.stderr}")
    return json.loads(r.stdout.strip().splitlines()[-1])


def register_landmark(
    root: Path,
    theorem: str,
    tier: str,
    stats: dict | None = None,
    routes: list[tuple[str, str, str]] | None = None,
) -> dict:
    """Create/update `data/<id>.json` (provenance-free) and optional `tawatur/<id>/route.json` from kernel metadata."""
    if tier not in ("landmark", "pillar", "foundational"):
        raise ValueError(f"invalid tier {tier!r}")
    st = stats if stats is not None else fetch_kernel_stats_and_isnad(root, "Tengai")
    meta = st.get("isnad", {}).get(theorem)
    if not meta:
        raise KeyError(f"theorem {theorem!r} not found in compiled Tengai environment")

    # Preserve existing id if theorem is already registered in data/*.json (zero churn on existing landmarks!)
    existing_id = None
    data_dir = root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    for f in sorted(data_dir.glob("*.json")):
        rec = json.loads(f.read_text(encoding="utf-8"))
        if rec.get("name") == theorem:
            existing_id = rec["id"]
            break

    sid = existing_id or meta["id"]
    mod = meta["module"]
    parts = mod.split(".")
    topic = parts[1] if len(parts) >= 2 and parts[0] == "Tengai" else "Unknown"

    record = {
        "id": sid,
        "name": theorem,
        "module": mod,
        "topic": topic,
        "tier": tier,
    }
    if existing_id is None:
        (data_dir / f"{sid}.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")

    if routes is not None:
        tdir = root / "tawatur" / sid
        tdir.mkdir(parents=True, exist_ok=True)
        rjson = {
            "id": sid,
            "primary_theorem": theorem,
            "primary_module": mod,
            "routes": [
                {"file": fname, "theorem": rthm, "strategy": strat}
                for fname, rthm, strat in routes
            ],
        }
        (tdir / "route.json").write_text(json.dumps(rjson, indent=2) + "\n", encoding="utf-8")
    return record


def inspect_landmark(root: Path, query: str) -> dict:
    """Compile routes for a single landmark (`id` or `Tengai.*` name) and return detailed footprint overlap diagnostics."""
    data_dir = root / "data"
    rec = None
    for f in sorted(data_dir.glob("*.json")) if data_dir.is_dir() else []:
        cand = json.loads(f.read_text(encoding="utf-8"))
        if cand.get("id") == query or cand.get("name") == query or cand.get("name", "").endswith("." + query):
            rec = cand
            break
    if rec is None:
        raise KeyError(f"no data/*.json record matching {query!r}")

    sid = rec["id"]
    pmod = rec["module"]
    pname = rec["name"]
    tdir = root / "tawatur" / sid

    lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()

    fps: list[tuple[str, set[str]]] = []
    errors: list[str] = []

    if not tdir.is_dir() or not (tdir / "route.json").is_file():
        st = fetch_kernel_stats_and_isnad(root, pmod)
        fps.append(("primary", set(st.get("footprints", {}).get(pname, []))))
    else:
        rjson = json.loads((tdir / "route.json").read_text(encoding="utf-8"))
        entries = rjson.get("routes", [])
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            env = {**os.environ, "LEAN_PATH": f"{tdp}:{base_lp}"}
            manifest: list[dict] = []
            for idx, rf in enumerate(sorted(tdir.glob("route-*.lean")), start=1):
                meta = next((e for e in entries if e.get("file") == rf.name), None)
                if not meta:
                    errors.append(f"missing route.json entry for {rf.name}")
                    continue
                rmod = f"TawaturInspect_{idx}_{rf.stem.replace('-', '_')}"
                src = tdp / f"{rmod}.lean"
                olean = tdp / f"{rmod}.olean"
                src.write_text(rf.read_text(encoding="utf-8"), encoding="utf-8")
                rc = subprocess.run(
                    [lean_bin, "-DwarningAsError=true", "-R", str(tdp), str(src), "-o", str(olean)],
                    cwd=root,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if rc.returncode != 0:
                    errors.append(f"{rf.name} compile failed:\n{rc.stdout}{rc.stderr}")
                    continue
                manifest.append(
                    {
                        "id": sid,
                        "file": rf.name,
                        "stem": rf.stem,
                        "primary_module": pmod,
                        "primary_theorem": pname,
                        "route_module": rmod,
                        "route_theorem": meta["theorem"],
                    }
                )
            if manifest:
                mp = tdp / "inspect_manifest.json"
                mp.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
                ra = subprocess.run(
                    [*_audit_cmd(root), "--routes-manifest", str(mp)],
                    cwd=root,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                lines = [ln for ln in ra.stdout.strip().splitlines() if ln.strip()]
                if lines:
                    rep = json.loads(lines[-1])
                    for res in rep.get("results", []):
                        if not res.get("ok"):
                            errors.append(f"{res['file']} audit failed: {res.get('error')}")
                        else:
                            if not fps:
                                fps.append(("primary", set(res["primary_footprint"])))
                            fps.append((res["file"], set(res["route_footprint"])))
                else:
                    errors.append(ra.stdout + ra.stderr)

    pairs = []
    for (n1, f1), (n2, f2) in itertools.combinations(fps, 2):
        u = f1 | f2
        dist = 0.0 if not u else 1.0 - (len(f1 & f2) / len(u))
        pairs.append(
            {
                "pair": [n1, n2],
                "jaccard_distance": round(dist, 4),
                "shared": sorted(f1 & f2),
            }
        )
    return {
        "id": sid,
        "name": pname,
        "module": pmod,
        "footprints": {k: sorted(v) for k, v in fps},
        "pairs": pairs,
        "errors": errors,
    }


def run_doctor(root: Path, fix: bool = False) -> int:
    """Run all local layout, normaliser, canonicalisation, soundness, and Tawatur gates in sequence."""
    steps: list[tuple[str, list[str]]] = [
        ("1. Layout & source safety", [sys.executable, "tools/check_layout.py"]),
    ]
    lean_files = [root / "Tengai.lean"] if (root / "Tengai.lean").is_file() else []
    if (root / "Tengai").is_dir():
        lean_files.extend(sorted((root / "Tengai").rglob("*.lean")))

    norm_bin = root / ".lake" / "build" / "bin" / "tengai-normalise"
    canon_bin = root / ".lake" / "build" / "bin" / "tengai-canon"
    audit_bin = root / ".lake" / "build" / "bin" / "tengai-audit"
    norm_cmd = [str(norm_bin)] if norm_bin.is_file() else ["lake", "exe", "tengai-normalise"]
    canon_cmd = [str(canon_bin)] if canon_bin.is_file() else ["lake", "exe", "tengai-canon"]
    audit_cmd = [str(audit_bin)] if audit_bin.is_file() else ["lake", "exe", "tengai-audit"]

    for name, cmd in steps:
        print(f"=== {name} ===")
        r = subprocess.run(cmd, cwd=root)
        if r.returncode != 0:
            return r.returncode

    print(f"=== 2. Normaliser ({'--write' if fix else '--check'}) & source no-peek on {len(lean_files)} files ===")
    for lf in lean_files:
        rel = str(lf.relative_to(root))
        rn = subprocess.run([*norm_cmd, rel, "--write" if fix else "--check"], cwd=root)
        if rn.returncode != 0:
            print(f"FAIL normalise: {rel}", file=sys.stderr)
            return rn.returncode
        rc = subprocess.run([*canon_cmd, "--source", rel], cwd=root)
        if rc.returncode != 0:
            print(f"FAIL canon --source: {rel}", file=sys.stderr)
            return rc.returncode

    for name, cmd in [
        ("3. Elaborated canonical form (tengai-canon --module Tengai)", [*canon_cmd, "--module", "Tengai"]),
        ("4. Zero-trust kernel audit (tengai-audit --module Tengai)", [*audit_cmd, "--module", "Tengai"]),
        ("5. Two-speed Tawatur batch gate", [sys.executable, "tools/tawatur_policy.py", "check"]),
    ]:
        print(f"=== {name} ===")
        r = subprocess.run(cmd, cwd=root)
        if r.returncode != 0:
            return r.returncode

    print("doctor: ALL GATES GREEN")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_id = sub.add_parser("isnad", help="Dump deterministic kernel isnad IDs for all theorems in module")
    p_id.add_argument("--root", type=Path, default=Path("."))
    p_id.add_argument("--module", default="Tengai")

    p_reg = sub.add_parser("register", help="Create/update data/<id>.json and optional tawatur/<id>/route.json")
    p_reg.add_argument("--root", type=Path, default=Path("."))
    p_reg.add_argument("--theorem", required=True)
    p_reg.add_argument("--tier", choices=["pillar", "landmark", "foundational"], default="pillar")

    p_ins = sub.add_parser("inspect", help="Inspect route footprints, Jaccard divergence, and shared constants")
    p_ins.add_argument("query")
    p_ins.add_argument("--root", type=Path, default=Path("."))

    p_doc = sub.add_parser("doctor", help="Run full pre-flight gate suite")
    p_doc.add_argument("--root", type=Path, default=Path("."))
    p_doc.add_argument("--fix", action="store_true", help="Auto-apply tengai-normalise --write before checking")

    a = ap.parse_args(argv)
    if a.cmd == "isnad":
        st = fetch_kernel_stats_and_isnad(a.root.resolve(), a.module)
        print(json.dumps(st.get("isnad", {}), indent=2, sort_keys=True))
        return 0
    if a.cmd == "register":
        rec = register_landmark(a.root.resolve(), a.theorem, a.tier)
        print(json.dumps(rec, indent=2))
        return 0
    if a.cmd == "inspect":
        rep = inspect_landmark(a.root.resolve(), a.query)
        print(json.dumps(rep, indent=2))
        return 1 if rep["errors"] else 0
    if a.cmd == "doctor":
        return run_doctor(a.root.resolve(), fix=a.fix)
    return 2


if __name__ == "__main__":
    sys.exit(main())

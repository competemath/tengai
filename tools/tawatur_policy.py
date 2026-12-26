#!/usr/bin/env python3
"""tawatur_policy.py - Two-Speed Tawatur Gate, Route Independence Verifier, and Core Consolidation (ADR-0002).

Empirically calibrated rules:
  1. Area definition: each declared topic cone `Tengai/<Topic>/` in `cones.toml` (excluding `Negative`).
  2. Two-speed maturity threshold: default `90` public non-auxiliary theorems per topic cone (`maturity_threshold`).
     - Immature topics (`< 90` public theorems): foundational commits land freely with zero multi-proof block
       (any provided `tawatur/` routes are still compiled and verified for kernel statement equality & independence).
     - Mature topics (`>= 90` public theorems):
       * Must declare at least `max(3, ceil(0.05 * public_theorems))` headline theorems (`tier` in `{"landmark", "pillar"}`).
       * Every `landmark` and `pillar` theorem MUST have `>= 2` pairwise genuinely independent proofs (primary + `>= 1`
         verified alternate route with reduced-footprint Jaccard distance `>= 0.57` and substance `>= 2` constants).
       * Auxiliary / foundational 1-step lemmas (`tier == "foundational"`) are NEVER forced to carry alternate proofs.
  3. Hard cap & 3-proof encouragement:
     - Hard ceiling: `MAX_TOTAL_PROOFS = 3` (primary + at most `2` alternate routes in `tawatur/<id>/`). Never more than 3.
     - `3/3` independent proofs earns `gold_pillar` status (highest priority during Tawatur consolidation).
     - Any `"tier": "pillar"` theorem at `2/3` prints a non-blocking `ENCOURAGE_3RD_PROOF` callout.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

DEFAULT_MATURITY_THRESHOLD = 90
MIN_REQUIRED_ROUTES_MATURE = 2
MAX_TOTAL_PROOFS = 3
MIN_FOOTPRINT_DIVERGENCE = 0.57  # Calibrated in competemath/tenro calibration/thresholds.json
MIN_ROUTE_SUBSTANCE = 2  # Non-`Init` mathematical lemmas/defs in reduced footprint (blocks 1-line aliases)


def jaccard_distance(a: set[str], b: set[str]) -> float:
    u = a | b
    if not u:
        return 0.0
    return 1.0 - (len(a & b) / len(u))


def evaluate_route_set(
    footprints: list[tuple[str, set[str]]],
    min_div: float = MIN_FOOTPRINT_DIVERGENCE,
    min_substance: int = MIN_ROUTE_SUBSTANCE,
) -> dict:
    """Evaluate a theorem's full route list (`[("primary", fp0), ("route-1", fp1), ...]`)."""
    total = len(footprints)
    if total > MAX_TOTAL_PROOFS:
        return {
            "ok": False,
            "error": f"exceeds hard cap of {MAX_TOTAL_PROOFS} total proofs ({total} provided)",
            "total_proofs": total,
            "independent_count": 0,
            "tier_status": "over_cap",
        }

    # Check pairwise divergence across ALL stored routes
    weak_pairs = []
    for (n1, fp1), (n2, fp2) in itertools.combinations(footprints, 2):
        d = jaccard_distance(fp1, fp2)
        if d < min_div:
            weak_pairs.append({"pair": [n1, n2], "jaccard_distance": round(d, 4), "required": min_div})

    under_substance = [n for n, fp in footprints if len(fp) < min_substance]

    if weak_pairs:
        return {
            "ok": False,
            "error": f"non-independent routes (Jaccard distance < {min_div}): {weak_pairs}",
            "total_proofs": total,
            "independent_count": 1,
            "weak_pairs": weak_pairs,
            "tier_status": "non_divergent",
        }

    if total >= 2 and under_substance:
        return {
            "ok": False,
            "error": f"routes below substance floor ({min_substance} non-core constants): {under_substance}",
            "total_proofs": total,
            "independent_count": 1,
            "tier_status": "insufficient_substance",
        }

    if total == 3:
        status = "gold_pillar"
    elif total == 2:
        status = "verified_tawatur"
    else:
        status = "foundational"

    min_pair = (
        min(jaccard_distance(f1, f2) for (_, f1), (_, f2) in itertools.combinations(footprints, 2))
        if total >= 2
        else None
    )
    return {
        "ok": True,
        "total_proofs": total,
        "independent_count": total,
        "min_pairwise_divergence": round(min_pair, 4) if min_pair is not None else None,
        "tier_status": status,
    }


def evaluate_policy(
    cones_cfg: dict,
    topic_counts: dict[str, int],
    data_records: list[dict],
    route_footprints_by_id: dict[str, list[tuple[str, set[str]]]],
    min_div: float = MIN_FOOTPRINT_DIVERGENCE,
    min_substance: int = MIN_ROUTE_SUBSTANCE,
) -> dict:
    """Pure deterministic policy evaluator over topic maturity, data records, and audited route footprints."""
    errors: list[str] = []
    encouragements: list[str] = []
    topic_reports: dict[str, dict] = {}
    theorem_scorecard: list[dict] = []

    rec_by_topic: dict[str, list[dict]] = {}
    for rec in data_records:
        mod = str(rec.get("module", ""))
        parts = mod.split(".")
        topic = rec.get("topic") or (parts[1] if len(parts) >= 2 and parts[0] == "Tengai" else "Unknown")
        rec_by_topic.setdefault(topic, []).append(rec)

    # First verify every theorem that has tawatur routes (even in immature cones!)
    eval_by_id: dict[str, dict] = {}
    for rec in data_records:
        sid = rec["id"]
        fps = route_footprints_by_id.get(sid)
        if fps is None:
            fps = [("primary", set())]
        ev = evaluate_route_set(fps, min_div=min_div, min_substance=min_substance)
        eval_by_id[sid] = ev
        if len(fps) > 1 and not ev["ok"]:
            errors.append(f"tawatur-route: {rec['name']} ({sid}): {ev['error']}")
        if len(fps) > MAX_TOTAL_PROOFS:
            errors.append(f"tawatur-cap: {rec['name']} ({sid}): has {len(fps)} total proofs (max {MAX_TOTAL_PROOFS})")

        tier = rec.get("tier", "foundational")
        theorem_scorecard.append(
            {
                "id": sid,
                "name": rec["name"],
                "module": rec["module"],
                "declared_tier": tier,
                "total_proofs": ev["total_proofs"],
                "status": ev["tier_status"],
                "min_pairwise_divergence": ev.get("min_pairwise_divergence"),
            }
        )
        if tier == "pillar" and ev["ok"] and ev["total_proofs"] == 2:
            encouragements.append(
                f"ENCOURAGE_3RD_PROOF: {rec['name']} ({sid}) is a pillar theorem with 2/3 independent proofs — "
                f"add 1 more independent proof to promote to gold_pillar (hard cap: 3)."
            )

    # Next check per-topic maturity & landmark requirements
    for topic, cfg in sorted(cones_cfg.items()):
        if topic == "Negative":
            continue
        threshold = int(cfg.get("maturity_threshold", DEFAULT_MATURITY_THRESHOLD))
        pub_count = int(topic_counts.get(topic, 0))
        mature = pub_count >= threshold
        trecs = rec_by_topic.get(topic, [])
        qualifying = [r for r in trecs if r.get("tier") in ("landmark", "pillar")]
        gold_pillars = [r for r in qualifying if eval_by_id.get(r["id"], {}).get("tier_status") == "gold_pillar"]
        verified = [
            r for r in qualifying if eval_by_id.get(r["id"], {}).get("tier_status") in ("verified_tawatur", "gold_pillar")
        ]

        min_landmarks = max(3, math.ceil(0.05 * pub_count)) if mature else 0
        if mature:
            if len(qualifying) < min_landmarks:
                errors.append(
                    f"tawatur-maturity: mature topic {topic} ({pub_count} >= {threshold} theorems) declares only "
                    f"{len(qualifying)} landmark/pillar theorem(s); requires at least {min_landmarks}."
                )
            for r in qualifying:
                ev = eval_by_id.get(r["id"], {})
                if not ev.get("ok") or ev.get("independent_count", 0) < MIN_REQUIRED_ROUTES_MATURE:
                    errors.append(
                        f"tawatur-gate: mature topic {topic} landmark {r['name']} ({r['id']}) has "
                        f"{ev.get('independent_count', 1)}/{MIN_REQUIRED_ROUTES_MATURE} required independent proofs."
                    )

        topic_reports[topic] = {
            "public_theorems": pub_count,
            "maturity_threshold": threshold,
            "stage": "mature" if mature else "foundational",
            "qualifying_landmarks": len(qualifying),
            "min_landmarks_if_mature": min_landmarks,
            "verified_tawatur_2plus": len(verified),
            "gold_pillars_3of3": len(gold_pillars),
        }

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "encouragements": encouragements,
        "topics": topic_reports,
        "scorecard": theorem_scorecard,
    }


def consolidate_by_tawatur(
    candidates: list[dict],
    landmark_route_footprints: list[dict],
    budget: int,
) -> dict:
    """Distill a bloated theorem pool into a compact Core of size `budget` by Tawatur rather than raw popularity.

    Priority tiers:
      1. Footprints of `gold_pillar` (3/3) theorems, then `verified_tawatur` (2/3) theorems.
      2. Cross-topic bridge theorems (`bridges >= 2` topics).
      3. Non-silo foundational core API theorems (sorted by citation count).
      4. Remaining theorems by citation count up to `budget`.
    """
    by_id = {c["id"]: c for c in candidates}
    selected_ids: list[str] = []
    seen: set[str] = set()

    def take(tid: str) -> None:
        if tid in by_id and tid not in seen and len(selected_ids) < budget:
            seen.add(tid)
            selected_ids.append(tid)

    # Tier 1: Gold Pillar (3/3) footprints first, then Verified Tawatur (2/3) footprints
    ranked_landmarks = sorted(
        landmark_route_footprints,
        key=lambda lm: (-min(MAX_TOTAL_PROOFS, int(lm.get("route_count", 1))), lm.get("id", "")),
    )
    for lm in ranked_landmarks:
        if lm.get("route_count", 1) >= 2:
            take(lm["id"])
            for dep in lm.get("union_footprint", []):
                take(dep)

    # Tier 2: Cross-topic bridges
    for c in sorted(candidates, key=lambda x: (-int(x.get("cites", 0)), x["id"])):
        if c.get("bridge"):
            take(c["id"])

    # Tier 3: Foundational non-silo core lemmas, then citation fill
    for c in sorted(candidates, key=lambda x: (bool(x.get("silo", False)), -int(x.get("cites", 0)), x["id"])):
        take(c["id"])

    return {
        "budget": budget,
        "selected_count": len(selected_ids),
        "selected_ids": selected_ids,
        "dropped_count": max(0, len(candidates) - len(selected_ids)),
    }


def verify_live_repo(root: Path, min_div: float = MIN_FOOTPRINT_DIVERGENCE, min_substance: int = MIN_ROUTE_SUBSTANCE) -> dict:
    """Compile and audit all `tawatur/` routes via `lake exe tengai-audit` and evaluate full two-speed policy."""
    cfg_path = root / "cones.toml"
    cones_cfg = tomllib.loads(cfg_path.read_text(encoding="utf-8")).get("topic", {}) if cfg_path.is_file() else {}

    # 1. Run `lake exe tengai-audit --stats --module Tengai`
    r_stats = subprocess.run(
        ["lake", "exe", "tengai-audit", "--stats", "--module", "Tengai"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if r_stats.returncode != 0:
        raise RuntimeError(f"tengai-audit --stats failed:\n{r_stats.stdout}\n{r_stats.stderr}")
    stats = json.loads(r_stats.stdout.strip().splitlines()[-1])
    topic_counts = {t: int(v.get("theorems", 0)) for t, v in stats.get("topics", {}).items()}
    primary_fps: dict[str, set[str]] = {k: set(v) for k, v in stats.get("footprints", {}).items()}

    # 2. Load data/*.json records
    data_records: list[dict] = []
    if (root / "data").is_dir():
        for f in sorted((root / "data").glob("*.json")):
            data_records.append(json.loads(f.read_text(encoding="utf-8")))

    lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()

    route_fps_by_id: dict[str, list[tuple[str, set[str]]]] = {}
    compile_errors: list[str] = []

    for rec in data_records:
        sid = rec["id"]
        pname = rec["name"]
        pmod = rec["module"]
        fps: list[tuple[str, set[str]]] = [("primary", primary_fps.get(pname, set()))]
        tdir = root / "tawatur" / sid
        if tdir.is_dir():
            rjson = json.loads((tdir / "route.json").read_text(encoding="utf-8"))
            route_entries = rjson.get("routes", [])
            route_files = sorted(tdir.glob("route-*.lean"))
            if len(route_files) > MAX_TOTAL_PROOFS - 1:
                compile_errors.append(f"tawatur-cap: {sid} has {len(route_files)} alternate files (max {MAX_TOTAL_PROOFS - 1})")
            for rf in route_files:
                meta = next((e for e in route_entries if e.get("file") == rf.name), None)
                if not meta or not meta.get("theorem"):
                    compile_errors.append(f"tawatur-meta: {sid}/{rf.name} missing theorem entry in route.json")
                    continue
                rthm = meta["theorem"]
                rmod_name = f"TawaturRoute_{rf.stem.replace('-', '_')}"
                with tempfile.TemporaryDirectory() as td:
                    tdp = Path(td)
                    src = tdp / f"{rmod_name}.lean"
                    olean = tdp / f"{rmod_name}.olean"
                    src.write_text(rf.read_text(encoding="utf-8"), encoding="utf-8")
                    env = {**os.environ, "LEAN_PATH": f"{tdp}:{base_lp}"}
                    rc = subprocess.run(
                        [lean_bin, "-R", str(tdp), str(src), "-o", str(olean)],
                        cwd=root,
                        env=env,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if rc.returncode != 0:
                        compile_errors.append(f"tawatur-compile: {sid}/{rf.name} failed Lean build: {(rc.stdout + rc.stderr)[:400]}")
                        continue
                    ra = subprocess.run(
                        ["lake", "exe", "tengai-audit", "--route", pmod, pname, rmod_name, rthm],
                        cwd=root,
                        env=env,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if ra.returncode != 0:
                        compile_errors.append(f"tawatur-audit: {sid}/{rf.name} failed kernel audit: {(ra.stdout + ra.stderr)[:400]}")
                        continue
                    aj = json.loads(ra.stdout.strip().splitlines()[-1])
                    if not fps[0][1]:
                        fps[0] = ("primary", set(aj["primary_footprint"]))
                    fps.append((rf.stem, set(aj["route_footprint"])))
        route_fps_by_id[sid] = fps

    rep = evaluate_policy(
        cones_cfg,
        topic_counts,
        data_records,
        route_fps_by_id,
        min_div=min_div,
        min_substance=min_substance,
    )
    if compile_errors:
        rep["errors"] = compile_errors + rep["errors"]
        rep["ok"] = False
    return rep


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    ck = sub.add_parser("check", help="Compile & audit all tawatur routes and enforce two-speed maturity policy")
    ck.add_argument("--root", type=Path, default=Path("."))
    ck.add_argument("--min-div", type=float, default=MIN_FOOTPRINT_DIVERGENCE)
    ck.add_argument("--min-substance", type=int, default=MIN_ROUTE_SUBSTANCE)
    ck.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd == "check":
        rep = verify_live_repo(a.root.resolve(), min_div=a.min_div, min_substance=a.min_substance)
        if a.json:
            print(json.dumps(rep, indent=2))
        else:
            for t, info in sorted(rep["topics"].items()):
                print(
                    f"  topic {t:16s} [{info['stage']:12s}] thms={info['public_theorems']:3d}/{info['maturity_threshold']} "
                    f"| landmarks={info['qualifying_landmarks']} | verified(2+)={info['verified_tawatur_2plus']} "
                    f"| gold_pillars(3/3)={info['gold_pillars_3of3']}"
                )
            for enc in rep["encouragements"]:
                print(f"  {enc}")
            for err in rep["errors"]:
                print(f"ERROR: {err}", file=sys.stderr)
            print("tawatur-policy: ok" if rep["ok"] else f"tawatur-policy: {len(rep['errors'])} error(s)")
        return 0 if rep["ok"] else 1
    return 2


if __name__ == "__main__":
    sys.exit(main())

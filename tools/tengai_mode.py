#!/usr/bin/env python3
"""tengai_mode.py - Switchable Blazing-Fast Tengai Modes, Auto-Router, and Seamless Tengoku Slice Coexistence.

  tengai_mode.py list [--slices-dir DIR]
  tengai_mode.py header --mode MODE [--slice SLICE ...] [--slices-dir DIR] [--no-solver]
  tengai_mode.py route "<lean statement or problem description>" [--slices-dir DIR]
  tengai_mode.py verify-coexistence [--root .] [--slices-dir DIR]

Each Tengai Mode loads ONLY its walled dependency cone and domain-scoped counterexamples, never loading
sibling specialisms into RAM or `TengaiSolver`'s search index. Any Mode can simultaneously mount one or
more deliberate `Tengoku` general-math `.olean` slices (`TengaiData.Foundation` + `TengaiData.Topic.<Slice>`)
on `LEAN_PATH` with zero namespace collisions and automatic `by tengai` / `#tengai_search` fusion.
Standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

MOD_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")

MODES: dict[str, dict] = {
    "surgical-robotics": {
        "module": "Tengai.Modes.SurgicalRobotics",
        "description": "3D SO(3)/SE(3), trocar RCM, separating-plane keep-out, antagonistic tendon wrists, dual-trocar skew-shaft collision, tissue palpation, CBF/passivity",
        "never_loads": ["Tengai.Physics", "Tengai.Arithmetic.Primes", "Tengai.Combinatorics.Graphs"],
        "nouns": (
            "TrocarSafeClearance",
            "rcmShaftPoint",
            "SeparatingPlane",
            "AnatomicalKeepOut",
            "wristManipGram",
            "GimbalLocked",
            "tendonPlus",
            "tendonMinus",
            "NoSlackTendonPair",
            "skewSepProj",
            "TissueStiffness3",
            "ValidTissue3",
            "twiceStrainEnergy3",
            "palpationForce3",
            "Pose3",
            "ValidPose3",
            "trocar",
            "surgical",
            "laparoscopic",
            "tendon",
            "palpation",
            "gimbal",
        ),
    },
    "physics": {
        "module": "Tengai.Modes.Physics",
        "description": "Central-force & rigid-body mechanics, Symplectic Leapfrog, 4D Minkowski relativity, Maxwell Poynting bounds, 2-level Bloch qubit & Second-Law detailed balance",
        "never_loads": ["Tengai.Robotics", "Tengai.Arithmetic.Primes", "Tengai.Combinatorics.Graphs"],
        "nouns": (
            "verletShadowEnergy",
            "leapfrogStep",
            "eulerStep",
            "harmEnergy",
            "Phase2",
            "ScaledLorentzParams",
            "Event4",
            "Timelike",
            "Spacelike",
            "Nullcone",
            "minkowskiSq",
            "lorentzBoostX",
            "EMField",
            "poyntingVec",
            "emTwiceEnergy",
            "ValidBloch3",
            "blochPurityDeficit",
            "dephaseBloch",
            "ValidUncertainty2",
            "schrodingerDet2",
            "DetailedBalance2",
            "markovFlux2",
            "thermodynamicAffinity2",
            "entropyProdProxy2",
            "torque3",
            "angMom3",
            "symplectic",
            "leapfrog",
            "lorentz",
            "minkowski",
            "poynting",
            "bloch",
            "qubit",
            "dephase",
            "thermodynamic",
            "schnakenberg",
        ),
    },
    "control-optimization": {
        "module": "Tengai.Modes.ControlOptimization",
        "description": "Bregman/Moreau/Huber convex optimization, Joseph-form discrete Kalman filtering, receding-horizon MPC terminal Lyapunov certificates, saddle duality, CBF/Hurwitz/passivity",
        "never_loads": ["Tengai.Physics", "Tengai.Robotics.SurgicalRCM", "Tengai.Robotics.DexterousTooling"],
        "nouns": (
            "DiscreteCBF",
            "DiscreteLyapunov",
            "Hurwitz2",
            "Hurwitz3",
            "PassivePort",
            "bregmanSq",
            "clampInt",
            "FirmlyNonExpansive1D",
            "softThresh",
            "twiceHuber",
            "gdQuadStep",
            "proxQuadNum",
            "josephCov1D",
            "kalmanInnovVar1D",
            "naiveKalmanCov1D",
            "MPCLyapunovCert",
            "mpcStageSum",
            "SaddlePoint1D",
            "fenchelQuadGap",
            "kalman",
            "joseph",
            "mpc",
            "lyapunov",
            "hurwitz",
            "bregman",
            "huber",
            "moreau",
            "saddle",
        ),
    },
    "discrete-algebra": {
        "module": "Tengai.Modes.DiscreteAlgebra",
        "description": "Primes & modular arithmetic, combinatorics & graph theory, Gaussian integers, Pell conic group, Hamilton quaternions, and 2x2 integer matrices",
        "never_loads": ["Tengai.Geometry", "Tengai.Robotics", "Tengai.Physics", "Tengai.Bounds.KalmanMPC"],
        "nouns": (
            "IsPrime",
            "ModEq",
            "Coprime",
            "SumTwoSq",
            "DiffTwoSq",
            "SumFourSq",
            "PellSol",
            "ScaledRotorQ",
            "fib",
            "choose",
            "cubeSum",
            "triSum",
            "InvolFixedMod2",
            "prime",
            "modular",
            "fibonacci",
            "binomial",
            "pell",
            "gaussian",
            "turan",
            "handshaking",
        ),
    },
    "core": {
        "module": "Tengai.Modes.Core",
        "description": "Foundational pure mathematics (`DiscreteAlgebra` + `Bounds.Inequalities` + `Bounds.HigherNorms`)",
        "never_loads": ["Tengai.Geometry", "Tengai.Robotics", "Tengai.Physics"],
        "nouns": ("SecantBound", "cauchy_schwarz", "chebyshev", "rearrangement", "bernoulli"),
    },
    "full": {
        "module": "Tengai",
        "description": "Omnibus mode loading all 7 mature cones and all counterexample banks simultaneously",
        "never_loads": [],
        "nouns": (),
    },
}

MODE_ALIASES: dict[str, str] = {
    "robotics": "surgical-robotics",
    "surgical": "surgical-robotics",
    "control": "control-optimization",
    "optimization": "control-optimization",
    "kalman": "control-optimization",
    "mpc": "control-optimization",
    "algebra": "discrete-algebra",
    "number-theory": "discrete-algebra",
    "combinatorics": "discrete-algebra",
    "all": "full",
    "omnibus": "full",
}


def normalize_mode(name: str) -> str:
    key = name.strip().lower().replace("_", "-")
    key = MODE_ALIASES.get(key, key)
    if key not in MODES:
        raise ValueError(f"unknown Tengai mode {name!r}; available: {sorted(MODES)}")
    return key


def discover_slices(slices_dir: Path | None) -> dict[str, dict]:
    """Inspect an unpacked `TengaiData` slice directory (`manifest.json` or `TengaiData/**/*.olean`)."""
    if slices_dir is None or not slices_dir.is_dir():
        return {}
    out: dict[str, dict] = {}
    manifest_path = slices_dir / "manifest.json"
    if manifest_path.is_file():
        m = json.loads(manifest_path.read_text(encoding="utf-8"))
        for layer in m.get("layers", []):
            mod = layer["module"]
            if not MOD_NAME_RE.fullmatch(mod):
                continue
            key = (layer.get("topic") or mod.removeprefix("TengaiData.").replace(".", "-")).lower()
            out[key] = {
                "module": mod,
                "topic": layer.get("topic"),
                "imports": layer.get("imports", []),
                "constants": layer.get("constants", 0),
                "keywords": layer.get("keywords", []),
            }
        return out

    td = slices_dir / "TengaiData"
    if td.is_dir():
        for olean in sorted(td.rglob("*.olean")):
            mod = olean.relative_to(slices_dir).with_suffix("").as_posix().replace("/", ".")
            if MOD_NAME_RE.fullmatch(mod):
                short = mod.removeprefix("TengaiData.Topic.").removeprefix("TengaiData.").lower().replace(".", "-")
                out[short] = {
                    "module": mod,
                    "topic": None if mod == "TengaiData.Foundation" else short,
                    "imports": ["TengaiData.Foundation"] if mod != "TengaiData.Foundation" and (td / "Foundation.olean").is_file() else [],
                    "constants": None,
                    "keywords": [short],
                }
    return out


def resolve_slice_modules(requested: list[str], slices_dir: Path | None) -> list[str]:
    catalog = discover_slices(slices_dir)
    by_mod_lower = {v["module"].lower(): v["module"] for v in catalog.values()}
    modules: list[str] = []
    for raw in requested:
        s = raw.strip()
        if not s:
            continue
        low = s.lower().replace("_", "-")
        if low in catalog:
            mod = catalog[low]["module"]
        elif s.lower() in by_mod_lower:
            mod = by_mod_lower[s.lower()]
        elif MOD_NAME_RE.fullmatch(s) and s.startswith("TengaiData."):
            mod = s
        else:
            avail = sorted(k for k in catalog if k != "foundation")
            raise ValueError(f"unknown Tengoku slice {s!r}; available in {slices_dir}: {avail}")
        if mod not in modules:
            modules.append(mod)
    return modules


def build_header(
    mode: str,
    slices: list[str] | None = None,
    slices_dir: Path | None = None,
    include_solver: bool = True,
) -> dict:
    mkey = normalize_mode(mode)
    mode_mod = MODES[mkey]["module"]
    slice_mods = resolve_slice_modules(slices or [], slices_dir)
    imports = [mode_mod, *slice_mods]
    if include_solver:
        imports.append("TengaiSolver")
    header = "".join(f"import {m}\n" for m in imports)
    return {
        "mode": mkey,
        "mode_module": mode_mod,
        "slice_modules": slice_mods,
        "imports": imports,
        "header": header,
        "slices_dir": str(slices_dir.resolve()) if slices_dir and slices_dir.is_dir() else None,
    }


def route_query(query: str, slices_dir: Path | None = None) -> dict:
    """Deterministic sub-2ms Noun & keyword auto-router choosing the leanest Mode + Tengoku slice(s)."""
    q_low = query.lower()
    scores: dict[str, int] = {}
    matched_by_mode: dict[str, list[str]] = {}
    for mkey in ("surgical-robotics", "physics", "control-optimization", "discrete-algebra", "core"):
        hits: list[str] = []
        sc = 0
        for noun in MODES[mkey]["nouns"]:
            if noun in query:
                sc += 3
                hits.append(noun)
            elif noun.lower() in q_low:
                sc += 1
                hits.append(noun)
        if sc > 0:
            scores[mkey] = sc
            matched_by_mode[mkey] = hits

    specialist_hits = [m for m in ("surgical-robotics", "physics") if scores.get(m, 0) >= 3]
    if len(specialist_hits) >= 2:
        chosen = "full"
    elif scores:
        chosen = max(scores.items(), key=lambda kv: (kv[1], kv[0] != "core"))[0]
    else:
        chosen = "core"

    recommended_slices: list[str] = []
    catalog = discover_slices(slices_dir)
    for skey, info in sorted(catalog.items()):
        if info["module"] == "TengaiData.Foundation":
            continue
        kws = [skey, *(info.get("keywords") or [])]
        if any(kw and kw.lower() in q_low for kw in kws):
            recommended_slices.append(info["module"])

    hdr = build_header(chosen, recommended_slices, slices_dir=slices_dir, include_solver=True)
    return {
        "recommended_mode": chosen,
        "scores": scores,
        "matched_nouns": matched_by_mode,
        "recommended_slices": recommended_slices,
        **hdr,
    }


def verify_coexistence(root: Path, slices_dir: Path | None = None) -> dict:
    """Verify via the Lean 4 kernel that sibling Modes never load each other AND coexist cleanly with Tengoku slices."""
    lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    lp = f"{slices_dir.resolve()}:{base_lp}" if slices_dir and slices_dir.is_dir() else base_lp
    env = {**os.environ, "LEAN_PATH": lp}

    isolation_checks: dict[str, dict] = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        for mkey in ("surgical-robotics", "physics", "control-optimization", "discrete-algebra", "core"):
            info = MODES[mkey]
            mod = info["module"]
            forbidden = info["never_loads"]
            probe = tdp / f"Iso_{mkey.replace('-', '_')}.lean"
            lines = [
                f"import {mod}",
                "import Lean",
                "open Lean in",
                "#eval show MetaM Unit from do",
                "  let env ← getEnv",
                "  let mods := env.header.moduleNames.map toString",
            ]
            for fpre in forbidden:
                lines.append(
                    f'  if mods.any (fun m => m == "{fpre}" || m.startsWith "{fpre}.") then throwError "forbidden {fpre} loaded in {mod}"'
                )
            lines.append('  IO.println s!"MODS={mods.size};CONSTS={env.constants.toList.length}"')
            probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
            r = subprocess.run([lean_bin, str(probe)], cwd=root, env=env, capture_output=True, text=True, check=False)
            if r.returncode != 0:
                raise RuntimeError(f"Mode isolation failed for {mkey}:\n{r.stdout}\n{r.stderr}")
            metrics = {}
            for ln in r.stdout.splitlines():
                if ln.startswith("MODS="):
                    for kv in ln.split(";"):
                        k, v = kv.split("=")
                        metrics[k.lower()] = int(v)
            isolation_checks[mkey] = {"isolated": True, "never_loaded_verified": forbidden, **metrics}

        slice_fusion = None
        catalog = discover_slices(slices_dir)
        topic_mods = sorted(v["module"] for v in catalog.values() if v["module"] != "TengaiData.Foundation")
        if topic_mods:
            joint = tdp / "JointModeAndSlices.lean"
            jlines = [
                "import Tengai.Modes.SurgicalRobotics",
                *(f"import {m}" for m in topic_mods),
                "import TengaiSolver",
                "",
                "open Tengai.Geometry Tengai.Robotics",
                "example (tr d : Vec3) (l1 l2 r : Int) (hr : 0 ≤ r) :",
                "    TrocarSafeClearance (rcmShaftPoint tr d l1) (rcmShaftPoint tr d l2) tr r := by tengai",
            ]
            joint.write_text("\n".join(jlines) + "\n", encoding="utf-8")
            rj = subprocess.run([lean_bin, str(joint)], cwd=root, env=env, capture_output=True, text=True, check=False)
            if rj.returncode != 0:
                raise RuntimeError(f"Mode + Tengoku slice coexistence failed:\n{rj.stdout}\n{rj.stderr}")
            slice_fusion = {"ok": True, "mounted_slices": topic_mods}

    return {"ok": True, "modes": isolation_checks, "slice_fusion": slice_fusion}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ls = sub.add_parser("list")
    p_ls.add_argument("--slices-dir", type=Path, default=None)

    p_hd = sub.add_parser("header")
    p_hd.add_argument("--mode", required=True)
    p_hd.add_argument("--slice", action="append", default=[])
    p_hd.add_argument("--slices-dir", type=Path, default=None)
    p_hd.add_argument("--no-solver", action="store_true")

    p_rt = sub.add_parser("route")
    p_rt.add_argument("query")
    p_rt.add_argument("--slices-dir", type=Path, default=None)

    p_vc = sub.add_parser("verify-coexistence")
    p_vc.add_argument("--root", type=Path, default=Path("."))
    p_vc.add_argument("--slices-dir", type=Path, default=None)

    a = ap.parse_args(argv)
    sdir = a.slices_dir or (Path(os.environ["TENGAI_SNAPSHOT_DIR"]) if os.environ.get("TENGAI_SNAPSHOT_DIR") else None)
    if a.cmd == "list":
        print(json.dumps({"modes": {k: {x: y for x, y in v.items() if x != "nouns"} for k, v in MODES.items()}, "slices": discover_slices(sdir)}, indent=2, sort_keys=True))
    elif a.cmd == "header":
        print(json.dumps(build_header(a.mode, a.slice, sdir, include_solver=not a.no_solver), indent=2, sort_keys=True))
    elif a.cmd == "route":
        print(json.dumps(route_query(a.query, sdir), indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_coexistence(a.root.resolve(), sdir), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""run_warrant.py - Default external independent kernel gate using OCaml WARRANT (competemath/warrant).

Exports every public theorem in `Tengai` via `lean4export Tengai -- <thms>` and verifies the complete
transitive kernel closure through WARRANT (`--allow-axioms` restricted strictly to `propext`,
`Classical.choice`, and `Quot.sound`), enforcing exit code `0` (`accepted`) and zero unpermitted axioms.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def run_warrant_gate(
    root: Path,
    lean4export_bin: Path,
    warrant_bin: Path,
    report_out: Path | None = None,
) -> dict:
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    audit_bin = root / ".lake" / "build" / "bin" / "tengai-audit"
    audit_cmd = [str(audit_bin)] if audit_bin.is_file() else ["lake", "exe", "tengai-audit"]
    r_stats = subprocess.run(
        [*audit_cmd, "--stats", "--module", "Tengai"],
        cwd=root,
        env={**os.environ, "LEAN_PATH": base_lp},
        capture_output=True,
        text=True,
        check=True,
    )
    stats = json.loads(r_stats.stdout.strip().splitlines()[-1])
    thms = sorted(stats.get("footprints", {}).keys())
    if not thms:
        return {"ok": True, "theorems_exported": 0, "verdict": "empty"}

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        ndjson_path = tdp / "tengai_export.ndjson"
        allow_path = tdp / "allowed_axioms.json"
        rep_path = report_out if report_out is not None else (tdp / "warrant_report.json")
        allow_path.write_text(json.dumps(list(STANDARD_AXIOMS)) + "\n", encoding="utf-8")

        with ndjson_path.open("wb") as out_f:
            rexp = subprocess.run(
                ["lake", "env", str(lean4export_bin), "Tengai", "--", *thms],
                cwd=root,
                stdout=out_f,
                stderr=subprocess.PIPE,
                check=False,
            )
        if rexp.returncode != 0:
            raise RuntimeError(f"lean4export failed ({rexp.returncode}):\n{rexp.stderr.decode('utf-8', 'replace')[:1500]}")

        rw = subprocess.run(
            [
                str(warrant_bin),
                "--allow-axioms",
                str(allow_path),
                "--report",
                str(rep_path),
                str(ndjson_path),
            ],
            cwd=root,
            capture_output=True,
            text=True,
            check=False,
        )
        rep_data = json.loads(rep_path.read_text(encoding="utf-8")) if rep_path.is_file() else {}
        if rw.returncode != 0:
            raise RuntimeError(
                f"WARRANT rejected/declined Tengai export (exit {rw.returncode}):\n"
                f"stdout: {rw.stdout}\nstderr: {rw.stderr}\nreport: {json.dumps(rep_data, indent=2)}"
            )
        return {
            "ok": True,
            "theorems_exported": len(thms),
            "export_bytes": ndjson_path.stat().st_size,
            "warrant_report": rep_data,
        }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path("."))
    ap.add_argument("--lean4export", type=Path, required=True)
    ap.add_argument("--warrant", type=Path, required=True)
    ap.add_argument("--report", type=Path, default=None)
    a = ap.parse_args(argv)
    res = run_warrant_gate(a.root.resolve(), a.lean4export.resolve(), a.warrant.resolve(), a.report)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

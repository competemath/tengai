"""Runs concrete positive/negative semantic sanity checks and live nameless `by tengai` demos against Tengai Core."""

import os
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class MathSanityTests(unittest.TestCase):
    def test_concrete_noun_sanity_and_live_solver_on_tengai_core(self):
        solver_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "TengaiSolver.olean"
        tengai_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "Tengai.olean"
        if not (solver_olean.exists() and tengai_olean.exists()):
            raise unittest.SkipTest("Tengai or TengaiSolver not built")
        lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        r = subprocess.run(
            [lean_bin, str(ROOT / "tests" / "sanity" / "MathSanity.lean")],
            cwd=ROOT,
            env={**os.environ, "LEAN_PATH": base_lp},
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertGreaterEqual(r.stdout.count("[tengai:DISPROVED]"), 7, r.stdout)
        self.assertGreaterEqual(r.stdout.count("[tengai:SEARCH]"), 3, r.stdout)
        self.assertIn("[tengai?]", r.stdout)


if __name__ == "__main__":
    unittest.main()

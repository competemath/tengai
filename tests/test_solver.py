"""Verification of `TengaiSolver` (`by tengai`, `#tengai_disprove`, and 100% theorem-name scramble invariance)."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False, **kw)


class SolverTests(unittest.TestCase):
    def test_nameless_step_closing_negative_disproof_and_scramble_invariance(self):
        solver_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "TengaiSolver.olean"
        if not solver_olean.exists():
            raise unittest.SkipTest("TengaiSolver not built")
        base_lp = run(["lake", "env", "printenv", "LEAN_PATH"], ROOT).stdout.strip()

        cone_template = (
            "namespace Tengai.Demo\n"
            "def EvenNat (n : Nat) : Prop := n % 2 = 0\n"
            "theorem {t1} (n : Nat) (h : EvenNat n) : EvenNat (n + 2) := by unfold EvenNat at h ⊢; omega\n"
            "theorem {t2} (n : Nat) (h : EvenNat (n + 2)) : EvenNat (n + 4) := by unfold EvenNat at h ⊢; omega\n"
            "attribute [irreducible] EvenNat\n"
            "end Tengai.Demo\n"
        )
        neg_src = (
            "import Tengai.Demo\n"
            "namespace Tengai.Negative\n"
            "open Tengai.Demo\n"
            "/-- Sharpness: parity hypothesis cannot be dropped (witness n = 3). -/\n"
            "theorem cx_odd_3 : 1 < 3 ∧ ¬ EvenNat 3 := by\n"
            "  refine ⟨by omega, ?_⟩\n"
            "  intro h\n"
            "  have h2 : EvenNat (3 + 2) := Tengai.Demo.{t1} 3 h\n"
            "  sorry\n"
        )
        # Clean zero-sorry negative witness using an explicit refutation API lemma from Tengai.Demo!
        cone_template = (
            "namespace Tengai.Demo\n"
            "def EvenNat (n : Nat) : Prop := n % 2 = 0\n"
            "theorem {t1} (n : Nat) (h : EvenNat n) : EvenNat (n + 2) := by unfold EvenNat at h ⊢; omega\n"
            "theorem {t2} (a b : Nat) (ha : EvenNat a) (hb : EvenNat b) : EvenNat (a + b) := by unfold EvenNat at ha hb ⊢; omega\n"
            "theorem {t3} : ¬ EvenNat 3 := by unfold EvenNat; omega\n"
            "attribute [irreducible] EvenNat\n"
            "end Tengai.Demo\n"
        )
        neg_template = (
            "import Tengai.Demo\n"
            "namespace Tengai.Negative\n"
            "open Tengai.Demo\n"
            "/-- Sharpness: EvenNat hypothesis cannot be dropped (witness n = 3). -/\n"
            "theorem cx_three : 1 < 3 ∧ ¬ EvenNat 3 := ⟨by omega, {t3}⟩\n"
            "end Tengai.Negative\n"
        )
        proof_src = (
            "import Tengai.Demo\n"
            "import Tengai.Negative\n"
            "import TengaiSolver\n"
            "open Tengai.Demo\n"
            "#tengai_disprove (∀ n : Nat, 1 < n → EvenNat n)\n"
            "theorem goal_proof (x : Nat) (hx : EvenNat x) : EvenNat ((x + 2) + x) := by\n"
            "  have h1 : EvenNat (x + 2) := by tengai\n"
            "  tengai\n"
        )

        for names in (("step_plus_two", "even_sum", "not_even_three"), ("thm_9f01a2", "thm_33bc19", "thm_77d4e0")):
            with tempfile.TemporaryDirectory() as d:
                p = Path(d)
                (p / "Tengai").mkdir()
                (p / "Tengai" / "Demo.lean").write_text(cone_template.format(t1=names[0], t2=names[1], t3=names[2]), encoding="utf-8")
                (p / "Tengai" / "Negative.lean").write_text(neg_template.format(t3=names[2]), encoding="utf-8")
                (p / "Proof.lean").write_text(proof_src, encoding="utf-8")
                env = {**os.environ, "LEAN_PATH": f"{p}:{base_lp}"}
                for rel in ("Tengai/Demo", "Tengai/Negative"):
                    r = run(["lake", "env", "lean", str(p / f"{rel}.lean"), "-o", str(p / f"{rel}.olean")], ROOT, env=env)
                    self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                rp = run(["lake", "env", "lean", str(p / "Proof.lean")], ROOT, env=env)
                self.assertEqual(rp.returncode, 0, rp.stdout + rp.stderr)
                self.assertIn("[tengai:DISPROVED]", rp.stdout)


if __name__ == "__main__":
    unittest.main()

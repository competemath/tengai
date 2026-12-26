"""Kernel verification tests for `tengai-lens-check` (`defeq`, `strengthen`, `equiv`, `split`, and refusal of false/sorry bridges)."""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False, **kw)


class LensCheckTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bin = ROOT / ".lake" / "build" / "bin" / "tengai-lens-check"
        if not cls.bin.exists():
            raise unittest.SkipTest("tengai-lens-check binary not built")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        mod = cls.dir / "LensFx.lean"
        mod.write_text(
            "namespace LensFx\n"
            "theorem old_gt (a b : Nat) : a > b → a ≠ b := fun h hEq => by subst hEq; exact Nat.lt_irrefl a h\n"
            "theorem new_lt (a b : Nat) : b < a → a ≠ b := fun h hEq => by subst hEq; exact Nat.lt_irrefl a h\n"
            "theorem old_spec (a : Nat) : 0 < a → 0 ≤ a := fun h => Nat.le_of_lt h\n"
            "theorem new_gen (a : Nat) : 0 ≤ a := Nat.zero_le a\n"
            "theorem old_succ (n : Nat) : Nat.succ n = n + 1 := rfl\n"
            "theorem new_add (n : Nat) : n + 1 = n + 1 := rfl\n"
            "theorem split_old (a b : Nat) : a ≤ b ∧ b ≤ a := sorry\n"
            "end LensFx\n",
            encoding="utf-8",
        )
        # Compile clean fixture without sorry for valid + invalid bridge testing
        mod.write_text(
            "namespace LensFx\n"
            "theorem old_gt (a b : Nat) : a > b → a ≠ b := fun h hEq => by subst hEq; exact Nat.lt_irrefl a h\n"
            "theorem new_lt (a b : Nat) : b < a → a ≠ b := fun h hEq => by subst hEq; exact Nat.lt_irrefl a h\n"
            "theorem old_spec : ∀ a : Nat, 1 ≤ a → 0 ≤ a := fun a _ => Nat.zero_le a\n"
            "theorem new_gen : ∀ a : Nat, 0 ≤ a := fun a => Nat.zero_le a\n"
            "def LeftProp : Prop := 1 = 1\n"
            "def RightProp : Prop := 2 = 2\n"
            "def CombinedProp : Prop := 1 = 1 ∧ 2 = 2\n"
            "theorem thm_combined : CombinedProp := ⟨rfl, rfl⟩\n"
            "theorem thm_left : LeftProp := rfl\n"
            "theorem thm_wrong : 1 = 2 → False := by decide\n"
            "end LensFx\n",
            encoding="utf-8",
        )
        olean = cls.dir / "LensFx.olean"
        c = run(["lake", "env", "lean", str(mod), "-o", str(olean)], ROOT)
        assert c.returncode == 0, c.stdout + c.stderr
        base_lp = run(["lake", "env", "printenv", "LEAN_PATH"], ROOT).stdout.strip()
        cls.env = {**os.environ, "LEAN_PATH": f"{cls.dir}:{base_lp}"}

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "tmp"):
            cls.tmp.cleanup()

    def check_bridges(self, rows):
        f = self.dir / "bridges.ndjson"
        f.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
        return run([str(self.bin), str(f), "--module", "LensFx"], ROOT, env=self.env)

    def test_valid_defeq_strengthen_equiv_and_split_bridges_pass_kernel(self):
        rows = [
            {"kind": "defeq", "old": ["LensFx", "old_gt"], "new": ["LensFx", "new_lt"]},
            {"kind": "strengthen", "old": ["LensFx", "old_spec"], "new": ["LensFx", "new_gen"], "fwd": "fun hnew a _ => hnew a"},
            {"kind": "equiv", "old": ["LensFx", "old_gt"], "new": ["LensFx", "new_lt"], "fwd": "fun h => h", "bwd": "fun h => h"},
            {
                "kind": "split",
                "old": ["LensFx", "thm_combined"],
                "new": ["LensFx", "thm_left"],
                "residual": ["LensFx", "RightProp"],
                "fwd": "fun hl hr => And.intro hl hr",
                "bwd": "fun hc => hc",
            },
        ]
        r = self.check_bridges(rows)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        summary = json.loads(r.stdout.strip().splitlines()[-1])
        self.assertEqual(summary["checked"], 4)

    def test_false_or_sorry_bridges_are_refused(self):
        bad_defeq = [{"kind": "defeq", "old": ["LensFx", "old_spec"], "new": ["LensFx", "new_gen"]}]
        self.assertNotEqual(self.check_bridges(bad_defeq).returncode, 0)

        bad_sorry = [{"kind": "strengthen", "old": ["LensFx", "thm_wrong"], "new": ["LensFx", "thm_left"], "fwd": "by sorry"}]
        r = self.check_bridges(bad_sorry)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("sorry", (r.stdout + r.stderr).lower())


if __name__ == "__main__":
    unittest.main()

"""End-to-end kernel tests for `tengai-audit` (axiom lock, unused hyps, vacuity, and Tawatur route verification)."""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False, **kw)


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.audit_bin = ROOT / ".lake" / "build" / "bin" / "tengai-audit"
        if not self.audit_bin.exists():
            raise unittest.SkipTest("tengai-audit not built")
        self.lean_bin = run(["lake", "env", "which", "lean"], ROOT).stdout.strip()
        self.base_lp = run(["lake", "env", "printenv", "LEAN_PATH"], ROOT).stdout.strip()

    def compile_and_audit(self, files: dict[str, str], module: str, extra_args: list[str] | None = None):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            env = {**os.environ, "LEAN_PATH": f"{p}:{self.base_lp}"}
            for rel, code in files.items():
                fp = p / rel
                fp.parent.mkdir(parents=True, exist_ok=True)
                fp.write_text(code, encoding="utf-8")
            for rel in files:
                src = p / rel
                olean = src.with_suffix(".olean")
                rc = run([self.lean_bin, "-R", str(p), str(src), "-o", str(olean)], ROOT, env=env)
                self.assertEqual(rc.returncode, 0, f"compile failed for {rel}:\n{rc.stdout}\n{rc.stderr}")
            return run([str(self.audit_bin), "--module", module, *(extra_args or [])], ROOT, env=env)

    def test_clean_module_passes_and_emits_stats(self):
        r = self.compile_and_audit(
            {
                "AuditFx/Clean.lean": (
                    "namespace AuditFx.Clean\n"
                    "theorem add_zero_right (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                    "theorem pos_add_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by omega\n"
                    "end AuditFx.Clean\n"
                )
            },
            "AuditFx.Clean",
            ["--stats"],
        )
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        data = json.loads(r.stdout.strip().splitlines()[-1])
        self.assertTrue(data["ok"])
        self.assertIn("AuditFx.Clean.pos_add_pos", data["footprints"])

    def test_custom_axiom_and_native_decide_are_rejected(self):
        r1 = self.compile_and_audit({"AuditAx.lean": "axiom fake_ax : False\ntheorem bad : False := fake_ax\n"}, "AuditAx")
        self.assertNotEqual(r1.returncode, 0)
        self.assertIn("unpermitted axiom", r1.stdout)

        r2 = self.compile_and_audit(
            {"AuditNd.lean": "theorem bad_nd : 2 + 2 = 4 := by native_decide\n"},
            "AuditNd",
        )
        self.assertNotEqual(r2.returncode, 0)
        self.assertIn("unpermitted axiom", r2.stdout)
        self.assertTrue("native_decide" in r2.stdout or "Lean.ofReduceBool" in r2.stdout, r2.stdout)

    def test_unused_hyp_and_vacuous_premises_are_rejected(self):
        r1 = self.compile_and_audit(
            {"AuditUnused.lean": "theorem bad_u (n : Nat) (_h : 0 < n) : n + 0 = n := Nat.add_zero n\n"},
            "AuditUnused",
        )
        self.assertNotEqual(r1.returncode, 0)
        self.assertIn("unused-hyp", r1.stdout)

        r2 = self.compile_and_audit(
            {"AuditVac.lean": "theorem bad_v (n : Nat) (h : n < 0) : n = 42 := by omega\n"},
            "AuditVac",
        )
        self.assertNotEqual(r2.returncode, 0)
        self.assertIn("vacuous-hyps", r2.stdout)

    def test_route_audit_checks_exact_expr_equality_and_divergence(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            env = {**os.environ, "LEAN_PATH": f"{p}:{self.base_lp}"}
            (p / "Prim.lean").write_text(
                "theorem h_a (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "theorem h_b (n : Nat) : 0 + n = n := Nat.zero_add n\n"
                "theorem main_t (n : Nat) : n + 0 = n := h_a n\n",
                encoding="utf-8",
            )
            (p / "GoodRoute.lean").write_text(
                "import Prim\n"
                "theorem alt_t (n : Nat) : n + 0 = n := by rw [Nat.add_comm]; exact h_b n\n",
                encoding="utf-8",
            )
            (p / "WrongRoute.lean").write_text(
                "import Prim\n"
                "theorem wrong_t (n : Nat) : 0 + n = n := h_b n\n",
                encoding="utf-8",
            )
            for name in ("Prim", "GoodRoute", "WrongRoute"):
                rc = run([self.lean_bin, "-R", str(p), str(p / f"{name}.lean"), "-o", str(p / f"{name}.olean")], ROOT, env=env)
                self.assertEqual(rc.returncode, 0, rc.stdout + rc.stderr)
            ok = run([str(self.audit_bin), "--route", "Prim", "main_t", "GoodRoute", "alt_t"], ROOT, env=env)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            j = json.loads(ok.stdout.strip().splitlines()[-1])
            self.assertTrue(j["ok"])
            self.assertGreater(j["jaccard_distance"], 0.5)

            bad = run([str(self.audit_bin), "--route", "Prim", "main_t", "WrongRoute", "wrong_t"], ROOT, env=env)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("statement mismatch", bad.stderr)


if __name__ == "__main__":
    unittest.main()

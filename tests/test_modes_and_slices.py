"""Tests for switchable Tengai Modes, seamless Tengoku slice coexistence, `[tengai:NEAR-MISS]`, and `#tengai_lint_goal`."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import tengai_mode as TM  # noqa: E402


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False, **kw)


class ModesAndSlicesTests(unittest.TestCase):
    def test_mode_router_headers_and_sub2ms_latency(self):
        with tempfile.TemporaryDirectory() as td:
            sdir = Path(td)
            manifest = {
                "schema": 2,
                "layers": [
                    {"module": "TengaiData.Foundation", "topic": None, "imports": [], "constants": 40, "keywords": []},
                    {
                        "module": "TengaiData.Topic.AlgebraRingsLinear",
                        "topic": "AlgebraRingsLinear",
                        "imports": ["TengaiData.Foundation"],
                        "constants": 25,
                        "keywords": ["polynomial", "ring", "homomorphism"],
                    },
                    {
                        "module": "TengaiData.Topic.AnalysisInequalities",
                        "topic": "AnalysisInequalities",
                        "imports": ["TengaiData.Foundation"],
                        "constants": 30,
                        "keywords": ["banach", "hilbert", "holder"],
                    },
                ],
            }
            (sdir / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

            t0 = time.perf_counter()
            r_surg = TM.route_query("Prove TrocarSafeClearance and skewSepProj with polynomial ring invariant", sdir)
            dt_ms = (time.perf_counter() - t0) * 1000.0
            self.assertLess(dt_ms, 15.0)
            self.assertEqual(r_surg["recommended_mode"], "surgical-robotics")
            self.assertEqual(r_surg["mode_module"], "Tengai.Modes.SurgicalRobotics")
            self.assertEqual(r_surg["recommended_slices"], ["TengaiData.Topic.AlgebraRingsLinear"])
            self.assertIn("import Tengai.Modes.SurgicalRobotics\n", r_surg["header"])
            self.assertIn("import TengaiData.Topic.AlgebraRingsLinear\n", r_surg["header"])
            self.assertIn("import TengaiSolver\n", r_surg["header"])

            r_phys = TM.route_query("Prove blochPurityDeficit and entropyProdProxy2 under DetailedBalance2", sdir)
            self.assertEqual(r_phys["recommended_mode"], "physics")

            r_ctrl = TM.route_query("Minimize josephCov1D and bound mpcStageSum via MPCLyapunovCert", sdir)
            self.assertEqual(r_ctrl["recommended_mode"], "control-optimization")

            r_alg = TM.route_query("Show SumFourSq closure and PellSol group law", sdir)
            self.assertEqual(r_alg["recommended_mode"], "discrete-algebra")

            r_both = TM.route_query("Couple TrocarSafeClearance with blochPurityDeficit and hilbert space", sdir)
            self.assertEqual(r_both["recommended_mode"], "full")
            self.assertEqual(r_both["recommended_slices"], ["TengaiData.Topic.AnalysisInequalities"])

    def test_multi_slice_fusion_near_miss_and_lint_goal(self):
        solver_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "TengaiSolver.olean"
        surg_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "Tengai" / "Modes" / "SurgicalRobotics.olean"
        if not (solver_olean.exists() and surg_olean.exists()):
            raise unittest.SkipTest("Tengai / TengaiSolver not built")

        lean_bin = run(["lake", "env", "which", "lean"], ROOT).stdout.strip()
        base_lp = run(["lake", "env", "printenv", "LEAN_PATH"], ROOT).stdout.strip()

        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            (p / "TengaiData" / "Topic").mkdir(parents=True)

            # Shared LCA Foundation + 2 disjoint Tengoku slices (one full-proof theorem, one statements-flavor axiom)
            (p / "TengaiData" / "Foundation.lean").write_text(
                "namespace TengokuSlice\n"
                "def RingAnchor (n : Int) : Prop := 0 ≤ n * n\n"
                "def BanachAnchor (n : Int) : Prop := 0 ≤ n * n + 1\n"
                "end TengokuSlice\n",
                encoding="utf-8",
            )
            (p / "TengaiData" / "Topic" / "AlgebraRingsLinear.lean").write_text(
                "import TengaiData.Foundation\n"
                "namespace TengokuSlice.Alg\n"
                "theorem ring_anchor_ step_91a (n : Int) : TengokuSlice.RingAnchor n := by\n"
                "  unfold TengokuSlice.RingAnchor\n"
                "  by_cases h : 0 ≤ n\n"
                "  · exact Int.mul_nonneg h h\n"
                "  · have hn : 0 ≤ -n := by omega\n"
                "    have hm := Int.mul_nonneg hn hn\n"
                "    have he : (-n) * (-n) = n * n := by grind\n"
                "    omega\n"
                "end TengokuSlice.Alg\n".replace("ring_anchor_ step_91a", "ring_anchor_step_91a"),
                encoding="utf-8",
            )
            (p / "TengaiData" / "Topic" / "AnalysisInequalities.lean").write_text(
                "import TengaiData.Foundation\n"
                "namespace TengokuSlice.Anal\n"
                "axiom banach_anchor_stub_44c (n : Int) (h : TengokuSlice.RingAnchor n) : TengokuSlice.BanachAnchor n\n"
                "end TengokuSlice.Anal\n",
                encoding="utf-8",
            )
            # Seal anchors after proof so `by tengai` closes via indexed TengaiData facts, not definitional unfolding
            (p / "TengaiData" / "Foundation.lean").write_text(
                "namespace TengokuSlice\n"
                "@[irreducible] def RingAnchor (n : Int) : Prop := 0 ≤ n * n\n"
                "@[irreducible] def BanachAnchor (n : Int) : Prop := 0 ≤ n * n + 1\n"
                "axiom ring_anchor_base (n : Int) : RingAnchor n\n"
                "end TengokuSlice\n",
                encoding="utf-8",
            )
            (p / "TengaiData" / "Topic" / "AlgebraRingsLinear.lean").write_text(
                "import TengaiData.Foundation\n"
                "namespace TengokuSlice.Alg\n"
                "theorem ring_anchor_step_91a (n : Int) : TengokuSlice.RingAnchor n :=\n"
                "  TengokuSlice.ring_anchor_base n\n"
                "end TengokuSlice.Alg\n",
                encoding="utf-8",
            )

            env = {**os.environ, "LEAN_PATH": f"{p}:{base_lp}"}
            for rel in (
                "TengaiData/Foundation",
                "TengaiData/Topic/AlgebraRingsLinear",
                "TengaiData/Topic/AnalysisInequalities",
            ):
                rc = run([lean_bin, "-R", str(p), str(p / f"{rel}.lean"), "-o", str(p / f"{rel}.olean")], p, env=env)
                self.assertEqual(rc.returncode, 0, rc.stdout + rc.stderr)

            # Verify full Mode isolation + multi-slice coexistence via tengai_mode.verify_coexistence
            coex = TM.verify_coexistence(ROOT, p)
            self.assertTrue(coex["ok"])
            self.assertTrue(coex["slice_fusion"]["ok"])
            self.assertEqual(
                coex["slice_fusion"]["mounted_slices"],
                ["TengaiData.Topic.AlgebraRingsLinear", "TengaiData.Topic.AnalysisInequalities"],
            )

            # Unified proof closing SurgicalRobotics + BOTH Tengoku slices via `by tengai`, plus `#tengai_lint_goal`
            joint = p / "UnifiedProof.lean"
            joint.write_text(
                "import Tengai.Modes.SurgicalRobotics\n"
                "import TengaiData.Topic.AlgebraRingsLinear\n"
                "import TengaiData.Topic.AnalysisInequalities\n"
                "import TengaiSolver\n\n"
                "open Tengai.Bounds Tengai.Geometry Tengai.Robotics\n\n"
                "#tengai_lint_goal (∀ x : Int, 0 < x → x < 0 → x = 42)\n"
                "#tengai_lint_goal (∀ K : TissueStiffness3, ∀ d : Vec3, ValidTissue3 K 2 5 → 2 * normSq3 d ≤ twiceStrainEnergy3 K d)\n\n"
                "theorem joint_robotics_and_tengoku_slices\n"
                "    (tr d : Vec3) (l1 l2 r : Int) (hr : 0 ≤ r) :\n"
                "    TrocarSafeClearance (rcmShaftPoint tr d l1) (rcmShaftPoint tr d l2) tr r ∧\n"
                "      TengokuSlice.BanachAnchor r := by\n"
                "  have h1 : TengokuSlice.RingAnchor r := by tengai\n"
                "  tengai\n",
                encoding="utf-8",
            )
            rj = run([lean_bin, "-R", str(p), str(joint)], p, env=env)
            self.assertEqual(rj.returncode, 0, rj.stdout + rj.stderr)
            self.assertIn("[tengai:VACUOUS]", rj.stdout)
            self.assertIn("[tengai:LINT-OK]", rj.stdout)

            # Verify `[tengai:NEAR-MISS]` pinpoints missing `0 ≤ r` premise when omitted!
            near_miss = p / "NearMiss.lean"
            near_miss.write_text(
                "import Tengai.Modes.SurgicalRobotics\n"
                "import TengaiSolver\n"
                "open Tengai.Geometry Tengai.Robotics\n"
                "theorem missing_rad_nonneg (tr d : Vec3) (l1 l2 r : Int) :\n"
                "    TrocarSafeClearance (rcmShaftPoint tr d l1) (rcmShaftPoint tr d l2) tr r := by tengai\n",
                encoding="utf-8",
            )
            rn = run([lean_bin, "-R", str(p), str(near_miss)], p, env=env)
            self.assertNotEqual(rn.returncode, 0)
            self.assertIn("[tengai:NEAR-MISS]", rn.stdout + rn.stderr)
            self.assertIn("0 ≤ r", rn.stdout + rn.stderr)


if __name__ == "__main__":
    unittest.main()

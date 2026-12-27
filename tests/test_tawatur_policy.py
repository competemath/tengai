"""Unit tests for the two-speed Tawatur policy, 3-proof cap, pillar encouragement, and Tawatur consolidation."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import tawatur_policy as tp  # noqa: E402


def fp(prefix: str, n: int = 6) -> set[str]:
    return {f"{prefix}_{i}" for i in range(n)}


class TawaturPolicyTests(unittest.TestCase):
    def test_immature_topic_allows_fast_foundational_growth(self):
        cones = {"Arithmetic": {"parents": [], "maturity_threshold": 90}}
        data = [{"id": "eq.0h1v.s4.000000000001", "name": "Tengai.Arithmetic.t1", "module": "Tengai.Arithmetic.Basic", "tier": "landmark"}]
        rep = tp.evaluate_policy(cones, {"Arithmetic": 30}, data, {})
        self.assertTrue(rep["ok"], rep)
        self.assertEqual(rep["topics"]["Arithmetic"]["stage"], "foundational")

    def test_mature_topic_requires_two_independent_proofs_for_landmarks_not_auxiliaries(self):
        cones = {"Arithmetic": {"parents": [], "maturity_threshold": 90}}
        # 100 theorems -> requires ceil(5%) = 5 landmarks
        data = [
            {"id": f"eq.0h1v.s4.00000000000{i}", "name": f"Tengai.Arithmetic.lm_{i}", "module": "Tengai.Arithmetic.Core", "tier": "landmark"}
            for i in range(1, 6)
        ] + [
            {"id": "eq.0h1v.s4.000000000099", "name": "Tengai.Arithmetic.aux_1", "module": "Tengai.Arithmetic.Core", "tier": "foundational"}
        ]
        # Fail when landmarks have only 1 proof
        rep_fail = tp.evaluate_policy(cones, {"Arithmetic": 100}, data, {})
        self.assertFalse(rep_fail["ok"])
        self.assertTrue(any("1/2 required independent proofs" in e for e in rep_fail["errors"]))

        # Pass when all 5 landmarks have 2 genuinely divergent proofs, even though aux_1 has only 1 proof!
        fps = {
            f"eq.0h1v.s4.00000000000{i}": [("primary", fp(f"a{i}")), ("route-1", fp(f"b{i}"))]
            for i in range(1, 6)
        }
        rep_ok = tp.evaluate_policy(cones, {"Arithmetic": 100}, data, fps)
        self.assertTrue(rep_ok["ok"], rep_ok)
        self.assertEqual(rep_ok["topics"]["Arithmetic"]["verified_tawatur_2plus"], 5)

    def test_three_proof_encouragement_and_hard_cap_at_three(self):
        cones = {"Arithmetic": {"parents": [], "maturity_threshold": 10}}
        data = [
            {"id": "eq.0h1v.s4.000000000001", "name": "Tengai.Arithmetic.pillar_two", "module": "Tengai.Arithmetic.Core", "tier": "pillar"},
            {"id": "eq.0h1v.s4.000000000002", "name": "Tengai.Arithmetic.pillar_three", "module": "Tengai.Arithmetic.Core", "tier": "pillar"},
            {"id": "eq.0h1v.s4.000000000003", "name": "Tengai.Arithmetic.lm_three", "module": "Tengai.Arithmetic.Core", "tier": "landmark"},
        ]
        fps = {
            "eq.0h1v.s4.000000000001": [("primary", fp("p1")), ("route-1", fp("q1"))],
            "eq.0h1v.s4.000000000002": [("primary", fp("p2")), ("route-1", fp("q2")), ("route-2", fp("r2"))],
            "eq.0h1v.s4.000000000003": [("primary", fp("p3")), ("route-1", fp("q3"))],
        }
        rep = tp.evaluate_policy(cones, {"Arithmetic": 12}, data, fps)
        self.assertTrue(rep["ok"], rep)
        self.assertEqual(rep["topics"]["Arithmetic"]["gold_pillars_3of3"], 1)
        self.assertEqual(len(rep["encouragements"]), 1)
        self.assertIn("ENCOURAGE_3RD_PROOF", rep["encouragements"][0])

        # Hard cap: 4 total proofs MUST fail
        fps["eq.0h1v.s4.000000000002"].append(("route-3", fp("s2")))
        rep_over = tp.evaluate_policy(cones, {"Arithmetic": 12}, data, fps)
        self.assertFalse(rep_over["ok"])
        self.assertTrue(any("hard cap of 3" in e for e in rep_over["errors"]))

    def test_alias_route_is_rejected(self):
        ev = tp.evaluate_route_set([("primary", fp("x", 10)), ("route-1", fp("x", 9) | {"y"})])
        self.assertFalse(ev["ok"])
        self.assertEqual(ev["tier_status"], "non_divergent")

    def test_consolidate_by_tawatur_prioritizes_gold_pillars_and_bridges_over_silo_citations(self):
        cands = [
            {"id": "silo_1", "cites": 500, "bridge": False, "silo": True},
            {"id": "silo_2", "cites": 400, "bridge": False, "silo": True},
            {"id": "bridge_1", "cites": 15, "bridge": True, "silo": False},
            {"id": "pillar_dep", "cites": 10, "bridge": False, "silo": False},
            {"id": "pillar_thm", "cites": 20, "bridge": True, "silo": False},
        ]
        landmarks = [{"id": "pillar_thm", "route_count": 3, "union_footprint": ["pillar_dep"]}]
        res = tp.consolidate_by_tawatur(cands, landmarks, budget=3)
        self.assertEqual(res["selected_ids"], ["pillar_thm", "pillar_dep", "bridge_1"])


if __name__ == "__main__":
    unittest.main()

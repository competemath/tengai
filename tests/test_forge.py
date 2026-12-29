"""Unit tests for `tools/tengai_forge.py` and `tools/run_warrant.py` infra tooling."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import tengai_forge as tf  # noqa: E402
import run_warrant as rw  # noqa: E402


class ForgeAndWarrantTests(unittest.TestCase):
    def test_register_landmark_stays_strictly_provenance_free_and_preserves_existing_id(self):
        fake_stats = {
            "isnad": {
                "Tengai.Robotics.demo_thm": {
                    "id": "le.1h2v.s15.112233445566",
                    "module": "Tengai.Robotics.SurgicalRCM",
                    "hyps": 1,
                    "vars": 2,
                    "size": 15,
                }
            }
        }
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            rec = tf.register_landmark(
                p,
                "Tengai.Robotics.demo_thm",
                "pillar",
                stats=fake_stats,
                routes=[("route-1.lean", "Tawatur.Demo.demo_thm", "Geometric proof")],
            )
            self.assertEqual(rec["id"], "le.1h2v.s15.112233445566")
            self.assertNotIn("promoted_from", rec)
            saved = json.loads((p / "data" / "le.1h2v.s15.112233445566.json").read_text(encoding="utf-8"))
            self.assertNotIn("promoted_from", saved)
            self.assertEqual(saved["topic"], "Robotics")
            rjson = json.loads((p / "tawatur" / "le.1h2v.s15.112233445566" / "route.json").read_text(encoding="utf-8"))
            self.assertEqual(len(rjson["routes"]), 1)

    def test_all_new_data_records_in_repo_have_zero_provenance_leak(self):
        existing_baseline = {
            "cop.0h1v.s6.a1b2c3d4e506",
            "eq.0h1v.s6.a1b2c3d4e503",
            "eq.0h1v.s7.a1b2c3d4e505",
            "ex.0h1v.s8.a1b2c3d4e501",
            "le.0h4v.s12.a1b2c3d4e507",
            "ne.1h2v.s10.a1b2c3d4e502",
            "s4.2h2v.s9.a1b2c3d4e504",
        }
        data_files = sorted((ROOT / "data").glob("*.json"))
        self.assertGreaterEqual(len(data_files), 45)
        for f in data_files:
            if f.stem in existing_baseline:
                continue
            rec = json.loads(f.read_text(encoding="utf-8"))
            self.assertNotIn("promoted_from", rec, f"{f.name} leaked upstream provenance into Tengai")

    def test_warrant_allowed_axioms_lock(self):
        self.assertEqual(rw.STANDARD_AXIOMS, ("propext", "Classical.choice", "Quot.sound"))


if __name__ == "__main__":
    unittest.main()

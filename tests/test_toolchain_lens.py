"""Unit tests for tools/toolchain_lens.py (tracks.toml policy, Init diffing, and format-3 NDJSON relocation)."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import toolchain_lens as tl  # noqa: E402


class ToolchainLensTests(unittest.TestCase):
    def test_repository_tracks_toml_agrees_with_lean_toolchain(self):
        self.assertEqual(tl.check_tracks(ROOT / "tracks.toml", ROOT / "lean-toolchain"), [])

    def test_tracks_validation_catches_mismatch_and_bad_order(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            (p / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n", encoding="utf-8")
            (p / "tracks.toml").write_text(
                'rolling_minors = 3\nhead = "leanprover/lean4:v4.37.1"\n'
                'back_lenses = ["leanprover/lean4:v4.35.0", "leanprover/lean4:v4.36.0"]\n',
                encoding="utf-8",
            )
            probs = tl.check_tracks(p / "tracks.toml", p / "lean-toolchain")
            self.assertTrue(any("strictly downward" in x for x in probs), probs)

    def test_diff_and_adapt_relocate_public_and_internal_shifted_helpers_only(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            hi = p / "hi.tsv"
            lo = p / "lo.tsv"
            hi.write_text(
                "Nat\tind\t0\t111\tpublic\n"
                "Nat.gcd\tdef\t0\t222\tpublic\n"
                "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1\tthm\t0\t999\tinternal\n"
                "Init.New437Lemma\tthm\t0\t555\tpublic\n",
                encoding="utf-8",
            )
            lo.write_text(
                "Nat\tind\t0\t111\tpublic\n"
                "Nat.gcd\tdef\t0\t222\tpublic\n"
                "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1\tthm\t0\t888\tinternal\n",
                encoding="utf-8",
            )
            diff = tl.diff_sigs(tl.read_sigs(hi), tl.read_sigs(lo), "v4.37.1", "v4.36.0")
            self.assertEqual(diff["exact_public"], 2)
            self.assertEqual(diff["backfill_count"], 1)
            self.assertEqual(diff["shifted"], ["_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1"])

            sample_export = [
                '{"meta":{"format":{"version":"3.0.0"}}}',
                '{"in":1,"str":{"pre":0,"str":"_private"}}',
                '{"in":2,"str":{"pre":1,"str":"Init"}}',
                '{"in":3,"str":{"pre":2,"str":"Data"}}',
                '{"in":4,"str":{"pre":3,"str":"Nat"}}',
                '{"in":5,"str":{"pre":4,"str":"Gcd"}}',
                '{"in":6,"num":{"pre":5,"i":0}}',
                '{"in":7,"str":{"pre":6,"str":"Nat"}}',
                '{"in":8,"str":{"pre":7,"str":"gcd"}}',
                '{"in":9,"str":{"pre":8,"str":"_unary"}}',
                '{"in":10,"str":{"pre":9,"str":"_proof_1"}}',
                '{"in":11,"str":{"pre":0,"str":"Tengai"}}',
                '{"in":12,"str":{"pre":11,"str":"my_thm"}}',
                '{"thm":{"name":10,"levelParams":[],"type":1,"value":1}}',
                '{"thm":{"name":12,"levelParams":[],"type":1,"value":1}}',
            ]
            adapted, reloc = tl.adapt_ndjson(
                sample_export,
                set(diff["shifted"]) | {"Tengai.my_thm"},
                prefix="_bf437",
            )
            self.assertEqual(reloc, ["_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1"])
            self.assertIn('"_bf437__proof_1"', adapted[10])
            # Tengai constants are protected and never renamed
            self.assertIn('"my_thm"', adapted[12])


if __name__ == "__main__":
    unittest.main()

"""tengai-replay: an export of a fixture becomes a built .olean through the kernel; a corrupted export is refused. CI runs it after building lean4export.

Needs: LEAN4EXPORT (path of the lean4export binary), and `lake build tengai-replay` done. Without LEAN4EXPORT every test is skipped (a laptop has no Lean here: CI is where this runs).
"""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "replay" / "fixture"
EXPORTER = os.environ.get("LEAN4EXPORT")


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False, **kw)


@unittest.skipUnless(EXPORTER, "LEAN4EXPORT is not set")
class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        b = run(["lake", "build"], FIXTURE)
        assert b.returncode == 0, b.stdout + b.stderr
        e = run(["lake", "env", EXPORTER, "Fx"], FIXTURE)
        assert e.returncode == 0, e.stderr
        cls.export = cls.dir / "fx.ndjson"
        cls.export.write_text(e.stdout, encoding="utf-8")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def replay(self, export, out, *extra):
        return run(["lake", "exe", "tengai-replay", str(export), "--module", "TengaiData.Fx", "--out", str(out), *extra], ROOT)

    def check(self, out, name):
        env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
        return run(["lake", "env", "lean", str(ROOT / "tests" / "replay" / name)], ROOT, env=env)

    def test_the_fixture_is_replayed_and_used(self):
        out = self.dir / "out"
        r = self.replay(self.export, out)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        stats = json.loads(r.stdout.strip().splitlines()[-1])["replay"]
        self.assertGreater(stats["added"], 10)
        self.assertGreater(stats["skipped"], 5)  # Lean core's own constants are not added again
        self.assertGreaterEqual(stats["inductives"], 3)  # Color, Pt, Tree
        self.assertTrue((out / "TengaiData" / "Fx.olean").exists())
        env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
        c = run(["lake", "env", "lean", str(ROOT / "tests" / "replay" / "check.lean")], ROOT, env=env)
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        # the axioms are the ones the proofs use, and nothing else
        self.assertIn("'Fx.add_swap' does not depend on any axioms", c.stdout)
        self.assertIn("Quot.sound", c.stdout.split("Fx.fun_ext_ex")[1].split("Fx.")[0])
        self.assertIn("Classical.choice", c.stdout.split("Fx.em_ex")[1])

    def test_extension_entries_are_carried_and_without_them_the_goal_fails(self):
        # negative control: a plain replay holds the kernel constants only, so instance synthesis and reducible unfolding find nothing
        plain = self.dir / "plain"
        self.assertEqual(self.replay(self.export, plain).returncode, 0)
        c = self.check(plain, "check_ext.lean")
        self.assertNotEqual(c.returncode, 0, c.stdout)
        self.assertIn("synthesize", c.stdout + c.stderr)
        # what Lean keeps about the constants, read where they were built, then put back
        added, ext, withext = self.dir / "added.jsonl", self.dir / "ext.jsonl", self.dir / "withext"
        self.assertEqual(self.replay(self.export, self.dir / "pass1", "--added", str(added)).returncode, 0)
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "Fx"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        ext.write_text(x.stdout, encoding="utf-8")
        rows = [json.loads(ln) for ln in x.stdout.splitlines()]
        kinds = {k for r in rows for k in r if k != "n"}
        self.assertEqual(kinds, {"red", "proj", "class", "inst", "sinst", "bi", "st"})
        r = self.replay(self.export, withext, "--ext", str(ext))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        counts = json.loads(r.stdout.strip().splitlines()[-1])["ext"]
        self.assertGreaterEqual(counts["instances"], 1)
        self.assertGreaterEqual(counts["classes"], 1)
        self.assertGreaterEqual(counts["reducibility"], 1)
        c = self.check(withext, "check_ext.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        self.assertIn("instSzNat", c.stdout)

    def test_instances_are_added_as_the_source_holds_them_so_that_private_constants_with_one_user_facing_name_do_not_collide(self):
        # Lean keeps the constants added to an environment in a registry by their name WITHOUT the private prefix; the second private constant with a name that is taken panics there and is not found by Lean's lookups,
        # though the kernel has it (the first whole-tree comparison lost 5 instances to `Unknown constant`, all private). Two modules of the fixture each have `private instance Fx.instCollide`.
        e = run(["lake", "env", EXPORTER, "FxA", "FxB"], FIXTURE)
        self.assertEqual(e.returncode, 0, e.stderr)
        export = self.dir / "collide.ndjson"
        export.write_text(e.stdout, encoding="utf-8")
        added = self.dir / "collide-added.jsonl"
        both = ["lake", "exe", "tengai-replay", str(export), "--module", "TengaiData.FxAB"]
        self.assertEqual(run([*both, "--out", str(self.dir / "collide-pass1"), "--added", str(added)], ROOT).returncode, 0)
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "FxA", "FxB"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        rows = [json.loads(ln) for ln in x.stdout.splitlines()]
        private = [r for r in rows if "inst" in r and r["n"][0] == "_private"]
        self.assertEqual(sorted(r["n"][1] for r in private), ["FxA", "FxB"])
        for r in private:
            self.assertIn("keys", r["inst"], r)  # the entry as the source holds it
            self.assertTrue(r["inst"]["synth"] == [] or all(isinstance(i, int) for i in r["inst"]["synth"]), r)
        out = self.dir / "collide-out"
        r = run([*both, "--out", str(out), "--ext", str(self.write_rows(rows, "collide-ext.jsonl"))], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        counts = json.loads(r.stdout.strip().splitlines()[-1])["ext"]
        self.assertEqual(counts["failed"], 0, r.stderr)
        self.assertEqual(counts["carriedInstances"], counts["instances"] + counts["scopedInstances"])  # every registration came from a row's entry
        c = self.check(out, "check_collide.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        # read back from the replayed module by the same tool, the entries (their keys included) are the source's: what was added is what the source holds, not what the replay would compute
        env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
        y = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "TengaiData.FxAB"], ROOT, env=env)
        self.assertEqual(y.returncode, 0, y.stderr)
        back = {tuple(json.loads(ln)["n"]): json.loads(ln) for ln in y.stdout.splitlines()}
        for r in private:
            self.assertEqual(back[tuple(r["n"])]["inst"], r["inst"])
        # the control, and the fallback for a file of an older tool (rows without keys): the instance is computed from its type by `addInstance`, which needs Lean's lookups, and one of the two is not found
        def without_keys(e):
            return {k: v for k, v in e.items() if k not in ("keys", "synth")}

        old = [{**r, **({"inst": without_keys(r["inst"])} if "inst" in r else {}), **({"sinst": [without_keys(e) for e in r["sinst"]]} if "sinst" in r else {})} for r in rows]
        r = run([*both, "--out", str(self.dir / "collide-old"), "--ext", str(self.write_rows(old, "collide-ext-old.jsonl"))], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        counts = json.loads(r.stdout.strip().splitlines()[-1])["ext"]
        self.assertEqual(counts["carriedInstances"], 0)
        if counts["failed"] >= 1:
            self.assertIn("Unknown constant", r.stderr)
        else:
            self.assertEqual(self.check(self.dir / "collide-old", "check_collide.lean").returncode, 0)

    def test_the_binders_of_a_type_are_read_through_expression_metadata(self):
        # the first whole-tree comparison listed nine `_proof_N` constants as differing: Tengoku's type has a metadata node after its seventh to tenth binder and a replayed type has none, so the telescope of the
        # source stopped there and the snapshot's went on, two binders longer. `tengai-extinfo` now looks through the node, on both sides.
        names = self.dir / "md-names.jsonl"
        names.write_text(json.dumps(["FxMd", "throughMData"]) + "\n", encoding="utf-8")
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(names), "FxMd"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        (row,) = [json.loads(ln) for ln in x.stdout.splitlines()]
        self.assertEqual(row["bi"], [[["a"], "implicit"], [["b"], "default"]])

    @staticmethod
    def share_the_arrow_name(text, hygienic="a._@._internal._hyg.0", plain="a"):
        """what lean4export does when it meets, before it meets the arrow `(a : #0) → Prop` of `Pred`, another arrow equal to it up to binder names: it shares the term and keeps the name of the first. The export of the
        fixture has one name for that node (the source's, hygienic); this writes the other one (a plain name) into every such node, as the sharing would."""
        lines = text.splitlines()
        names, bvar0, sort0, top = {}, set(), set(), 0
        for ln in lines:
            if ln.startswith('{"in"'):
                o = json.loads(ln)
                v = o.get("str") or o["num"]
                part = v["str"] if "str" in v else str(v["i"])
                names[o["in"]] = f"{names[v['pre']]}.{part}" if v["pre"] in names else part
                top = max(top, o["in"])
            elif ln.startswith('{"ie"') or ln.startswith('{"bvar"') or ln.startswith('{"sort"'):
                o = json.loads(ln)
                if o.get("bvar") == 0:
                    bvar0.add(o["ie"])
                if o.get("sort") == 0:
                    sort0.add(o["ie"])
        by_name = {n: i for i, n in names.items()}
        plain_id, hyg_id = by_name.get(plain), by_name[hygienic]
        edited = 0
        # the node is `{"forallE": {..., "name": hygienic id, "type": bvar 0, "body": Prop}, "ie": n}`
        rewritten = []
        for ln in lines:
            if ln.startswith('{"forallE"'):
                o = json.loads(ln)
                f = o["forallE"]
                if f["name"] == hyg_id and f["type"] in bvar0 and f["body"] in sort0:
                    if plain_id is None:
                        plain_id = top + 1
                        rewritten.append(json.dumps({"in": plain_id, "str": {"pre": 0, "str": plain}}, separators=(",", ":")))
                    f["name"] = plain_id
                    ln = json.dumps(o, separators=(",", ":"))
                    edited += 1
            rewritten.append(ln)
        return "\n".join(rewritten) + "\n", edited

    def test_the_binder_names_of_a_recursor_are_the_sources_when_the_kernel_took_them_from_a_definition_it_unfolds(self):
        # the whole-tree comparison of Tengai v0.0.22 had 11 binder differences left, all recursors: the source's index binder is `a✝`, the replay's is `a`. The kernel names the index binder of a recursor after the binder of the
        # arrow it finds by unfolding the declared type of the family (`: ObjectProperty C` is `C → Prop`), and lean4export shares terms that are equal up to binder names, keeping the first it saw: the replayed `Pred`
        # below has an arrow with another binder, so the recursor the kernel generates has it too. A `bi` row puts back the binders of a declared type before the kernel sees it, never the ones inside a value.
        e = run(["lake", "env", EXPORTER, "FxIdx"], FIXTURE)
        self.assertEqual(e.returncode, 0, e.stderr)
        shared, edited = self.share_the_arrow_name(e.stdout)
        self.assertGreaterEqual(edited, 1, "the arrow of `Pred` is in the export, with the source's binder")
        export = self.dir / "idx.ndjson"
        export.write_text(shared, encoding="utf-8")
        added = self.dir / "idx-added.jsonl"
        both = ["lake", "exe", "tengai-replay", str(export), "--module", "TengaiData.FxIdx"]
        self.assertEqual(run([*both, "--out", str(self.dir / "idx-pass1"), "--added", str(added)], ROOT).returncode, 0)
        extinfo = str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo")
        x = run(["lake", "env", extinfo, str(added), "FxIdx"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        rows = [json.loads(ln) for ln in x.stdout.splitlines()]
        source = {tuple(r["n"]): r["bi"] for r in rows if "bi" in r}
        self.assertEqual(source[("FxIdx", "Cl", "rec")][4], [["a", "_@", "_internal", "_hyg", 0], "implicit"], "the source's index binder of the recursor is hygienic")

        def read(out):
            env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
            y = run(["lake", "env", extinfo, str(added), "TengaiData.FxIdx"], ROOT, env=env)
            self.assertEqual(y.returncode, 0, y.stderr)
            return {tuple(json.loads(ln)["n"]): json.loads(ln).get("bi") for ln in y.stdout.splitlines()}

        # the control: a replay without the rows has the name of the shared arrow, `a`: this is the difference of the whole tree
        plain = self.dir / "idx-plain"
        self.assertEqual(run([*both, "--out", str(plain)], ROOT).returncode, 0)
        self.assertEqual(read(plain)[("FxIdx", "Cl", "rec")][4], [["a"], "implicit"])
        # with the rows the recursor is the source's, whatever the kernel named its binders
        fixed = self.dir / "idx-fixed"
        r = run([*both, "--out", str(fixed), "--ext", str(self.write_rows(rows, "idx-ext.jsonl"))], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        back = read(fixed)
        for n, want in source.items():
            self.assertEqual(back.get(n), want, n)  # every recursor, and everything else the rows say, equals the source's
        self.assertEqual(back[("FxIdx", "Cl", "rec")][4], [["a", "_@", "_internal", "_hyg", 0], "implicit"])

    def test_scoped_instances_are_carried_with_their_namespace_and_found_only_where_it_is_open(self):
        rows = self.extinfo(self.export, "sc")
        by = {".".join(str(c) for c in r["n"]): r for r in rows}
        row = by["Fx.Scp.instTgBool"]
        (reg,) = row["sinst"]
        self.assertEqual((reg["ns"], reg["prio"]), (["Fx", "Scp"], 1000))
        self.assertEqual(reg["keys"][0], ["c", ["Fx", "Tg"], 1])  # the entry as the source holds it: the path starts with the class and its arity
        self.assertNotIn("inst", row, "a scoped instance is not a global one")
        self.assertIn("inst", by["Fx.instSzNat"], "the global instance is still carried as before")
        ext = self.write_rows(rows, "sc-ext.jsonl")
        out = self.dir / "sc-out"
        r = self.replay(self.export, out, "--ext", str(ext))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        counts = json.loads(r.stdout.strip().splitlines()[-1])["ext"]
        self.assertEqual((counts["scopedInstances"], counts["failed"]), (1, 0))
        # where its namespace is open the instance is found, and where it is not it is not (the library it came from behaves so)
        opened = self.check(out, "check_scoped_open.lean")
        self.assertEqual(opened.returncode, 0, opened.stdout + opened.stderr)
        self.assertIn("instTgBool", opened.stdout)  # `#synth` prints the name relative to the open namespace
        closed = self.check(out, "check_scoped_closed.lean")
        self.assertNotEqual(closed.returncode, 0, closed.stdout)
        self.assertIn("synthesize", closed.stdout + closed.stderr)
        # the control: a replay without the rows has no instance at all, open or not
        plain = self.dir / "sc-plain"
        self.assertEqual(self.replay(self.export, plain).returncode, 0)
        self.assertNotEqual(self.check(plain, "check_scoped_open.lean").returncode, 0)
        # read back from the replayed module by the same tool, the rows are the source's
        added = self.dir / "sc-added.jsonl"
        self.assertEqual(self.replay(self.export, self.dir / "sc-pass2", "--added", str(added)).returncode, 0)
        env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "TengaiData.Fx"], ROOT, env=env)
        self.assertEqual(x.returncode, 0, x.stderr)
        back = {".".join(str(c) for c in r["n"]): r for r in (json.loads(ln) for ln in x.stdout.splitlines())}
        self.assertEqual(back["Fx.Scp.instTgBool"]["sinst"], row["sinst"])
        self.assertEqual(back["Fx.instSzNat"]["inst"], by["Fx.instSzNat"]["inst"])

    def extinfo(self, export, tag):
        """the replay's first pass names what it added, tengai-extinfo reads what Lean keeps about those constants where they were built: the rows of an `--ext` file"""
        added = self.dir / f"{tag}-added.jsonl"
        self.assertEqual(self.replay(export, self.dir / f"{tag}-pass1", "--added", str(added)).returncode, 0)
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "Fx"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        return [json.loads(ln) for ln in x.stdout.splitlines()]

    def write_rows(self, rows, name):
        path = self.dir / name
        path.write_text("".join(json.dumps(r) + "\n" for r in rows if len(r) > 1), encoding="utf-8")
        return path

    def test_structure_information_is_carried_and_without_it_the_notation_fails(self):
        """`p.x` through a parent reads a structure's field information, which Lean keeps outside the kernel like instances and reducibility. Structure instance notation reads it too, and the structure's
        flat constructor, a constant of its own that an export holds only when it is named as a root."""
        rows = self.extinfo(self.export, "s")
        st = {".".join(str(c) for c in r["n"]): r["st"] for r in rows if "st" in r}
        self.assertEqual(sorted(st), ["Fx.Pt", "Fx.Pt3", "Fx.Sz", "Fx.Tg"])  # the structures and the classes of the fixture
        self.assertEqual([f["f"] for f in st["Fx.Pt3"]["fields"]], [["toPt"], ["z"]])
        self.assertEqual(st["Fx.Pt3"]["fields"][0]["sub"], ["Fx", "Pt"])  # the embedded parent
        self.assertEqual(st["Fx.Pt3"]["parents"], [{"s": ["Fx", "Pt"], "sub": True, "proj": ["Fx", "Pt3", "toPt"]}])
        # the control: the same entries without the structure information
        plain = self.dir / "sout_plain"
        r = self.replay(self.export, plain, "--ext", str(self.write_rows([{k: v for k, v in r.items() if k != "st"} for r in rows], "swithout.jsonl")))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        c = self.check(plain, "check_struct.lean")
        self.assertNotEqual(c.returncode, 0, c.stdout)
        full = self.dir / "sout_full"
        r = self.replay(self.export, full, "--ext", str(self.write_rows(rows, "swith.jsonl")))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        counts = json.loads(r.stdout.strip().splitlines()[-1])["ext"]
        self.assertEqual(counts["structures"], 4)  # Pt, Pt3 and the classes Sz and Tg
        self.assertEqual(counts["failed"], 0, r.stderr)
        c = self.check(full, "check_struct.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        # structure instance notation, same replay: the default export leaves out the flat constructors (internal names), so it is still refused, and says which constant it wants
        c = self.check(full, "check_struct_inst.lean")
        self.assertNotEqual(c.returncode, 0, c.stdout)
        self.assertIn("_flat_ctor", c.stdout + c.stderr)
        # an export that names the flat constructors (and the projections, which the notation applies) as roots has them
        roots = ["Fx.Pt.mk._flat_ctor", "Fx.Pt3.mk._flat_ctor", "Fx.Pt.x", "Fx.Pt.y", "Fx.Pt3.toPt", "Fx.Pt3.z"]
        e = run(["lake", "env", EXPORTER, "Fx", "--", *roots], FIXTURE)
        self.assertEqual(e.returncode, 0, e.stderr)
        flat = self.dir / "fx-flat.ndjson"
        flat.write_text(e.stdout, encoding="utf-8")
        frows = self.extinfo(flat, "f")
        fout = self.dir / "sout_flat"
        r = self.replay(flat, fout, "--ext", str(self.write_rows(frows, "fwith.jsonl")))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        c = self.check(fout, "check_struct_inst.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)

    def test_binder_annotations_survive_the_export(self):
        """the binder annotations lean4export wrote for constants whose annotations are known (Lean core): the exporter and the reader agree on them"""
        names, exprs, decls = {0: ""}, {}, {}
        for ln in self.export.read_text(encoding="utf-8").splitlines():
            o = json.loads(ln)
            if "in" in o:
                v = o.get("str") or o["num"]
                part = v["str"] if "str" in v else str(v["i"])
                names[o["in"]] = f"{names[v['pre']]}.{part}" if names[v["pre"]] else part
            elif "ie" in o:
                exprs[o["ie"]] = o
            else:
                for kind in ("def", "thm", "axiom", "opaque"):
                    if kind in o:
                        decls[names[o[kind]["name"]]] = o[kind]["type"]
                if "inductive" in o:
                    for t in o["inductive"]["types"] + o["inductive"]["ctors"]:
                        decls[names[t["name"]]] = t["type"]

        def chain(name):
            out, e = [], exprs[decls[name]]
            while "forallE" in e:
                out.append(e["forallE"]["binderInfo"])
                e = exprs[e["forallE"]["body"]]
            return out

        got = {n: chain(n) for n in ("Inhabited.default", "Nat.add_comm", "Eq.mpr", "Fx.Sz.n", "Fx.add_swap", "Fx.Sz.mk", "Add.add", "instAddNat") if n in decls}
        known = {"Inhabited.default": ["implicit", "instImplicit"], "Nat.add_comm": ["default", "default"], "Add.add": ["implicit", "instImplicit", "default", "default"]}
        for n, want in known.items():
            self.assertEqual(got.get(n), want, f"{n}: lean4export wrote {got.get(n)}, Lean core declares {want}; all: {got}")

    def test_the_binder_names_and_annotations_of_the_source_are_restored(self):
        """lean4export shares terms equal up to binder names and annotations and keeps the first it saw: the plain replay of `Fx.Sz.n` has {α} and an explicit self, `Fx.add_swap` has `n m`.
        With the extension file the leading binders are put back before the kernel sees the type, and tengai-typeinfo reads the same telescope in both environments."""
        names = self.dir / "tnames.jsonl"
        names.write_text(
            json.dumps(["Fx", "add_swap"]) + "\n" + json.dumps(["Fx", "Sz", "n"]) + "\n" + json.dumps(["Fx", "add_swap_imp"]) + "\n",
            encoding="utf-8",
        )
        typeinfo = str(ROOT / ".lake" / "build" / "bin" / "tengai-typeinfo")
        src = run(["lake", "env", typeinfo, str(names), "Fx"], FIXTURE)
        self.assertEqual(src.returncode, 0, src.stderr)
        added, ext = self.dir / "tadded.jsonl", self.dir / "text.jsonl"
        self.assertEqual(self.replay(self.export, self.dir / "tpass1", "--added", str(added)).returncode, 0)
        x = run(["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "tengai-extinfo"), str(added), "Fx"], FIXTURE)
        self.assertEqual(x.returncode, 0, x.stderr)
        ext.write_text(x.stdout, encoding="utf-8")

        def read(out):
            env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
            r = run(["lake", "env", typeinfo, str(names), "TengaiData.Fx"], ROOT, env=env)
            self.assertEqual(r.returncode, 0, r.stderr)
            return [json.loads(ln) for ln in r.stdout.splitlines()]

        plain_out, fixed_out = self.dir / "tplain", self.dir / "tfixed"
        self.assertEqual(self.replay(self.export, plain_out).returncode, 0)
        r = self.replay(self.export, fixed_out, "--ext", str(ext))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        a = [json.loads(ln) for ln in src.stdout.splitlines()]
        plain, fixed = read(plain_out), read(fixed_out)
        self.assertEqual(len(a), 3)
        # the control: without `--ext`, `lean4export` shares both `Fx.add_swap` and `Fx.add_swap_imp` with `Init`'s `Nat.add_comm (n m : Nat)` (`stage1`), losing both names and implicit annotations
        self.assertNotEqual([b["name"] for b in plain[0]["binders"]], [b["name"] for b in a[0]["binders"]], plain[0])
        self.assertNotEqual([b["info"] for b in plain[2]["binders"]], [b["info"] for b in a[2]["binders"]], plain[2])
        for x_, y_ in zip(a, fixed):
            self.assertNotIn("missing", y_)
            self.assertEqual(x_["binders"], y_["binders"], x_["n"])  # names, annotations and heads
            self.assertEqual(x_["size"] - x_["mdata"], y_["size"] - y_["mdata"], x_["n"])

    def test_the_hashes_of_the_source_and_of_its_replay_agree_and_tell_declarations_apart(self):
        """`tengai-typeinfo --hashes` is the cheap faithfulness check of a replay: the same declaration in the source's environment and in the replayed one gives the same record (what it is, the hash and the
        size of its type, the hash of its value, its universe parameters), whatever the binder names and annotations the exporter shared, and a name that is not a constant is reported, not skipped"""
        names = self.dir / "hnames.jsonl"
        wanted = [
            ["Fx", "swap"],
            ["Fx", "swap_swap"],
            ["Fx", "add_swap"],
            ["Fx", "fib"],
            ["Fx", "fib_two"],
            ["Fx", "em_ex"],
            ["Fx", "Color"],  # an inductive type: its constructors and its recursor follow
            ["Fx", "Pt"],
            ["Fx", "Sz", "n"],  # a class projection: the plain replay has other binder annotations, which a hash does not read
            ["Fx", "Tree"],
            ["Fx", "no_such_constant"],
        ]
        names.write_text("".join(json.dumps(n) + "\n" for n in wanted), encoding="utf-8")
        typeinfo = str(ROOT / ".lake" / "build" / "bin" / "tengai-typeinfo")
        src = run(["lake", "env", typeinfo, "--hashes", str(names), "Fx"], FIXTURE)
        self.assertEqual(src.returncode, 0, src.stderr)
        out = self.dir / "hout"
        r = self.replay(self.export, out)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        env = {**os.environ, "LEAN_PATH": f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"}
        rep = run(["lake", "env", typeinfo, "--hashes", str(names), "TengaiData.Fx"], ROOT, env=env)
        self.assertEqual(rep.returncode, 0, rep.stderr)
        a = [json.loads(ln) for ln in src.stdout.splitlines()]
        b = [json.loads(ln) for ln in rep.stdout.splitlines()]
        self.assertGreater(len(a), len(wanted))
        self.assertEqual(a[-1], {"n": ["Fx", "no_such_constant"], "missing": True})
        self.assertEqual(a, b)  # the whole record, for every kind of declaration: theorem, definition, inductive type, constructor, recursor, projection
        by = {".".join(x["n"]): x for x in a if "missing" not in x}
        self.assertEqual(by["Fx.swap_swap"]["kind"], "thm")
        self.assertEqual(by["Fx.fib"]["kind"], "def")
        self.assertEqual(by["Fx.Color"]["kind"], "induct")
        self.assertEqual([by[f"Fx.Color.{c}"]["kind"] for c in ("red", "green", "blue", "rec")], ["ctor", "ctor", "ctor", "rec"])  # the recursor the kernel derived is the source's
        self.assertEqual(by["Fx.Pt.mk"]["kind"], "ctor")
        self.assertEqual(by["Fx.Tree.rec"]["kind"], "rec")  # a nested inductive: the kernel builds auxiliary types for it
        self.assertTrue(any(k.startswith("Fx.Tree.") for k in by if k not in ("Fx.Tree", "Fx.Tree.rec")))
        self.assertNotIn("vhash", by["Fx.Color"])  # an inductive type has no value
        self.assertIn("vhash", by["Fx.fib_two"])
        # the control: the hash is not constant, other statements have other hashes
        self.assertNotEqual(by["Fx.swap_swap"]["thash"], by["Fx.add_swap"]["thash"])
        self.assertNotEqual(by["Fx.add_swap"]["thash"], by["Fx.em_ex"]["thash"])
        # and the default mode still prints what it printed
        d = run(["lake", "env", typeinfo, str(names), "Fx"], FIXTURE)
        self.assertEqual(d.returncode, 0, d.stderr)
        self.assertIn("binders", json.loads(d.stdout.splitlines()[0]))

    def test_a_promotion_in_layers_loads_a_layer_with_what_it_imports_and_no_more(self):
        # two theorems share a definition: it is the foundation layer, each theorem is a layer of its own that imports it (`--only` names what a layer adds, `--import` what it starts from)
        out = self.dir / "layers"
        for stem, names in (("f", ["Fx.shared"]), ("a", ["Fx.left_use"]), ("b", ["Fx.right_use"])):
            (self.dir / f"{stem}.names").write_text("".join(json.dumps(n.split(".")) + "\n" for n in names))
        lean_path = f"{out}:{run(['lake', 'env', 'printenv', 'LEAN_PATH'], ROOT).stdout.strip()}"
        env = {**os.environ, "LEAN_PATH": lean_path}

        def layer(module, stem, *imports):
            cmd = ["lake", "exe", "tengai-replay", str(self.export), "--module", module, "--out", str(out), "--only", str(self.dir / f"{stem}.names")]
            for m in imports:
                cmd += ["--import", m]
            r = run(cmd, ROOT, env=env)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            return json.loads(r.stdout.strip().splitlines()[-1])["replay"]

        foundation = layer("TengaiData.F", "f")
        left = layer("TengaiData.A", "a", "TengaiData.F")
        right = layer("TengaiData.B", "b", "TengaiData.F")
        # each layer holds exactly the constants it was given; everything else of the export was left out (or is in an imported layer)
        self.assertEqual((foundation["added"], left["added"], right["added"]), (1, 1, 1))
        self.assertGreater(foundation["filtered"], 0)

        def check(name):
            return run(["lake", "env", "lean", str(ROOT / "tests" / "replay" / name)], ROOT, env=env)

        a = check("check_layer_a.lean")
        self.assertEqual(a.returncode, 0, a.stdout + a.stderr)  # layer A sees its theorem and the foundation it imports
        self.assertIn("'Fx.left_use' does not depend on any axioms", a.stdout)
        b = check("check_layer_b.lean")
        self.assertEqual(b.returncode, 0, b.stdout + b.stderr)
        self.assertIn("'Fx.right_use' does not depend on any axioms", b.stdout)
        # layers are independent of each other: A does not pull B in
        only = check("check_layer_a_only.lean")
        self.assertNotEqual(only.returncode, 0, only.stdout)
        self.assertIn("right_use", only.stdout + only.stderr)
        both = check("check_layer_ab.lean")
        self.assertEqual(both.returncode, 0, both.stdout + both.stderr)
        # the replay of a layer is itself kernel-checked: a layer given a constant whose dependency is in no imported layer is refused
        broken = run(["lake", "exe", "tengai-replay", str(self.export), "--module", "TengaiData.Bad", "--out", str(out), "--only", str(self.dir / "a.names")], ROOT, env=env)
        self.assertNotEqual(broken.returncode, 0, broken.stdout)  # Fx.left_use without Fx.shared: unknown constant

    def test_a_parsed_snapshot_of_the_export_gives_the_same_modules_and_layers_without_parsing_it_again(self):
        # `--save-tables` parses the export once and writes the result as a file; `--tables` replays from it. A layer of a promotion is then a replay of its own declarations, not a reading of the whole export.
        tables = self.dir / "tables.olean"
        saved = self.replay_tables_save(tables)
        self.assertEqual(saved["declarations"] > 1000 and saved["exprs"] > 100_000, True, saved)
        # the terms are kept as records of 5 to about 20 bytes each, not as objects (about 250 bytes each in the parse of the whole tree): the file is far smaller than the export it came from
        self.assertTrue(5 * saved["exprs"] <= saved["record_bytes"] <= 21 * saved["exprs"], saved)
        self.assertLess(tables.stat().st_size, self.export.stat().st_size / 2, (tables.stat().st_size, self.export.stat().st_size))
        ext = self.write_rows(self.extinfo(self.export, "tb"), "tb-ext.jsonl")  # the binder fixes and the extension entries apply to a replay from the file as to one from the export
        from_export, from_tables = self.dir / "tb-export", self.dir / "tb-tables"
        a = self.replay(self.export, from_export, "--ext", str(ext))
        b = run(["lake", "exe", "tengai-replay", "--tables", str(tables), "--module", "TengaiData.Fx", "--out", str(from_tables), "--ext", str(ext)], ROOT)
        self.assertEqual((a.returncode, b.returncode), (0, 0), a.stdout + a.stderr + b.stdout + b.stderr)
        self.assertEqual(json.loads(b.stdout.strip().splitlines()[-1]), json.loads(a.stdout.strip().splitlines()[-1]))  # the same counts, the same extension entries
        rel = Path("TengaiData") / "Fx.olean"
        self.assertEqual((from_tables / rel).read_bytes(), (from_export / rel).read_bytes())
        c = self.check(from_tables, "check_ext.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)

        # layers: each is the module a replay from the export writes, byte for byte, and a layer that adds one constant takes a fraction of the time
        for stem, names in (("tf", ["Fx.shared"]), ("ta", ["Fx.left_use"])):
            (self.dir / f"{stem}.names").write_text("".join(json.dumps(n.split(".")) + "\n" for n in names))
        lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], ROOT).stdout.strip()
        times = {}
        for how, out in (("export", self.dir / "tl-export"), ("tables", self.dir / "tl-tables")):
            env = {**os.environ, "LEAN_PATH": f"{out}:{lean_path}"}
            for module, stem, imports in (("TengaiData.F", "tf", []), ("TengaiData.A", "ta", ["TengaiData.F"])):
                source = [str(self.export)] if how == "export" else ["--tables", str(tables)]
                cmd = ["lake", "exe", "tengai-replay", *source, "--module", module, "--out", str(out), "--only", str(self.dir / f"{stem}.names")]
                for m in imports:
                    cmd += ["--import", m]
                started = time.perf_counter()
                r = run(cmd, ROOT, env=env)
                times[how, module] = time.perf_counter() - started
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        for module in ("F", "A"):
            rel = Path("TengaiData") / f"{module}.olean"
            self.assertEqual((self.dir / "tl-tables" / rel).read_bytes(), (self.dir / "tl-export" / rel).read_bytes(), module)
        self.assertLess(times["tables", "TengaiData.A"], times["export", "TengaiData.A"] / 3, times)

    def replay_tables_save(self, path):
        return self.replay_tables_save_of(self.export, path)

    def test_a_table_file_that_is_not_one_and_options_that_do_not_go_together_are_refused(self):
        junk = self.dir / "junk.olean"
        junk.write_bytes(b"not an olean file")
        r = run(["lake", "exe", "tengai-replay", "--tables", str(junk), "--module", "TengaiData.X", "--out", str(self.dir / "junk-out")], ROOT)
        self.assertNotEqual(r.returncode, 0, r.stdout)
        # a module's olean is not a table file either: it has no tables in it
        out = self.dir / "mod-out"
        self.assertEqual(self.replay(self.export, out).returncode, 0)
        r = run(["lake", "exe", "tengai-replay", "--tables", str(out / "TengaiData" / "Fx.olean"), "--module", "TengaiData.X", "--out", str(self.dir / "mod-out2")], ROOT)
        self.assertNotEqual(r.returncode, 0, r.stdout)
        self.assertIn("not a table file", r.stderr)
        for args in (
            [str(self.export), "--save-tables", str(self.dir / "t1"), "--module", "TengaiData.X"],  # saving takes the export and nothing else
            [str(self.export), "--tables", str(self.dir / "t2"), "--module", "TengaiData.X", "--out", str(self.dir / "o")],  # the tables replace the export
            ["--tables", str(self.dir / "t3")],  # a replay needs its module and its output
        ):
            r = run(["lake", "exe", "tengai-replay", *args], ROOT)
            self.assertEqual(r.returncode, 2, (args, r.stdout, r.stderr))

    def test_the_names_a_replay_would_add_are_found_without_replaying_it(self):
        # `--added-only` lists them from the export, or from a table file, without the kernel: the same set `--added` writes after a replay (what `tengai-extinfo` is asked about), in a fraction of the time
        def names(path):
            return {json.dumps(json.loads(ln)) for ln in Path(path).read_text(encoding="utf-8").splitlines() if ln.strip()}

        added = self.dir / "ao-added.jsonl"
        self.assertEqual(self.replay(self.export, self.dir / "ao-out", "--added", str(added)).returncode, 0)
        reference = names(added)
        self.assertGreater(len(reference), 50)
        from_export = self.dir / "ao-export.jsonl"
        r = run(["lake", "exe", "tengai-replay", str(self.export), "--added-only", str(from_export)], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(json.loads(r.stdout.strip().splitlines()[-1]), {"added_only": len(reference)})
        self.assertEqual(names(from_export), reference)
        tables = self.dir / "ao-tables.olean"
        self.replay_tables_save(tables)
        from_tables = self.dir / "ao-from-tables.jsonl"
        started = time.perf_counter()
        r = run(["lake", "exe", "tengai-replay", "--tables", str(tables), "--added-only", str(from_tables)], ROOT)
        quick = time.perf_counter() - started
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(names(from_tables), reference)
        self.assertLess(quick, 10, quick)  # the replay of the same export takes more than that on the fixture; reading the mapped file does not
        # options that do not go together are refused
        for args in (
            [str(self.export), "--added-only", str(self.dir / "x"), "--module", "TengaiData.X"],
            [str(self.export), "--tables", str(tables), "--added-only", str(self.dir / "x")],
            ["--added-only", str(self.dir / "x")],
        ):
            r = run(["lake", "exe", "tengai-replay", *args], ROOT)
            self.assertEqual(r.returncode, 2, (args, r.stdout, r.stderr))

    def test_the_replay_is_deterministic(self):
        a, b = self.dir / "a", self.dir / "b"
        self.assertEqual(self.replay(self.export, a).returncode, 0)
        self.assertEqual(self.replay(self.export, b).returncode, 0)
        self.assertEqual((a / "TengaiData" / "Fx.olean").read_bytes(), (b / "TengaiData" / "Fx.olean").read_bytes())

    def corrupted_export(self, name):
        """the fixture's export with the value of the theorem Fx.add_swap pointed at its own type: the kernel must say the value does not have the type"""
        lines = self.export.read_text(encoding="utf-8").splitlines()
        bad = []
        done = False
        names = {0: ""}
        for ln in lines:
            o = json.loads(ln)
            if "in" in o:
                v = o.get("str") or o["num"]
                part = v["str"] if "str" in v else str(v["i"])
                pre = names[v["pre"]]
                names[o["in"]] = f"{pre}.{part}" if pre else part
            # a theorem of the fixture, not one of Lean core (a core constant is skipped, so corrupting it proves nothing)
            if not done and "thm" in o and names[o["thm"]["name"]] == "Fx.add_swap":
                o["thm"]["value"] = o["thm"]["type"]
                done = True
            bad.append(json.dumps(o, separators=(",", ":")))
        self.assertTrue(done)
        corrupted = self.dir / name
        corrupted.write_text("\n".join(bad) + "\n", encoding="utf-8")
        return corrupted

    def test_a_wrong_proof_is_refused_by_the_kernel(self):
        corrupted = self.corrupted_export("bad.ndjson")
        r = self.replay(corrupted, self.dir / "badout")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("kernel", r.stderr + r.stdout)
        self.assertFalse((self.dir / "badout" / "TengaiData" / "Fx.olean").exists())

    def test_with_stub_refused_a_declaration_the_kernel_refuses_becomes_an_axiom_of_its_type_and_is_counted(self):
        corrupted = self.corrupted_export("bad-stub.ndjson")
        out = self.dir / "stubout"
        r = self.replay(corrupted, out, "--stub-refused")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        stats = json.loads(r.stdout.strip().splitlines()[-1])["replay"]
        self.assertEqual(stats["refused"], ["Fx.add_swap"])
        self.assertTrue((out / "TengaiData" / "Fx.olean").exists())
        c = self.check(out, "stub.lean")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        # the statement is there, and it rests on itself: an axiom now
        self.assertIn("'Fx.add_swap' depends on axioms: [Fx.add_swap]", c.stdout)
        # an uncorrupted export refuses nothing, with the option or without it
        ok = self.replay(self.export, self.dir / "stubok", "--stub-refused")
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertEqual(json.loads(ok.stdout.strip().splitlines()[-1])["replay"]["refused"], [])

    def test_from_the_parsed_tables_a_wrong_proof_is_refused_by_the_kernel_and_stubbed_on_request(self):
        # parsing builds no term (the tables hold records), so it checks nothing: the kernel is asked when a layer replays, as for a replay from the export
        corrupted = self.corrupted_export("bad-tables.ndjson")
        tables = self.dir / "bad-tables.olean"
        self.replay_tables_save_of(corrupted, tables)
        replay = ["lake", "exe", "tengai-replay", "--tables", str(tables), "--module", "TengaiData.Fx", "--out", str(self.dir / "bad-tables-out")]
        r = run(replay, ROOT)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("kernel", r.stderr + r.stdout)
        self.assertFalse((self.dir / "bad-tables-out" / "TengaiData" / "Fx.olean").exists())
        r = run([*replay, "--stub-refused"], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(json.loads(r.stdout.strip().splitlines()[-1])["replay"]["refused"], ["Fx.add_swap"])

    def test_a_term_built_from_one_that_is_not_defined_yet_is_refused_by_the_parse_and_by_the_replay_alike(self):
        bad, done = [], False
        for ln in self.export.read_text(encoding="utf-8").splitlines():
            o = json.loads(ln)
            if not done and "ie" in o and "app" in o:
                o["app"]["arg"] = o["ie"]  # the term itself: a term is built from smaller ids
                done = True
            bad.append(json.dumps(o, separators=(",", ":")))
        self.assertTrue(done)
        forward = self.dir / "forward.ndjson"
        forward.write_text("\n".join(bad) + "\n", encoding="utf-8")
        for how, cmd in (
            ("tables", ["lake", "exe", "tengai-replay", str(forward), "--save-tables", str(self.dir / "forward.olean")]),
            ("export", ["lake", "exe", "tengai-replay", str(forward), "--module", "TengaiData.Fx", "--out", str(self.dir / "forward-out")]),
        ):
            r = run(cmd, ROOT)
            self.assertNotEqual(r.returncode, 0, how)
            self.assertIn("is not defined yet", r.stderr + r.stdout, how)

    def replay_tables_save_of(self, export, path):
        r = run(["lake", "exe", "tengai-replay", str(export), "--save-tables", str(path)], ROOT)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        return json.loads(r.stdout.strip().splitlines()[-1])["tables"]


if __name__ == "__main__":
    sys.exit(unittest.main())

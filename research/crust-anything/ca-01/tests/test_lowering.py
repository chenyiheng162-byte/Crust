"""Transformations against rustc on small crates, written and random, with controls that must fail."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import lower as lw  # noqa: E402
import oracle  # noqa: E402
import random_programs  # noqa: E402
from lowering import emit, mir, ops, shapes, std, typedefs  # noqa: E402

RUSTC = ["rustc", f"+{lw.TOOLCHAIN}", "--edition", "2021", "-C", "overflow-checks=on", "-C", "debug-assertions=on", "--cap-lints", "allow"]
REFUSED = {
    "slice": "slice", "vector": "vec", "string": "string", "str_len": "str_operation", "generic": "generic",
    "const_generic": "generic", "float32": "float32", "powi": "float_unspecified_precision",
    "sine": "float_unspecified_precision", "float_max": "float_signed_zero_choice", "float_rem": "float_rem",
    "nan_bits": "float_unspecified_precision", "static_mut": "heap_pointer", "interior": "heap_pointer",
    "raw_pointer": "heap_pointer", "transmute": "cast_unsupported", "union_read": "float32", "boxed": "heap_pointer",
    "map": "collection", "dynamic": "closure", "fn_pointer": "closure", "io": "nondeterministic_or_io",
    "clock": "nondeterministic_or_io", "coded": "aggregate_type", "mut_closure": "mut_reference",
    "caller_of_blocked": "dependency_blocked", "large_array": "array_too_large", "returns_mut": "mut_reference",
    "shr_wide_signed": "shift128_signed", "question_mark": "aggregate_type",
    "stateful_find": "closure", "reversed_find": "iterator_adapter", "wrapping_div": "std_call_unsupported",
    "derived_order": "std_call_unsupported", "either_borrow": "mut_reference", "narrow_step": "step_by_type",
    "non_ascii": "non_ascii_string", "renamed_import": "aggregate_type", "alias_of_vec": "vec",
}


def program(root, text):
    typedefs.install(root)
    prog = emit.Program(mir.parse(text), mir.statics(text))
    prog.aliases = {a: p for p in prog.fns for a in ("<u32 as accept::Swap>::swap_bytes_like", "accept_more::Level::in_unit")
                    if p.rsplit("::", 1)[-1] == a.rsplit("::", 1)[-1] and "promoted" not in p}
    return prog


def generate(prog, module="accept"):
    """-> (items for the oracle, {name: reason})"""
    done, refused = lw.lower_all(prog)
    items, why = [], {p.rsplit("::", 1)[-1]: e.code for p, e in refused.items()}
    for path, low in done.items():
        if not path.startswith(module) or "{closure" in path or path.rpartition("::")[0] in prog.fns:   # nested: not callable
            continue
        name = path.rsplit("::", 1)[-1]
        if "impl at" in path and name != "swap_bytes_like":      # derived impls
            continue
        try:
            fns = "\n".join(done[p].text for p in lw.closure_of(path, done, []))
        except mir.Reject as exc:
            why[name] = exc.code
            continue
        call = "<u32 as Swap>::swap_bytes_like" if "impl at" in path else path
        items.append({"path": call, "file": low.body.file, "text": fns + "\n" + emit.helpers_for(fns), "interface": lw.interface(low)})
    return sorted(items, key=lambda i: i["path"]), why


class Harness:
    """Translate a small crate, build the original next to it, compare."""
    @classmethod
    def build(cls):
        env = dict(os.environ, RUSTC_BOOTSTRAP="1")
        subprocess.run([*RUSTC, "--crate-type", "lib", "--crate-name", "fixture", "--out-dir", str(cls.work), f"--emit=mir={cls.work}/f.mir",
                        "-Zmir-include-spans=yes", "-Ztrim-diagnostic-paths=no", "src/lib.rs"], cwd=cls.crate, env=env, check=True)
        cls.text = (cls.work / "f.mir").read_text()
        cls.items, cls.why = generate(program(cls.crate, cls.text))
        copy = cls.work / "copy"
        shutil.copytree(cls.crate / "src", copy / "src")
        cls.skipped = oracle.instrument(copy, cls.items)
        # one binary: the library modules plus the driver
        lib = (copy / "src" / "lib.rs").read_text()
        (copy / "src" / "main.rs").write_text(lib + oracle.MAIN.replace("KRATE", "crate"))
        subprocess.run([*RUSTC, "-o", str(cls.work / "oracle"), "src/main.rs"], cwd=copy, check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_items(self, items, n=80, skip=(), good=None):
        return oracle.deep(oracle.compare, self.work / "oracle", items, set(self.skipped) | set(skip), n, 1, None, good)

    def changed(self, items, n=80):
        """Compare only what differs from the correct output, on inputs the correct output finishes."""
        same = [k for k, i in enumerate(items) if i["text"] == self.items[k]["text"]]
        self.assertLess(len(same), len(items), "the mutation changed nothing")
        rep = self.run_items(items, n, same, self.items)
        return {self.items[k]["path"].rsplit("::", 1)[-1]: r["mismatch"] for k, r in rep.items() if r["mismatch"]}

    def wrong(self, *patches, n=40):
        """Regenerate with a deliberately wrong rule; return the names the comparison catches."""
        for p in patches:
            p.start()
        try:
            items, _ = generate(program(self.crate, self.text))
        finally:
            for p in patches:
                p.stop()
        index = {i["path"]: i for i in items}
        merged = [index.get(i["path"], i) for i in self.items]
        return self.changed(merged, n)

    @staticmethod
    def wrong_rules():
        """name -> (patches, function of the fixtures that must notice)"""
        O, arith, cmp_, cast, divrem, shift = ops.Ops, ops.Ops.arith, ops.Ops.cmp, ops.Ops.cast, ops.Ops.divrem, ops.Ops.shift
        nxt, switch, over = std.range_next, emit.parse_switch, ops.Ops.overflows

        def unsigned(a):
            return ops.S(a.ty.replace("i", "u", 1), a.parts) if a.ty in ops.SIGNED else a

        def swapped(w, t):
            v, cases, other = switch(w, t)
            return (v, [(cases[0][0], other)], cases[0][1]) if len(cases) == 1 else (v, cases, other)

        def no_reverse(w, it, ty, back=False):
            return nxt(w, it, ty, False)

        def inclusive_as_exclusive(w, it, ty, back=False):
            if ty.name.startswith("std::ops::RangeInclusive<"):
                c, x, new = nxt(w, shapes.Tup(it.items[:2]), shapes.shape(ty.name.replace("Inclusive", "")), back)
                return c, x, shapes.Tup((*new.items, it.items[2]))
            return nxt(w, it, ty, back)

        return {
            "wrapping instead of checked": ([mock.patch.object(O, "arith", lambda s, op, mode, a, b, h="t": arith(s, op, "wrap", a, b, h))], "narrow_u8"),
            "checked instead of wrapping": ([mock.patch.object(O, "arith", lambda s, op, mode, a, b, h="t": arith(s, op, "checked", a, b, h))], "wrapping"),
            "signed compare as unsigned": ([mock.patch.object(O, "cmp", lambda s, op, a, b: cmp_(s, op, unsigned(a), unsigned(b)))], "signed8"),
            "missing truncation in casts": ([mock.patch.object(O, "cast", lambda s, a, to, h="c": ops.S(to, a.parts) if len(a.parts) == ops.width(to) == 1 and a.ty != "bool" and "f64" not in (a.ty, to) and ops.BITS[to] < ops.BITS[a.ty] else cast(s, a, to, h))], "casts"),
            "signed division as unsigned": ([mock.patch.object(O, "divrem", lambda s, op, a, b, h="t": ops.S(a.ty, divrem(s, op, unsigned(a), unsigned(b), h).parts))], "signed64"),
            "shift directions swapped": ([mock.patch.object(O, "shift", lambda s, op, a, k, h="s": shift(s, "shr" if op == "shl" else "shl", a, k, h))], "shifts"),
            "branches swapped": ([mock.patch.object(emit, "parse_switch", swapped)], "short_circuit"),
            "rev ignored": ([mock.patch.object(std, "range_next", no_reverse)], "nested_loops"),
            "last value of ..= dropped": ([mock.patch.object(std, "range_next", inclusive_as_exclusive)], "inclusive"),
            "overflow flag always false": ([mock.patch.object(O, "overflows", lambda s, op, a, b: ops.mk("bool", 0))], "checked"),
        }


class Lowering(Harness, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="ca01-low-")
        cls.work = Path(cls.tmp.name)
        cls.crate = HERE / "fixtures"
        cls.build()

    def test_every_accepted_function_agrees_with_rustc(self):
        names = {n for f in ("accept", "accept_more", "accept_hard", "accept_geo/seg") for n in re.findall(r"(?m)^pub fn (\w+)", (self.crate / f"src/{f}.rs").read_text())}
        have = {i["path"].rsplit("::", 1)[-1] for i in self.items}
        self.assertEqual(names - have, set(), {k: v for k, v in self.why.items() if k in names})
        self.assertEqual(self.skipped, [])
        for k, r in self.run_items(self.items, 160).items():
            with self.subTest(self.items[k]["path"]):
                self.assertEqual(r["mismatch"][:2], [])
                self.assertGreater(r["traps" if self.items[k]["path"].endswith("never_called") else "values"], 0)

    def test_refused_functions(self):
        items, why = generate(program(self.crate, self.text), "refuse")
        names = set(re.findall(r"(?m)^pub fn (\w+)", (self.crate / "src/refuse.rs").read_text()))
        self.assertEqual(items, [])
        self.assertEqual(names, set(REFUSED))
        self.assertEqual({n: why.get(n) for n in names}, REFUSED)

    def test_wrong_rules_are_caught(self):
        for name, (patches, witness) in self.wrong_rules().items():
            with self.subTest(name):
                self.assertIn(witness, self.wrong(*patches))

    def test_wrong_text_is_caught(self):
        """Edits of single generated files, as if the emitter had slipped."""
        edits = [("while_loop", " / 2", " / 3"), ("early_return", "__bb", None), ("recursion", "- 2", "- 1"),
                 ("mutation", "- ", "+ "), ("array_read", "0 => 9", "0 => 8"), ("floats", "rt_fsub(", "rt_fadd("),
                 ("text", '"zero"', '"zer0"'), ("asserts", "22 - ", "23 - "), ("asserts", "== 13", "== 14")]
        for name, old, new in edits:
            with self.subTest(name):
                items = [dict(i) for i in self.items]
                it = next(i for i in items if i["path"].endswith("::" + name))
                if new is None:                      # swap the first two arguments of the first loop call
                    t = re.sub(r"(__bb\d+\()(\w+), (\w+)(.*\)\n)", r"\1\3, \2\4", it["text"], count=1)
                else:
                    t = it["text"].replace(old, new, 1)
                self.assertNotEqual(t, it["text"])
                it["text"] = t
                self.assertEqual(set(self.changed(items, 160)), {name})

    def test_unknown_mir_is_refused(self):
        def reason(old, new, fn="mutation"):
            i = self.text.index(f"fn accept::{fn}(")
            j = self.text.index("\n}\n", i)
            body = self.text[i:j]
            self.assertIn(old, body)
            t = self.text[:i] + body.replace(old, new, 1) + self.text[j:]
            _, why = generate(program(self.crate, t))
            return why.get(fn)
        self.assertEqual(reason("AddWithOverflow(", "AddSideways("), "operator_unsupported")
        self.assertEqual(reason("goto -> ", "teleport -> ", "while_loop"), "mir_syntax")
        self.assertEqual(reason("return;", "Deinit(_1);\n        return;"), "statement_unsupported")
        self.assertEqual(reason("copy _1", "borrowed _1"), "rvalue_unsupported")
        self.assertEqual(reason("(IntToInt)", "(Transmute)", "casts"), "cast_unsupported")

    def test_struct_definition_must_match_mir(self):
        copy = self.work / "edited"
        shutil.copytree(self.crate, copy, dirs_exist_ok=True)
        p = copy / "src" / "accept.rs"
        src = p.read_text()
        for old, new in (("    a: i32,\n    b: u8,", "    b: u8,\n    a: i32,"), ("    a: i32,\n    b: u8,", "    a: i32,\n    b: u16,")):
            self.assertIn(old, src)
            p.write_text(src.replace(old, new))
            _, why = generate(program(copy, self.text))
            self.assertEqual(why.get("structs"), "internal")

    def test_result_functions_trap_together(self):
        """No result scalar may hide a panic: compare() reports MIXED otherwise."""
        items = [dict(i) for i in self.items]
        it = next(i for i in items if i["path"].endswith("::local_calls"))
        self.assertEqual(it["text"].count('trap("panic")'), 2)
        it["text"] = it["text"].replace('trap("panic")', "0", 1)
        bad = self.changed(items)["local_calls"]
        self.assertEqual({(m["crust"], m["rust"]) for m in bad}, {("MIXED", "P")})

    def test_command_line_replay_and_tampering(self):
        """lower writes files, check replays them; any edited input or output is rejected."""
        root = self.work / "cli"
        shutil.copytree(self.crate, root / "src-tree")
        raw = (self.crate / "src/accept.rs").read_bytes()
        bodies = []
        for name in ("mutation", "while_loop", "powers"):
            i = raw.index(b"pub fn " + name.encode() + b"(")
            j = raw.index(b"\n}\n", i) + 2
            line = raw[:i].count(b"\n") + 1
            bodies.append({"id": f"accept::{name}", "path": f"accept::{name}", "name": name, "file": "src/accept.rs", "byte_start": i, "byte_end": j,
                           "line_start": line, "line_end": line + raw[i:j].count(b"\n"), "sha256": lw.sha(raw[i:j])})
        bodies.append(dict(bodies[0], id="accept::ghost", path="accept::ghost", name="ghost"))
        vv = lw.rustc_vv()
        inv = {"bodies": bodies, "source": {"repo": "fixture", "commit": "0"}, "toolchain": {"rustc_vv": vv}}
        files = {"inv.json": lw.json.dumps(inv), "f.mir": self.text, "f.mir.json": lw.json.dumps({"rustc_vv": vv, "sha256": lw.sha(self.text)})}
        for n, t in files.items():
            (root / n).write_text(t)

        def cli(command):
            with open(os.devnull, "w") as null, mock.patch("sys.stdout", null), mock.patch("sys.stderr", null):
                return lw.main([command, "--source", str(root / "src-tree"), "--mir", str(root / "f.mir"),
                                "--inventory", str(root / "inv.json"), "--out", str(root)])
        self.assertEqual((cli("lower"), cli("check")), (0, 0))
        result = lw.json.loads((root / "lowering.json").read_text())
        self.assertEqual({k: result["counts"][k] for k in ("active_bodies", "generated", "blocked")}, {"active_bodies": 4, "generated": 3, "blocked": 1})
        self.assertEqual(result["counts"]["blocked_by_reason"], {"no_unique_mir_body": 1})
        target = root / "out" / "accept__mutation.crust"
        for path, old, new in ((target, " * 3", " * 4"), (root / "lowering.json", '"generated": 3', '"generated": 4'),
                               (root / "f.mir", "const 3_u32", "const 4_u32"), (root / "src-tree/src/accept.rs", "x *= 3", "x *= 4"),
                               (root / "f.mir.json", "rustc 1", "rustc 2")):
            with self.subTest(path.name):
                text = path.read_text()
                self.assertIn(old, text)
                path.write_text(text.replace(old, new, 1))
                self.assertEqual(cli("check"), 1)
                path.write_text(text)
        (root / "out" / "extra.crust").write_text("")
        self.assertEqual(cli("check"), 1)

    def test_replay_is_deterministic(self):
        again, _ = generate(program(self.crate, self.text))
        self.assertEqual([i["text"] for i in again], [i["text"] for i in self.items])


class RandomPrograms(Harness, unittest.TestCase):
    """150 seeded random functions; every one is translated and compared."""
    COUNT, SEED = 150, 512

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="ca01-rnd-")
        cls.work = Path(cls.tmp.name)
        cls.crate = cls.work / "crate"
        (cls.crate / "src").mkdir(parents=True)
        (cls.crate / "src" / "lib.rs").write_text("pub mod accept;\n")
        (cls.crate / "src" / "accept.rs").write_text(random_programs.source(cls.SEED, cls.COUNT))
        cls.build()

    def test_every_random_function_agrees_with_rustc(self):
        self.assertEqual((len(self.items), self.skipped), (self.COUNT, []))
        rep = self.run_items(self.items, 60)
        self.assertEqual({self.items[k]["path"]: r["mismatch"][:1] for k, r in rep.items() if r["mismatch"]}, {})
        self.assertGreater(sum(r["values"] for r in rep.values()), sum(r["runs"] for r in rep.values()) // 2)

    def test_wrong_rules_are_caught(self):
        for name, (patches, _) in self.wrong_rules().items():
            with self.subTest(name):
                self.assertNotEqual(self.wrong(*patches, n=5), {})


if __name__ == "__main__":
    unittest.main()

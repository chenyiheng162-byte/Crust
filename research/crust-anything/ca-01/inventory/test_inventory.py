#!/usr/bin/env python3
"""Tests for the CA-01 inventory.

The unit and fixture tests need only Python and the pinned toolchain (with
rustc-dev). The tests on the pinned library also need CA01_SOURCE (checkout)
and CA01_CARGO_HOME (filled by `inventory.py fetch`); they are skipped, not
passed, when those are unset.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

import inventory as inv

SOURCE = os.environ.get("CA01_SOURCE")
CARGO_HOME = os.environ.get("CA01_CARGO_HOME")
FIXTURE = inv.HERE / "fixtures" / "cases"
COMMITTED = inv.HERE.parent / "inventory.json"


class SourcePin(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "src").mkdir()
        (self.root / "src" / "lib.rs").write_bytes(b"pub fn f() -> u64 { 1 }\n")
        digest = inv.sha((self.root / "src" / "lib.rs").read_bytes())
        self.manifest = {"files": {"src/lib.rs": digest}}

    def test_clean_tree_passes(self):
        inv.verify_source(self.root, self.manifest)

    def test_one_changed_byte_fails(self):
        (self.root / "src" / "lib.rs").write_bytes(b"pub fn f() -> u64 { 2 }\n")
        with self.assertRaisesRegex(inv.InventoryError, "differs from the pin"):
            inv.verify_source(self.root, self.manifest)

    def test_added_build_script_fails(self):
        (self.root / "build.rs").write_bytes(b"fn main() {}\n")
        with self.assertRaisesRegex(inv.InventoryError, "file set differs"):
            inv.verify_source(self.root, self.manifest)


class ReviewGate(unittest.TestCase):
    """The gate runs before cargo check; cargo is replaced by fixed answers."""

    def gate(self, review, kinds, content=b"fn main() {}\n"):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "build.rs").write_bytes(content)
            meta = {"packages": [{"name": "dep", "version": "1.0.0", "license": "MIT",
                                  "manifest_path": f"{tmp}/Cargo.toml", "targets": [{"kind": kinds}]}]}

            def answer(cmd, **_):
                return "dep v1.0.0\n" if "tree" in cmd else json.dumps(meta)

            with mock.patch.object(inv.subprocess, "check_output", answer), \
                    mock.patch.object(inv, "host_of", lambda env: "host"):
                return inv.check_reviewed("cargo", {}, tmp, review)

    def review(self):
        return {"packages": {"dep 1.0.0": {"files": {"build.rs": inv.sha(b"fn main() {}\n")}}}}

    def test_reviewed_build_script_passes(self):
        self.assertEqual(self.gate(self.review(), ["custom-build"])[0]["runs_at_build"], ["custom-build"])

    def test_unreviewed_build_script_and_macro_are_refused(self):
        for kind in ("custom-build", "proc-macro"):
            with self.assertRaisesRegex(inv.InventoryError, "unreviewed"):
                self.gate({"packages": {}}, [kind])

    def test_review_of_a_package_that_is_not_built(self):
        review = self.review()
        review["packages"]["other 1.0.0"] = {"files": {}, "only_on": ["x86_64"]}
        self.gate(review, ["custom-build"])
        for only_on in ({"only_on": ["host"]}, {}):
            review["packages"]["other 1.0.0"] = {"files": {}, **only_on}
            with self.assertRaisesRegex(inv.InventoryError, "not built"):
                self.gate(review, ["custom-build"])

    def test_changed_reviewed_file_is_refused(self):
        with self.assertRaisesRegex(inv.InventoryError, "reviewed file changed"):
            self.gate(self.review(), ["custom-build"], b"fn main() { loop {} }\n")


class CompilerView(unittest.TestCase):
    """Runs the real driver on the fixture crate."""

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        work = Path(tmp.name).resolve()
        shutil.copytree(FIXTURE, work / "crate")
        root = inv.sysroot()
        inv.build_driver(root, work / "driver")
        env = inv.clean_env(root, work, work / "cargo-home", CA01_CRATE="cases",
                            CA01_REPORT=str(work / "raw.json"), CA01_SYSROOT=root)
        subprocess.run([str(work / "driver"), "--crate-name", "cases", "--crate-type", "lib",
                        "--edition", "2021", "--emit=metadata", "-o", str(work / "cases.rmeta"),
                        "src/lib.rs"], cwd=work / "crate", env=env, check=True)
        cls.bodies, cls.excluded = inv.assemble(inv.load(work / "raw.json"), work / "crate")
        cls.by_path = {e["path"]: e for e in cls.bodies}

    def test_exact_set_of_bodies(self):
        self.assertEqual(sorted(self.by_path), sorted([
            "plain", "plain::nested", "enabled_by_cfg", "Point::get", "Point::origin",
            "<Point as std::default::Default>::default", "Shape::doubled",
            "<Point as Shape>::sides", "one", "two"]))

    def test_cfg_disabled_functions_are_absent(self):
        self.assertFalse([p for p in self.by_path if "disabled" in p])

    def test_derives_and_closures_are_kept_apart(self):
        derived = [e for e in self.excluded if e["derived"]]
        self.assertTrue(any(e["path"].endswith("Clone>::clone") for e in derived))
        self.assertFalse([e for e in self.bodies if e["derived"]])
        closures = [e for e in self.excluded if e["kind"] == "closure" and not e["derived"]]
        self.assertEqual([e["parent"] for e in closures], [self.by_path["plain"]["id"]])

    def test_kinds_macros_and_dependencies(self):
        kinds = {p: e["kind"] for p, e in self.by_path.items()}
        self.assertEqual(kinds["Point::get"], "method")
        self.assertEqual(kinds["Point::origin"], "assoc")
        self.assertEqual(kinds["Shape::doubled"], "trait-default")
        self.assertEqual(kinds["<Point as Shape>::sides"], "trait-impl")
        self.assertEqual(self.by_path["one"]["expansion"], "constant!")
        self.assertIn(self.by_path["plain::nested"]["id"], self.by_path["plain"]["deps"])
        self.assertEqual(self.by_path["Point::get"]["deps"], [self.by_path["plain"]["id"]])


@unittest.skipUnless(SOURCE and CARGO_HOME, "set CA01_SOURCE and CA01_CARGO_HOME")
class PinnedLibrary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        for name in ("first.json", "second.json"):
            inv.run(SOURCE, cls.work / name, CARGO_HOME, verbose=False)
        cls.data = inv.load(cls.work / "first.json")

    def test_two_runs_are_byte_identical(self):
        self.assertEqual((self.work / "first.json").read_bytes(), (self.work / "second.json").read_bytes())

    def test_bodies_match_the_committed_inventory(self):
        committed = inv.load(COMMITTED)
        key = lambda d: [(e["id"], e["kind"], e["signature"], e["deps"]) for e in d["bodies"]]
        self.assertEqual(key(self.data), key(committed))

    def test_counts(self):
        self.assertEqual(self.data["counts"]["active_bodies"], 1337)
        self.assertEqual(len(self.data["bodies"]), 1337)

    def test_one_changed_character_is_rejected(self):
        copy = self.work / "tampered"
        shutil.copytree(SOURCE, copy, ignore=shutil.ignore_patterns(".git"))
        body = self.data["bodies"][0]
        path = copy / body["file"]
        raw = bytearray(path.read_bytes())
        raw[raw.index(b"{", body["byte_start"]) + 1] ^= 1
        path.write_bytes(bytes(raw))
        with self.assertRaises(inv.InventoryError):
            inv.check(copy, self.work / "first.json")
        with self.assertRaises(inv.InventoryError):
            inv.run(copy, self.work / "third.json", CARGO_HOME, verbose=False)
        self.assertFalse((self.work / "third.json").exists())

    def test_tampered_body_hash_is_rejected(self):
        data = inv.load(self.work / "first.json")
        data["bodies"][0]["sha256"] = "0" * 64
        inv.dump(self.work / "forged.json", data)
        with self.assertRaisesRegex(inv.InventoryError, "body hash mismatch"):
            inv.check(SOURCE, self.work / "forged.json")


if __name__ == "__main__":
    unittest.main()

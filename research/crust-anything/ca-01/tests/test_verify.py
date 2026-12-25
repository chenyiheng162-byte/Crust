"""verify.py must refuse edited records, also when the edit is carried through every hash.

The last two tests need the pinned source: set CA01_SOURCE.
"""
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import differential  # noqa: E402
import lower as lw  # noqa: E402
import oracle  # noqa: E402
import verify  # noqa: E402

SOURCE = os.environ.get("CA01_SOURCE")


class Tampering(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="ca01-tamper-")
        self.root = Path(self.tmp.name).resolve() / "ca-01"
        shutil.copytree(HERE.parent, self.root, ignore=shutil.ignore_patterns("__pycache__"))

    def tearDown(self):
        self.tmp.cleanup()

    def edit(self, name, change):
        data = json.loads((self.root / name).read_text())
        change(data)
        (self.root / name).write_text(lw.dump_json(data))

    def sign(self):
        """Make the receipt follow from the edited files, as a careful forger would."""
        (self.root / "receipt.json").write_text(lw.dump_json(verify.receipt(self.root)))

    def refused(self, message):
        with self.assertRaisesRegex(verify.VerifyError, message):
            verify.records(self.root)

    def test_the_untouched_copy_passes(self):
        verify.records(self.root)
        self.sign()
        verify.records(self.root)

    def test_edited_receipt(self):
        for change in (lambda d: d["counts"]["proved"].update(total=99), lambda d: d["counts"]["generated"].update(total=1337),
                       lambda d: d["differential"].update(compared=10 ** 6), lambda d: d["files"].popitem(),
                       lambda d: d["denominator"].update(blocked=0), lambda d: d["theorems"].popitem()):
            before = (self.root / "receipt.json").read_text()
            self.edit("receipt.json", change)
            self.refused("receipt.json does not follow")
            (self.root / "receipt.json").write_text(before)

    def test_deleted_inventory_row(self):
        self.edit("inventory.json", lambda d: d["bodies"].pop(700))
        self.refused("must list 1337")
        self.edit("inventory.json", lambda d: d["counts"].update(active_bodies=1336))
        self.sign()
        self.refused("must list 1337")

    def test_inventory_row_replaced_by_an_invented_one(self):
        self.edit("inventory.json", lambda d: d["bodies"][700].update(id=d["bodies"][700]["id"] + "x"))
        self.sign()
        self.refused("list different bodies")

    def test_blocked_body_without_a_reason(self):
        self.edit("lowering.json", lambda d: next(e for e in d["entries"] if e["status"] == "blocked").pop("reason"))
        self.sign()
        self.refused("neither generated nor blocked")

    def test_extra_and_missing_files(self):
        (self.root / "out" / "hand_written.crust").write_text("fn f() -> u64 {\n  1\n}\n")
        self.refused("exactly the generated files")
        (self.root / "out" / "hand_written.crust").unlink()
        (self.root / "notes.txt").write_text("x")
        self.refused("receipt.json does not follow")

    def test_edited_program(self):
        for name in ("lower.py", "lowering/emit.py", "differential.py", "tests/oracle.py", "inventory/driver.rs"):
            path, before = self.root / name, (self.root / name).read_text()
            path.write_text(before + "\n")
            self.sign()
            self.refused("not the version that made the record")
            path.write_text(before)

    def test_edited_crust_file(self):
        """Wrong Crust with every hash made to fit: only running it shows the difference."""
        target = "out/hashing__blake2b__ceil.crust"
        path = self.root / target
        path.write_text(path.read_text().replace("if (!mult_7) { 1 }", "if (!mult_7) { 2 }"))
        self.refused("changed: " + target)
        digest = verify.sha(path)
        ids = []

        def fix(d):
            for e in d["entries"]:
                if e.get("target") == target:
                    e["target_sha256"] = digest
                    ids.append(e["id"])
        self.edit("lowering.json", fix)
        self.edit("differential.json", lambda d: next(r for r in d["bodies"] if r["id"] == ids[0]).update(target_sha256=digest))
        self.sign()
        self.refused("not about the committed Crust")            # this body also has a theorem
        with self.assertRaisesRegex(ValueError, "does not replay"):
            oracle.deep(differential.replay, self.root, set(ids), False)

    def test_forged_differential(self):
        def one(d):
            return next(r for r in d["bodies"] if r["values"] and r["rust"] == "compared")
        self.edit("differential.json", lambda d: one(d).update(rust_transcript_sha256="0" * 64))
        self.sign()
        self.refused("Rust and Crust differ")
        self.edit("differential.json", lambda d: one(d).update(crust_transcript_sha256="0" * 64))
        self.sign()
        verify.records(self.root)                                 # consistent on paper
        data = json.loads((self.root / "differential.json").read_text())
        with self.assertRaisesRegex(ValueError, "does not replay"):
            oracle.deep(differential.replay, self.root, {one(data)["id"]}, False)

    def test_untested_body_cannot_be_called_tested(self):
        self.edit("differential.json", lambda d: next(r for r in d["bodies"] if r["rust"] == "not_callable").update(rust="compared", mismatches=0))
        self.sign()
        self.refused("totals do not match|Rust and Crust differ")

    def test_proof_file(self):
        path = self.root / "proofs" / "Proofs.lean"
        before = path.read_text()
        for old, new, message in (("theorem lowbit_eq", "theorem lowbit_xx", "no theorem lowbit_eq"),
                                  ("U64.sub 18446744073709551615 x_1", "U64.sub 18446744073709551614 x_1", "not about the committed Crust"),
                                  ("  exact flag_steps x h", "  sorry", "not allowed")):
            self.assertIn(old, before)
            path.write_text(before.replace(old, new, 1))
            self.sign()
            self.refused(message)
        path.write_text(before)

    @unittest.skipUnless(SOURCE, "CA01_SOURCE is not set")
    def test_edited_source(self):
        copy = Path(self.tmp.name) / "src"
        shutil.copytree(SOURCE, copy, ignore=shutil.ignore_patterns(".git"))
        verify.source(self.root, copy)
        path = copy / "src" / "hashing" / "blake2b.rs"
        before = path.read_text()
        path.write_text(before.replace("overflowing_add", "overflowing_sub", 1))
        self.assertTrue(path.read_text() != before)
        with self.assertRaisesRegex(verify.inventory.InventoryError, "source differs"):
            verify.source(self.root, copy)
        path.write_text(before)
        (copy / "src" / "extra.rs").write_text("")
        with self.assertRaisesRegex(verify.inventory.InventoryError, "file set differs"):
            verify.source(self.root, copy)

    @unittest.skipUnless(SOURCE, "CA01_SOURCE is not set")
    def test_edited_body_hash(self):
        self.edit("inventory.json", lambda d: d["bodies"][5].update(byte_end=d["bodies"][5]["byte_end"] - 1))
        self.sign()
        verify.records(self.root)
        with self.assertRaisesRegex(verify.inventory.InventoryError, "body hash mismatch"):
            verify.source(self.root, SOURCE)


class WrongTranslations(unittest.TestCase):
    def test_every_control_changes_the_text_and_still_type_checks(self):
        texts = {i["target"]: i["text"] for i in differential.load()}
        for c in differential.CONTROLS:
            with self.subTest(c["name"]):
                new = differential.apply(c, texts[c["target"]])
                self.assertNotEqual(new, texts[c["target"]])
                lw.load_module(new)

    def test_a_stopped_rust_process_is_a_limit_and_not_a_pass(self):
        fake = Path(tempfile.mkdtemp()) / "fake"
        fake.write_text("#!/bin/sh\nwhile read -r x; do [ \"$x\" = hang ] && exit 3; echo \"V $x\"; done\n")
        fake.chmod(0o755)
        self.assertEqual(differential.run_rust(fake, ["1", "hang", "2", "hang"], 1), ["V 1", "L", "V 2", "L"])
        shutil.rmtree(fake.parent)


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Check the CA-01 delivery.

    python3 verify.py                                      records + Crust side, needs only Python 3.12
    python3 verify.py --source SRC --cargo-home CARGO --lean    everything, offline
    python3 verify.py --write --source SRC --cargo-home CARGO --lean    make receipt.json again

Without options: every file hash, the 1,337-body denominator, the counts, a type
check of every generated file, a new run of the Crust side whose transcript must
have the hash that rustc's side produced, and the wrong translations.

With --source and --cargo-home (made by `inventory/inventory.py fetch`): the
source tree is compared with the pin, the compiler makes the inventory again,
rustc's MIR is made again and lowered again, and the pinned crate is built and
run next to the Crust side. With --lean: the proofs go through Lean 4.36.0.

A stage that was not asked for is printed as NOT RUN. Exit code 0 means that no
stage failed, so read the NOT RUN lines. --all makes a missing stage a failure.
"""
import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "tests")]
import differential  # noqa: E402
import lower as lw  # noqa: E402
import oracle  # noqa: E402

SCHEMA = "crust-ca01-receipt/1"
COMMIT = "976f1cdcdab3fab85301c38b28c28e6c5c503e9a"
REFERENCE = 1337
LEAN = "Lean 4.36.0"
FLOAT_NOTE = "bodies whose interface or arithmetic uses f64, computed here by integer software binary64"


class VerifyError(Exception):
    pass


def need(ok, message):
    if not ok:
        raise VerifyError(message)


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


prove = load_module(HERE / "proofs" / "prove.py", "ca01_prove")
inventory = load_module(HERE / "inventory" / "inventory.py", "ca01_inventory")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def tree(root):
    """Every file of the delivery except the receipt."""
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(root.rglob("*"))
            if p.is_file() and "__pycache__" not in p.parts and p != root / "receipt.json"}


def receipt(root):
    """The receipt as it follows from the other files."""
    inv, low, diff = (json.loads((root / f"{n}.json").read_text()) for n in ("inventory", "lowering", "differential"))
    records = diff["bodies"]
    floats = {r["id"] for r in records if r["float"]}
    by_target = {e["target"]: e["id"] for e in low["entries"] if e["status"] == "generated"}
    proved = {by_target[f"out/{f}.crust"]: t for f, t in prove.PROVED.items()}

    def split(ids):
        ids = set(ids)
        return {"total": len(ids), "without_f64": len(ids - floats), "with_f64": len(ids & floats)}
    return {
        "schema": SCHEMA, "bounty": "CA-01 (#512)",
        "source": {"repo": inv["source"]["repo"], "commit": inv["source"]["commit"], "license": "MIT"},
        "tools": {"rustc": inv["toolchain"]["rustc_vv"], "lean": LEAN, "python": "3.12"},
        "denominator": {"active_function_bodies": len(inv["bodies"]), "reference": REFERENCE, "difference": len(inv["bodies"]) - REFERENCE,
                        "blocked": low["counts"]["blocked"], "blocked_by_reason": low["counts"]["blocked_by_reason"]},
        "counts": {
            "generated": split(by_target.values()),
            "type_checked": split(e["id"] for e in low["entries"] if e.get("type_checked")),
            "executable": split(r["id"] for r in records if r["values"] > 0),
            "runtime_tested": split(r["id"] for r in records if r["rust"] == "compared" and r["mismatches"] == 0 and r["values"] > 0),
            "proved": split(proved)},
        "counts_mean": {
            "generated": "written by lower.py from rustc's MIR; nothing is ported by hand",
            "type_checked": "accepted by compiler/typecheck.py",
            "executable": "returned a value at least once in compiler/interp.py",
            "runtime_tested": "every compared input gave the same value or panic as the pinned Rust; a sample, not a proof",
            "proved": "a theorem about the Lean model of the generated Crust, for all inputs; not about rustc and not that Rust and Crust are equal",
            "with_f64": FLOAT_NOTE},
        "differential": {**diff["totals"], "seed": diff["seed"]},
        "wrong_translations": {"made_by_hand": len(diff["wrong_translations"]),
                               "caught": sum(c["inputs_that_catch_it"] > 0 for c in diff["wrong_translations"]),
                               "random_edits": diff["random_edits"]["made"], "random_edits_caught": diff["random_edits"]["caught"]},
        "theorems": proved,
        "files": tree(root),
    }


# ---------------------------------------------------------------- stages
def records(root):
    """Files, hashes, ids and counts agree with each other."""
    inv, low, diff = (json.loads((root / f"{n}.json").read_text()) for n in ("inventory", "lowering", "differential"))
    ids = [b["id"] for b in inv["bodies"]]
    need(inv["source"]["commit"] == low["source"]["commit"] == COMMIT, "wrong source commit")
    need(len(ids) == REFERENCE and ids == sorted(set(ids)), f"the inventory must list {REFERENCE} different bodies in order, it has {len(ids)}")
    need(inv["counts"]["active_bodies"] == len(ids), "inventory counts do not match its rows")
    need(all(b["file"] in inv["source_files"] and b["license"] == "MIT" and not b["derived"] for b in inv["bodies"]), "bad inventory row")
    need([e["id"] for e in low["entries"]] == ids, "lowering.json and inventory.json list different bodies")
    gen = [e for e in low["entries"] if e["status"] == "generated"]
    blocked = Counter(e.get("reason") for e in low["entries"] if e["status"] == "blocked")
    need(None not in blocked and len(gen) + blocked.total() == len(ids), "a body is neither generated nor blocked with a reason")
    c = low["counts"]
    need((c["active_bodies"], c["generated"], c["blocked"]) == (len(ids), len(gen), blocked.total())
         and c["blocked_by_reason"] == dict(blocked), "lowering counts do not match the entries")
    need({p.name for p in (root / "out").iterdir()} == {Path(e["target"]).name for e in gen}, "out/ does not hold exactly the generated files")
    for e in gen:
        text = (root / e["target"]).read_text()
        need(lw.sha(text) == e["target_sha256"], f"changed: {e['target']}")
        lw.load_module(text)
        need(f"// Body: {e['id']}\n" in text, f"{e['target']} names another body")
    for data, base in ((low, root), (diff, root), (inv, root / "inventory")):
        for name, digest in data["producer"].items():
            need(sha(base / name) == digest, f"{name} is not the version that made the record")
    need([r["id"] for r in diff["bodies"]] == [e["id"] for e in gen], "differential.json does not list the generated bodies")
    need([r["target_sha256"] for r in diff["bodies"]] == [e["target_sha256"] for e in gen], "the differential ran on other files")
    need(diff["totals"] == differential.totals(diff["bodies"]), "differential totals do not match the bodies")
    for r in diff["bodies"]:
        if r["rust"] == "compared":
            need(r["mismatches"] == 0 and r["rust_transcript_sha256"] == r["crust_transcript_sha256"], f"Rust and Crust differ: {r['id']}")
        else:
            need(r["rust_transcript_sha256"] is None, f"no Rust run, but a Rust hash: {r['id']}")
    need(len(diff["wrong_translations"]) == len(differential.CONTROLS) and all(c["inputs_that_catch_it"] for c in diff["wrong_translations"]),
         "a wrong translation was not caught")
    bad = prove.problem(root)
    need(bad is None, bad)
    need((root / "receipt.json").read_text() == lw.dump_json(receipt(root)), "receipt.json does not follow from the files")
    return f"{len(ids)} bodies = {len(gen)} generated + {blocked.total()} blocked; {len(tree(root))} file hashes"


def crust(root):
    """The Crust side again; its transcripts must have the hashes of the Rust side."""
    data = oracle.deep(differential.replay, root)
    t, r = data["totals"], data["random_edits"]
    return (f"{t['compared']} inputs, {t['bodies_compared']} bodies have the Rust hash; {len(data['wrong_translations'])} wrong translations "
            f"and {r['caught']} of {r['made']} random edits caught")


def source(root, src):
    inventory.verify_source(Path(src), inventory.load(root / "inventory" / "source-manifest.json"))
    inventory.check(src, root / "inventory.json")
    return "the source tree is the pinned commit and every body hash matches"


def portable(data):
    """An inventory without the fields that name the host."""
    return {k: v for k, v in data.items() if k not in ("toolchain", "dependencies")}


def rust(root, src, cargo_home):
    """Inventory, MIR, lowering and differential run, all made again."""
    committed = json.loads((root / "inventory.json").read_text())
    with tempfile.TemporaryDirectory(prefix="ca01-verify-") as tmp:
        tmp = Path(tmp).resolve()
        inventory.run(src, tmp / "inventory.json", cargo_home, verbose=False)
        again = json.loads((tmp / "inventory.json").read_text())
        same_host = again["toolchain"]["rustc_vv"] == committed["toolchain"]["rustc_vv"]
        need(again == committed if same_host else portable(again) == portable(committed), "the compiler gives another inventory")
        mir = tmp / "pinned.mir"
        lw.build_mir(src, cargo_home, root / "inventory" / "Cargo.lock", mir)
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(20000)
        result, files = lw.lower(src, again, mir.read_text(), json.loads(Path(f"{mir}.json").read_text()))
        sys.setrecursionlimit(old)
        need(files == {p.name: p.read_text() for p in (root / "out").iterdir()}, "lowering gives other Crust files")
        low = json.loads((root / "lowering.json").read_text())
        need(result == low if same_host else {**result, "mir": 0} == {**low, "mir": 0}, "lowering gives another lowering.json")
    data, new = json.loads((root / "differential.json").read_text()), differential.run(src, cargo_home, differential.load(root))
    drop = "observed_on_this_machine"
    need({k: v for k, v in new.items() if k != drop} == {k: v for k, v in data.items() if k != drop}, "the differential run gives another record")
    return ("inventory, MIR, lowering and differential run made again, equal" if same_host else
            "inventory, lowering and differential run made again on another host, equal except for the host fields")


def lean(root):
    version, result = prove.audit()
    need(LEAN.removeprefix("Lean ") in version, f"needs {LEAN}, found {version}")
    need(result.accepted, f"{result.reason}")
    return f"{len(result.theorems)} theorems, kernel replay, standard axioms only"


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--source", help="checkout of the pinned commit")
    p.add_argument("--cargo-home", help="cargo home that holds the fetched crates")
    p.add_argument("--lean", action="store_true", help="check the proofs with Lean")
    p.add_argument("--all", action="store_true", help="fail if a stage was not run")
    p.add_argument("--write", action="store_true", help="write receipt.json before checking")
    a = p.parse_args(argv)
    if a.write:
        (HERE / "receipt.json").write_text(lw.dump_json(receipt(HERE)))
    stages = [("records", True, lambda: records(HERE)), ("crust", True, lambda: crust(HERE)),
              ("source", a.source, lambda: source(HERE, a.source)),
              ("rust", a.source and a.cargo_home, lambda: rust(HERE, a.source, a.cargo_home)), ("lean", a.lean, lambda: lean(HERE))]
    failed = False
    for name, wanted, stage in stages:
        if not wanted:
            print(f"NOT RUN  {name}", flush=True)
            failed |= a.all
            continue
        try:
            print(f"PASS     {name}: {stage()}", flush=True)
        except (VerifyError, ValueError, KeyError, OSError, RuntimeError, SystemExit, lw.LowerError, lw.CompileError,
                inventory.InventoryError, subprocess.CalledProcessError) as exc:
            print(f"FAIL     {name}: {exc}", flush=True)
            failed = True
    if (HERE / "receipt.json").is_file():
        print(json.dumps(json.loads((HERE / "receipt.json").read_text())["counts"], indent=1))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

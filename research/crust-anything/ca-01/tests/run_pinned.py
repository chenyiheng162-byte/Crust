#!/usr/bin/env python3
"""Compare every generated body with the original Rust of the pinned crate.

Copies the crate, appends a dispatcher to each module (oracle.instrument),
builds it offline with overflow checks and with the build-script stub, then runs
the same inputs through both sides. Needs about 1.5 GB of disk for one build.
Prints a JSON summary; exits 1 on any difference.
"""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import lower as lw  # noqa: E402
import oracle  # noqa: E402

LOOP = "fn f(n: u64) -> u64 {\n  g(n, 0)\n}\nfn g(n: u64, i: u64) -> u64 {\n  if i == n { i } else {\n    let j = i + 1;\n    g(n, j)\n  }\n}\n"


def load(out, inventory):
    bodies = {b["id"]: b for b in json.loads(Path(inventory).read_text())["bodies"]}
    items = []
    for e in json.loads((Path(out) / "lowering.json").read_text())["entries"]:
        if e["status"] == "generated":
            b = bodies[e["id"]]
            text = (Path(out) / e["target"]).read_text()
            if lw.sha(text) != e["target_sha256"]:
                raise SystemExit(f"hash mismatch: {e['target']}")
            items.append({"path": b["path"], "file": b["file"], "nested": b["nested"], "interface": e["interface"], "text": text})
    return items


def build(source, cargo_home, lock, work, items):
    crate = work / "crate"
    shutil.copytree(Path(source) / "src", crate / "src")
    shutil.copyfile(Path(source) / "Cargo.toml", crate / "Cargo.toml")
    shutil.copyfile(lock, crate / "Cargo.lock")
    skipped = oracle.instrument(crate, items)
    (crate / "src" / "main.rs").write_text(oracle.MAIN.replace("KRATE", "the_algorithms_rust"))
    root, env = lw.build_env(work, cargo_home)
    env.pop("RUSTC_BOOTSTRAP")
    subprocess.run([f"{root}/bin/cargo", "build", "--offline", "--locked", "--quiet", "--bins", "--target-dir", str(work / "target")],
                   cwd=crate, env=env, check=True)
    return work / "target" / "debug" / "the_algorithms_rust", skipped


def loop_limit(recursion):
    """Most loop iterations the reference interpreter finishes at a given Python recursion limit."""
    module = oracle.interp.load_module(LOOP)
    fns = {f.name: f for f in module.items}

    def ok(n):
        try:
            return oracle.interp._call_fn(fns, fns["f"], [n]) == n
        except RecursionError:
            return False

    def go():
        sys.setrecursionlimit(recursion)
        lo, hi = 0, recursion
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if ok(mid) else (lo, mid)
        return lo
    return oracle.deep(go)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--source", required=True)
    p.add_argument("--cargo-home", required=True)
    p.add_argument("--lock", default=str(HERE.parent / "inventory" / "Cargo.lock"))
    p.add_argument("--inventory", default=str(HERE.parent / "inventory.json"))
    p.add_argument("--out", default=str(HERE.parent))
    p.add_argument("--cases", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    a = p.parse_args()
    items = load(a.out, a.inventory)
    with tempfile.TemporaryDirectory(prefix="ca01-pinned-") as tmp:
        binary, skipped = build(a.source, a.cargo_home, a.lock, Path(tmp).resolve(), items)
        rep = oracle.deep(oracle.compare, binary, items, set(skipped), a.cases, a.seed)
    total = {k: sum(r[k] for r in rep.values()) for k in ("runs", "values", "traps", "budget")}
    bad = {items[k]["path"]: r["mismatch"][:3] for k, r in rep.items() if r["mismatch"]}
    print(json.dumps({
        "generated": len(items), "compared": sum(r["runs"] > 0 for r in rep.values()), "seed": a.seed, **total,
        "bodies_with_both_a_value_and_a_panic": sum(r["values"] > 0 and r["traps"] > 0 for r in rep.values()),
        "not_callable_from_outside": [items[k]["path"] for k in skipped],
        "never_returned_a_value": [items[k]["path"] for k, r in rep.items() if not r["values"]],
        "over_budget_in_20_percent_of_cases": [items[k]["path"] for k, r in rep.items() if r["budget"] * 5 > r["budget"] + r["runs"]],
        "deepest_crust_calls": sorted(((r["max_depth"], items[k]["path"]) for k, r in rep.items()), reverse=True)[:5],
        "loop_iterations_at_recursion_limit": {str(n): loop_limit(n) for n in (1000, 10000, 100000)},
        "mismatches": bad}, indent=1))
    return 1 if bad or total["runs"] == 0 else 0


if __name__ == "__main__":
    sys.exit(main())

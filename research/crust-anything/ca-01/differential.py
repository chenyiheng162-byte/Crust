#!/usr/bin/env python3
"""Run the original Rust and the generated Crust on the same fixed inputs.

run     build the pinned crate, compare every input, write differential.json
replay  no Rust: run the Crust side again and compare with the recorded Rust hashes
survivors  no Rust: try the random edits that were not caught on many more inputs

The Rust side is a copy of the pinned crate. No function body is edited: each
module gets one dispatcher appended, so private functions can be called where
they are (tests/oracle.py). rustc runs with overflow checks on. A returned value
and a panic are both outcomes; Crust must return the same value or trap.

For every body the record holds SHA-256 of the transcript, one line per input
with its outcome. The Rust and the Crust transcript are hashed separately, so
`replay` can check the Crust side against what Rust did without a Rust compiler.
"""
import argparse
import hashlib
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "tests")]
import lower as lw  # noqa: E402
import oracle  # noqa: E402
from compiler import ast_nodes as A  # noqa: E402
from compiler.errors import CompileError  # noqa: E402
from lowering import softfloat as sf  # noqa: E402
from lowering.ops import BITS, SIGNED  # noqa: E402

SCHEMA = "crust-ca01-differential/1"
SEED = 512
RANDOM_CASES = 100
MIXED_CASES = 150     # random cases where each parameter draws from its own pool
GRID = 256            # most inputs of the small-value grid, and of the boundary grid
TIES = 12
CALLS, DEPTH = 20000, 4000      # limits of one Crust evaluation
RUST_LIMIT_MS = 300
MUTANTS = 6           # random one-token edits per body
PRODUCER = ["differential.py", "tests/oracle.py"]


# ---------------------------------------------------------------- inputs
def scalars(shape):
    """Scalar types of a shape without enums, or None."""
    if "scalar" in shape:
        return [shape["scalar"]]
    if "enum" in shape:
        return None
    parts = [shape["array"]] * shape["len"] if "array" in shape else shape.get("tuple", shape.get("struct"))
    out = []
    for s in parts:
        x = scalars(s)
        if x is None:
            return None
        out += x
    return out


def encode(t, v):
    v &= (1 << BITS[t]) - 1
    return (v >> 64, v & ((1 << 64) - 1)) if BITS[t] == 128 else (v,)


def small(t, k):
    """The k values nearest to zero (all of them for a narrow type)."""
    if t == "bool":
        return [(0,), (1,)][:k]
    if t == "f64":
        return [(sf.bits(v),) for v in [0.0, 1.0, -1.0, 0.5, 2.0, -2.5, 100.0, 0.1][:k]]
    if t == "char":
        return [(ord(c),) for c in "aZ0zAIVXLCDM9 ~\n"][:k] if k < 128 else [(c,) for c in range(128)]
    if t in SIGNED:
        return [encode(t, (i + 1) // 2 if i % 2 else -(i // 2)) for i in range(min(k, 1 << BITS[t]))]
    return [encode(t, i) for i in range(min(k, 1 << BITS[t]))]


def edges(t):
    if t in ("bool", "f64"):
        return [(0,), (1,)] if t == "bool" else [(sf.bits(v),) for v in oracle.F64]
    if t == "char":
        return [(c,) for c in (0, 64, 65, 90, 91, 96, 97, 122, 123, 127, 128, 255, 256, 0xD7FF, 0xE000, 0x10FFFF)]
    b = BITS[t]
    vals = [0, 1, 2, 3, (1 << b) - 1, (1 << b) - 2, 1 << (b - 1), (1 << (b - 1)) - 1, (1 << (b - 1)) + 1,
            1 << (b // 2), (1 << (b // 2)) - 1, (1 << (b // 2 - 1)), 10]
    return list(dict.fromkeys(encode(t, v) for v in vals))


def flat(parts):
    return [x for p in parts for x in p]


def product(rng, choices):
    """The whole product if it is small, else a seeded sample of it."""
    size = 1
    for c in choices:
        size *= len(c)
    if size <= GRID:
        return [flat(p) for p in itertools.product(*choices)]
    return [flat(rng.choice(c) for c in choices) for _ in range(GRID // 2)]


def inputs(item):
    """-> [(kind, leaves)], without repeats. Depends only on the interface, the text and SEED."""
    params, rng = item["interface"]["params"], random.Random(f"{SEED}:{item['path']}")
    if not params:
        return [("small", [])]
    types, out = [], []
    for p in params:
        s = scalars(p["shape"])
        types = None if s is None or types is None else types + s
    if types is not None:
        k = max(2, int(GRID ** (1 / len(types)) + 1e-9))
        out += [("small", x) for x in product(rng, [small(t, k) for t in types])]
        out += [("edge", x) for x in product(rng, [edges(t) for t in types])]
        out += [("edge", x) for x in ties_and_nans(random.Random(f"{SEED}:{item['path']}:ties"), types)]
    else:                             # enums: every variant of each parameter, values from the two pools
        sizes = [len(p["shape"].get("enum", [0])) for p in params]
        for pick in itertools.islice(itertools.cycle(itertools.product(*map(range, sizes))), max(GRID // 2, *sizes)):
            leaves = []
            for p, v in zip(params, pick):
                leaves += variant(rng, p["shape"], v) if "enum" in p["shape"] else pooled(rng, p["shape"])
            out.append(("edge", leaves))
    body = item["text"].split("\nfn rt_")[0]
    out += [("random", x) for x in oracle.cases(random.Random(f"{SEED}:{item['path']}:random"), item["interface"], RANDOM_CASES, body)]
    literals = sorted({int(x) for x in re.findall(r"(?<![\w.])\d+(?!\w)", body)} - {0, 1}) or [2]
    out += [("random", [x for p in params for x in oracle.value(rng, p["shape"], rng.choice(["small", "mid", "wild", literals]))])
            for _ in range(MIXED_CASES)]
    seen, unique = set(), []
    for kind, x in out:
        if tuple(x) not in seen:
            seen.add(tuple(x))
            unique.append((kind, list(x)))
    return unique


def ties_and_nans(rng, types):
    """Inputs where every scalar of a type has the same value, and inputs with a single NaN."""
    out = []
    if len(types) > len(set(types)):
        for _ in range(TIES):
            same = {t: rng.choice(rng.choice([small(t, 16), edges(t)])) for t in dict.fromkeys(types)}
            out.append(flat(same[t] for t in types))
    for i, t in enumerate(types):
        if t == "f64":
            for _ in range(3):
                out.append(flat((sf.QNAN,) if j == i else rng.choice(small(u, 8)) for j, u in enumerate(types)))
    return out


def pooled(rng, shape):
    s = scalars(shape)
    if s is None:
        return oracle.value(rng, shape, "wild")
    return flat(rng.choice(rng.choice([small(t, 8), edges(t)])) for t in s)


def variant(rng, shape, v):
    out = [v]
    for i, e in enumerate(shape["enum"]):
        for f in e["fields"]:
            x = pooled(rng, f)
            out += x if i == v else [0] * len(x)
    return out


# ---------------------------------------------------------------- Crust side
class Crust:
    def __init__(self, text, interface):
        self.module = oracle.interp.load_module(text)
        self.fns = {f.name: f for f in self.module.items if isinstance(f, A.FnDecl)}
        self.interface = interface
        self.types = [t for _, t in self.fns[interface["results"][0]["fn"]].params]
        self.runner = oracle.Runner(CALLS, DEPTH)
        self.max_depth = 0

    def __call__(self, leaves):
        """'V ...', 'P' for a trap, 'MIXED' if only some results trap, 'L' for a limit."""
        r = oracle.outcome(self.runner, self.module, self.fns, self.interface["results"], oracle.crust_args(leaves, self.types))
        self.max_depth = max(self.max_depth, self.runner.max_depth)
        if r == "V 1" and self.interface["unit_result"]:
            r = "V"
        return "L" if r is None else r


def digest(lines):
    return hashlib.sha256("".join(l + "\n" for l in lines).encode()).hexdigest()


def line(leaves, outcome):
    return " ".join(map(str, leaves)) + " => " + outcome


def load(root=HERE):
    bodies = {b["id"]: b for b in json.loads((root / "inventory.json").read_text())["bodies"]}
    items = []
    for e in json.loads((root / "lowering.json").read_text())["entries"]:
        if e["status"] == "generated":
            b, text = bodies[e["id"]], (root / e["target"]).read_text()
            if lw.sha(text) != e["target_sha256"]:
                raise SystemExit(f"hash mismatch: {e['target']}")
            items.append({"id": e["id"], "path": b["path"], "file": b["file"], "nested": b["nested"], "target": e["target"],
                          "target_sha256": e["target_sha256"], "interface": e["interface"], "text": text})
    return items


def is_float(item):
    return '"f64"' in json.dumps(item["interface"]) or re.search(r"\brt_f(?!old)", item["text"]) is not None


def crust_side(item):
    """-> (record without the Rust hash, compared lines, limit lines)"""
    run, kinds, done, limits = Crust(item["text"], item["interface"]), {"small": 0, "edge": 0, "random": 0}, [], []
    for kind, leaves in inputs(item):
        r = run(leaves)
        kinds[kind] += 1
        (limits if r == "L" else done).append((leaves, r))
    return {"id": item["id"], "target_sha256": item["target_sha256"], "float": is_float(item), "inputs": kinds,
            "compared": len(done), "values": sum(r[0] == "V" for _, r in done), "traps": sum(r == "P" for _, r in done),
            "crust_limit": len(limits), "limit_inputs_sha256": digest(line(x, "L") for x, _ in limits),
            "deepest_call_nesting": run.max_depth, "crust_transcript_sha256": digest(line(x, r) for x, r in done)}, done, limits


# ---------------------------------------------------------------- Rust side
def build(source, cargo_home, work, items, lock=HERE / "inventory" / "Cargo.lock"):
    """Copy the pinned crate, append the dispatchers, build with overflow checks. -> (binary, indexes not callable)"""
    crate = work / "crate"
    shutil.copytree(Path(source) / "src", crate / "src")
    shutil.copyfile(Path(source) / "Cargo.toml", crate / "Cargo.toml")
    shutil.copyfile(lock, crate / "Cargo.lock")
    before = {p: p.read_text() for p in (crate / "src").rglob("*.rs")}
    skipped = oracle.instrument(crate, items)
    for p, text in before.items():             # only `mod` visibility and appended text may differ
        if not re.sub(r"(?m)^(\s*)pub mod (\w+);", r"\1mod \2;", p.read_text()).startswith(re.sub(r"(?m)^(\s*)pub mod (\w+);", r"\1mod \2;", text)):
            raise SystemExit(f"instrumentation changed existing code: {p.name}")
    (crate / "src" / "main.rs").write_text(oracle.MAIN.replace("KRATE", "the_algorithms_rust"))
    root, env = lw.build_env(work, cargo_home)
    env.pop("RUSTC_BOOTSTRAP")
    env.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true", CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    subprocess.run([f"{root}/bin/cargo", "build", "--offline", "--locked", "--quiet", "--bins", "--target-dir", str(work / "target")],
                   cwd=crate, env=env, check=True)
    return work / "target" / "debug" / "the_algorithms_rust", set(skipped)


def run_rust(binary, lines, limit_ms):
    """One outcome per line; 'L' where the process passed the time limit or ran out of stack."""
    out = []
    while len(out) < len(lines):
        p = subprocess.run([str(binary)], input="\n".join(lines[len(out):]) + "\n", capture_output=True, text=True,
                           env={"CA01_LIMIT_MS": str(limit_ms)})
        got = p.stdout.splitlines()
        out += got
        if len(out) < len(lines):
            if p.returncode == 0:
                raise RuntimeError("the Rust side stopped early without an error")
            out.append("L")
    return out


def compare(items, binary, skipped):
    """-> (records, outcomes by id, observations about the inputs that Crust could not finish)"""
    records, good, extra, seen = [], {}, [], {"limit_inputs": 0, "rust_finished": 0, "rust_hit_the_time_limit_or_stack": 0}
    for k, it in enumerate(items):
        rec, done, limits = crust_side(it)
        records.append(rec)
        good[it["id"]] = done
        if k in skipped:
            rec.update(rust="not_callable", mismatches=None, rust_transcript_sha256=None)
            continue
        got = run_rust(binary, [" ".join(map(str, [k, *x])) for x, _ in done], 10000)
        bad = [{"input": x, "crust": c, "rust": r} for (x, c), r in zip(done, got) if c != r]
        rec.update(rust="compared", mismatches=len(bad), rust_transcript_sha256=digest(line(x, r) for (x, _), r in zip(done, got)))
        if bad:
            rec["first_mismatches"] = bad[:3]
        late = run_rust(binary, [" ".join(map(str, [k, *x])) for x, _ in limits], RUST_LIMIT_MS)
        seen["limit_inputs"] += len(late)
        seen["rust_hit_the_time_limit_or_stack"] += late.count("L")
        seen["rust_finished"] += len(late) - late.count("L")
        if "L" in late:
            extra.append(it["id"])
    return records, good, {**seen, "time_limit_ms": RUST_LIMIT_MS, "bodies_where_rust_hit_the_limit": extra}


# ---------------------------------------------------------------- wrong translations
def edit(name, body, why, *subs):
    return {"name": name, "target": f"out/{body}.crust", "why": why, "subs": subs}


CONTROLS = [
    edit("range_check_dropped", "ciphers__caesar__shift_char", "a u8 sum above 255 no longer traps",
         ('if a <= 255 { a } else { trap("u8 overflow") }', "a")),
    edit("loop_bound_off_by_one", "math__lucas_series__dynamic_lucas_number", "0..n runs once more", ("(iter_4 < iter_5)", "(iter_4 <= iter_5)")),
    edit("loop_start_off_by_one", "math__factorial__factorial", "2..=n starts at 3", ("rt_foldmul_u64(2,", "rt_foldmul_u64(3,")),
    edit("operands_swapped", "geometry__polygon_points__cross", "a - b becomes b - a", ("rt_csub_i64(t_5, t_6)", "rt_csub_i64(t_6, t_5)")),
    edit("wrapping_as_checked", "hashing__blake2b__add", "wrapping_add traps on overflow", ("rt_wadd_u64(a_1, b_2)", "a_1 + b_2")),
    edit("checked_as_wrapping", "math__lucas_series__dynamic_lucas_number", "u32 + u32 wraps instead of trapping",
         ("rt_chk_u32(b_3 + a_2)", "(b_3 + a_2) % 4294967296")),
    edit("break_dropped", "math__aliquot_sum__aliquot_sum", "the loop goes on after its last value",
         ("if (i_4 == last_5) {\n      acc_10", "if (i_4 > last_5) {\n      acc_10")),
    edit("early_return_dropped", "math__perfect_square__perfect_square_binary_search", "a match no longer leaves the loop",
         ("(discr_14 == 0) {\n        true", "(discr_14 == 0) {\n        math__perfect_square__perfect_square_binary_search__bb3(n_2, left_3, rt_csub_i32(mid_9, 1))")),
    edit("wrong_callee", "conversions__temperature__convert_temperature", "the second call goes to the first callee",
         ("kelvin_to_unit(to_3, r_4)", "to_kelvin(to_3, r_4)")),
    edit("signed_as_unsigned", "math__sum_of_digits__sum_digits_iterative", "i32 comparison without the sign", None),
    edit("panic_lost_in_one_result", "data_structures__b_tree__impl_b_tree_45__new", "one result scalar forgets the panic", None),
]


def apply(control, text):
    if control["name"] == "signed_as_unsigned":
        new = re.sub(r"(fn rt_lt_i32\(a: u64, b: u64\) -> bool \{\n).*\n", r"\1  a < b\n", text)
    elif control["name"] == "panic_lost_in_one_result":
        new = text.replace("  let t_2 = degree_1 - 1;\n  let t_3 = degree_1 - 1;\n", "", 1)
    else:
        new = text
        for old, to in control["subs"]:
            if new.count(old) != 1:
                raise SystemExit(f"control {control['name']} no longer applies")
            new = new.replace(old, to)
    if new == text:
        raise SystemExit(f"control {control['name']} changes nothing")
    return new


def differs(item, text, good, stop=False):
    """-> (inputs on which `text` does something else than `good`, the first of them)"""
    bad, hits, first = Crust(text, item["interface"]), 0, None
    for leaves, a in good:
        b = bad(leaves)
        if a != b:
            hits += 1
            first = first or {"input": leaves, "correct": a, "wrong": b}
            if stop:
                break
    return hits, first


def controls(items, good):
    """good: id -> [(leaves, outcome)] of the correct translation, without the inputs it cannot finish."""
    by_target, out = {i["target"]: i for i in items}, []
    for c in CONTROLS:
        it = by_target[c["target"]]
        hits, first = differs(it, apply(c, it["text"]), good[it["id"]])
        out.append({"name": c["name"], "id": it["id"], "why": c["why"], "inputs": len(good[it["id"]]), "inputs_that_catch_it": hits, "first": first})
    return out


SWAP = {"+": "-", "-": "+", "*": "+", "/": "%", "%": "/", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==",
        "&&": "||", "||": "&&", "true": "false", "false": "true"}


def mutants(item, n=MUTANTS):
    """Seeded one-token edits of the body's own functions (not of the rt_ helpers or the input range checks)."""
    text = item["text"]
    end = text.find("\nfn rt_")
    end = len(text) if end < 0 else end
    spots = []
    for m in re.finditer(r"<=|>=|==|!=|&&|\|\||(?<=\s)[-+*/%<>](?=\s)|\b(?:true|false)\b|(?<![\w.])\d+(?!\w)", text[:end]):
        at = text.rfind("\n", 0, m.start()) + 1
        row = text[at:text.find("\n", m.start())]
        if not (row.startswith("//") or re.match(lw.PARAM_RANGE.replace("(?m)", ""), row)):
            spots.append(m)
    rng = random.Random(f"{SEED}:{item['path']}:mutants")
    for m in rng.sample(spots, min(n, len(spots))):
        new = SWAP.get(m[0]) or str(int(m[0]) + 1 if int(m[0]) < (1 << 64) - 1 else 0)
        yield {"line": text.count("\n", 0, m.start()) + 1, "column": m.start() - text.rfind("\n", 0, m.start()), "from": m[0], "to": new}, text[:m.start()] + new + text[m.end():]


def mutation_run(items, good):
    made = caught = 0
    survivors = []
    for it in items:
        for what, text in mutants(it):
            try:
                hits, _ = differs(it, text, good[it["id"]], True)
            except CompileError:
                continue
            made += 1
            caught += hits > 0
            if not hits:
                survivors.append({"id": it["id"], **what})
    return {"per_body": MUTANTS, "made": made, "caught": caught, "survived": len(survivors), "survivors": survivors}


def survivors(n=1000):
    """Try every edit that survived on n more random inputs per body. -> (tried, [caught now])"""
    data, now = json.loads((HERE / "differential.json").read_text()), []
    listed = {json.dumps(s, sort_keys=True) for s in data["random_edits"]["survivors"]}
    tried = 0
    for it in load():
        edits = [(w, t) for w, t in mutants(it) if json.dumps({"id": it["id"], **w}, sort_keys=True) in listed]
        if not edits:
            continue
        rng, params = random.Random(f"{SEED}:{it['path']}:survivors"), it["interface"]["params"]
        literals = sorted({int(x) for x in re.findall(r"(?<![\w.])\d+(?!\w)", it["text"].split("\nfn rt_")[0])} - {0, 1}) or [2]
        right = Crust(it["text"], it["interface"])
        right.runner = oracle.Runner(4000, 800)          # long runs are left out here
        seen = {tuple(x) for _, x in inputs(it)}
        extra = [[x for p in params for x in oracle.value(rng, p["shape"], rng.choice(["small", "mid", "wild", literals]))] for _ in range(n)]
        good = [(x, r) for x in extra if tuple(x) not in seen and (r := right(x)) != "L"]
        for what, text in edits:
            hits, first = differs(it, text, good, True)
            tried += 1
            if hits:
                now.append({"id": it["id"], **what, **first})
    return tried, now


# ---------------------------------------------------------------- loop depth
LOOP = "fn f(n: u64) -> u64 {\n  g(n, 0)\n}\nfn g(n: u64, i: u64) -> u64 {\n  if i == n { i } else {\n    let j = i + 1;\n    g(n, j)\n  }\n}\n"


def loop_limit(recursion):
    """Most iterations of a one-variable loop that the interpreter finishes at a Python recursion limit."""
    fns = {f.name: f for f in oracle.interp.load_module(LOOP).items}

    def ok(n):
        try:
            return oracle.interp._call_fn(fns, fns["f"], [n]) == n
        except RecursionError:
            return False

    def go():
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(recursion)
        lo, hi = 0, recursion
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if ok(mid) else (lo, mid)
        sys.setrecursionlimit(old)
        return lo
    return oracle.deep(go)


# ---------------------------------------------------------------- record
def totals(records):
    c = [r for r in records if r["rust"] == "compared"]
    return {"bodies": len(records), "bodies_compared": len(c), "bodies_not_callable": len(records) - len(c),
            **{k: sum(r[k] for r in c) for k in ("compared", "values", "traps", "crust_limit", "mismatches")},
            "bodies_with_a_value_and_a_trap": sum(r["values"] > 0 and r["traps"] > 0 for r in c),
            "bodies_with_a_limit": sum(r["crust_limit"] > 0 for r in c),
            "deepest_call_nesting": max(r["deepest_call_nesting"] for r in records)}


def record(records, good, observed, items):
    return {"schema": SCHEMA, "seed": SEED, "producer": {n: lw.sha((HERE / n).read_bytes()) for n in PRODUCER},
            "limits": {"crust_calls_per_evaluation": CALLS, "crust_call_nesting": DEPTH},
            "totals": totals(records), "bodies": records, "observed_on_this_machine": observed,
            "wrong_translations": controls(items, good), "random_edits": mutation_run(items, good)}


def replay(root=HERE, only=None, wrong=True):
    """Run the Crust side again. Raises ValueError on the first difference from the record."""
    data, items = json.loads((root / "differential.json").read_text()), load(root)
    if [r["id"] for r in data["bodies"]] != [i["id"] for i in items]:
        raise ValueError("differential.json does not list the generated bodies")
    good = {}
    for r, it in zip(data["bodies"], items):
        if only and it["id"] not in only:
            continue
        rec, good[it["id"]], _ = crust_side(it)
        if {k: r.get(k) for k in rec} != rec:
            raise ValueError(f"the Crust side does not replay: {it['id']}")
        if r["rust"] == "compared" and (r["rust_transcript_sha256"] != rec["crust_transcript_sha256"] or r["mismatches"] != 0):
            raise ValueError(f"Rust and Crust differ: {it['id']}")
    if data["totals"] != totals(data["bodies"]):
        raise ValueError("the totals do not match the bodies")
    if wrong and data["wrong_translations"] != controls(items, good):
        raise ValueError("the wrong translations do not replay")
    if wrong and data["random_edits"] != mutation_run(items, good):
        raise ValueError("the random edits do not replay")
    return data


def run(source, cargo_home, items):
    """Build and compare; a full record."""
    with tempfile.TemporaryDirectory(prefix="ca01-diff-") as tmp:
        binary, skipped = build(source, cargo_home, Path(tmp).resolve(), items)
        records, good, observed = oracle.deep(compare, items, binary, skipped)
    return oracle.deep(record, records, good, observed, items)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("command", choices=["run", "replay", "survivors"])
    p.add_argument("--source", help="checkout of the pinned commit (run)")
    p.add_argument("--cargo-home", help="cargo home that holds the fetched crates (run)")
    p.add_argument("--out", default=str(HERE / "differential.json"))
    a = p.parse_args(argv)
    if a.command == "survivors":
        tried, now = oracle.deep(survivors)
        print(json.dumps({"edits_tried_again": tried, "caught_now": now}, indent=1))
        return 0
    if a.command == "replay":
        data = oracle.deep(replay)
    else:
        if not (a.source and a.cargo_home):
            p.error("run needs --source and --cargo-home")
        data = run(a.source, a.cargo_home, load())
        Path(a.out).write_text(lw.dump_json(data))
    print(json.dumps({"totals": data["totals"], "observed": data["observed_on_this_machine"],
                      "wrong_translations_caught": f"{sum(c['inputs_that_catch_it'] > 0 for c in data['wrong_translations'])} of {len(data['wrong_translations'])}",
                      "random_edits": {k: v for k, v in data["random_edits"].items() if k != "survivors"}}, indent=1))
    return 1 if data["totals"]["mismatches"] or not all(c["inputs_that_catch_it"] for c in data["wrong_translations"]) else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Automatic lowering of the pinned TheAlgorithms/Rust bodies to Crust.

mir    build the pinned crate offline and save rustc's MIR text
lower  MIR + source + inventory.json -> out/*.crust and lowering.json
check  lower again in memory and compare every byte with the committed files

`mir` runs no build script of any dependency: each one is replaced with
lowering/stub_build.rs before rustc sees it.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2])]

from compiler.errors import CompileError  # noqa: E402
from compiler.interp import load_module  # noqa: E402
from lowering import emit, mir, shapes, typedefs  # noqa: E402
from lowering.mir import Reject  # noqa: E402

TOOLCHAIN = "1.97.1"
SCHEMA = "crust-ca01-lowering/1"
MAX_TEXT = 512 * 1024     # bytes per generated file; one function per result scalar can multiply out
MIR_FLAGS = ["-C", "overflow-checks=on", "-C", "debug-assertions=on", "--cap-lints", "allow",
             "-Zmir-include-spans=yes", "-Ztrim-diagnostic-paths=no"]
PRODUCER = ["lower.py"] + [f"lowering/{n}.py" for n in ("emit", "mir", "ops", "shapes", "softfloat", "std", "typedefs")]


class LowerError(Exception):
    pass


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def dump_json(value):
    return json.dumps(value, indent=1, sort_keys=True, ensure_ascii=True) + "\n"


# ---------------------------------------------------------------- mir
def rustc_vv():
    return subprocess.check_output(["rustc", f"+{TOOLCHAIN}", "-Vv"], text=True)


def build_env(work, cargo_home):
    root = subprocess.check_output(["rustc", f"+{TOOLCHAIN}", "--print", "sysroot"], text=True).strip()
    return root, {"PATH": f"{root}/bin:/usr/bin:/bin", "HOME": str(work), "TMPDIR": str(work),
                  "CARGO_HOME": str(Path(cargo_home).resolve()), "RUSTC": f"{root}/bin/rustc",
                  "CARGO_BUILD_JOBS": "1", "CARGO_NET_OFFLINE": "true",
                  "RUSTC_WRAPPER": str(HERE / "lowering" / "stub_wrapper.sh"),
                  "STUB_BUILD_RS": str(HERE / "lowering" / "stub_build.rs"), "STUB_LOG": str(work / "stubs.log"),
                  "RUSTC_BOOTSTRAP": "the_algorithms_rust"}


def build_mir(source, cargo_home, lock, out):
    with tempfile.TemporaryDirectory(prefix="ca01-mir-") as tmp:
        work = Path(tmp).resolve()
        crate = work / "crate"
        shutil.copytree(Path(source) / "src", crate / "src")
        shutil.copyfile(Path(source) / "Cargo.toml", crate / "Cargo.toml")
        shutil.copyfile(lock, crate / "Cargo.lock")
        root, env = build_env(work, cargo_home)
        subprocess.run([f"{root}/bin/cargo", "rustc", "--lib", "--offline", "--locked", "--quiet", "--target-dir",
                        str(work / "target"), "--", f"--emit=mir={work / 'crate.mir'}", *MIR_FLAGS],
                       cwd=crate, env=env, check=True)
        text = (work / "crate.mir").read_bytes()
        stubs = sorted(set((work / "stubs.log").read_text().split("\n")) - {""})
    Path(out).write_bytes(text)
    meta = {"rustc_vv": rustc_vv(), "flags": MIR_FLAGS, "sha256": sha(text), "stubbed_build_scripts": stubs,
            "cargo_lock_sha256": sha(Path(lock).read_bytes())}
    Path(str(out) + ".json").write_text(dump_json(meta))
    print(f"MIR: {len(text)} bytes, sha256 {meta['sha256']}; {len(stubs)} build scripts replaced by the stub")


# ---------------------------------------------------------------- lower
def verify_inventory(source, inv):
    """The source on disk must be the text the inventory describes."""
    texts = {}
    for body in inv["bodies"]:
        f = body["file"]
        if f not in texts:
            raw = (Path(source) / f).read_bytes()
            if f in inv.get("source_files", {}) and sha(raw) != inv["source_files"][f]:
                raise LowerError(f"source differs from the inventory: {f}")
            texts[f] = raw.removeprefix(b"\xef\xbb\xbf").replace(b"\r\n", b"\n")
        if "byte_start" in body and sha(texts[f][body["byte_start"]:body["byte_end"]]) != body["sha256"]:
            raise LowerError(f"body hash mismatch: {body['id']}")


def match(bodies, prog):
    """Join inventory ids and MIR bodies by file, line range and name; ambiguity is a refusal."""
    by_file = {}
    for b in bodies:
        by_file.setdefault(b["file"], []).append(b)
    hits = {b["id"]: [] for b in bodies}
    for b in bodies:                       # free functions: rustc prints the same path in both places
        if b["path"] in prog.fns and prog.fns[b["path"]].file == b["file"]:
            hits[b["id"]].append(b["path"])
    direct = {ps[0] for ps in hits.values() if ps}
    for path, m in sorted(prog.fns.items()):
        if path in direct:
            continue
        if "{closure" in path or m.file is None:
            continue
        inside = [b for b in by_file.get(m.file, ()) if b["line_start"] <= m.line_lo and m.line_hi <= b["line_end"]
                  and b["name"] == path.rsplit("::", 1)[-1] and not hits[b["id"]][:1] == [b["path"]]]
        if inside:
            size = min(b["line_end"] - b["line_start"] for b in inside)
            for b in inside:
                if b["line_end"] - b["line_start"] == size:
                    hits[b["id"]].append(path)
    owners = Counter(p for ps in hits.values() for p in ps)
    return {i: ps[0] if len(ps) == 1 and owners[ps[0]] == 1 and ps[0] not in prog.ambiguous else None
            for i, ps in hits.items()}


def lower_all(prog):
    """Lower every function of the dump once; returns (lowered, refused)."""
    done, refused = {}, {}
    for path, body in prog.fns.items():
        if path in prog.ambiguous:
            continue
        try:
            low = emit.Lowerer(prog, body).lower()
            low.text = emit.render(low)
            done[path] = low
        except Reject as exc:
            refused[path] = exc
    return done, refused


def closure_of(path, done, order):
    """Functions reachable by calls, callers first; raises on a refused callee."""
    if path in order:
        return order
    order.append(path)
    for callee in done[path].calls:
        if callee not in done:
            raise Reject("dependency_blocked", callee)
        closure_of(callee, done, order)
    return order


PARAM_RANGE = r"(?m)^  assert\((?:\w+ <= \d+|\(\w+ < 55296\) \|\| .*|\(\(\w+ % 9223372036854775808\) <= .*)\);$"
TRANSFORMS = [
    ("checked_narrow_arithmetic", r"\brt_chk_"), ("signed_twos_complement", r"\brt_(c|w|o)?(add|sub|mul|lt|mag|neg|div|rem|shr)_i"),
    ("wrapping_arithmetic", r"\brt_w(add|sub|mul)"), ("bitwise_helpers", r"\brt_(and\d|popcnt|bitlen|tz|rotl)"),
    ("shift_as_power_of_two", r"\brt_(pow2|shl|shr)"), ("u128_two_limbs", r"\brt_\w*128|\brt_\w+h\b"),
    ("soft_float_f64", r"\brt_f(add|sub|mul|div|neg|sqrt|eq|lt|nan|from|mag|trunc|floor|ceil|round)\b"),
    ("integer_pow", r"\brt_pow[hl]?_"), ("range_fold", r"\brt_fold"), ("panic_to_trap", r'trap\("(panic|unreachable)"\)|\bassert\('),
    ("dynamic_index", r"index out of bounds"),
]


def transforms(low, text):
    """Rules used by the body and its callees; `text` leaves out the runtime helpers."""
    ranged = re.search(PARAM_RANGE, text)
    t = {n for n, rx in TRANSFORMS if re.search(rx, re.sub(PARAM_RANGE, "", text))}
    t |= {"param_range_check"} if ranged else set()
    body = low.body.text
    t |= {"mutation_to_fresh_bindings"} if re.search(r"^\s*let mut _\d+: .*\n(?:.*\n)*?.*debug", body, re.M) else set()
    t |= {"loop_to_recursion"} if low.used["loops"] else set()
    t |= {"join_to_function"} if low.used["joins"] else set()
    t |= {"local_calls"} if low.calls else set()
    t |= {"range_iterator"} if re.search(r"std::ops::Range(Inclusive)?<", body) else set()
    t |= {"result_split_into_scalars"} if len(low.results) > 1 else set()
    t |= {"mut_param_as_result"} if low.muts else set()
    t |= {"aggregates_flattened"} if any(k in body for k in ("std::option::Option<", "std::result::Result<")) \
        or any(emit.shape(x).kind in ("tuple", "array", "struct") and emit.shape(x).sub for _, x in low.body.args
               if emit.shape(x).kind != "mutref") else set()
    return sorted(t)


def interface(low):
    name = emit.mangle(low.body.path)
    params, k = [], 0
    names = [p for p, _ in low.fns[0][1]]
    for a, t in low.body.args:
        mut = "%" + a in low.muts
        ty = shapes.shape(t[5:] if mut else t)
        n = shapes.leaves(ty)
        params.append({"name": low.body.names.get(a, a), "rust_type": t, "shape": shapes.describe(ty),
                       "mutable_reference": mut, "crust": names[k:k + n]})
        k += n
    n = len(low.results)
    fns = [name] if n <= 1 else [f"{name}__r{i}" for i in range(n)]
    unit = n == 0
    ret = None if low.ret_ty.kind == "never" else shapes.describe(low.ret_ty)
    return {"params": params, "return": {"rust_type": low.body.ret, "shape": ret,
                                         "leaves": n - sum(shapes.leaves(low.lty(l)) for l in low.muts)},
            "mut_results": [l[1:] and low.body.names.get(l[1:], l[1:]) for l in low.muts],
            "results": [{"fn": f, "type": t} for f, t in zip(fns, low.results or ["bool"])],
            "unit_result": unit}


def lower(source, inv, mir_text, mir_meta):
    """-> (lowering dict, {file name: text})"""
    verify_inventory(source, inv)
    if mir_meta["rustc_vv"] != inv["toolchain"]["rustc_vv"]:
        raise LowerError("the MIR and the inventory come from different compilers")
    if sha(mir_text) != mir_meta["sha256"]:
        raise LowerError("MIR text does not match its metadata")
    typedefs.install(source)
    prog = emit.Program(mir.parse(mir_text), mir.statics(mir_text))
    where = match(inv["bodies"], prog)
    prog.aliases = {b["path"]: where[b["id"]] for b in inv["bodies"] if where[b["id"]]}
    done, refused = lower_all(prog)
    names = Counter(emit.mangle(p) for p in done)
    clash = [n for n, k in names.items() if k > 1]
    if clash:
        raise LowerError(f"two paths share a Crust name: {clash[:3]}")
    ids = {p: i for i, p in where.items() if p}
    entries, files = [], {}
    for b in sorted(inv["bodies"], key=lambda x: x["id"]):
        path = where[b["id"]]
        e = {"id": b["id"], "status": "blocked"}
        entries.append(e)
        try:
            if path is None:
                raise Reject("macro_expansion" if b.get("expansion") else "no_unique_mir_body")
            if b.get("unsafe"):
                raise Reject("unsafe")
            if path in refused:
                raise refused[path]
            order = closure_of(path, done, [])
        except Reject as exc:
            code, detail = exc.code, exc.detail
            if b.get("generic") and code != "dependency_blocked":
                code, detail = "generic", f"{exc.code}: {exc.detail}" if exc.detail else exc.code
            if code == "dependency_blocked":
                detail = ids.get(detail, detail)
            e.update(reason=code, detail=detail)
            continue
        low = done[path]
        fns = "\n".join(done[p].text for p in order)
        helpers = emit.helpers_for(fns)
        text = (f"// Generated by research/crust-anything/ca-01/lower.py. Do not edit.\n// Source: {inv['source']['repo']} "
                f"{inv['source']['commit']} (MIT)\n// Body: {b['id']}\n// Rust signature: "
                f"({', '.join(t for _, t in low.body.args)}) -> {low.body.ret}\n\n{fns}" + (f"\n{helpers}" if helpers else ""))
        if len(text) > MAX_TEXT:
            e.update(reason="output_too_large", detail=f"{len(text)} bytes, {len(low.results)} result scalars")
            continue
        name = emit.mangle(path) + ".crust"
        try:
            load_module(text)
        except (CompileError, RecursionError) as exc:
            e.update(reason="crust_type_check_failed", detail=str(exc)[:200])
            continue
        files[name] = text
        e.update(status="generated", type_checked=True, target=f"out/{name}", target_sha256=sha(text),
                 crust_functions=text.count("\nfn ") + text.startswith("fn "), transforms=transforms(low, fns),
                 deps=sorted(ids[p] for p in order[1:] if p in ids), interface=interface(low),
                 inventory_generic=bool(b.get("generic")))
    gen = [e for e in entries if e["status"] == "generated"]
    result = {
        "schema": SCHEMA,
        "source": {"repo": inv["source"]["repo"], "commit": inv["source"]["commit"], "license": "MIT"},
        "mir": mir_meta,
        "producer": {n: sha((HERE / n).read_bytes()) for n in PRODUCER},
        "encoding": {"unsigned": "value", "signed": "two's complement pattern of the Rust width", "usize_bits": 64,
                     "128_bit": "two u64 scalars, high limb first", "char": "code point", "bool": "bool", "f64": "IEEE-754 bit pattern; every NaN is 0x7ff8000000000000, other NaN patterns are refused as input",
                     "option_and_two_variant_enum": "bool tag (true = second variant), then every payload; inactive payload is zero",
                     "other_enum": "u64 variant index", "tuple_array_struct": "fields in order",
                     "mutable_reference": "value in, final value appended to the results"},
        "counts": {"active_bodies": len(entries), "generated": len(gen), "type_checked": sum(e["type_checked"] for e in gen),
                   "blocked": len(entries) - len(gen),
                   "blocked_by_reason": dict(sorted(Counter(e["reason"] for e in entries if e["status"] == "blocked").items())),
                   "generated_by_transform": dict(sorted(Counter(t for e in gen for t in e["transforms"]).items()))},
        "entries": entries,
    }
    return result, files


def load_inputs(a):
    inv = json.loads(Path(a.inventory).read_text())
    return lower(a.source, inv, Path(a.mir).read_text(), json.loads(Path(a.mir + ".json").read_text()))


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("command", choices=["mir", "lower", "check"])
    p.add_argument("--source", required=True, help="checkout of the pinned commit")
    p.add_argument("--mir", required=True, help="MIR text file (written by `mir`)")
    p.add_argument("--cargo-home", help="cargo home that holds the fetched crates (mir only)")
    p.add_argument("--lock", default=str(HERE / "inventory" / "Cargo.lock"))
    p.add_argument("--inventory", default=str(HERE / "inventory.json"))
    p.add_argument("--out", default=str(HERE), help="directory for out/ and lowering.json")
    a = p.parse_args(argv)
    sys.setrecursionlimit(20000)
    try:
        if a.command == "mir":
            if not a.cargo_home:
                raise LowerError("--cargo-home is required")
            build_mir(a.source, a.cargo_home, a.lock, a.mir)
            return 0
        result, files = load_inputs(a)
        out, target = Path(a.out) / "out", Path(a.out) / "lowering.json"
        if a.command == "check":
            old = {f.name: f.read_text() for f in out.glob("*.crust")}
            if old != files or target.read_text() != dump_json(result):
                raise LowerError("the committed lowering does not replay")
            print(f"replayed {len(files)} files byte for byte")
        else:
            out.mkdir(parents=True, exist_ok=True)
            for f in out.glob("*.crust"):
                f.unlink()
            for n, t in sorted(files.items()):
                (out / n).write_text(t)
            target.write_text(dump_json(result))
        print(json.dumps({k: v for k, v in result["counts"].items()}, indent=1))
    except (LowerError, subprocess.CalledProcessError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

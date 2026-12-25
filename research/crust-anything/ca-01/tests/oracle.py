"""Runs generated Crust next to the original Rust and compares outcomes.

The Rust side is a copy of the crate with one dispatcher function appended to
each module, so private functions are called in place and their bodies are not
touched. Values cross as the scalar encoding documented in lowering.json.
"""
import random
import re
import subprocess
import sys
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[3])]
from compiler import ast_nodes as A  # noqa: E402
from compiler import interp  # noqa: E402
from lowering import softfloat as sf  # noqa: E402
from lowering.ops import BITS, SIGNED  # noqa: E402

CODEC = r'''
pub mod ca01_codec {
    pub type It<'a> = std::str::SplitWhitespace<'a>;
    pub trait Leaf: Sized { fn dec(i: &mut It) -> Self; fn enc(&self, o: &mut String); fn zero(o: &mut String); }
    macro_rules! ints { ($($t:ty => $u:ty),*) => { $(impl Leaf for $t {
        fn dec(i: &mut It) -> Self { i.next().unwrap().parse::<u64>().unwrap() as $u as $t }
        fn enc(&self, o: &mut String) { o.push_str(&format!(" {}", *self as $u as u64)); }
        fn zero(o: &mut String) { o.push_str(" 0"); } })* } }
    ints!(u8 => u8, u16 => u16, u32 => u32, u64 => u64, usize => usize, i8 => u8, i16 => u16, i32 => u32, i64 => u64, isize => usize);
    macro_rules! wide { ($($t:ty),*) => { $(impl Leaf for $t {
        fn dec(i: &mut It) -> Self { let h = u64::dec(i) as u128; ((h << 64) | u64::dec(i) as u128) as $t }
        fn enc(&self, o: &mut String) { ((*self as u128 >> 64) as u64).enc(o); (*self as u128 as u64).enc(o); }
        fn zero(o: &mut String) { o.push_str(" 0 0"); } })* } }
    wide!(u128, i128);
    impl Leaf for bool { fn dec(i: &mut It) -> Self { u64::dec(i) == 1 } fn enc(&self, o: &mut String) { (*self as u64).enc(o) } fn zero(o: &mut String) { o.push_str(" 0") } }
    impl Leaf for char { fn dec(i: &mut It) -> Self { char::from_u32(u32::dec(i)).unwrap() } fn enc(&self, o: &mut String) { (*self as u32).enc(o) } fn zero(o: &mut String) { o.push_str(" 0") } }
    impl Leaf for f64 { fn dec(i: &mut It) -> Self { f64::from_bits(u64::dec(i)) }
        fn enc(&self, o: &mut String) { if self.is_nan() { 0x7ff8000000000000u64.enc(o) } else { self.to_bits().enc(o) } } fn zero(o: &mut String) { o.push_str(" 0") } }
    impl Leaf for &'static str { fn dec(_: &mut It) -> Self { unreachable!() }
        fn enc(&self, o: &mut String) { o.push_str(" s"); for b in self.bytes() { o.push_str(&format!("{b:02x}")); } } fn zero(o: &mut String) { o.push_str(" s") } }
    impl Leaf for () { fn dec(_: &mut It) -> Self {} fn enc(&self, _: &mut String) {} fn zero(_: &mut String) {} }
    macro_rules! tup { ($($n:ident $i:tt),*) => { impl<$($n: Leaf),*> Leaf for ($($n,)*) {
        fn dec(i: &mut It) -> Self { ($($n::dec(i),)*) } fn enc(&self, o: &mut String) { $(self.$i.enc(o);)* } fn zero(o: &mut String) { $($n::zero(o);)* } } } }
    tup!(A 0); tup!(A 0, B 1); tup!(A 0, B 1, C 2); tup!(A 0, B 1, C 2, D 3); tup!(A 0, B 1, C 2, D 3, E 4); tup!(A 0, B 1, C 2, D 3, E 4, F 5); tup!(A 0, B 1, C 2, D 3, E 4, F 5, G 6); tup!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);
    impl<T: Leaf, const N: usize> Leaf for [T; N] { fn dec(i: &mut It) -> Self { std::array::from_fn(|_| T::dec(i)) }
        fn enc(&self, o: &mut String) { for x in self { x.enc(o) } } fn zero(o: &mut String) { for _ in 0..N { T::zero(o) } } }
    impl<T: Leaf> Leaf for Option<T> { fn dec(i: &mut It) -> Self { let t = bool::dec(i); let v = T::dec(i); if t { Some(v) } else { None } }
        fn enc(&self, o: &mut String) { self.is_some().enc(o); match self { Some(v) => v.enc(o), None => T::zero(o) } } fn zero(o: &mut String) { o.push_str(" 0"); T::zero(o) } }
    impl<T: Leaf, E: Leaf> Leaf for Result<T, E> { fn dec(i: &mut It) -> Self { let e = bool::dec(i); let (v, x) = (T::dec(i), E::dec(i)); if e { Err(x) } else { Ok(v) } }
        fn enc(&self, o: &mut String) { self.is_err().enc(o); match self { Ok(v) => { v.enc(o); E::zero(o) } Err(e) => { T::zero(o); e.enc(o) } } }
        fn zero(o: &mut String) { o.push_str(" 0"); T::zero(o); E::zero(o) } }
    impl Leaf for std::cmp::Ordering { fn dec(i: &mut It) -> Self { [Self::Less, Self::Equal, Self::Greater][u64::dec(i) as usize] }
        fn enc(&self, o: &mut String) { ((*self as i8 + 1) as u64).enc(o) } fn zero(o: &mut String) { o.push_str(" 0") } }
    impl<T: Leaf> Leaf for std::num::Wrapping<T> { fn dec(i: &mut It) -> Self { std::num::Wrapping(T::dec(i)) } fn enc(&self, o: &mut String) { self.0.enc(o) } fn zero(o: &mut String) { T::zero(o) } }
}
'''

MAIN = r'''
// CA01_LIMIT_MS: time limit for one input. When it passes, the process exits; the
// caller records a limit for that input. A stack overflow ends the process the same way.
static START: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn main() {
    use std::sync::atomic::Ordering::SeqCst;
    std::panic::set_hook(Box::new(|_| {}));
    let zero = std::time::Instant::now();
    if let Ok(limit) = std::env::var("CA01_LIMIT_MS") {
        let limit: u64 = limit.parse().unwrap();
        std::thread::spawn(move || loop {
            std::thread::sleep(std::time::Duration::from_millis(5));
            let s = START.load(SeqCst);
            if s > 0 && zero.elapsed().as_millis() as u64 + 1 > s + limit { std::process::exit(3) }
        });
    }
    let t = std::thread::Builder::new().stack_size(64 << 20).spawn(move || {
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let mut it = line.split_whitespace();
            let k: usize = it.next().unwrap().parse().unwrap();
            START.store(zero.elapsed().as_millis() as u64 + 1, SeqCst);
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut o = String::new(); KRATE::ca01_run(k, &mut it, &mut o); o }));
            START.store(0, SeqCst);
            match r { Ok(o) => println!("V{o}"), Err(_) => println!("P") }
        }
    }).unwrap();
    t.join().unwrap();
}
'''


def crate_types(shape, out):
    """Crate structs and enums used in an interface shape."""
    if isinstance(shape, dict):
        n = shape.get("name", "")
        if n and re.fullmatch(r"\w+(::\w+)+", n) and not n.startswith("std::"):
            out[n] = shape
        for v in shape.values():
            crate_types(v, out)
    elif isinstance(shape, list):
        for v in shape:
            crate_types(v, out)


def type_impl(name, shape):
    """Leaf codec for a crate type; placed in its own module so private fields are visible."""
    short = name.rsplit("::", 1)[-1]
    if "enum" in shape:
        tag, enc, read, arms = [], [], [], []
        for i, v in enumerate(shape["enum"]):
            names = v.get("names", [])
            tag.append(f"Self::{v['variant']} {{ .. }} => {i}u64,")
            enc += [f"match self {{ Self::{v['variant']} {{ {n}: f, .. }} => f.enc(o), _ => o.push_str(\" 0\") }}" for n in names]
            read += [f"let p{i}_{n} = crate::ca01_codec::Leaf::dec(i);" for n in names]
            arms.append(f"{i} => Self::{v['variant']} {{ {', '.join(f'{n}: p{i}_{n}' for n in names)} }},")
        dec = f"let tag = u64::dec(i); {' '.join(read)} match tag {{ {' '.join(arms)} _ => unreachable!() }}"
        enc = [f"(match self {{ {' '.join(tag)} }}).enc(o);"] + enc
    else:
        fs = shape.get("fields", [])
        dec = f"{short} {{ {', '.join(f'{f}: crate::ca01_codec::Leaf::dec(i)' for f in fs)} }}"
        enc = [f"self.{f}.enc(o);" for f in fs]
    zeros = " 0" * leaf_count(shape)
    return (f"#[allow(warnings)] impl crate::ca01_codec::Leaf for {short} {{\n fn dec(i: &mut crate::ca01_codec::It) -> Self {{ {dec} }}\n"
            f" fn enc(&self, o: &mut String) {{ {' '.join(enc)} }}\n fn zero(o: &mut String) {{ o.push_str(\"{zeros}\") }}\n}}\n")


def leaf_count(s):
    if "scalar" in s:
        return 2 if BITS.get(s["scalar"]) == 128 else 1
    if "array" in s:
        return s["len"] * leaf_count(s["array"])
    if "enum" in s:
        return 1 + sum(leaf_count(f) for v in s["enum"] for f in v["fields"])
    return sum(leaf_count(x) for x in s.get("tuple", s.get("struct")))


def rust_type(t, roots):
    return re.sub(rf"(?<![\w:])({roots})::", r"crate::\1::", t)


def instrument(crate, items):
    """Append dispatchers. items: [{path, file, interface}] -> list of skipped indexes."""
    roots = "|".join(sorted({p.stem for p in (crate / "src").iterdir() if p.stem not in ("lib", "main")}))
    types, by_file, skipped = {}, {}, []
    for k, it in enumerate(items):
        ps = it["interface"]["params"]
        if any(p["rust_type"].lstrip("&").startswith("str") for p in ps) or it.get("nested"):
            skipped.append(k)
            continue
        crate_types([p["shape"] for p in ps] + [it["interface"]["return"]["shape"]], types)
        args, code = [], []
        for i, p in enumerate(ps):
            t, pre = p["rust_type"], ""
            m = re.match(r"(&mut |&+)", t)
            if m:
                pre, t = m[1], t[m.end():]
            code.append(f"let mut a{i}: {rust_type(t, roots)} = Leaf::dec(it);")
            args.append(pre + f"a{i}")
        code.append(f"let r = {rust_type(it['path'], roots)}({', '.join(args)});")
        if it["interface"]["return"]["rust_type"] != "!":
            code.append("r.enc(o);")
        code += [f"a{i}.enc(o);" for i, p in enumerate(ps) if p["mutable_reference"]]
        by_file.setdefault(it["file"], []).append(f"{k} => {{ {' '.join(code)} }}")
    impls = {}
    for n, s in sorted(types.items()):
        f = "src/" + n.rsplit("::", 1)[0].replace("::", "/") + ".rs"
        impls.setdefault(f, []).append(type_impl(n, s))
    calls = []
    for f in sorted(set(by_file) | set(impls)):
        text = (crate / f).read_text()
        text += "\n#[allow(unused_imports)] use crate::ca01_codec::Leaf as _;\n" + "".join(impls.get(f, []))
        if f in by_file:
            text += ("#[allow(warnings)] pub fn ca01_run(k: usize, it: &mut crate::ca01_codec::It, o: &mut String) -> bool {\n"
                     "use crate::ca01_codec::Leaf; match k {\n" + "\n".join(by_file[f]) + "\n_ => return false }\ntrue }\n")
            calls.append("crate::" + f[4:-3].replace("/", "::") + "::ca01_run")
        (crate / f).write_text(text)
    for p in (crate / "src").rglob("*.rs"):
        text = p.read_text()
        new = re.sub(r"(?m)^(\s*)mod (\w+);", r"\1pub mod \2;", text)
        if new != text:
            p.write_text(new)
    lib = crate / "src" / "lib.rs"
    lib.write_text(lib.read_text() + CODEC + "#[allow(warnings)] pub fn ca01_run(k: usize, it: &mut ca01_codec::It, o: &mut String) { "
                   + " || ".join(f"{c}(k, it, o)" for c in calls) + "; }\n")
    return skipped


# ---------------------------------------------------------------- Crust side
class Budget(Exception):
    pass


class Runner:
    """Interpreter with a call budget; reports the deepest Crust call nesting."""

    def __init__(self, budget=20000, depth=4000):
        self.budget, self.limit = budget, depth
        self._orig = interp._call_fn

    def run(self, module, fns, name, args):
        self.calls = self.depth = self.max_depth = 0

        def counted(f, fn, a):
            self.calls += 1
            self.depth += 1
            self.max_depth = max(self.max_depth, self.depth)
            if self.calls > self.budget or self.depth > self.limit:
                raise Budget()
            try:
                return self._orig(f, fn, a)
            finally:
                self.depth -= 1
        interp._call_fn = counted
        try:
            return interp._call_fn(fns, fns[name], list(args))
        finally:
            interp._call_fn = self._orig


def outcome(runner, module, fns, results, args):
    """'P' for a trap, 'V ...' for values, None when out of budget."""
    out, traps = [], 0
    for r in results:
        try:
            v = runner.run(module, fns, r["fn"], args)
        except interp.CrustTrap:
            traps += 1
            continue
        except Budget:
            return None
        out.append("s" + v.encode().hex() if isinstance(v, str) else str(int(v)))
    if traps:
        # every result function must trap, not just one
        return "P" if traps == len(results) else "MIXED"
    return "V" + "".join(" " + x for x in out)


# ---------------------------------------------------------------- inputs
F64 = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, -2.5, 3.0, 0.1, 100.0, 1e-3, 1e300, -1e300, 1e-300, 5e-324, 2.2250738585072014e-308,
       1.7976931348623157e308, float("inf"), -float("inf"), float("nan"), 4503599627370495.5, 9007199254740993.0, 9.3e18, 1.9e19, 0.49999999999999994]


def scalar(rng, t, mode):
    if t == "bool":
        return [rng.randrange(2)]
    if t == "f64":
        if mode == "wild":
            return [rng.choice([sf.bits(rng.choice(F64)), sf.bits(sf.value(rng.getrandbits(64)))])]
        return [sf.bits(rng.choice([rng.uniform(-50, 50), float(rng.randint(-20, 20)), rng.choice(F64[:14])]))]
    if isinstance(mode, list) and t != "f64":
        v = rng.choice(mode) + rng.randint(-1, 1)
        if t == "char":
            return [v if v < 0xD800 else 97]
        v &= (1 << BITS[t]) - 1
        return [v >> 64, v & ((1 << 64) - 1)] if BITS[t] == 128 else [v]
    if t == "char":
        return [ord(rng.choice("azAZ09 mQ~\n")) if mode != "wild" else rng.choice([0, 127, 128, 0xD7FF, 0xE000, 0x10FFFF, rng.randrange(0xD800)])]
    b = BITS[t]
    if mode == "small":
        v = rng.randint(-12 if t in SIGNED else 0, 12)
    elif mode == "mid":
        v = rng.randint(-3000 if t in SIGNED else 0, 3000) if b > 8 else rng.getrandbits(b)
    else:
        k = rng.randrange(b + 1)
        v = rng.choice([rng.getrandbits(b), (1 << k) + rng.randint(-2, 2), (1 << b) - 1 - rng.randrange(3), (1 << (b - 1)) + rng.randint(-2, 2),
                        rng.getrandbits(max(k, 1))])
    v &= (1 << b) - 1
    return [v >> 64, v & ((1 << 64) - 1)] if b == 128 else [v]


def value(rng, shape, mode):
    """Leaves of a random canonical value."""
    if "scalar" in shape:
        return scalar(rng, shape["scalar"], mode)
    if "array" in shape:
        return [x for _ in range(shape["len"]) for x in value(rng, shape["array"], mode)]
    if "enum" in shape:
        k = rng.randrange(len(shape["enum"]))
        out = [k]
        for i, v in enumerate(shape["enum"]):
            for f in v["fields"]:
                x = value(rng, f, mode)
                out += x if i == k else [0] * len(x)
        return out
    return [x for s in shape.get("tuple", shape.get("struct")) for x in value(rng, s, mode)]


def crust_args(leaves, types):
    return [bool(x) if t == "bool" else x for x, t in zip(leaves, types)]


def cases(rng, interface, n, text=""):
    """Random argument lists; every fifth one uses constants of the generated text, off by at most one."""
    literals = sorted({int(x) for x in re.findall(r"(?<![\w.])\d+(?!\w)", text)} - {0, 1}) or [2]
    if not interface["params"]:
        return [[]]
    out = []
    for i in range(n):
        mode = ("small", "small", "mid", "wild", literals)[i % 5]
        modes = [mode if mode is literals or rng.random() < 0.7 else rng.choice(["small", "mid", "wild"]) for _ in interface["params"]]
        out.append([x for p, m in zip(interface["params"], modes) for x in value(rng, p["shape"], m)])
    return out


def compare(binary, items, skipped, n=60, seed=1, runner=None, good=None):
    """With good (correct items), inputs those cannot finish are left out: Rust could run for hours.

    -> {index: {"runs", "values", "traps", "budget", "max_depth", "mismatch": [...]}}"""
    runner = runner or Runner()
    report, lines, want = {}, [], []
    for k, it in enumerate(items):
        if k in skipped:
            continue
        module = interp.load_module(it["text"])
        fns = {f.name: f for f in module.items if isinstance(f, A.FnDecl)}
        ref = None
        if good:
            ref_module = interp.load_module(good[k]["text"])
            ref = {f.name: f for f in ref_module.items if isinstance(f, A.FnDecl)}
        types = [t for _, t in fns[it["interface"]["results"][0]["fn"]].params]
        rep = report[k] = {"runs": 0, "values": 0, "traps": 0, "budget": 0, "max_depth": 0, "mismatch": []}
        for leaves in cases(random.Random(f"{seed}:{it['path']}"), it["interface"], n, it["text"].split("\nfn rt_")[0]):
            args = crust_args(leaves, types)
            if ref and outcome(runner, ref_module, ref, it["interface"]["results"], args) is None:
                rep["budget"] += 1
                continue
            r = outcome(runner, module, fns, it["interface"]["results"], args)
            if ref and r is None:
                r = "BUDGET"                       # the correct version finishes here
            rep["max_depth"] = max(rep["max_depth"], runner.max_depth)
            if r is None:
                rep["budget"] += 1
                continue
            if it["interface"]["unit_result"] and r == "V 1":
                r = "V"
            lines.append(" ".join(map(str, [k, *leaves])))
            want.append((k, leaves, r))
    p = subprocess.run([str(binary)], input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=300)
    got = p.stdout.splitlines()
    if len(got) != len(want):
        raise RuntimeError(f"oracle stopped at line {len(got)}: {lines[len(got)] if len(got) < len(lines) else ''} {p.stderr[-300:]}")
    for (k, leaves, c), r in zip(want, got):
        rep = report[k]
        rep["runs"] += 1
        rep["traps" if r == "P" else "values"] += 1
        if c != r:
            rep["mismatch"].append({"args": leaves, "crust": c, "rust": r})
    return report


def deep(fn, *a):
    """Run with a large stack: the interpreter recurses once per Crust call."""
    box = {}
    def go():
        try:
            box["r"] = fn(*a)
        except BaseException as exc:  # handed to the caller below
            box["e"] = exc
    sys.setrecursionlimit(200000)
    threading.stack_size(512 << 20)
    t = threading.Thread(target=go)
    t.start()
    t.join()
    threading.stack_size(0)
    if "e" in box:
        raise box["e"]
    return box["r"]

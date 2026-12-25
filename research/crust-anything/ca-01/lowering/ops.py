"""Scalar semantics: Rust integers encoded in Crust u64 / bool values.

Encoding (exact, no information lost):
  * u8..u64, usize (64-bit target), char: the value itself.
  * i8..i64, isize: the N-bit two's complement pattern as an unsigned number.
  * u128, i128: two u64 limbs (hi, lo) of the 128-bit pattern.
  * bool -> bool, &'static str -> str.

Each operation exists twice: `py_*` folds constants with Python integers, and
HELPERS holds the Crust source used at run time. tests/ compares the two with
each other and with rustc.
"""
from dataclasses import dataclass

from . import softfloat as sf
from .mir import Reject

BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64, "u128": 128,
        "i8": 8, "i16": 16, "i32": 32, "i64": 64, "isize": 64, "i128": 128,
        "char": 32}
SIGNED = {"i8", "i16", "i32", "i64", "isize", "i128"}
SCALARS = set(BITS) | {"bool", "&str", "str", "f64"}
M64 = (1 << 64) - 1


def is_int(t):
    return t in BITS and t != "char"


def fval(s):
    return sf.value(int(s.x))


def width(t):
    return 2 if BITS.get(t) == 128 else 1


@dataclass(frozen=True)
class S:
    """A scalar: Rust type plus its Crust expression(s)."""
    ty: str
    parts: tuple
    cond: str = None      # set when the value is exactly `if cond { 1 } else { 0 }`

    @property
    def const(self):
        return all(p.isdigit() or p in ("true", "false") or p.startswith('"') for p in self.parts)

    @property
    def x(self):
        assert len(self.parts) == 1
        return self.parts[0]

    @property
    def pat(self):
        """Constant bit pattern."""
        if self.ty == "bool":
            return int(self.parts[0] == "true")
        v = 0
        for p in self.parts:
            v = (v << 64) | int(p)
        return v

    @property
    def val(self):
        v = self.pat
        if self.ty in SIGNED and v >> (BITS[self.ty] - 1):
            v -= 1 << BITS[self.ty]
        return v


def mk(ty, v):
    if ty == "bool":
        return S("bool", ("true" if v else "false",))
    v &= (1 << BITS[ty]) - 1
    if BITS[ty] == 128:
        return S(ty, (str(v >> 64), str(v & M64)))
    return S(ty, (str(v),))


def crust_str(v):
    if not all(32 <= ord(c) < 127 or c in "\n\t" for c in v):
        raise Reject("non_ascii_string", ascii(v)[:40])
    return S("&str", ('"' + v.replace("\\", "\\\\").replace('"', '\\"')
                      .replace("\n", "\\n").replace("\t", "\\t") + '"',))


# ---------------------------------------------------------------- Python side
def in_range(ty, v):
    b = BITS[ty]
    return -(1 << (b - 1)) <= v < (1 << (b - 1)) if ty in SIGNED else 0 <= v < (1 << b)


def tdiv(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def py_arith(op, a, b):
    return {"add": a + b, "sub": a - b, "mul": a * b}[op]


# ---------------------------------------------------------------- Crust side
def _n(t):
    """Helper suffix: representation, not the Rust name (usize == u64)."""
    return {"usize": "u64", "isize": "i64", "char": "u32"}.get(t, t)


def helper_source(name):
    """Crust source of one runtime helper; its callees are found by scanning."""
    kind, _, t = name[3:].rpartition("_")
    fixed = FIXED.get(name) or sf.HELPERS.get(name)
    if fixed:
        return fixed
    b = BITS[t]
    M, H, W = (1 << b) - 1, 1 << (b - 1), 1 << b
    f = lambda sig, body, ret="u64": f"fn {name}({sig}) -> {ret} {{\n{body}\n}}\n"
    ab = "a: u64, b: u64"
    if t in SIGNED and not kind.startswith(("pow", "fold")):
        if kind == "lt":
            return f(ab, f"  if (a >= {H}) == (b >= {H}) {{ a < b }} else {{ a >= {H} }}", "bool")
        if kind == "mag":
            return f("a: u64", f"  if a < {H} {{ a }} else {{ ({M} - a) + 1 }}")
        if kind == "neg":
            return f("a: u64", f"  if a == 0 {{ 0 }} else {{ ({M} - a) + 1 }}")
        if kind == "oadd":
            return f(ab, f"  let s = rt_wadd_u{b}(a, b);\n  ((a >= {H}) == (b >= {H})) && ((s >= {H}) != (a >= {H}))", "bool")
        if kind == "osub":
            return f(ab, f"  let s = rt_wsub_u{b}(a, b);\n  ((a >= {H}) != (b >= {H})) && ((s >= {H}) != (a >= {H}))", "bool")
        if kind == "omul":
            return f(ab, f"  let x = rt_mag_{t}(a);\n  let y = rt_mag_{t}(b);\n"
                         f"  if (x == 0) || (y == 0) {{ false }} else {{\n"
                         f"    if x > ({H} / y) {{ true }} else {{ ((a >= {H}) == (b >= {H})) && ((x * y) == {H}) }}\n  }}", "bool")
        if kind in ("cadd", "csub", "cmul"):
            o = kind[1:]
            return f(ab, f"  assert(!rt_o{o}_{t}(a, b));\n  rt_w{o}_u{b}(a, b)")
        if kind == "div":
            return f(ab, f"  let q = rt_mag_{t}(a) / rt_mag_{t}(b);\n"
                         f"  if (a >= {H}) == (b >= {H}) {{ q }} else {{ rt_neg_{t}(q) }}")
        if kind == "rem":
            return f(ab, f"  let r = rt_mag_{t}(a) % rt_mag_{t}(b);\n"
                         f"  if a >= {H} {{ rt_neg_{t}(r) }} else {{ r }}")
        if kind == "shr":
            return f("a: u64, k: u64", f"  if a < {H} {{ a / rt_pow2(k) }} else {{ {M} - (({M} - a) / rt_pow2(k)) }}")
    elif not kind.startswith(("pow", "fold")):
        if kind == "chk":
            return f("a: u64", f"  if a <= {M} {{ a }} else {{ trap(\"{t} overflow\") }}")
        if kind == "wadd":
            return f(ab, f"  (a + b) % {W}" if b < 64 else "  if a <= (U64_MAX - b) { a + b } else { (a - (U64_MAX - b)) - 1 }")
        if kind == "wsub":
            return f(ab, f"  if a >= b {{ a - b }} else {{ ({M} - (b - a)) + 1 }}")
        if kind == "wmul":
            if b < 64:
                return f(ab, f"  (a * b) % {W}")
            return f(ab, "  let al = a % 4294967296;\n  let bl = b % 4294967296;\n"
                         "  let m = ((((a / 4294967296) * bl) % 4294967296) + ((al * (b / 4294967296)) % 4294967296)) % 4294967296;\n"
                         "  rt_wadd_u64(al * bl, m * 4294967296)")
        if kind == "oadd":
            return f(ab, f"  a > ({M} - b)", "bool")
        if kind == "osub":
            return f(ab, "  a < b", "bool")
        if kind == "omul":
            return f(ab, f"  if b == 0 {{ false }} else {{ a > ({M} / b) }}", "bool")
        if kind == "shl":
            return f("a: u64, k: u64", f"  if k == 0 {{ a }} else {{ (a % rt_pow2({b} - k)) * rt_pow2(k) }}")
        if kind == "rotl":
            return f("a: u64, k: u64", f"  if k == 0 {{ a }} else {{\n    let p = rt_pow2({b} - k);\n"
                                       f"    ((a % p) * rt_pow2(k)) + (a / p)\n  }}")
        if kind == "popcnt":
            return f("a: u64", "  if a == 0 { 0 } else { (a % 2) + rt_popcnt_u64(a / 2) }")
        if kind == "bitlen":
            return f("a: u64", "  if a == 0 { 0 } else { 1 + rt_bitlen_u64(a / 2) }")
        if kind == "tz":
            return f("a: u64", "  if (a % 2) == 1 { 0 } else { 1 + rt_tz_u64(a / 2) }")
    if kind == "pow":
        mul = f"rt_cmul_{t}" if t in SIGNED else None
        m = lambda x, y: f"{mul}({x}, {y})" if mul else f"{x} * {y}" if b == 64 else f"rt_chk_{t}({x} * {y})"
        # same square-and-multiply order as core: the base is squared only when bits remain
        return (f"fn {name}(base: u64, exp: u64, acc: u64) -> u64 {{\n"
                f"  if exp == 0 {{ acc }} else {{\n"
                f"    let next = if (exp % 2) == 1 {{ {m('acc', 'base')} }} else {{ acc }};\n"
                f"    if exp == 1 {{ next }} else {{ {name}({m('base', 'base')}, exp / 2, next) }}\n  }}\n}}\n")
    if kind in ("foldadd", "foldmul"):             # s..=e, s <= e
        o = kind[4:]
        acc = f"rt_c{o}_{t}(acc, s)" if t in SIGNED else f"acc {'+' if o == 'add' else '*'} s"
        if t not in SIGNED and b < 64:
            acc = f"rt_chk_{t}({acc})"
        nxt = f"rt_wadd_u{b}(s, 1)" if t in SIGNED else "s + 1"
        return (f"fn {name}(s: u64, e: u64, acc: u64) -> u64 {{\n  let next = {acc};\n"
                f"  if s == e {{ next }} else {{ {name}({nxt}, e, next) }}\n}}\n")
    if kind in ("foldaddh", "foldaddl", "foldmulh", "foldmull"):
        o, x = kind[4:7], kind[7]
        return (f"fn {name}(sh: u64, sl: u64, eh: u64, el: u64, ah: u64, al: u64) -> u64 {{\n"
                f"  assert(!rt_o{o}{t}(ah, al, sh, sl));\n"
                f"  let nh = rt_w{o}h(ah, al, sh, sl);\n  let nl = rt_w{o}_u64(al, sl);\n"
                f"  if (sh == eh) && (sl == el) {{ n{x} }} else {{\n"
                f"    {name}(rt_waddh(sh, sl, 0, 1), rt_wadd_u64(sl, 1), eh, el, nh, nl)\n  }}\n}}\n")
    if kind in ("powh", "powl"):
        return (f"fn {name}(bh: u64, bl: u64, exp: u64, ah: u64, al: u64) -> u64 {{\n"
                f"  if exp == 0 {{ {'ah' if kind == 'powh' else 'al'} }} else {{\n"
                f"    let odd = (exp % 2) == 1;\n"
                f"    assert((!odd) || (!rt_omul{t}(ah, al, bh, bl)));\n"
                f"    let nh = if odd {{ rt_wmulh(ah, al, bh, bl) }} else {{ ah }};\n"
                f"    let nl = if odd {{ rt_wmul_u64(al, bl) }} else {{ al }};\n"
                f"    if exp == 1 {{ {'nh' if kind == 'powh' else 'nl'} }} else {{\n"
                f"      assert(!rt_omul{t}(bh, bl, bh, bl));\n"
                f"      {name}(rt_wmulh(bh, bl, bh, bl), rt_wmul_u64(bl, bl), exp / 2, nh, nl)\n    }}\n  }}\n}}\n")
    raise Reject("internal", f"no helper {name}")


def _and_levels():
    out = {"rt_and1": "fn rt_and1(a: u64, b: u64) -> u64 {\n  a * b\n}\n"}
    w = 2
    while w <= 64:
        p, lo = 1 << (w // 2), f"rt_and{w // 2}"
        out[f"rt_and{w}"] = (f"fn rt_and{w}(a: u64, b: u64) -> u64 {{\n"
                             f"  ({lo}(a / {p}, b / {p}) * {p}) + {lo}(a % {p}, b % {p})\n}}\n")
        w *= 2
    return out


_AB = "ah: u64, al: u64, bh: u64, bl: u64"
_NEG = 1 << 63
FIXED = {
    "rt_pow2": "fn rt_pow2(k: u64) -> u64 {\n  match k {\n"
               + "".join(f"    {i} => {1 << i},\n" for i in range(64))
               + "    _ => trap(\"shift amount out of range\")\n  }\n}\n",
    **_and_levels(),
    # ---- 128-bit, limb pairs
    "rt_mulhi": "fn rt_mulhi(a: u64, b: u64) -> u64 {\n"
                "  let al = a % 4294967296;\n  let ah = a / 4294967296;\n"
                "  let bl = b % 4294967296;\n  let bh = b / 4294967296;\n"
                "  let p1 = ah * bl;\n  let p2 = al * bh;\n"
                "  let mid = (((al * bl) / 4294967296) + (p1 % 4294967296)) + (p2 % 4294967296);\n"
                "  (((ah * bh) + (p1 / 4294967296)) + (p2 / 4294967296)) + (mid / 4294967296)\n}\n",
    "rt_lt128": f"fn rt_lt128({_AB}) -> bool {{\n  if ah == bh {{ al < bl }} else {{ ah < bh }}\n}}\n",
    # wrapping high limbs; the low limbs are plain wrapping u64 operations
    "rt_waddh": f"fn rt_waddh({_AB}) -> u64 {{\n  let h = rt_wadd_u64(ah, bh);\n"
                "  if al > (U64_MAX - bl) { rt_wadd_u64(h, 1) } else { h }\n}\n",
    "rt_wsubh": f"fn rt_wsubh({_AB}) -> u64 {{\n  let h = rt_wsub_u64(ah, bh);\n"
                "  if al < bl { rt_wsub_u64(h, 1) } else { h }\n}\n",
    "rt_wmulh": f"fn rt_wmulh({_AB}) -> u64 {{\n"
                "  rt_wadd_u64(rt_wadd_u64(rt_wmul_u64(ah, bl), rt_wmul_u64(al, bh)), rt_mulhi(al, bl))\n}\n",
    "rt_oaddu128": f"fn rt_oaddu128({_AB}) -> bool {{\n"
                   "  rt_lt128(U64_MAX - bh, U64_MAX - bl, ah, al)\n}\n",
    "rt_osubu128": f"fn rt_osubu128({_AB}) -> bool {{\n  rt_lt128(ah, al, bh, bl)\n}}\n",
    "rt_omulu128": f"fn rt_omulu128({_AB}) -> bool {{\n"
                   "  if (ah > 0) && (bh > 0) { true } else {\n"
                   "    if (rt_mulhi(ah, bl) > 0) || (rt_mulhi(al, bh) > 0) { true } else {\n"
                   "      rt_wadd_u64(rt_wmul_u64(ah, bl), rt_wmul_u64(al, bh)) > (U64_MAX - rt_mulhi(al, bl))\n"
                   "    }\n  }\n}\n",
    "rt_oaddi128": f"fn rt_oaddi128({_AB}) -> bool {{\n  let s = rt_waddh(ah, al, bh, bl);\n"
                   f"  ((ah >= {_NEG}) == (bh >= {_NEG})) && ((s >= {_NEG}) != (ah >= {_NEG}))\n}}\n",
    "rt_osubi128": f"fn rt_osubi128({_AB}) -> bool {{\n  let s = rt_wsubh(ah, al, bh, bl);\n"
                   f"  ((ah >= {_NEG}) != (bh >= {_NEG})) && ((s >= {_NEG}) != (ah >= {_NEG}))\n}}\n",
    "rt_magh": f"fn rt_magh(h: u64, l: u64) -> u64 {{\n  if h < {_NEG} {{ h }} else {{ rt_wsubh(0, 0, h, l) }}\n}}\n",
    "rt_magl": f"fn rt_magl(h: u64, l: u64) -> u64 {{\n  if h < {_NEG} {{ l }} else {{ rt_wsub_u64(0, l) }}\n}}\n",
    "rt_omuli128": f"fn rt_omuli128({_AB}) -> bool {{\n"
                   "  let xh = rt_magh(ah, al);\n  let xl = rt_magl(ah, al);\n"
                   "  let yh = rt_magh(bh, bl);\n  let yl = rt_magl(bh, bl);\n"
                   "  if rt_omulu128(xh, xl, yh, yl) { true } else {\n"
                   "    let h = rt_wmulh(xh, xl, yh, yl);\n"
                   f"    if (ah >= {_NEG}) == (bh >= {_NEG}) {{ h >= {_NEG} }} else {{ (h > {_NEG}) || ((h == {_NEG}) && (rt_wmul_u64(xl, yl) > 0)) }}\n"
                   "  }\n}\n",
    # (h*2^64 + l) divided by d, h < d; exact through the wide muldiv builtin
    "rt_div21r1": "fn rt_div21r1(h: u64, d: u64) -> u64 {\n"
                  "  rt_wsub_u64(rt_wmul_u64(h, U64_MAX), rt_wmul_u64(muldiv(h, U64_MAX, d), d))\n}\n",
    "rt_addmod": "fn rt_addmod(a: u64, b: u64, d: u64) -> u64 {\n"
                 "  if a >= (d - b) { a - (d - b) } else { a + b }\n}\n",
    "rt_div21r": "fn rt_div21r(h: u64, l: u64, d: u64) -> u64 {\n"
                 "  rt_addmod(rt_addmod(rt_div21r1(h, d), h, d), l % d, d)\n}\n",
    "rt_div21q": "fn rt_div21q(h: u64, l: u64, d: u64) -> u64 {\n"
                 "  let r1 = rt_div21r1(h, d);\n  let r2 = rt_addmod(r1, h, d);\n"
                 "  let c1 = if r1 >= (d - h) { 1 } else { 0 };\n"
                 "  let c2 = if r2 >= (d - (l % d)) { 1 } else { 0 };\n"
                 "  ((muldiv(h, U64_MAX, d) + c1) + (l / d)) + c2\n}\n",
    # bit-serial tail for divisors >= 2^64: quotient fits one limb
    "rt_divbig": "fn rt_divbig(i: u64, al: u64, rh: u64, rl: u64, bh: u64, bl: u64, q: u64, sel: u64) -> u64 {\n"
                 "  if i == 0 { if sel == 0 { q } else { if sel == 1 { rh } else { rl } } } else {\n"
                 "    let bit = (al / rt_pow2(i - 1)) % 2;\n"
                 f"    let sh = ((rh % {_NEG}) * 2) + (rl / {_NEG});\n"
                 f"    let sl = ((rl % {_NEG}) * 2) + bit;\n"
                 f"    if (rh >= {_NEG}) || (!rt_lt128(sh, sl, bh, bl)) {{\n"
                 "      rt_divbig(i - 1, al, rt_wsubh(sh, sl, bh, bl), rt_wsub_u64(sl, bl), bh, bl, (q * 2) + 1, sel)\n"
                 "    } else {\n"
                 "      rt_divbig(i - 1, al, sh, sl, bh, bl, q * 2, sel)\n"
                 "    }\n  }\n}\n",
    "rt_divhu128": f"fn rt_divhu128({_AB}) -> u64 {{\n  if bh == 0 {{ ah / bl }} else {{ 0 }}\n}}\n",
    "rt_divlu128": f"fn rt_divlu128({_AB}) -> u64 {{\n"
                   "  if bh == 0 { rt_div21q(ah % bl, al, bl) } else { rt_divbig(64, al, 0, ah, bh, bl, 0, 0) }\n}\n",
    "rt_remhu128": f"fn rt_remhu128({_AB}) -> u64 {{\n"
                   "  if bh == 0 { 0 } else { rt_divbig(64, al, 0, ah, bh, bl, 0, 1) }\n}\n",
    "rt_remlu128": f"fn rt_remlu128({_AB}) -> u64 {{\n"
                   "  if bh == 0 { rt_div21r(ah % bl, al, bl) } else { rt_divbig(64, al, 0, ah, bh, bl, 0, 2) }\n}\n",
}

BINOP = {"Add": "add", "Sub": "sub", "Mul": "mul"}
CMP = {"Eq": "==", "Ne": "!=", "Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">="}


class Ops:
    """Mixin for the code emitter. Needs self.let(expr, hint, trap) and self.h(name).

    `trap=True` marks a binding whose evaluation can trap, so that dead-code
    removal must keep it. Everything else is total for in-range operands.
    """

    def one(self, ty, expr, hint, trap=False):
        return S(ty, (self.let(expr, hint, trap),))

    def two(self, ty, hi, lo, hint):
        return S(ty, (self.let(hi, hint + "_hi"), self.let(lo, hint + "_lo")))

    # -------- add / sub / mul
    def arith(self, op, mode, a, b, hint="t"):
        """mode: 'checked' (panic == trap) or 'wrap' (two's complement)."""
        t = a.ty
        if t == "f64" == b.ty:
            return self.float2(op, a, b, hint)
        if not is_int(t) or b.ty != t:
            raise Reject("internal", f"arith {t} {b.ty}")
        if a.const and b.const:
            v = py_arith(op, a.val, b.val)
            if mode == "checked" and not in_range(t, v):
                self.stmt("assert(false)")
            return mk(t, v)
        if BITS[t] == 128:
            args = ", ".join(a.parts + b.parts)
            if mode == "checked":
                self.stmt(f"assert(!{self.h('rt_o' + op + t)}({args}))")
            return self.two(t, f"{self.h('rt_w' + op + 'h')}({args})",
                            f"{self.h('rt_w' + op + '_u64')}({a.parts[1]}, {b.parts[1]})", hint)
        n = _n(t)
        sym = {"add": "+", "sub": "-", "mul": "*"}[op]
        if mode == "wrap":
            return self.one(t, f"{self.h(f'rt_w{op}_u{BITS[t]}')}({a.x}, {b.x})", hint)
        if t in SIGNED:
            return self.one(t, f"{self.h(f'rt_c{op}_{n}')}({a.x}, {b.x})", hint, True)
        if BITS[t] == 64 or op == "sub":
            return self.one(t, f"{a.x} {sym} {b.x}", hint, True)
        return self.one(t, f"{self.h(f'rt_chk_{n}')}({a.x} {sym} {b.x})", hint, True)

    def overflows(self, op, a, b):
        t = a.ty
        if a.const and b.const:
            return mk("bool", not in_range(t, py_arith(op, a.val, b.val)))
        args = ", ".join(a.parts + b.parts)
        name = f"rt_o{op}{t}" if BITS[t] == 128 else f"rt_o{op}_{_n(t)}"
        return S("bool", (f"{self.h(name)}({args})",))

    # -------- division (caller has already emitted the Rust guards)
    def divrem(self, op, a, b, hint="t"):
        t = a.ty
        if t == "f64":
            if op == "rem":
                raise Reject("float_rem")
            return self.float2("div", a, b, hint)
        if a.const and b.const and b.val != 0:
            q = tdiv(a.val, b.val)
            return mk(t, q if op == "div" else a.val - q * b.val)
        if t == "u128":
            args = ", ".join(a.parts + b.parts)
            return self.two(t, f"{self.h(f'rt_{op}hu128')}({args})", f"{self.h(f'rt_{op}lu128')}({args})", hint)
        if t == "i128":
            x, y = self.mag128(a), self.mag128(b)
            args = ", ".join(x.parts + y.parts)
            r = self.two("u128", f"{self.h(f'rt_{op}hu128')}({args})", f"{self.h(f'rt_{op}lu128')}({args})", hint)
            na, nb = f"({a.parts[0]} >= {_NEG})", f"({b.parts[0]} >= {_NEG})"
            flip = f"{na} != {nb}" if op == "div" else f"{a.parts[0]} >= {_NEG}"
            neg = self.neg(S(t, r.parts))
            c = self.let(flip, "flip")
            return self.two(t, f"if {c} {{ {neg.parts[0]} }} else {{ {r.parts[0]} }}",
                            f"if {c} {{ {neg.parts[1]} }} else {{ {r.parts[1]} }}", hint)
        if t in SIGNED:
            return self.one(t, f"{self.h(f'rt_{op}_{_n(t)}')}({a.x}, {b.x})", hint)
        return self.one(t, f"{a.x} {'/' if op == 'div' else '%'} {b.x}", hint)

    def float2(self, op, a, b, hint):
        """binary64 + - * /; constants fold with the host's IEEE arithmetic."""
        if a.const and b.const:
            x, y = fval(a), fval(b)
            if op != "div" or y != 0:
                return S("f64", (str(sf.bits({"add": x + y, "sub": x - y, "mul": x * y}[op] if op != "div" else x / y)),))
        return self.one("f64", f"{self.h('rt_f' + op)}({a.x}, {b.x})", hint)

    def mag128(self, a):
        args = ", ".join(a.parts)
        return self.two("u128", f"{self.h('rt_magh')}({args})", f"{self.h('rt_magl')}({args})", "mag")

    def neg(self, a, hint="neg"):
        """Wrapping negation."""
        t = a.ty
        if t == "f64":
            return S(t, (str(sf.neg(int(a.x))),)) if a.const else self.one(t, f"{self.h('rt_fneg')}({a.x})", hint)
        if a.const:
            return mk(t, -a.val)
        if BITS[t] == 128:
            return self.two(t, f"{self.h('rt_wsubh')}(0, 0, {a.parts[0]}, {a.parts[1]})",
                            f"{self.h('rt_wsub_u64')}(0, {a.parts[1]})", hint)
        return self.one(t, f"{self.h('rt_wsub_u' + str(BITS[t]))}(0, {a.x})", hint)

    # -------- comparisons: pure expressions, embedded where used
    def cmp(self, op, a, b):
        t = a.ty
        if t != b.ty:
            raise Reject("internal", f"cmp {t} {b.ty}")
        if t == "f64":
            if op in ("Gt", "Ge"):
                a, b, op = b, a, {"Gt": "Lt", "Ge": "Le"}[op]
            if a.const and b.const:
                x, y = fval(a), fval(b)
                return mk("bool", {"Eq": x == y, "Ne": x != y, "Lt": x < y, "Le": x <= y}[op])
            eq, lt = f"rt_feq({a.x}, {b.x})", f"rt_flt({a.x}, {b.x})"
            return S("bool", ({"Eq": eq, "Ne": f"(!{eq})", "Lt": lt, "Le": f"({lt} || {eq})"}[op],))
        if a.const and b.const:
            if t in ("&str", "str"):
                x, y = a.x, b.x
            else:
                x, y = a.val if t in BITS else a.pat, b.val if t in BITS else b.pat
            return mk("bool", {"Eq": x == y, "Ne": x != y, "Lt": x < y, "Le": x <= y, "Gt": x > y, "Ge": x >= y}[op])
        if op in ("Eq", "Ne"):
            e = " && ".join(f"({x} == {y})" for x, y in zip(a.parts, b.parts))
            if len(a.parts) == 1:
                return S("bool", (f"({a.x} {CMP[op]} {b.x})",))
            return S("bool", (f"({e})" if op == "Eq" else f"(!({e}))",))
        if t in ("bool", "&str", "str"):
            raise Reject("ordering_on_" + t.strip("&"))
        if op in ("Gt", "Le"):
            a, b = b, a
        inv = op in ("Le", "Ge")
        if BITS[t] == 128:
            p = [a.parts[0], a.parts[1], b.parts[0], b.parts[1]]
            if t in SIGNED:                       # flip sign bits
                p[0] = self.flip(p[0])
                p[2] = self.flip(p[2])
            e = f"{self.h('rt_lt128')}({', '.join(p)})"
        elif t in SIGNED:
            e = f"{self.h('rt_lt_' + _n(t))}({a.x}, {b.x})"
        else:
            return S("bool", (f"({a.x} >= {b.x})" if inv else f"({a.x} < {b.x})",))
        return S("bool", (f"(!{e})" if inv else e,))

    def flip(self, h):
        if h.isdigit():
            return str(int(h) ^ _NEG)
        return f"{self.h('rt_wadd_u64')}({h}, {_NEG})"

    # -------- bits
    def bit(self, op, a, b, hint="bits"):
        t = a.ty
        if t == "bool":
            if a.const and b.const:
                x, y = a.pat, b.pat
                return mk("bool", {"and": x & y, "or": x | y, "xor": x ^ y}[op])
            return S("bool", (f"({a.x} {({'and': '&&', 'or': '||', 'xor': '!='})[op]} {b.x})",))
        if a.const and b.const:
            x, y = a.pat, b.pat
            return mk(t, {"and": x & y, "or": x | y, "xor": x ^ y}[op])
        w = min(BITS[t], 64)
        return S(t, tuple(self._bit1(op, x, y, w, hint) for x, y in zip(a.parts, b.parts)))

    def _bit1(self, op, x, y, w, hint):
        if x.isdigit() and y.isdigit():
            i, j = int(x), int(y)
            return str({"and": i & j, "or": i | j, "xor": i ^ j}[op])
        if x.isdigit():
            x, y = y, x
        if y.isdigit():
            m = int(y)
            if m == 0:
                return "0" if op == "and" else x
            if op == "and" and m & (m + 1) == 0:            # low mask
                return x if m == (1 << w) - 1 else self.let(f"{x} % {m + 1}", hint)
        a = self.let(f"{self.h(f'rt_and{w}')}({x}, {y})", hint)
        if op == "and":
            return a
        r = self.let(f"{x} + ({y} - {a})", hint)
        return r if op == "or" else self.let(f"{r} - {a}", hint)

    def bnot(self, a, hint="not"):
        if a.ty == "bool":
            return mk("bool", not a.pat) if a.const else S("bool", (f"(!{a.x})",))
        if a.const:
            return mk(a.ty, ~a.pat)
        m = M64 if BITS[a.ty] >= 64 else (1 << BITS[a.ty]) - 1
        return S(a.ty, tuple(self.let(f"{m} - {p}", hint) for p in a.parts))

    def shift(self, op, a, k, hint="sh"):
        """MIR Shl/Shr: the amount is taken modulo the bit width."""
        t, b = a.ty, BITS[a.ty]
        if k.const:
            n = k.pat % b
            if a.const:
                return mk(t, a.val << n if op == "shl" else a.val >> n)
            if n == 0:
                return a
            if b == 128:
                return self._shift128(op, a, n, hint)
            p = 1 << n
            if op == "shl":
                return self.one(t, f"({a.x} % {1 << (b - n)}) * {p}", hint)
            if t in SIGNED:
                return self.one(t, f"{self.h('rt_shr_' + _n(t))}({a.x}, {n})", hint)
            return self.one(t, f"{a.x} / {p}", hint)
        if b == 128:
            raise Reject("shift128_dynamic")
        n = self.let(f"{k.parts[-1]} % {b}", "amt")
        if op == "shl":
            return self.one(t, f"{self.h(f'rt_shl_u{b}')}({a.x}, {n})", hint)
        if t in SIGNED:
            return self.one(t, f"{self.h('rt_shr_' + _n(t))}({a.x}, {n})", hint)
        return self.one(t, f"{a.x} / {self.h('rt_pow2')}({n})", hint)

    def int_to_float(self, a, hint):
        if a.const:
            return S("f64", (str(sf.bits(float(a.val))),))
        if BITS[a.ty] == 128:
            raise Reject("float", "128-bit cast")
        if a.ty in SIGNED:
            n = _n(a.ty)
            return self.one("f64", f"{self.h('rt_ffrom')}(if {a.x} >= {1 << (BITS[a.ty] - 1)} {{ 1 }} else {{ 0 }}, {self.h('rt_mag_' + n)}({a.x}))", hint)
        return self.one("f64", f"{self.h('rt_ffrom')}(0, {a.x})", hint)

    def float_to_int(self, a, to, hint):
        """Rust `as`: truncate, saturate at the bounds, NaN becomes 0."""
        b = BITS[to]
        if b == 128:
            raise Reject("float", "128-bit cast")
        if a.const:
            v = fval(a)
            lo, hi = (-(1 << (b - 1)), (1 << (b - 1)) - 1) if to in SIGNED else (0, (1 << b) - 1)
            return mk(to, 0 if v != v else hi if v >= hi else lo if v <= lo else int(v))
        m = self.let(f"{self.h('rt_fmag')}({a.x})", hint)
        neg = f"{a.x} >= {sf.SIGN}"
        if to in SIGNED:
            h = 1 << (b - 1)
            return self.one(to, f"if {neg} {{ if {m} >= {h} {{ {h} }} else {{ {self.h('rt_neg_' + _n(to))}({m}) }} }} "
                                f"else {{ if {m} >= {h} {{ {h - 1} }} else {{ {m} }} }}", hint)
        top = m if b == 64 else f"if {m} > {(1 << b) - 1} {{ {(1 << b) - 1} }} else {{ {m} }}"
        return self.one(to, f"if {neg} {{ 0 }} else {{ {top} }}", hint)

    def _shift128(self, op, a, n, hint):
        h, l = a.parts
        if a.ty == "i128" and op == "shr":
            raise Reject("shift128_signed")
        lo, r = (h, l), n
        if op == "shl":
            if n >= 64:
                return self.two(a.ty, l if n == 64 else f"({l} % {1 << (128 - n)}) * {1 << (n - 64)}", "0", hint)
            return self.two(a.ty, f"(({h} % {1 << (64 - n)}) * {1 << n}) + ({l} / {1 << (64 - n)})",
                            f"({l} % {1 << (64 - n)}) * {1 << n}", hint)
        if n >= 64:
            return self.two(a.ty, "0", h if n == 64 else f"{h} / {1 << (n - 64)}", hint)
        return self.two(a.ty, f"{h} / {1 << n}",
                        f"(({h} % {1 << n}) * {1 << (64 - n)}) + ({l} / {1 << n})", hint)

    # -------- casts between integers, bool and char
    def cast(self, a, to, hint="cast"):
        t = a.ty
        if to == "f64" and is_int(t):
            return self.int_to_float(a, hint)
        if t == "f64" and is_int(to):
            return self.float_to_int(a, to, hint)
        if to not in BITS or t not in SCALARS or t in ("&str", "str", "f64"):
            raise Reject("cast_unsupported", f"{t} as {to}")
        if a.const:
            return mk(to, a.pat if t == "bool" else a.val)
        if t == "bool":
            lo = f"(if {a.x} {{ 1 }} else {{ 0 }})"
            return S(to, ("0", lo)) if BITS[to] == 128 else S(to, (lo,), a.x)
        bf, bt = BITS[t], BITS[to]
        if bt == 128:
            if bf == 128:
                return S(to, a.parts)
            if t not in SIGNED:
                return S(to, ("0", a.x))
            lo = self.cast(a, "i64", hint)
            return S(to, (self.let(f"if {lo.x} >= {_NEG} {{ U64_MAX }} else {{ 0 }}", hint + "_hi"), lo.x))
        if bf == 128:
            a, t, bf = S("u64", (a.parts[1],)), "u64", 64
        if bt == bf:
            return S(to, (a.x,))
        if bt < bf:
            return self.one(to, f"{a.x} % {1 << bt}", hint)
        if t in SIGNED:
            return self.one(to, f"if {a.x} >= {1 << (bf - 1)} {{ {a.x} + {(1 << bt) - (1 << bf)} }} else {{ {a.x} }}", hint)
        return S(to, (a.x,))

"""Scalar functions of the Rust standard library with an exact Crust meaning.

The table is keyed by the resolved path rustc prints. A callee that is not
listed blocks its caller. Panics of the inherent integer methods (`pow`,
`abs`, ...) follow the caller's overflow-check setting, which is on here.
"""
import re

from . import softfloat as sf
from .mir import Reject
from .ops import BITS, S, SIGNED, _n, mk
from .shapes import Enum, MutRef, Tup, classify, filler, payload, shape, variant

INT = r"[iu](?:8|16|32|64|128|size)"
RANGE = r"(?:std::iter::Rev<|std::iter::StepBy<)?std::ops::Range(?:Inclusive)?<" + INT + ">>?"
B = lambda x: S("bool", (x,))


def _and(w, *cs):
    cs = [c for c in cs if not (c.const and c.pat)]
    if any(c.const for c in cs):
        return mk("bool", 0)
    if not cs:
        return mk("bool", 1)
    return cs[0] if len(cs) == 1 else B("(" + " && ".join(c.x for c in cs) + ")")


def _or(w, a, b):
    return w.bnot(_and(w, w.bnot(a), w.bnot(b)))


def _neg(w, a):
    return w.cmp("Lt", a, mk(a.ty, 0))


def _min(t):
    return mk(t, -(1 << (BITS[t] - 1)))


def _some(w, ty, cond, v):
    """Option value: Some(v) when cond, else None."""
    cond = w.atom(cond)
    return Enum(ty, cond, (None, (v,)))


def _nonzero_divisor(w, a, b, op):
    """Panics of `a / b` and `a % b`."""
    w.require(w.cmp("Ne", b, mk(b.ty, 0)))
    if a.ty in SIGNED:
        w.require(w.bnot(_and(w, w.cmp("Eq", b, mk(b.ty, -1)), w.cmp("Eq", a, _min(a.ty)))))


def _pow(w, a, k, hint):
    t = a.ty
    if a.const and k.const and k.pat < 4096:
        v = a.val ** k.pat
        lo, hi = (-(1 << (BITS[t] - 1)), (1 << (BITS[t] - 1)) - 1) if t in SIGNED else (0, (1 << BITS[t]) - 1)
        if lo <= v <= hi:
            return mk(t, v)
    if BITS[t] == 128:
        args = ", ".join(a.parts + k.parts)
        return S(t, tuple(w.let(f"{w.h(f'rt_pow{x}_{t}')}({args}, {', '.join(mk(t, 1).parts)})", hint, True) for x in "hl"))
    return w.one(t, f"{w.h('rt_pow_' + _n(t))}({a.x}, {k.x}, 1)", hint, True)


def _popcount(w, a, ty):
    ps = [p for p in a.parts]
    e = " + ".join(f"{w.h('rt_popcnt_u64')}({p})" for p in ps)
    return w.one(ty, e, "ones")


def _bitlen(w, a, ty):
    f = w.h("rt_bitlen_u64")
    if len(a.parts) == 2:
        h, l = a.parts
        return w.one(ty, f"if {h} == 0 {{ {f}({l}) }} else {{ 64 + {f}({h}) }}", "len")
    return w.one(ty, f"{f}({a.x})", "len")


def _tz(w, a, ty):
    f = w.h("rt_tz_u64")
    if len(a.parts) == 2:
        h, l = a.parts
        return w.one(ty, f"if {l} == 0 {{ if {h} == 0 {{ 128 }} else {{ 64 + {f}({h}) }} }} else {{ {f}({l}) }}", "tz")
    return w.one(ty, f"if {a.x} == 0 {{ {BITS[a.ty]} }} else {{ {f}({a.x}) }}", "tz")


def _unsigned(a):
    return S(a.ty.replace("i", "u", 1) if a.ty in SIGNED else a.ty, a.parts)


def _divrem_safe(w, op, a, b, bad):
    """Wrapping quotient or remainder that is total: divisor 1 when `bad`."""
    d = w.select(bad, mk(b.ty, 1), b, shape(b.ty), "div")
    return w.divrem(op, a, d)


def _rotate(w, a, k, left, hint):
    b = BITS[a.ty]
    if k.const:
        n = k.pat % b
        n = n if left else (b - n) % b
        if n == 0:
            return a
        u = _unsigned(a)
        hi = w.shift("shl", u, mk("u32", n), hint)
        lo = w.shift("shr", u, mk("u32", b - n), hint)
        return S(a.ty, w.arith("add", "wrap", hi, lo, hint).parts) if b == 128 else w.one(a.ty, f"{hi.x} + {lo.x}", hint)
    if b == 128:
        raise Reject("shift128_dynamic")
    n = w.let(f"{k.x} % {b}", "amt") if left else w.let(f"({b} - ({k.x} % {b})) % {b}", "amt")
    return w.one(a.ty, f"{w.h(f'rt_rotl_u{b}')}({a.x}, {n})", hint)


def int_method(w, t, name, v, ty, hint):
    a = v[0]
    b = v[1] if len(v) > 1 else None
    ut = shape("u32")
    arith = {"add": "add", "sub": "sub", "mul": "mul"}
    m = re.fullmatch(r"(wrapping|checked|saturating|overflowing|strict)_(\w+)", name)
    if m:
        mode, op = m[1], m[2]
        if op in arith and b is not None and a.ty == b.ty:
            if mode == "strict":
                return w.arith(op, "checked", a, b, hint)
            if mode == "wrapping":
                return w.arith(op, "wrap", a, b, hint)
            o = w.atom(w.overflows(op, a, b))
            r = w.arith(op, "wrap", a, b, hint)
            if mode == "checked":
                return _some(w, ty, w.bnot(o), r)
            if mode == "overflowing":
                return Tup((r, o))
            top = mk(t, (1 << (BITS[t] - (t in SIGNED))) - 1)
            if t in SIGNED:
                low = _neg(w, a) if op != "mul" else B(f"({_neg(w, a).x} != {_neg(w, b).x})")
                limit = w.select(low, _min(t), top, shape(t))
            else:
                limit = mk(t, 0) if op == "sub" else top
            return w.select(o, limit, r, shape(t), hint)
        if op == "neg":
            if mode == "wrapping":
                return w.neg(a, hint)
            ok = w.cmp("Ne", a, _min(t)) if t in SIGNED else w.cmp("Eq", a, mk(t, 0))
            if mode == "checked":
                return _some(w, ty, ok, w.neg(a, hint))
        if op in ("div", "rem", "div_euclid", "rem_euclid") and t not in SIGNED or op in ("div", "rem"):
            o = op[:3]
            zero = w.cmp("Eq", b, mk(t, 0))
            if mode == "wrapping":
                w.require(w.bnot(zero))
                return w.divrem(o, a, b, hint)
            if mode == "checked":
                bad = w.atom(zero)
                r = _divrem_safe(w, o, a, b, bad)
                if t in SIGNED:
                    bad = w.atom(_or(w, bad, _and(w, w.cmp("Eq", b, mk(t, -1)), w.cmp("Eq", a, _min(t)))))
                return _some(w, ty, w.bnot(bad), r)
        if op in ("shl", "shr"):
            if mode == "wrapping":
                return w.shift(op, a, b, hint)
            if mode == "checked":
                return _some(w, ty, w.cmp("Lt", b, mk("u32", BITS[t])), w.shift(op, a, b, hint))
        if op == "abs" and mode == "wrapping":
            return w.select(_neg(w, a), w.neg(a), a, shape(t), hint)
        raise Reject("std_call_unsupported", f"{t}::{name}")
    if name == "is_multiple_of" and t not in SIGNED:
        zero = w.atom(w.cmp("Eq", b, mk(t, 0)))
        r = _divrem_safe(w, "rem", a, b, zero)
        return w.select(zero, w.cmp("Eq", a, mk(t, 0)), w.cmp("Eq", r, mk(t, 0)), shape("bool"), "mult")
    if name == "pow":
        return _pow(w, a, b, hint)
    if name == "abs" and t in SIGNED:
        w.require(w.cmp("Ne", a, _min(t)))
        return w.select(_neg(w, a), w.neg(a), a, shape(t), hint)
    if name == "unsigned_abs":
        return S(ty.name, w.select(_neg(w, a), w.neg(a), a, shape(t), hint).parts)
    if name == "abs_diff":
        r = w.select(w.cmp("Lt", a, b), w.arith("sub", "wrap", b, a), w.arith("sub", "wrap", a, b), shape(t), hint)
        return S(ty.name, r.parts)
    if name == "midpoint" and BITS[t] <= 32:      # rounds towards zero; exact in 64 bits
        wide = "i64" if t in SIGNED else "u64"
        s = w.arith("add", "wrap", w.cast(a, wide), w.cast(b, wide))
        return w.cast(w.divrem("div", s, mk(wide, 2)), t, hint)
    if name == "signum":
        return w.select(w.cmp("Eq", a, mk(t, 0)), mk(t, 0), w.select(_neg(w, a), mk(t, -1), mk(t, 1), shape(t)), shape(t), hint)
    if name in ("is_positive", "is_negative"):
        return w.cmp("Gt" if name == "is_positive" else "Lt", a, mk(t, 0))
    if name in ("rem_euclid", "div_euclid"):
        _nonzero_divisor(w, a, b, name)
        q, r = (w.divrem(o, a, b, hint) for o in ("div", "rem"))
        if t not in SIGNED:
            return r if name == "rem_euclid" else q
        nr, nb = w.atom(_neg(w, r)), w.atom(_neg(w, b))
        if name == "rem_euclid":
            mag = w.select(nb, w.neg(b), b, shape(t))
            return w.select(nr, w.arith("add", "wrap", r, mag), r, shape(t), hint)
        adj = w.select(nb, w.arith("add", "wrap", q, mk(t, 1)), w.arith("sub", "wrap", q, mk(t, 1)), shape(t))
        return w.select(nr, adj, q, shape(t), hint)
    if name in ("count_ones", "count_zeros"):
        n = _popcount(w, a, "u32")
        return n if name == "count_ones" else w.one("u32", f"{BITS[t]} - {n.x}", hint)
    if name == "trailing_zeros":
        return _tz(w, a, "u32")
    if name == "trailing_ones":
        return _tz(w, w.bnot(a), "u32")
    if name in ("leading_zeros", "bit_width"):
        n = _bitlen(w, a, "u32")
        return n if name == "bit_width" else w.one("u32", f"{BITS[t]} - {n.x}", hint)
    if name in ("ilog2", "checked_ilog2"):
        ok = w.cmp("Gt", a, mk(t, 0))
        if name == "ilog2":
            w.require(ok)
        n = _bitlen(w, a, "u32")
        r = w.one("u32", f"if {n.x} == 0 {{ 0 }} else {{ {n.x} - 1 }}", hint)
        return r if name == "ilog2" else _some(w, ty, ok, r)
    if name == "isolate_lowest_one":
        return w.bit("and", a, w.neg(a), hint)
    if name == "is_power_of_two":
        n = _popcount(w, a, "u32")
        return w.cmp("Eq", n, mk("u32", 1))
    if name in ("rotate_left", "rotate_right"):
        return _rotate(w, a, b, name == "rotate_left", hint)
    if name in ("cast_signed", "cast_unsigned"):
        return S(ty.name, a.parts)
    if name in ("to_be_bytes", "to_le_bytes") and BITS[t] <= 64:
        bs = [w.cast(w.shift("shr", _unsigned(a), mk("u32", 8 * i)), "u8") for i in range(BITS[t] // 8)]
        bs = [S("u8", (w.let(x.x, "byte"),)) for x in bs]
        return Tup(tuple(bs[::-1] if name == "to_be_bytes" else bs))
    if name in ("from_be_bytes", "from_le_bytes") and BITS[t] <= 64:
        xs = [x.x for x in a.items][:: -1 if name == "from_be_bytes" else 1]
        e = xs[0]
        for i, x in enumerate(xs[1:], 1):
            e = f"({e} + ({x} * {1 << (8 * i)}))"
        return w.one(t, e, hint)
    raise Reject("std_call_unsupported", f"{t}::{name}")


def ordering(w, a, b, ty):
    lt, eq = w.atom(w.cmp("Lt", a, b)), w.atom(w.cmp("Eq", a, b))
    if lt.const and eq.const:
        return variant(ty, "Less" if lt.pat else "Equal" if eq.pat else "Greater")
    tag = w.let(f"if {lt.x} {{ 0 }} else {{ if {eq.x} {{ 1 }} else {{ 2 }} }}", "ord")
    return Enum(ty, S("u64", (tag,)), ((), (), ()))


def scalar_pair(v):
    return len(v) == 2 and all(isinstance(x, S) for x in v)


def char_class(w, c, name):
    n = c.x
    r = lambda lo, hi: f"(({ord(lo)} <= {n}) && ({n} <= {ord(hi)}))"
    table = {
        "is_ascii_lowercase": r("a", "z"), "is_ascii_uppercase": r("A", "Z"), "is_ascii_digit": r("0", "9"),
        "is_ascii_alphabetic": f"({r('a', 'z')} || {r('A', 'Z')})",
        "is_ascii_alphanumeric": f"(({r('a', 'z')} || {r('A', 'Z')}) || {r('0', '9')})",
        "is_ascii_hexdigit": f"(({r('a', 'f')} || {r('A', 'F')}) || {r('0', '9')})",
        "is_ascii": f"({n} < 128)",
        "is_ascii_whitespace": f"((({n} == 32) || ({n} == 9)) || (({n} == 10) || (({n} == 12) || ({n} == 13))))",
    }
    if name in table:
        return B(table[name])
    if name == "to_ascii_lowercase":
        return w.one(c.ty, f"if {r('A', 'Z')} {{ {n} + 32 }} else {{ {n} }}", "low")
    if name == "to_ascii_uppercase":
        return w.one(c.ty, f"if {r('a', 'z')} {{ {n} - 32 }} else {{ {n} }}", "up")
    raise Reject("std_call_unsupported", f"char::{name}")


# ---------------------------------------------------------------- iterators over integer ranges
def range_next(w, it, ty, back=False):
    """One `next` (or `next_back`) step of a range value -> (cond, item, new range)."""
    name = ty.name
    if name.startswith("std::ops::Range<"):
        s, e = it.items
        c = w.atom(w.cmp("Lt", s, e))
        t = shape(s.ty)
        if back:
            last = w.select(c, w.arith("sub", "wrap", e, mk(e.ty, 1)), e, t, "end")
            return c, last, Tup((s, last))
        return c, s, Tup((w.select(c, w.arith("add", "wrap", s, mk(s.ty, 1)), s, t, "start"), e))
    if name.startswith("std::ops::RangeInclusive<"):
        s, e, done = it.items
        t = shape(s.ty)
        c = w.atom(_and(w, w.bnot(done), w.bnot(w.cmp("Lt", e, s))))
        more = w.atom(_and(w, c, w.cmp("Lt", s, e)))
        ended = _or(w, done, _and(w, c, w.bnot(more)))
        ended = w.atom(ended)
        if back:
            return c, e, Tup((s, w.select(more, w.arith("sub", "wrap", e, mk(e.ty, 1)), e, t, "end"), ended))
        return c, s, Tup((w.select(more, w.arith("add", "wrap", s, mk(s.ty, 1)), s, t, "start"), e, ended))
    if name.startswith("std::iter::Rev<"):
        c, x, r = range_next(w, it.items[0], ty.sub[0], not back)
        return c, x, Tup((r,))
    if name.startswith("std::iter::StepBy<") and not back:
        inner, step = it.items
        ity = ty.sub[0]
        s, e = inner.items[:2]
        if s.ty in SIGNED or BITS[s.ty] != 64:
            raise Reject("step_by_type", name)
        room = w.arith("sub", "wrap", e, s)
        k = S(s.ty, step.parts)
        if ity.name.startswith("std::ops::Range<"):
            c = w.atom(w.cmp("Lt", s, e))
            more = _and(w, c, w.cmp("Lt", k, room))
            n = w.select(w.atom(more), w.arith("add", "wrap", s, k), w.select(c, e, s, shape(s.ty)), shape(s.ty), "start")
            return c, s, Tup((Tup((n, e)), step))
        if ity.name.startswith("std::ops::RangeInclusive<"):
            done = inner.items[2]
            c = w.atom(_and(w, w.bnot(done), w.bnot(w.cmp("Lt", e, s))))
            more = w.atom(_and(w, c, w.bnot(w.cmp("Lt", room, k))))
            n = w.select(more, w.arith("add", "wrap", s, k), s, shape(s.ty), "start")
            return c, s, Tup((Tup((n, e, w.atom(_or(w, done, _and(w, c, w.bnot(more)))))), step))
    raise Reject("iterator_adapter", name[:90])


def float_method(w, name, v, hint):
    a = v[0]
    fn = {"sqrt": "rt_fsqrt", "floor": "rt_ffloor", "ceil": "rt_fceil", "round": "rt_fround", "trunc": "rt_ftrunc"}.get(name)
    if fn:
        return w.one("f64", f"{w.h(fn)}({a.x})", hint)
    if name == "abs":
        return w.one("f64", f"{a.x} % {sf.SIGN}", hint)
    if name == "is_nan":
        return B(f"{w.h('rt_fnan')}({a.x})")
    if name == "is_infinite":
        return B(f"(({a.x} % {sf.SIGN}) == {sf.INF})")
    if name == "is_finite":
        return B(f"(({a.x} % {sf.SIGN}) < {sf.INF})")
    if name in ("max", "min", "clamp"):
        raise Reject("float_signed_zero_choice", name)
    raise Reject("float_unspecified_precision", name)


def wrapping_op(w, op, assign, v, ty, hint):
    if assign and not isinstance(v[0], MutRef):
        raise Reject("internal", "Wrapping assign")
    p = v[0].place if assign else None
    a = (w.get(p.local, p.proj) if assign else v[0]).items[0]
    if op in ("Neg", "Not"):
        return Tup((w.neg(a, hint) if op == "Neg" else w.bnot(a, hint),))
    b = v[1].items[0] if isinstance(v[1], Tup) else v[1]
    if op in ("Add", "Sub", "Mul"):
        r = w.arith(op.lower(), "wrap", a, b, hint)
    elif op in ("BitAnd", "BitOr", "BitXor"):
        r = w.bit(op[3:].lower(), a, b, hint)
    elif op in ("Shl", "Shr"):                     # the amount is masked, as in core
        r = w.shift(op.lower(), a, b, hint)
    else:
        raise Reject("std_call_unsupported", f"Wrapping {op}")
    if assign:
        w.put(p, Tup((r,)))
        return Tup(())
    return Tup((r,))


def nonempty(w, it):
    """Unconsumed range -> (is it non-empty, first, last)."""
    if len(it.items) < 2 or not all(isinstance(x, S) for x in it.items):
        raise Reject("iterator_adapter", "reversed or stepped range")
    s, e = it.items[:2]
    if BITS[s.ty] == 128:
        raise Reject("iterator_adapter", "128-bit range")
    if len(it.items) == 3:
        if not it.items[2].const or it.items[2].pat:
            raise Reject("iterator_adapter", "partly consumed range")
        return w.atom(w.bnot(w.cmp("Lt", e, s))), s, e
    return w.atom(w.cmp("Lt", s, e)), s, w.arith("sub", "wrap", e, mk(e.ty, 1), "last")


def fold(w, it, ty, what, hint):
    """`sum` / `product` of a range: left fold with the caller's overflow checks."""
    s, e = it.items[:2]
    t, op = s.ty, "add" if what == "sum" else "mul"
    init = mk(t, 0 if what == "sum" else 1)
    if len(it.items) == 3:
        if not it.items[2].const or it.items[2].pat:
            raise Reject("iterator_adapter", "partly consumed range")
        cond = w.bnot(w.cmp("Lt", e, s))
        last = e
    else:
        cond = w.cmp("Lt", s, e)
        last = w.arith("sub", "wrap", e, mk(t, 1))
    if BITS[t] == 128:
        args = ", ".join(s.parts + last.parts + init.parts)
        c = w.atom(cond)
        r = tuple(w.let(f"if {c.x} {{ {w.h(f'rt_fold{op}{x}_{t}')}({args}) }} else {{ {i} }}", hint, True)
                  for x, i in zip("hl", init.parts))
        return S(t, r)
    f = w.h(f"rt_fold{op}_{_n(t)}")
    return w.one(t, f"if {cond.x} {{ {f}({s.x}, {last.x}, {init.x}) }} else {{ {init.x} }}", hint, True)




def call(w, callee, v, ty, hint):
    """Value of a call to a non-local function."""
    m = re.fullmatch(rf"core::num::<impl ({INT})>::(\w+)", callee)
    if m:
        if m[1] == "u8" and (m[2].startswith("is_ascii") or m[2].startswith("to_ascii")):
            return char_class(w, v[0], m[2])
        return int_method(w, m[1], m[2], v, ty, hint)
    m = re.fullmatch(r"(?:core|std)::f64::<impl f64>::(\w+)", callee)
    if m:
        return float_method(w, m[1], v, hint)
    m = re.fullmatch(rf"<std::num::Wrapping<({INT})> as std::ops::(\w+?)(Assign)?(?:<usize>)?>::\w+", callee)
    if m:
        return wrapping_op(w, m[2], bool(m[3]), v, ty, hint)
    m = re.fullmatch(rf"<({INT}) as std::convert::Try(?:Into|From)<({INT})>>::(try_into|try_from)", callee)
    if m:
        a, to = v[0], (m[2] if m[3] == "try_into" else m[1])
        if BITS[a.ty] == 128 or BITS[to] == 128 or a.ty in SIGNED or to in SIGNED:
            raise Reject("std_call_unsupported", callee)
        bad = w.atom(w.bnot(w.cmp("Lt", w.cast(a, "u128"), mk("u128", 1 << BITS[to]))))
        return Enum(ty, bad, ((w.cast(a, to),), (Tup(()),)))
    m = re.fullmatch(rf"<({RANGE}) as std::iter::Iterator>::filter::<(\{{closure@.*\}})>", callee)
    if m:
        return Tup((v[0], v[1]))
    m = re.fullmatch(rf"<std::iter::Filter<({RANGE}), (\{{closure@.*\}})> as std::iter::Iterator>::sum::<({INT})>", callee)
    if m and hasattr(w, "range_loop"):
        c, s, last = nonempty(w, v[0].items[0])
        zero = mk(s.ty, 0)
        call, = w.range_loop("sum", s, last, v[0].items[1], m[2], zero)
        return w.one(s.ty, f"if {c.x} {{ {call} }} else {{ {zero.x} }}", hint, True)
    m = re.fullmatch(rf"<({RANGE}) as std::iter::Iterator>::find::<(\{{closure@.*\}})>", callee)
    if m and hasattr(w, "range_loop") and isinstance(v[0], MutRef):
        p = v[0].place
        c, s, last = nonempty(w, w.get(p.local, p.proj))
        hit, val = w.range_loop("find", s, last, v[1], m[2])
        w.env.pop(p.local)                    # the partly consumed range must not be read again
        found = S("bool", (w.let(f"if {c.x} {{ {hit} }} else {{ false }}", "found", True),))
        return Enum(ty, found, (None, (w.one(s.ty, f"if {found.x} {{ {val} }} else {{ 0 }}", hint, True),)))
    m = re.fullmatch(r"std::char::methods::<impl char>::(\w+)", callee)
    if m and len(v) == 1:
        return char_class(w, v[0], m[1])
    m = re.fullmatch(rf"<&*({INT}|bool|char) as std::cmp::(Ord|PartialOrd|PartialEq)(?:<&*\1>)?>::(\w+)", callee) or \
        re.fullmatch(rf"std::cmp::()()(min|max)::<({INT}|char)>", callee)
    if m and scalar_pair(v):
        a, b, op = v[0], v[1], m[3]
        if op in ("eq", "ne", "lt", "le", "gt", "ge"):
            return w.cmp(op.capitalize(), a, b)
        if op == "cmp" and a.ty != "bool":
            return ordering(w, a, b, ty)
        if op == "partial_cmp" and a.ty != "bool":
            return variant(ty, "Some", [ordering(w, a, b, shape("std::cmp::Ordering"))])
        if op in ("min", "max") and a.ty != "bool":
            x, y = (a, b) if op == "min" else (b, a)
            return w.select(w.cmp("Lt", b, a), y, x, shape(a.ty), hint)
    m = re.fullmatch(r"<&*f64 as std::cmp::(?:PartialOrd|PartialEq)(?:<&*f64>)?>::(\w+)", callee)
    if m and scalar_pair(v):
        a, b, op = v[0], v[1], m[1]
        if op in ("eq", "ne", "lt", "le", "gt", "ge"):
            return w.cmp(op.capitalize(), a, b)
        if op == "partial_cmp":
            ok = w.atom(w.bnot(_or(w, B(f"{w.h('rt_fnan')}({a.x})"), B(f"{w.h('rt_fnan')}({b.x})"))))
            return Enum(ty, ok, (None, (ordering(w, a, b, shape("std::cmp::Ordering")),)))
    m = re.fullmatch(r"<f64 as std::convert::From<([iu](?:8|16|32))>>::from", callee)
    if m:
        return w.cast(v[0], "f64", hint)
    m = re.fullmatch(rf"<({INT}|char) as std::convert::(?:From|Into)<({INT}|bool|char)>>::(from|into)", callee)
    if m and isinstance(v[0], S):
        return w.cast(v[0], ty.name, hint)
    m = re.fullmatch(rf"<({RANGE}) as std::iter::IntoIterator>::into_iter", callee)
    if m:
        return v[0]
    m = re.fullmatch(rf"<({RANGE}) as std::iter::(?:Iterator|DoubleEndedIterator)>::(next|next_back)", callee)
    if m and isinstance(v[0], MutRef):
        pl = v[0].place
        c, x, new = range_next(w, w.get(pl.local, pl.proj), shape(m[1]), m[2] == "next_back")
        w.put(pl, new)
        return Enum(ty, c, (None, (x,)))
    m = re.fullmatch(r"std::mem::(swap|replace)::<.*>", callee)
    if m and isinstance(v[0], MutRef):
        p = v[0].place
        old = w.get(p.local, p.proj)
        if m[1] == "swap":
            q = v[1].place
            new = w.get(q.local, q.proj)
            w.put(q, old)
            w.put(p, new)
            return Tup(())
        w.put(p, v[1])
        return old
    m = re.fullmatch(rf"std::ops::RangeInclusive::<(?:{INT}|f64)>::new", callee)
    if m:
        return Tup((v[0], v[1], mk("bool", 0)))
    m = re.fullmatch(rf"<(std::ops::Range(?:Inclusive)?<{INT}>) as std::iter::Iterator>::(rev|step_by)", callee)
    if m:
        if m[2] == "rev":
            return Tup((v[0],))
        w.require(w.cmp("Ne", v[1], mk("usize", 0)))
        return Tup((v[0], v[1]))
    m = re.fullmatch(rf"<(std::ops::Range(?:Inclusive)?<({INT})>) as std::iter::Iterator>::(sum|product)::<\2>", callee)
    if m:
        return fold(w, v[0], shape(m[1]), m[3], hint)
    m = re.fullmatch(rf"std::ops::(Range|RangeInclusive)::<({INT}|f64)>::contains::<\2>", callee)
    if m:
        s, e = v[0].items[:2]
        if m[1] == "RangeInclusive" and (not v[0].items[2].const or v[0].items[2].pat):
            raise Reject("iterator_adapter", "partly consumed range")
        return _and(w, w.cmp("Le", s, v[1]), w.cmp("Lt" if m[1] == "Range" else "Le", v[1], e))
    m = re.fullmatch(r"std::(option::Option|result::Result)::<(.*?)>::(\w+)(?:::<.*>)?", callee)
    if m and isinstance(v[0], Enum):
        r = option_method(w, m[3], v, ty)
        if r is not None:
            return r
    raise Reject(call_reason(callee), callee[:120])


def option_method(w, name, v, ty):
    e = v[0]
    ok = 1 if e.ty.sub[1][0] == "Some" else 0             # Some is variant 1, Ok variant 0
    good = e.tag if ok else w.bnot(e.tag)
    if name in ("unwrap", "expect"):
        w.require(good)
        return payload(e, ok)[0]
    if name in ("is_some", "is_ok"):
        return good
    if name in ("is_none", "is_err"):
        return w.bnot(good)
    inner = e.ty.sub[ok][1][0]
    if name == "unwrap_or":
        return w.select(good, payload(e, ok)[0], v[1], inner)
    if name == "unwrap_or_default" and inner.kind == "scalar" and inner.name != "&str":
        return w.select(good, payload(e, ok)[0], filler(inner), inner)
    if name == "ok" and ok == 0:
        return Enum(ty, w.atom(good), (None, payload(e, 0)))
    if name == "ok_or":
        return Enum(ty, w.atom(w.bnot(good)), (payload(e, 1), (v[1],)))
    return None


def call_reason(callee):
    if re.match(r"(math|graph|geometry)::.*<", callee) and "::<" in callee:
        return "generic"
    if re.search(r"\bf(32|64)\b", callee):
        return "float"
    if callee.startswith("core::str::") or "std::str::" in callee or "<str as" in callee:
        return "str_operation"
    if re.search(r"std::io::|std::time::|SystemTime|rand::|std::env|std::fs|std::thread", callee):
        return "nondeterministic_or_io"
    if not re.search(r"\b(core|std|alloc)::", callee):
        return "external_crate_or_generic_call"
    c = classify(callee)
    return c if c not in ("aggregate_type", "type_unsupported", "generic") else "std_call_unsupported"

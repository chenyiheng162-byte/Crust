"""IEEE-754 binary64 on u64 bit patterns, round to nearest even.

Only operations whose result Rust fixes bit for bit are here: + - * /, sqrt,
comparisons, negation, abs, casts and rounding to an integer. Every NaN has
the one encoding 0x7ff8000000000000: Rust leaves sign and payload of a NaN
open, so functions that look at them (to_bits, copysign, signum) stay blocked. powi, powf, exp, ln and the trigonometric functions have
no specified precision and stay blocked.

Internal form: a significand `g` whose bit 62 stands for biased exponent
`x - 5000`; bit 0 is sticky. rt_fnp normalizes, rounds and packs it.
"""
import struct

QNAN = 0x7FF8000000000000
INF = 0x7FF0000000000000
SIGN = 1 << 63
H52, H62 = 1 << 52, 1 << 62


def bits(f):
    v = struct.unpack("<Q", struct.pack("<d", f))[0]
    return QNAN if f != f else v


def neg(b):
    return QNAN if b % SIGN > INF else b ^ SIGN


def value(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def _fn(sig, body, ret="u64"):
    return f"fn {sig} -> {ret} {{\n{body}\n}}\n"


HELPERS = {
    "rt_fnan": _fn("rt_fnan(a: u64)", f"  (a % {SIGN}) > {INF}", "bool"),
    "rt_fmsb": _fn("rt_fmsb(g: u64)",
                   "  let a = if g >= 4294967296 { 32 } else { 0 };\n  let g1 = g / rt_pow2(a);\n"
                   "  let b = if g1 >= 65536 { 16 } else { 0 };\n  let g2 = g1 / rt_pow2(b);\n"
                   "  let c = if g2 >= 256 { 8 } else { 0 };\n  let g3 = g2 / rt_pow2(c);\n"
                   "  let d = if g3 >= 16 { 4 } else { 0 };\n  let g4 = g3 / rt_pow2(d);\n"
                   "  let e = if g4 >= 4 { 2 } else { 0 };\n  let g5 = g4 / rt_pow2(e);\n"
                   "  ((((a + b) + c) + d) + e) + (if g5 >= 2 { 1 } else { 0 })"),
    # round `g / 2^k` to nearest even
    "rt_frnd": _fn("rt_frnd(g: u64, k: u64)",
                   "  let p = rt_pow2(k);\n  let q = g / p;\n  let r = g % p;\n  let half = p / 2;\n"
                   "  if (r > half) || ((r == half) && ((q % 2) == 1)) { q + 1 } else { q }"),
    "rt_fpack": _fn("rt_fpack(s: u64, x: u64, g: u64)",
                    f"  let top = s * {SIGN};\n  if x >= 7047 {{ top + {INF} }} else {{\n"
                    f"    if x > 5000 {{ top + (((x - 5001) * {H52}) + rt_frnd(g, 10)) }} else {{\n"
                    "      if (5011 - x) > 63 { top } else { top + rt_frnd(g, 5011 - x) }\n    }\n  }"),
    "rt_fnp": _fn("rt_fnp(s: u64, x: u64, g: u64)",
                  f"  if g >= {SIGN} {{ rt_fpack(s, x + 1, (g / 2) + (if ((g % 2) == 1) && (((g / 2) % 2) == 0) {{ 1 }} else {{ 0 }})) }} else {{\n"
                  "    let k = 62 - rt_fmsb(g);\n    rt_fpack(s, x - k, g * rt_pow2(k))\n  }"),
    # normalized significand (bit 52 set) and its exponent + 5000, for a finite nonzero magnitude
    "rt_fsig": _fn("rt_fsig(m: u64)",
                   f"  if m >= {H52} {{ (m % {H52}) + {H52} }} else {{ m * rt_pow2(52 - rt_fmsb(m)) }}"),
    "rt_fexp": _fn("rt_fexp(m: u64)",
                   f"  if m >= {H52} {{ 5000 + (m / {H52}) }} else {{ 4949 + rt_fmsb(m) }}"),
    "rt_fjam": _fn("rt_fjam(g: u64, k: u64)",
                   "  if k > 63 { 1 } else {\n    let p = rt_pow2(k);\n    let q = g / p;\n"
                   "    if ((g % p) > 0) && ((q % 2) == 0) { q + 1 } else { q }\n  }"),
    "rt_fadd2": _fn("rt_fadd2(a: u64, b: u64)",           # finite, nonzero, |a| >= |b|
                    f"  let s = a / {SIGN};\n  let ma = a % {SIGN};\n  let mb = b % {SIGN};\n"
                    "  let x = rt_fexp(ma);\n  let ga = rt_fsig(ma) * 1024;\n"
                    "  let gb = rt_fjam(rt_fsig(mb) * 1024, x - rt_fexp(mb));\n"
                    f"  if s == (b / {SIGN}) {{ rt_fnp(s, x, ga + gb) }} else {{\n"
                    "    if ga == gb { 0 } else { rt_fnp(s, x, ga - gb) }\n  }"),
    "rt_fadd": _fn("rt_fadd(a: u64, b: u64)",
                   f"  let ma = a % {SIGN};\n  let mb = b % {SIGN};\n"
                   f"  if (ma > {INF}) || (mb > {INF}) {{ {QNAN} }} else {{\n"
                   f"    if ma == {INF} {{ if (mb == {INF}) && (a != b) {{ {QNAN} }} else {{ a }} }} else {{\n"
                   f"      if mb == {INF} {{ b }} else {{\n"
                   "        if mb == 0 { if ma == 0 { if a == b { a } else { 0 } } else { a } } else {\n"
                   "          if ma == 0 { b } else {\n"
                   "            if ma >= mb { rt_fadd2(a, b) } else { rt_fadd2(b, a) }\n"
                   "          }\n        }\n      }\n    }\n  }"),
    "rt_fneg": _fn("rt_fneg(a: u64)",
                   f"  if rt_fnan(a) {{ {QNAN} }} else {{ if a >= {SIGN} {{ a - {SIGN} }} else {{ a + {SIGN} }} }}"),
    "rt_fsub": _fn("rt_fsub(a: u64, b: u64)", "  rt_fadd(a, rt_fneg(b))"),
    "rt_fmul": _fn("rt_fmul(a: u64, b: u64)",
                   f"  let ma = a % {SIGN};\n  let mb = b % {SIGN};\n"
                   f"  let s = if (a >= {SIGN}) == (b >= {SIGN}) {{ 0 }} else {{ 1 }};\n"
                   f"  if (ma > {INF}) || (mb > {INF}) {{ {QNAN} }} else {{\n"
                   f"    if (ma == {INF}) || (mb == {INF}) {{ if (ma == 0) || (mb == 0) {{ {QNAN} }} else {{ (s * {SIGN}) + {INF} }} }} else {{\n"
                   f"      if (ma == 0) || (mb == 0) {{ s * {SIGN} }} else {{\n"
                   "        let ga = rt_fsig(ma) * 2048;\n        let gb = rt_fsig(mb) * 1024;\n"
                   "        let h = rt_mulhi(ga, gb);\n"
                   "        let g = if (rt_wmul_u64(ga, gb) > 0) && ((h % 2) == 0) { h + 1 } else { h };\n"
                   # bit 62 of h stands for biased exponent ea + eb - 1022
                   "        rt_fnp(s, (rt_fexp(ma) + rt_fexp(mb)) - 6022, g)\n"
                   "      }\n    }\n  }"),
    "rt_fdiv": _fn("rt_fdiv(a: u64, b: u64)",
                   f"  let ma = a % {SIGN};\n  let mb = b % {SIGN};\n"
                   f"  let s = if (a >= {SIGN}) == (b >= {SIGN}) {{ 0 }} else {{ 1 }};\n"
                   f"  if (ma > {INF}) || (mb > {INF}) {{ {QNAN} }} else {{\n"
                   f"    if ma == {INF} {{ if mb == {INF} {{ {QNAN} }} else {{ (s * {SIGN}) + {INF} }} }} else {{\n"
                   f"      if mb == {INF} {{ s * {SIGN} }} else {{\n"
                   f"        if mb == 0 {{ if ma == 0 {{ {QNAN} }} else {{ (s * {SIGN}) + {INF} }} }} else {{\n"
                   f"          if ma == 0 {{ s * {SIGN} }} else {{\n"
                   "            let ga = rt_fsig(ma) * 1024;\n            let gb = rt_fsig(mb);\n"
                   f"            let q = muldiv(ga, {H52}, gb);\n"
                   f"            let g = if (rt_wmul_u64(q, gb) != rt_wmul_u64(ga, {H52})) && ((q % 2) == 0) {{ q + 1 }} else {{ q }};\n"
                   "            rt_fnp(s, (rt_fexp(ma) + 6023) - rt_fexp(mb), g)\n"
                   "          }\n        }\n      }\n    }\n  }"),
    # largest r with r * r <= (h, l), bit by bit
    "rt_fisq": _fn("rt_fisq(h: u64, l: u64, r: u64, k: u64)",
                   "  let t = r + rt_pow2(k);\n"
                   "  let n = if rt_lt128(h, l, rt_mulhi(t, t), rt_wmul_u64(t, t)) { r } else { t };\n"
                   "  if k == 0 { n } else { rt_fisq(h, l, n, k - 1) }"),
    # radicand = significand * 2^58 (even exponent) or 2^59 (odd), as two limbs
    "rt_fsqrt": _fn("rt_fsqrt(a: u64)",
                    f"  let m = a % {SIGN};\n  if m == 0 {{ a }} else {{\n"
                    f"    if (m > {INF}) || (a >= {SIGN}) {{ {QNAN} }} else {{\n"
                    f"      if m == {INF} {{ a }} else {{\n"
                    "        let e = rt_fexp(m) + 1;\n        let odd = e % 2;\n"
                    "        let g = rt_fsig(m) * 64;\n"
                    "        let h = g / rt_pow2(12 - odd);\n        let l = (g % rt_pow2(12 - odd)) * rt_pow2(52 + odd);\n"
                    "        let r = rt_fisq(h, l, 0, 55);\n"
                    "        let exact = (rt_mulhi(r, r) == h) && (rt_wmul_u64(r, r) == l);\n"
                    "        rt_fpack(0, ((e - odd) / 2) + 3011, (r * 128) + (if exact { 0 } else { 1 }))\n"
                    "      }\n    }\n  }"),
    "rt_feq": _fn("rt_feq(a: u64, b: u64)",
                  f"  if rt_fnan(a) || rt_fnan(b) {{ false }} else {{ (a == b) || (((a % {SIGN}) == 0) && ((b % {SIGN}) == 0)) }}", "bool"),
    "rt_flt": _fn("rt_flt(a: u64, b: u64)",
                  f"  if (rt_fnan(a) || rt_fnan(b)) || rt_feq(a, b) {{ false }} else {{\n"
                  f"    if a >= {SIGN} {{ if b >= {SIGN} {{ b < a }} else {{ true }} }} else {{ if b >= {SIGN} {{ false }} else {{ a < b }} }}\n  }}", "bool"),
    "rt_ffrom": _fn("rt_ffrom(s: u64, m: u64)", "  if m == 0 { 0 } else { rt_fnp(s, 6085, m) }"),
    # integer part of |a|, saturating at u64::MAX; NaN gives 0
    "rt_fmag": _fn("rt_fmag(a: u64)",
                   f"  let m = a % {SIGN};\n  let e = m / {H52};\n  if (m > {INF}) || (e < 1023) {{ 0 }} else {{\n"
                   "    if e > 1086 { U64_MAX } else {\n      let g = rt_fsig(m);\n"
                   "      if e >= 1075 { g * rt_pow2(e - 1075) } else { g / rt_pow2(1075 - e) }\n    }\n  }"),
    "rt_ftrunc": _fn("rt_ftrunc(a: u64)",
                     f"  let m = a % {SIGN};\n  let e = m / {H52};\n  if m > {INF} {{ {QNAN} }} else {{\n"
                     "    if e >= 1075 { a } else {\n"
                     "      if e < 1023 { a - m } else { a - (a % rt_pow2(1075 - e)) }\n    }\n  }"),
    "rt_ffloor": _fn("rt_ffloor(a: u64)",
                     f"  let t = rt_ftrunc(a);\n  if (a < {SIGN}) || (rt_fnan(a) || (t == a)) {{ t }} else {{ rt_fsub(t, {bits(1.0)}) }}"),
    "rt_fceil": _fn("rt_fceil(a: u64)",
                    f"  let t = rt_ftrunc(a);\n  if (a >= {SIGN}) || (rt_fnan(a) || (t == a)) {{ t }} else {{ rt_fadd(t, {bits(1.0)}) }}"),
    # half away from zero; a - trunc(a) is exact
    "rt_fround": _fn("rt_fround(a: u64)",
                     f"  let t = rt_ftrunc(a);\n  if (a % {SIGN}) >= {INF} {{ t }} else {{\n"
                     f"    if (rt_fsub(a, t) % {SIGN}) >= {bits(0.5)} {{ rt_fadd(t, {bits(1.0)} + (a - (a % {SIGN}))) }} else {{ t }}\n  }}"),
}

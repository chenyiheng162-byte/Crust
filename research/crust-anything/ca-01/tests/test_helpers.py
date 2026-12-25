"""Every runtime helper against Python integers and floats."""
import itertools
import math
import random
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[3])]
from compiler import ast_nodes as A  # noqa: E402
from compiler import interp  # noqa: E402
from lowering import emit, ops, softfloat as sf  # noqa: E402

M = (1 << 64) - 1
UN, SI = (8, 16, 32, 64), (8, 16, 32, 64)
KINDS_U = ("chk", "wadd", "wsub", "wmul", "oadd", "osub", "omul", "shl", "rotl", "pow", "foldadd", "foldmul")
KINDS_I = ("lt", "mag", "neg", "oadd", "osub", "omul", "cadd", "csub", "cmul", "div", "rem", "shr", "pow", "foldadd", "foldmul")
KINDS_128 = ("pow", "foldadd", "foldmul")


def all_names():
    out = list(ops.FIXED) + list(sf.HELPERS) + ["rt_popcnt_u64", "rt_bitlen_u64", "rt_tz_u64"]
    out += [f"rt_{k}_u{b}" for k in KINDS_U for b in UN] + [f"rt_{k}_i{b}" for k in KINDS_I for b in SI]
    out += [f"rt_{k}{x}_{t}" for k in KINDS_128 for x in "hl" for t in ("u128", "i128")]
    return out


def signed(v, b):
    return v - (1 << b) if v >> (b - 1) else v


class Helpers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.setrecursionlimit(20000)
        text = emit.helpers_for(" ".join(all_names()))
        module = interp.load_module(text)
        cls.fns = {f.name: f for f in module.items if isinstance(f, A.FnDecl)}
        cls.rng = random.Random(512)

    def call(self, name, *args):
        try:
            return interp._call_fn(self.fns, self.fns[name], list(args))
        except interp.CrustTrap:
            return "trap"

    def values(self, b, n=12):
        s = {0, 1, 2, 3, (1 << b) - 1, (1 << b) - 2, 1 << (b - 1), (1 << (b - 1)) - 1, (1 << (b - 1)) + 1}
        while len(s) < 9 + n:
            s.add(self.rng.getrandbits(self.rng.randint(1, b)))
        return sorted(s)

    def test_fixed_width(self):
        for b in UN:
            m = (1 << b) - 1
            for x, y in itertools.product(self.values(b), repeat=2):
                for op, r in (("add", x + y), ("sub", x - y), ("mul", x * y)):
                    self.assertEqual(self.call(f"rt_w{op}_u{b}", x, y), r & m, (op, b, x, y))
                    self.assertEqual(self.call(f"rt_o{op}_u{b}", x, y), not 0 <= r <= m, (op, b, x, y))
                sx, sy = signed(x, b), signed(y, b)
                self.assertEqual(self.call(f"rt_lt_i{b}", x, y), sx < sy)
                for op, r in (("add", sx + sy), ("sub", sx - sy), ("mul", sx * sy)):
                    bad = not -(1 << (b - 1)) <= r < 1 << (b - 1)
                    self.assertEqual(self.call(f"rt_o{op}_i{b}", x, y), bad, (op, b, sx, sy))
                    self.assertEqual(self.call(f"rt_c{op}_i{b}", x, y), "trap" if bad else r & m, (op, b, sx, sy))
                if y:
                    q = ops.tdiv(sx, sy)
                    self.assertEqual(self.call(f"rt_div_i{b}", x, y), q & m, (b, sx, sy))
                    self.assertEqual(self.call(f"rt_rem_i{b}", x, y), (sx - q * sy) & m, (b, sx, sy))
                self.assertEqual(self.call(f"rt_and{b}", x, y), x & y)
            for x in self.values(b):
                self.assertEqual(self.call(f"rt_neg_i{b}", x), -x & m)
                self.assertEqual(self.call(f"rt_mag_i{b}", x), abs(signed(x, b)))
                for k in range(b):
                    self.assertEqual(self.call(f"rt_shl_u{b}", x, k), (x << k) & m)
                    self.assertEqual(self.call(f"rt_shr_i{b}", x, k), (signed(x, b) >> k) & m)
                    self.assertEqual(self.call(f"rt_rotl_u{b}", x, k), ((x << k) | (x >> (b - k))) & m)
            for x in self.values(64):
                self.assertEqual(self.call(f"rt_chk_u{b}", x), x if x <= m else "trap")

    def test_bits(self):
        for x in self.values(64, 60):
            self.assertEqual(self.call("rt_popcnt_u64", x), bin(x).count("1"))
            self.assertEqual(self.call("rt_bitlen_u64", x), x.bit_length())
            if x:
                self.assertEqual(self.call("rt_tz_u64", x), (x & -x).bit_length() - 1)
                self.assertEqual(self.call("rt_fmsb", x), x.bit_length() - 1)
        self.assertEqual(self.call("rt_pow2", 64), "trap")

    def test_128(self):
        vs = self.values(128, 14) + [M, M + 1, M << 64, 1 << 127]
        sp = lambda v: ((v & ((1 << 128) - 1)) >> 64, v & M)
        for x, y in itertools.product(vs, repeat=2):
            a, sx, sy = (*sp(x), *sp(y)), signed(x, 128), signed(y, 128)
            for op, r, s in (("add", x + y, sx + sy), ("sub", x - y, sx - sy), ("mul", x * y, sx * sy)):
                self.assertEqual((self.call(f"rt_w{op}h", *a), self.call(f"rt_w{op}_u64", a[1], a[3])), sp(r), (op, x, y))
                self.assertEqual(self.call(f"rt_o{op}u128", *a), not 0 <= r < 1 << 128, (op, x, y))
                self.assertEqual(self.call(f"rt_o{op}i128", *a), not -(1 << 127) <= s < 1 << 127, (op, sx, sy))
            self.assertEqual(self.call("rt_lt128", *a), x < y)
            if y:
                self.assertEqual((self.call("rt_divhu128", *a), self.call("rt_divlu128", *a)), sp(x // y), (x, y))
                self.assertEqual((self.call("rt_remhu128", *a), self.call("rt_remlu128", *a)), sp(x % y), (x, y))
        for x in vs:
            self.assertEqual((self.call("rt_magh", *sp(x)), self.call("rt_magl", *sp(x))), sp(abs(signed(x, 128))))

    def test_pow_and_folds(self):
        for t, b, s in [(f"{k}{b}", b, k == "i") for k in "ui" for b in (8, 32, 64, 128)]:
            lo, hi = (-(1 << (b - 1)), (1 << (b - 1)) - 1) if s else (0, (1 << b) - 1)
            enc = lambda v: v & ((1 << b) - 1)
            fit = lambda v: enc(v) if lo <= v <= hi else "trap"
            def run(kind, *args):
                if b < 128:
                    return self.call(f"rt_{kind}_{t}", *args)
                flat = [w for v, wide in args for w in ((v >> 64, v & M) if wide else (v,))]
                h, l = (self.call(f"rt_{kind}{x}_{t}", *flat) for x in "hl")
                self.assertEqual(h == "trap", l == "trap")
                return h if h == "trap" else (h << 64) | l
            w = (lambda v: (enc(v), True)) if b == 128 else enc
            n = (lambda v: (v, False)) if b == 128 else (lambda v: v)
            for base in range(-5 if s else 0, 12):
                for e in list(range(12)) + [31, 63, 64, 127, 128]:
                    self.assertEqual(run("pow", w(base), n(e), w(1)), fit(base ** e), (t, base, e))
            for a in range(-6 if s else 0, 8):
                for c in range(a, a + 40, 3):
                    if c <= hi:
                        self.assertEqual(run("foldadd", w(a), w(c), w(0)), self.fold(a, c, 0, lambda p, q: p + q, fit))
                        self.assertEqual(run("foldmul", w(a), w(c), w(1)), self.fold(a, c, 1, lambda p, q: p * q, fit))

    @staticmethod
    def fold(a, c, acc, f, fit):
        r = fit(acc)
        for i in range(a, c + 1):
            acc = f(acc, i)
            r = fit(acc)
            if r == "trap":
                return r
        return r

    def floats(self, n):
        rng, out = self.rng, []
        special = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, 5e-324, -5e-324, 2.2250738585072014e-308, 2.225073858507201e-308,
                   1.7976931348623157e308, math.inf, -math.inf, math.nan, 4503599627370495.5, 9007199254740991.0, 0.49999999999999994]
        for _ in range(n):
            k = rng.randrange(6)
            out.append(sf.bits(rng.choice(special) if k == 0 else sf.value(rng.getrandbits(64)) if k == 1 else rng.uniform(-1e3, 1e3) if k == 2
                               else float(rng.randint(-1 << 54, 1 << 54)) if k == 3 else math.ldexp(rng.getrandbits(53), rng.randint(-1127, -1000)) if k == 4
                               else sf.value((rng.randint(1000, 1050) << 52) | (rng.getrandbits(6) << rng.randrange(47)))))
        return out

    def test_soft_float(self):
        def div(x, y):
            if y == 0:
                return math.nan if x == 0 or x != x else math.copysign(math.inf, x) * math.copysign(1.0, y)
            return x / y
        n = 6000
        for a, b in zip(self.floats(n), self.floats(n)):
            x, y = sf.value(a), sf.value(b)
            if self.rng.random() < 0.2 and abs(x) < 1e300:         # near cancellation and ties
                b = sf.bits(-x * (1 + self.rng.randint(-3, 3) * 2.0 ** -52))
                y = sf.value(b)
            for op, r in (("add", x + y), ("sub", x - y), ("mul", x * y), ("div", div(x, y))):
                self.assertEqual(self.call("rt_f" + op, a, b), sf.bits(r), (op, x, y))
            self.assertEqual(self.call("rt_flt", a, b), x < y, (x, y))
            self.assertEqual(self.call("rt_feq", a, b), x == y, (x, y))
            self.assertEqual(self.call("rt_fneg", a), sf.bits(-x))
            self.assertEqual(self.call("rt_fnan", a), x != x)

    def test_soft_float_unary(self):
        for a in self.floats(4000):
            x = sf.value(a)
            root = math.nan if x < 0 or x != x else math.sqrt(x)
            self.assertEqual(self.call("rt_fsqrt", a), sf.bits(root), x)
            fin = math.isfinite(x)
            for name, f in (("trunc", math.trunc), ("floor", math.floor), ("ceil", math.ceil)):
                r = math.copysign(float(f(x)), x) if fin else x
                self.assertEqual(self.call("rt_f" + name, a), sf.bits(r), (name, x))
            if fin:
                t = math.trunc(x)
                r = float(t + (1 if x > 0 else -1)) if abs(x - t) >= 0.5 else float(t)
                self.assertEqual(self.call("rt_fround", a), sf.bits(math.copysign(r, x)), x)
            self.assertEqual(self.call("rt_fmag", a), 0 if x != x else min(M, int(abs(x))) if fin else M, x)
        for v in self.values(64, 400):
            self.assertEqual(self.call("rt_ffrom", 0, v), sf.bits(float(v)), v)
            self.assertEqual(self.call("rt_ffrom", 1, v), sf.bits(-float(v)) if v else 0, v)

    def test_every_helper_is_reachable_by_name(self):
        self.assertEqual({n for n in self.fns if n.startswith("rt_")}, set(self.fns))
        with self.assertRaises(ops.Reject):
            ops.helper_source("rt_nonsense_u64")


if __name__ == "__main__":
    unittest.main()

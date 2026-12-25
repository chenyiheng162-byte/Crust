"""Seeded random Rust functions for the translator: nested loops with labels, shadowing,
early return, assignments inside operands, mixed-width shifts and casts, `&mut` calls."""
import random

from lowering.ops import BITS, SIGNED

INTS = [t for t in BITS if t != "char"]


class Gen:
    def __init__(self, seed):
        self.r, self.fns, self.n = random.Random(seed), [], 0

    def ty(self):
        return self.r.choice(INTS + ["u8", "i8", "i32", "u32", "u64", "i64", "bool"])

    def fresh(self):
        self.n += 1
        return f"v{self.n}"

    def lit(self, t):
        if t == "bool":
            return self.r.choice(["true", "false"])
        b, s = BITS[t], t in SIGNED
        hi, lo = (1 << (b - s)) - 1, -(1 << (b - 1)) if s else 0
        v = self.r.choice([0, 1, 2, 3, 7, 10, hi, hi - 1, lo, lo + 1, self.r.randint(0, 100), -1 if s else 5])
        return f"{t}::MIN" if s and v == lo else f"({v}{t})" if v < 0 else f"{v}{t}"

    def var(self, t, mutable=False):
        names = {}
        for n, (ty, m) in self.scope:       # a later name shadows an earlier one
            names[n] = (ty, m)
        hits = [n for n, (ty, m) in names.items() if ty == t and (m or not mutable)]
        return self.r.choice(hits) if hits else None

    def expr(self, t, d):
        r = self.r
        if d <= 0 or r.random() < 0.15:
            return (self.var(t) if r.random() < 0.8 else None) or self.lit(t)
        k = r.random()
        if k < 0.07:
            return f"(if {self.expr('bool', d - 1)} {{ {self.expr(t, d - 1)} }} else {{ {self.expr(t, d - 1)} }})"
        if k < 0.13 and self.var(t, True):
            v = self.var(t, True)
            return f"({{ {v} = {self.expr(t, d - 1)}; {v} }})"
        if k < 0.2:
            fs = [f for f in self.fns if f[2] == t]
            if fs:
                name, params, _ = r.choice(fs)
                args = []
                for p, m in params:
                    v = self.var(p, True) if m else None
                    if m and (v is None or f"&mut {v}" in args):
                        return self.lit(t)
                    args.append(f"&mut {v}" if m else self.expr(p, d - 1))
                # rustc refuses an argument that reads a variable already borrowed: bind the values first
                binds, use = "", []
                for a in args:
                    if a.startswith("&mut "):
                        use.append(a)
                    else:
                        x = self.fresh()
                        binds += f"let {x} = {a}; "
                        use.append(x)
                return f"({{ {binds}{name}({', '.join(use)}) }})"
        if t == "bool":
            if k < 0.6:
                u = r.choice(INTS)
                return f"({self.expr(u, d - 1)} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {self.expr(u, d - 1)})"
            if k < 0.9:
                return f"({self.expr(t, d - 1)} {r.choice(['&&', '||', '&', '|', '^'])} {self.expr(t, d - 1)})"
            return f"(!{self.expr(t, d - 1)})"
        if k < 0.36:
            u = r.choice(INTS + ["bool"])
            return f"({self.expr(u, d - 1)} as {t})"
        if k < 0.46:
            u = r.choice(INTS) if BITS[t] < 128 else None
            amount = f"({self.expr(u, d - 1)} & {r.choice([7, 15, 31, BITS[t] - 1])})" if u and r.random() < 0.8 else \
                self.expr(u, 0) if u else str(r.randrange(BITS[t]))
            return f"({self.expr(t, d - 1)} {'<<' if t == 'i128' else r.choice(['<<', '>>'])} {amount})"
        if k < 0.52:
            return f"(!{self.expr(t, d - 1)})" if t not in SIGNED or r.random() < 0.6 else f"(-({self.expr(t, d - 1)} / 2{t}))"
        if k < 0.68:
            m = r.choice(["wrapping_add", "wrapping_sub", "wrapping_mul", "saturating_add", "saturating_sub", "saturating_mul", "min", "max"])
            return f"({self.expr(t, d - 1)}).{m}({self.expr(t, d - 1)})"
        if k < 0.78:
            return f"({self.expr(t, d - 1)} {r.choice(['/', '%'])} ({self.expr(t, d - 1)} | 1))"
        op = r.choice(["+", "-", "*", "&", "|", "^"])
        if op in "+-*" and r.random() < 0.85:       # keep most checked arithmetic near its limits, not past them
            return f"(({self.expr(t, d - 1)} / 4{t}) {op} ({self.expr(t, d - 1)} & {1 if op == '*' else 3}{t}))"
        return f"({self.expr(t, d - 1)} {op} {self.expr(t, d - 1)})"

    def block(self, depth, labels):
        mark, out = len(self.scope), []
        for _ in range(self.r.randint(1, 4)):
            out.append(self.stmt(depth, labels))
        del self.scope[mark:]
        return " ".join(out)

    def stmt(self, depth, labels):
        r, k = self.r, self.r.random()
        if k < 0.3:
            t = self.ty()
            e = self.expr(t, 2)
            n = r.choice(self.scope)[0] if r.random() < 0.25 else self.fresh()
            if n in self.locked:
                n = self.fresh()
            self.scope.append((n, (t, True)))
            return f"let mut {n}: {t} = {e};"
        if k < 0.6:
            t = self.ty()
            v = self.var(t, True)
            if not v:
                return ""
            if t != "bool" and r.random() < 0.5:
                op = r.choice(["+", "-", "*", "^", "&", "|", "/", "%"])
                tame = {"+": " & 1", "-": " & 1", "*": " & 1", "/": " | 1", "%": " | 1"}.get(op, "")
                return f"{v} {op}= {self.expr(t, 2)}{tame};"
            return f"{v} = {self.expr(t, 2)};"
        if k < 0.72 or depth <= 0:
            return f"if {self.expr('bool', 2)} {{ {self.block(depth - 1, labels) if depth > 0 else ''} }} else {{ {self.block(depth - 1, labels) if depth > 0 else ''} }}"
        if k < 0.77:
            return f"if {self.expr('bool', 2)} {{ return {self.expr(self.ret, 1)}; }}"
        if k < 0.83 and labels:
            return f"if {self.expr('bool', 1)} {{ {r.choice(['break', 'continue'])} {r.choice(labels)}; }}"
        label, c = f"'l{self.fresh()}", self.fresh()
        self.locked.add(c)
        if k < 0.92:
            t = r.choice(INTS)
            hi = f"{t}::MAX"
            rng = r.choice([f"0{t}..{r.randint(0, 5)}", f"0{t}..={r.randint(0, 4)}", f"({hi} - {r.randint(0, 3)})..={hi}", f"({hi} - 3)..{hi}",
                            f"{t}::MIN..={t}::MIN + 2", f"3{t}..={r.randint(0, 5)}"])
            rng = f"({rng}).rev()" if r.random() < 0.3 else rng
            self.scope.append((c, (t, False)))
            body = self.block(depth - 1, labels + [label])
            self.scope.pop()
            return f"{label}: for {c} in {rng} {{ acc = acc.wrapping_mul(31) ^ ({c} as u64); {body} }}"
        body = self.block(depth - 1, labels + [label])
        return f"let mut {c} = 0u8; {label}: while {c} < {r.randint(1, 5)} && {self.expr('bool', 1)} {{ {c} += 1; acc = acc.wrapping_mul(7) ^ ({c} as u64); {body} }}"

    def fn(self, name):
        self.n, self.locked = 0, set()
        self.ret = self.ty()
        params = [(self.ty(), self.r.random() < 0.2) for _ in range(self.r.randint(1, 4))]
        self.scope = [(f"p{i}", (t, not m)) for i, (t, m) in enumerate(params) if not m]
        copies = ""
        for i, (t, m) in enumerate(params):
            if m:                       # work on a copy, write it back at the end
                copies += f"let mut q{i} = *p{i}; "
                self.scope.append((f"q{i}", (t, True)))
        mark = len(self.scope)
        body = " ".join(self.stmt(2, []) for _ in range(self.r.randint(2, 6)))
        last = self.expr(self.ret, 3)
        back = " ".join(f"*p{i} = {self.expr(t, 2)};" for i, (t, m) in enumerate(params) if m)
        del self.scope[mark:]
        sig = ", ".join(f"p{i}: &mut {t}" if m else f"mut p{i}: {t}" for i, (t, m) in enumerate(params))
        self.fns = (self.fns + [(name, params, self.ret)])[-12:]
        mix = "(acc % 2 == 1)" if self.ret == "bool" else f"(acc as {self.ret})"      # the order of iterations shows in the result
        return (f"pub fn {name}({sig}) -> {self.ret} {{ let mut acc = 0u64; {copies}{body} "
                f"let out: {self.ret} = {last}; {back} out ^ {mix} }}\n")


def source(seed, count):
    g = Gen(seed)
    return "".join(g.fn(f"r{i}") for i in range(count))

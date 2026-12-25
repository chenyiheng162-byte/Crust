"""MIR control-flow graph -> Crust functions.

Crust has no loops and no mutation. Each basic block that several edges reach
(loop headers, joins) becomes a function whose parameters are the locals live
on entry; every other block is emitted inline in its only predecessor. A jump
is a call in tail position, so break, continue and early return need no
special case: they are edges, taken from rustc.

A result that flattens to k scalars yields k functions, `f__r0` .. `f__r{k-1}`,
one per scalar. All of them keep every operation that can trap, so each one
traps exactly when the Rust function panics.
"""
import re

from . import shapes, std
from . import softfloat as sf
from .mir import Place, Reject, is_terminator, parse_place, split_call, split_top, successors, try_place
from .ops import BINOP, BITS, CMP, Ops, S, SIGNED, crust_str, helper_source, mk
from .shapes import (Enum, MutRef, Opaque, Tup, build, fields, filler, flatten, leaf_types, leaves,
                     payload, shape, variant)

IDENT = re.compile(r'"(?:\\.|[^"\\])*"|[A-Za-z_]\w*')
PANICS = re.compile(r"^(core::panicking::(panic|panic_fmt|panic_nounwind|assert_failed|unreachable_display|panic_explicit)"
                    r"|std::rt::(panic_fmt|begin_panic)|std::rt::panic_display|core::panicking::panic_display"
                    r"|core::option::(unwrap_failed|expect_failed))(::<.*>)?$")
CONST_STEPS = 200000


def mangle(path):
    """Rust path -> Crust function name. lower.py checks that no two paths collide."""
    path = re.sub(r"<impl at \S*?(\w+)\.rs:(\d+):.*?>", r"impl_\1_\2", path)
    return "__".join(re.sub(r"\W", "_", p) for p in path.split("::"))


def unescape(lit):
    """Rust debug-escaped string or char body -> text."""
    def one(m):
        e = m[1]
        if e[0] == "u":
            return chr(int(e[2:-1], 16))
        if e[0] == "x":
            return chr(int(e[1:], 16))
        table = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", "'": "'", '"': '"'}
        if e not in table:
            raise Reject("mir_syntax", lit[:40])
        return table[e]
    return re.sub(r"\\(u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)", one, lit)


class Program:
    """All bodies of the dump, plus the constant evaluator."""

    def __init__(self, bodies, statics=None):
        self.statics = statics or {}
        self.fns, self.consts, dup = {}, {}, set()
        for b in bodies:
            if b.kind == "bad":
                continue
            table = self.fns if b.kind == "fn" else self.consts
            if b.kind == "fn" and b.ctfe:
                continue
            if b.path in table:
                dup.add(b.path)
            table[b.path] = b
        self.ambiguous = dup
        self.aliases = {}              # public path of a method -> path of its MIR body
        self.const_cache, self.busy = {}, set()
        self.closures = {}             # closure type -> path of its body
        shapes._cache.clear()
        shapes.CLOSURES.clear()
        for path, b in self.fns.items():
            if re.search(r"::\{closure#\d+\}$", path) and b.args:
                m = re.fullmatch(r"(?:&mut |&)?(\{closure@.*\})", b.args[0][1])
                if m:
                    self.closures[m[1]] = path
        for b in self.fns.values():
            self.captures(b)

    @staticmethod
    def captures(b):
        """Captured types of each closure, from the literal that builds it."""
        for m in re.finditer(r" = (\{closure@[^}]*\})(?: \{ (.*) \})?;", b.text):
            types = []
            for part in split_top(m[2] or ""):
                x = re.fullmatch(r"\w+: (?:move|copy) (_\d+)", part)
                types.append(b.locals.get(x[1], "?") if x else "?")
            shapes.CLOSURES[m[1]] = tuple(types)
        for t in b.locals.values():
            if re.fullmatch(r"\{closure@[^}]*\}", t) and (" = " + t) not in b.text:
                shapes.CLOSURES.setdefault(t, ())      # captures nothing: never written in MIR

    def keeps_state(self, ctype):
        """Does the closure write to what it captured by value?  rustc types every
        closure passed as FnMut with `&mut self`, so the statements decide."""
        body = self.fns.get(self.closures.get(ctype))
        if body is None or not body.args[0][1].startswith("&mut "):
            return False
        read = r"(?:copy|deref_copy|&) ?\(+\*_1\)\.\d+: "
        for s in (s for b in body.blocks.values() for s in b):
            if re.search(r"(?<!\w)_1(?!\w)", re.sub(read, "", s)):
                return True              # anything but a plain read of a captured value
        return False

    def find(self, callee):
        return self.fns.get(callee) or self.fns.get(self.aliases.get(callee))

    def name_of(self, callee):
        return callee if callee in self.fns else self.aliases.get(callee, callee)

    def const(self, path):
        head, sep, n = path.rpartition("::promoted[")
        if sep and path not in self.consts:
            path = self.aliases.get(head, head) + sep + n
        if path in self.const_cache:
            r = self.const_cache[path]
            if isinstance(r, Reject):
                raise Reject(r.code, r.detail)
            return r
        b = self.consts.get(path)
        if b is None or path in self.ambiguous or b.mutable:
            raise Reject("const_unresolved", path[:90])
        if path in self.busy:
            raise Reject("const_unresolved", path[:90])
        self.busy.add(path)
        try:
            w = ConstWalk(self, b)
            v = w.operand(b.simple) if b.simple is not None else w.run()
            r = (shape(b.ret), v)
        except Reject as exc:
            r = exc
        self.busy.discard(path)
        self.const_cache[path] = r
        if isinstance(r, Reject):
            raise Reject(r.code, r.detail)
        return r


class Walk(Ops):
    """Symbolic execution of one body; subclasses decide what a jump does."""

    def __init__(self, prog, body):
        self.prog, self.body = prog, body
        self.count = 0
        self.env = {}
        self.out = None
        self.helpers = set()

    # ---- hooks used by Ops and std
    def h(self, name):
        self.helpers.add(name)
        return name

    def let(self, expr, hint, trap=False):
        if re.fullmatch(r"\w+", expr):
            return expr
        self.count += 1
        n = f"{hint}_{self.count}"
        self.out.append(["let", n, expr, trap])
        return n

    def stmt(self, text):
        self.out.append(["do", text])

    def require(self, cond):
        """Panic unless cond."""
        if cond.const:
            if not cond.pat:
                self.stmt("assert(false)")
            return
        self.stmt(f"assert({cond.x})")

    def atom(self, s):
        """Name a boolean expression so that it is evaluated once."""
        if s.const or re.fullmatch(r"\w+", s.x):
            return s
        return S("bool", (self.let(s.x, "c"),))

    def select(self, c, a, b, ty, hint="sel"):
        if c.const:
            return a if c.pat else b
        c = self.atom(c)
        fa, fb = flatten(a, ty), flatten(b, ty)
        names = [x if x == y else self.let(f"if {c.x} {{ {x} }} else {{ {y} }}", hint) for (_, x), (_, y) in zip(fa, fb)]
        return build(ty, iter(names))

    # ---- types
    def lty(self, local):
        return shape(self.body.locals[local])

    def place_ty(self, p):
        ty = self.lty(p.local)
        for step in p.proj:
            if step[0] == "deref" and ty.kind == "mutref":
                ty = shape(ty.name[5:])
            elif step[0] == "variant":
                k = [v[0] for v in ty.sub].index(step[1]) if ty.kind == "enum" else self.no("aggregate_type", ty.name)
                ty = ("variant", ty, k)
            elif step[0] == "field":
                ty = ty[1].sub[ty[2]][1][step[1]] if isinstance(ty, tuple) else \
                    ty.sub[step[1]] if ty.kind in ("tuple", "struct") else self.no("aggregate_type", ty.name)
                if shape(step[2]) != ty:           # rustc prints the field type; it must agree
                    self.no("internal", f"field type {step[2]} is not {ty.name}")
            elif step[0] in ("index", "const"):
                ty = ty.sub[0] if ty.kind == "array" else self.no("slice", ty.name)
        return ty

    def no(self, code, detail=""):
        raise Reject(code, detail)

    # ---- places
    def resolve(self, p):
        """Remove derefs: follow static &mut aliases, drop shared ones."""
        local, proj = p.local, ()
        for step in p.proj:
            if step[0] == "deref":
                v = self.get(local, proj)
                if isinstance(v, MutRef):
                    local, proj = v.place.local, v.place.proj
                continue
            if step[0] == "index":
                i = self.env.get(step[1])
                if i is None:
                    self.no("internal", "index before definition")
                step = ("const", i.pat) if i.const else ("dyn", i.x)
            proj += (step,)
        return Place(local, proj)

    def get(self, local, proj):
        if local not in self.env and self.zero_sized(local):
            return Tup(())                 # rustc never writes zero-sized locals
        if local not in self.env:
            self.no("read_of_uninitialized", local)
        v, i = self.env[local], 0
        while i < len(proj):
            step = proj[i]
            if isinstance(v, (Opaque, MutRef)):
                self.no("not_storable", self.body.locals.get(local, "")[:90])
            if step[0] == "variant":
                k = [x[0] for x in v.ty.sub].index(step[1])
                v = payload(v, k)[proj[i + 1][1]]
                i += 2
                continue
            if step[0] in ("field", "const"):
                if not isinstance(v, Tup) or step[1] >= len(v.items):
                    self.no("internal", f"projection {step}")
                v = v.items[step[1]]
            elif step[0] == "dyn":
                return self.get_dyn(local, proj, i, v)
            else:
                self.no("internal", f"projection {step}")
            i += 1
        return v

    def zero_sized(self, local):
        ty = shape(self.body.locals[local])
        return ty.kind == "struct" and not ty.sub

    def get_dyn(self, local, proj, i, arr):
        """Array read at a run-time index already checked against the length."""
        ty = self.sub_ty(self.lty(local), proj[:i])
        el, idx = ty.sub[0], proj[i][1]
        cols = [flatten(x, el) for x in arr.items]
        names = []
        for k in range(len(cols[0])):
            arms = ", ".join(f"{j} => {c[k][1]}" for j, c in enumerate(cols))
            names.append(self.let(f'match {idx} {{ {arms}, _ => trap("index out of bounds") }}', "elem"))
        v = build(el, iter(names))
        rest = proj[i + 1:]
        if not rest:
            return v
        self.env["%tmp"] = v
        self.body.locals["%tmp"] = el.name
        return self.get("%tmp", rest)

    @staticmethod
    def sub_ty(ty, proj):
        for step in proj:
            if step[0] == "variant":
                ty = ("variant", ty, [v[0] for v in ty.sub].index(step[1]))
            elif step[0] == "field":
                ty = ty[1].sub[ty[2]][1][step[1]] if isinstance(ty, tuple) else ty.sub[step[1]]
            else:
                ty = ty.sub[0]
        return ty

    def put(self, p, val):
        p = self.resolve(p)
        if not p.proj:
            self.env[p.local] = val
            return
        if p.local not in self.env:
            filler(self.lty(p.local))   # `let t; t[0] = ..`: borrowck rules out reads of the rest
        self.env[p.local] = self._put(self.env[p.local], self.lty(p.local), p.proj, val)

    def _put(self, v, ty, proj, val):
        if not proj:
            return val
        step = proj[0]
        if step[0] == "variant":
            k = [x[0] for x in ty.sub].index(step[1])
            pl = list(payload(v, k))
            j = proj[1][1]
            pl[j] = self._put(pl[j], ty.sub[k][1][j], proj[2:], val)
            return Enum(v.ty, v.tag, v.payload[:k] + (tuple(pl),) + v.payload[k + 1:])
        if not isinstance(v, Tup):
            self.no("internal", "write projection")
        items, ts = list(v.items), fields(ty)
        if step[0] in ("field", "const"):
            if step[1] >= len(items):
                self.no("internal", "write index")
            items[step[1]] = self._put(items[step[1]], ts[step[1]], proj[1:], val)
            return Tup(tuple(items))
        if step[0] == "dyn":
            for j, old in enumerate(items):
                new = self._put(old, ts[j], proj[1:], val)
                items[j] = self.select(S("bool", (f"({step[1]} == {j})",)), new, old, ts[j], "elem")
            return Tup(tuple(items))
        self.no("internal", f"write {step}")

    # ---- operands and rvalues
    def operand(self, s):
        m = re.match(r"(?:no_retag )?(copy|move|deref_copy) ", s)
        if m:
            p = parse_place(s[m.end():])
            self.place_ty(p)
            p = self.resolve(p)
            return self.get(p.local, p.proj)
        if s.startswith("const "):
            return self.constant(s[6:])
        self.no("mir_syntax", s[:80])

    def constant(self, c):
        m = re.fullmatch(r"(-?\d+)_([iu](?:8|16|32|64|128|size))", c)
        if m:
            return mk(m[2], int(m[1]))
        m = re.fullmatch(r"([iu](?:8|16|32|64|128|size))::(MIN|MAX)", c)
        if m:
            b, s = BITS[m[1]], m[1] in SIGNED
            v = (-(1 << (b - 1)) if s else 0) if m[2] == "MIN" else (1 << (b - s)) - 1
            return mk(m[1], v)
        if c in ("true", "false"):
            return mk("bool", c == "true")
        if c == "()":
            return Tup(())
        if re.match(r"'.*'$", c, re.S):
            ch = unescape(c[1:-1])
            if len(ch) != 1:
                self.no("mir_syntax", c[:40])
            return mk("char", ord(ch))
        if c.startswith('"') and c.endswith('"'):
            return crust_str(unescape(c[1:-1]))
        m = re.fullmatch(r"(-?[\d.]+(?:[eE][-+]?\d+)?)_?f64", c)
        if m:
            return S("f64", (str(sf.bits(float(m[1]))),))
        m = re.fullmatch(r"(?:core::f64::<impl f64>|f64)::(NAN|INFINITY|NEG_INFINITY|MAX|MIN|EPSILON|MIN_POSITIVE)", c)
        if m:
            top = 1.7976931348623157e308
            return S("f64", (str(sf.bits({"NAN": float("nan"), "INFINITY": float("inf"), "NEG_INFINITY": -float("inf"), "MAX": top,
                                          "MIN": -top, "EPSILON": 2.0 ** -52, "MIN_POSITIVE": 2.0 ** -1022}[m[1]])),))
        if re.fullmatch(r"std::f64::consts::PI", c):
            return S("f64", (str(sf.bits(3.141592653589793)),))
        if re.search(r"\bf32\b|[\d.]f32$", c):
            self.no("float32", c[:60])
        if re.search(r"\bf64\b", c):
            self.no("float", c[:60])
        m = re.fullmatch(r"core::num::<impl ([iu](?:8|16|32|64|128|size))>::(MIN|MAX|BITS)", c)
        if m:
            return mk("u32", BITS[m[1]]) if m[2] == "BITS" else self.constant(f"{m[1]}::{m[2]}")
        if c.startswith('b"') and c.endswith('"'):
            text = re.sub(r"\\x([0-9a-f]{2})|\\(.)", lambda m: chr(int(m[1], 16)) if m[1] else
                          {"n": "\n", "r": "\r", "t": "\t", "0": "\0"}.get(m[2], m[2]), c[2:-1])
            return Tup(tuple(mk("u8", ord(x)) for x in text))
        if re.fullmatch(r"[A-Z]\w*", c):
            self.no("generic", f"const parameter {c}")
        m = re.fullmatch(r"(std::option::Option::<.*>)::None", c)
        if m:
            return variant(shape(m[1].replace("Option::<", "Option<", 1)), "None")
        m = re.fullmatch(r"(?:std::cmp::)?Ordering::(Less|Equal|Greater)", c)
        if m:
            return variant(shape("std::cmp::Ordering"), m[1])
        m = re.fullmatch(r"\{(alloc\d+): &.*\}", c)
        if m:                              # reference to an immutable static
            c = self.prog.statics.get(m[1]) or self.no("const_unresolved", c[:60])
        return self.prog.const(c)[1]

    def rvalue(self, s, dest_ty, hint):
        if re.match(r"(no_retag )?(copy|move|deref_copy|const) ", s) and not re.search(r" \((\w+)(\(.*\))?\)$", s):
            return self.operand(s)
        m = re.match(r"(.*) as (.*) \((\w+)(\(.*\))?\)$", s)
        if m and re.match(r"(copy|move|const) ", s):
            if m[3] not in ("IntToInt", "IntToFloat", "FloatToInt"):
                code = {"FloatToFloat": "float32",
                        "PointerCoercion": "slice"}.get(m[3], "cast_unsupported")
                self.no(code, f"{m[3]} cast")
            v = self.operand(m[1])
            if isinstance(v, Enum):
                v = self.discriminant(v, "isize")
            if not isinstance(v, S):
                self.no("cast_unsupported", s[:80])
            return self.cast(v, m[2], hint)
        m = re.match(r"&(mut |raw const |raw mut |\(fake\) |fake shallow )?(.*)$", s)
        if m:
            if m[1] and "raw" in m[1]:
                self.no("heap_pointer", "raw reference")
            p = self.resolve(parse_place(m[2]))
            if m[1] == "mut ":
                if any(x[0] == "dyn" for x in p.proj):
                    self.no("mut_reference", "borrow at a run-time index")
                if p.local not in self.env:
                    self.no("read_of_uninitialized", p.local)
                return MutRef(p)
            return self.get(p.local, p.proj)
        m = re.match(r"([A-Z]\w*)\((.*)\)$", s)
        if m and "::" not in m[1]:
            return self.mir_op(m[1], split_top(m[2]), hint)
        m = re.match(r"discriminant\((.*)\)$", s)
        if m:
            p = self.resolve(parse_place(m[1]))
            v = self.get(p.local, p.proj)
            if not isinstance(v, Enum):
                self.no("internal", "discriminant")
            return self.discriminant(v, dest_ty.name)
        if s.startswith("(") and s.endswith(")") and dest_ty.kind == "tuple":
            return Tup(tuple(self.operand(x) for x in split_top(s[1:-1])))
        if s.startswith("[") and s.endswith("]"):
            if dest_ty.kind == "opaque":
                return Opaque("fmt")
            if dest_ty.kind != "array":
                self.no("slice", s[:60])
            rep = split_top(s[1:-1], ";")
            if len(rep) == 2:
                v = self.operand(rep[0])
                return Tup((v,) * dest_ty.n)
            items = tuple(self.operand(x) for x in split_top(s[1:-1]))
            if len(items) != dest_ty.n:
                self.no("internal", "array literal")
            return Tup(items)
        if dest_ty.kind == "enum":
            m = re.match(r"[\w:]+(?:::<.*>)?::(\w+)(?:\((.*)\))?$", s)
            if m and m[1] in [v[0] for v in dest_ty.sub]:
                return variant(dest_ty, m[1], [self.operand(x) for x in split_top(m[2] or "")])
            m = re.fullmatch(r"[\w:]+::(\w+) \{ (.*) \}", s)
            if m and dest_ty.names and m[1] in [v[0] for v in dest_ty.sub]:
                k = [v[0] for v in dest_ty.sub].index(m[1])
                parts = [p.partition(": ") for p in split_top(m[2])]
                if tuple(p[0] for p in parts) != dest_ty.names[k]:
                    self.no("internal", f"field order of {dest_ty.name}")
                return variant(dest_ty, m[1], [self.operand(p[2]) for p in parts])
        if dest_ty.kind == "struct" and s.startswith("std::ops::Range::<"):
            m = re.match(r"std::ops::Range::<\w+> \{ start: (.*), end: (.*) \}$", s)
            if m:
                return Tup((self.operand(m[1]), self.operand(m[2])))
        m = re.fullmatch(r"std::num::Wrapping::<\w+>\((.*)\)", s)
        if m:
            return Tup((self.operand(m[1]),))
        m = re.fullmatch(r"(\{closure@[^}]*\})(?: \{ (.*) \})?", s)
        if m and m[1] == dest_ty.name:
            return Tup(tuple(self.operand(p.partition(": ")[2]) for p in split_top(m[2] or "")))
        if dest_ty.kind == "struct" and dest_ty.names is not None and "::" in dest_ty.name:
            v = self.struct_literal(s, dest_ty)
            if v is not None:
                return v
        if dest_ty.kind == "opaque":
            return Opaque("fmt")
        self.no("rvalue_unsupported", s[:80])

    def struct_literal(self, s, ty):
        if s == ty.name and not ty.sub:
            return Tup(())
        m = re.fullmatch(re.escape(ty.name) + r" \{ (.*) \}", s)
        if m:
            parts = [p.partition(": ") for p in split_top(m[1])]
            if tuple(p[0] for p in parts) != ty.names:
                self.no("internal", f"field order of {ty.name}")
            return Tup(tuple(self.operand(p[2]) for p in parts))
        m = re.fullmatch(re.escape(ty.name) + r"\((.*)\)", s)
        if m:
            parts = split_top(m[1])
            if tuple(map(str, range(len(parts)))) != ty.names:
                self.no("internal", f"field count of {ty.name}")
            return Tup(tuple(self.operand(p) for p in parts))
        return None

    def discriminant(self, v, ty):
        discr = [d for _, _, d in v.ty.sub]
        if v.tag.const:
            return mk(ty, discr[v.tag.pat])
        if v.tag.ty == "bool":
            if discr != [0, 1]:
                self.no("internal", "discriminant values")
            return self.cast(v.tag, ty)
        e = "0"
        for k, d in reversed(list(enumerate(discr))):
            e = f"(if {v.tag.x} == {k} {{ {mk(ty, d).x} }} else {{ {e} }})" if k < len(discr) - 1 else mk(ty, d).x
        return S(ty, (self.let(e, "discr"),))

    def scalar(self, s):
        v = self.operand(s)
        if not isinstance(v, S):
            self.no("operator_unsupported", s[:80])
        return v

    def mir_op(self, op, args, hint):
        if op in ("PtrMetadata", "Len", "SizeOf", "AlignOf", "Offset", "ShallowInitBox"):
            self.no("slice" if op in ("PtrMetadata", "Len") else "rvalue_unsupported", op)
        v = [self.scalar(a) for a in args]
        a = v[0]
        if op == "Not":
            return self.bnot(a, hint)
        if op == "Neg":
            return self.neg(a, hint)
        b = v[1] if len(v) == 2 else self.no("operator_unsupported", op)
        if op in CMP:
            return self.cmp(op, a, b)
        if op in ("BitAnd", "BitOr", "BitXor"):
            return self.bit(op[3:].lower(), a, b, hint)
        if op in ("Shl", "Shr"):
            return self.shift(op.lower(), a, b, hint)
        if op in BINOP:                    # plain MIR arithmetic wraps
            return self.arith(BINOP[op], "wrap", a, b, hint)
        if op in ("Div", "Rem"):
            return self.divrem(op.lower(), a, b, hint)
        if op.endswith("WithOverflow") and op[:-12] in BINOP:
            o = BINOP[op[:-12]]
            flag = self.atom(self.overflows(o, a, b))
            return Tup((self.arith(o, "wrap", a, b, hint), flag))
        self.no("operator_unsupported", op)

    # ---- statements
    def hint(self, place):
        p = try_place(place)
        n = self.body.names.get(p.local) if p else None
        return n if n and re.fullmatch(r"[a-z]\w*", n) else "t"

    def assign(self, s, term):
        """One MIR statement. Returns True when it also consumed `term`."""
        dest, sep, rv = s.partition(" = ")
        if not sep:
            self.no("statement_unsupported", s[:80])
        p = parse_place(dest)
        ty = self.place_ty(p)
        m = re.match(r"(Add|Sub|Mul)WithOverflow\((.*)\)$", rv)
        fused = False
        if m and term.startswith(f"assert(!move ({dest}.1: bool), \"attempt to compute"):
            a, b = (self.scalar(x) for x in split_top(m[2]))
            v = Tup((self.arith(BINOP[m[1]], "checked", a, b, self.hint(dest)), mk("bool", 0)))
            fused = True
        else:
            v = self.rvalue(rv, ty, self.hint(dest))
        if isinstance(v, S) and v.ty == "bool" and len(v.x) > 60:
            v = self.atom(v)
        self.put(p, v)
        return fused

    def call(self, s):
        """Call terminator. Returns the block to continue in, or None after a panic."""
        dest, callee, args, ret = split_call(s)
        if PANICS.match(callee):
            return None                   # the message is dropped, the panic is kept
        p = parse_place(dest)
        ty = self.place_ty(p)
        if re.match(r"(core::fmt::rt::Argument|std::fmt::Arguments)\b", callee):
            self.put(p, Opaque("fmt"))
            return ret
        vals = [self.operand(a) for a in args]
        body = self.prog.find(callee)
        m = re.fullmatch(r"<(\{closure@[^}]*\}) as std::ops::(?:Fn|FnMut|FnOnce)<.*>>::call(?:_mut|_once)?", callee)
        if m and m[1] in self.prog.closures:
            v = self.call_closure(m[1], vals[0], vals[1].items)
        elif body is not None:
            v = self.user_call(self.prog.name_of(callee), body, vals, ty)
        else:
            v = std.call(self, callee, vals, ty, self.hint(dest))
        if ret is None:
            self.no("diverging_call", callee[:80])
        self.put(p, v)
        return ret

    def user_call(self, callee, body, vals, ty):
        self.no("internal", "user call")

    def call_closure(self, ctype, closure, args):
        path = self.prog.closures.get(ctype) or self.no("closure", ctype)
        body = self.prog.fns[path]
        if body.args[0][1].startswith("&mut ") and not isinstance(closure, MutRef):
            self.env["%closure"] = closure      # called by value (FnOnce): its state ends with the call
            self.body.locals["%closure"] = ctype
            closure = MutRef(Place("%closure"))
        return self.user_call(path, body, [closure, *args], shape(body.ret))


class ConstWalk(Walk):
    """Evaluates a const body; every value must fold."""

    def __init__(self, prog, body):
        super().__init__(prog, body)
        self.out = []

    def let(self, expr, hint, trap=False):
        if re.fullmatch(r"\w+", expr):
            return expr
        self.no("const_unresolved", self.body.path[:90])

    def stmt(self, text):
        self.no("const_unresolved", self.body.path[:90])

    def user_call(self, callee, body, vals, ty):
        w = ConstWalk(self.prog, body)
        w.env = {a: v for (a, _), v in zip(body.args, vals)}
        return w.run()

    def run(self):
        bb, steps = 0, 0
        while True:
            steps += 1
            if steps > CONST_STEPS:
                self.no("const_unresolved", "step limit")
            stmts = self.body.blocks[bb]
            for s in stmts[:-1]:
                self.assign(s, "")
            t = stmts[-1]
            if t == "return":
                return self.env.get("_0", Tup(()))
            if t.startswith("goto"):
                bb = successors(t)[0]
            elif t.startswith("switchInt"):
                v, cases, other = parse_switch(self, t)
                if not v.const:
                    self.no("const_unresolved", self.body.path[:90])
                bb = next((b for k, b in cases if k == v.pat), other)
            elif t.startswith("assert"):
                cond, bb = parse_assert(self, t)
                if not (cond.const and cond.pat):
                    self.no("const_unresolved", self.body.path[:90])
            elif " -> [return" in t:
                bb = self.call(t)
                if bb is None:
                    self.no("const_unresolved", "panic")
            else:
                self.no("const_unresolved", t[:60])


def parse_switch(w, t):
    m = re.match(r"switchInt\((.*)\) -> \[(.*)\]$", t)
    v = w.scalar(m[1])
    cases, other = [], None
    for part in m[2].split(", "):
        k, _, b = part.partition(": bb")
        if k == "otherwise":
            other = int(b)
        else:
            cases.append((int(k) if v.ty == "bool" else int(k) & ((1 << BITS[v.ty]) - 1), int(b)))
    return v, cases, other


def parse_assert(w, t):
    m = re.match(r"assert\((!)?((?:copy|move|const) .*)$", t)
    parts = split_top(m[2][:m[2].rindex(") -> [success")])
    v = w.scalar(parts[0])
    return (w.bnot(v) if m[1] else v), successors(t)[0]


class Block:
    def __init__(self):
        self.stmts, self.tail = [], None


class Lowerer(Walk):
    """Lowers one function body to unrendered Crust functions."""

    def __init__(self, prog, body):
        super().__init__(prog, body)
        self.calls = {}               # callee path -> Body, in first-use order
        self.fns = []                 # (suffix, params, Block)
        self.used = {"loops": False, "joins": False}

    # ---- CFG facts
    def analyse(self):
        blocks = self.body.blocks
        self.succ, order, state = {}, [], {}
        self.headers, preds = set(), {0: 0}
        def visit(b):
            t = blocks[b][-1] if blocks[b] else ""
            if not is_terminator(t):
                self.no("mir_syntax", f"terminator {t[:60]}")
            self.succ[b] = successors(t)
            state[b] = 1
            return iter(self.succ[b])
        stack = [(0, visit(0))]
        while stack:
            b, it = stack[-1]
            n = next(it, None)
            if n is None:
                state[b] = 2
                order.append(b)
                stack.pop()
                continue
            preds[n] = preds.get(n, 0) + 1
            if n not in state:
                stack.append((n, visit(n)))
            elif state[n] == 1:
                self.headers.add(n)
        self.joins = {b for b, k in preds.items() if k > 1} | self.headers
        self.live = self.liveness(order)

    def liveness(self, order):
        gen, kill = {}, {}
        for b in order:
            g, k = set(), set()
            for s in self.body.blocks[b]:
                uses, defs = self.uses(s)
                g |= uses - k
                k |= defs
            gen[b], kill[b] = g, k
        live = {b: set(gen[b]) for b in order}
        changed = True
        while changed:
            changed = False
            for b in order:
                new = gen[b] | (set().union(*(live[s] for s in self.succ[b])) - kill[b] if self.succ[b] else set())
                if new != live[b]:
                    live[b], changed = new, True
        return live

    @staticmethod
    def uses(s):
        clean = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
        if clean == "return":
            return {"_0"}, set()
        dest, sep, rest = clean.partition(" = ")
        if not sep:
            return set(re.findall(r"(?<!\w)_\d+(?!\w)", clean)), set()
        used = set(re.findall(r"(?<!\w)_\d+(?!\w)", rest))
        if re.fullmatch(r"_\d+", dest):
            return used, {dest}
        return used | set(re.findall(r"(?<!\w)_\d+(?!\w)", dest)), set()

    # ---- emission
    def lower(self):
        b = self.body
        self.ret_ty = shape(b.ret)
        if self.ret_ty.kind in ("opaque", "mutref"):
            self.no("mut_reference" if self.ret_ty.kind == "mutref" else "fmt", b.ret)
        self.muts = []                     # pseudo-locals holding what `&mut` parameters point to
        for a, t in b.args:
            if shape(t).kind == "mutref":
                b.locals["%" + a] = t[5:]
                self.muts.append("%" + a)
                leaves(shape(t[5:]))
            else:
                leaves(shape(t))
        for l, t in b.locals.items():      # refuse on declared types first: clearer reasons
            shape(t)
        self.results = [] if self.ret_ty.kind == "never" else list(leaf_types(self.ret_ty))
        for l in self.muts:
            self.results += leaf_types(self.lty(l))
        self.analyse()
        self.queue, self.seen = [], set()
        names, params = [], []
        self.env = {}
        for a, t in b.args:
            if "%" + a in self.muts:
                self.env["%" + a] = self.fresh_params(a, shape(t[5:]), params)
                self.env[a] = MutRef(Place("%" + a))
            else:
                self.env[a] = self.fresh_params(a, shape(t), params)
        root = Block()
        self.out = root.stmts
        for a, t in b.args:
            l = "%" + a if "%" + a in self.muts else a
            self.range_checks(self.env[l], self.lty(l))
        self.fns.append(("", params, root))
        self.walk(0, root)
        while self.queue:
            bb = self.queue.pop(0)
            params, self.env, blk = [], {}, Block()
            for l in self.muts:
                self.env[l[1:]] = MutRef(Place(l))
            for l in self.live_locals(bb):
                self.env[l] = self.fresh_params(l.strip("%"), self.lty(l), params)
            self.out = blk.stmts
            self.walk(bb, blk, entered=True)
            self.fns.append((f"__bb{bb}", params, blk))
        return self

    def range_loop(self, kind, s, last, closure, ctype, init=None):
        """Loop over `s..=last` (known non-empty) calling a predicate: `sum` of hits or first hit."""
        if self.prog.keeps_state(ctype):
            self.no("closure", "the predicate changes its captured state")
        self.loops = getattr(self, "loops", 0) + 1
        out = []
        for part in (["sum"] if kind == "sum" else ["hit", "val"]):
            suffix = f"__it{self.loops}{part}"
            keep_env, keep_out = self.env, self.out
            blk, params = Block(), []
            it = Tup(tuple(self.fresh_named(n, shape(s.ty), params) for n in ("i", "last")))
            c = self.fresh_named("cap", shape(ctype), params)
            acc = self.fresh_named("acc", shape(s.ty), params) if kind == "sum" else None
            self.env, self.out = {}, blk.stmts
            hit = self.call_closure(ctype, c, [it.items[0]])
            caps = [e for _, e in flatten(c, shape(ctype))]
            yes, no = Block(), Block()
            blk.tail = ("if", hit.x, yes, no)
            def step(b, a):
                self.out = b.stmts
                stop, go = Block(), Block()
                b.tail = ("if", self.cmp("Eq", *it.items).x, stop, go)
                stop.tail = ("ret", [("", a.x if a else "false" if part == "hit" else "0")])
                self.out = go.stmts
                nxt = self.arith("add", "wrap", it.items[0], mk(s.ty, 1), "i")
                args = [nxt.x, it.items[1].x, *caps] + ([a.x] if a else [])
                go.tail = ("ret", [("", f"@{suffix}({', '.join(args)})")])
            if kind == "sum":
                self.out = yes.stmts
                step(yes, self.arith("add", "checked", acc, it.items[0], "acc"))
            else:
                yes.tail = ("ret", [("", "true" if part == "hit" else it.items[0].x)])
            step(no, acc)
            self.env, self.out = keep_env, keep_out
            rt = "bool" if part == "hit" else "u64"
            self.fns.append((suffix, params, blk, rt))
            args = [s.x, last.x] + [e for _, e in flatten(closure, shape(ctype))] + ([init.x] if init else [])
            out.append(f"@{suffix}({', '.join(args)})")
        self.used["loops"] = True
        return out

    def fresh_named(self, base, ty, params):
        names = []
        for c in leaf_types(ty):
            self.count += 1
            names.append(f"{base}_{self.count}")
            params.append((names[-1], c))
        return build(ty, iter(names))

    def live_locals(self, bb):
        ls = [l for l in self.live[bb] if not (l == "_0" and self.body.ret in ("()", "!"))]
        ls = [l for l in ls if self.env.get(l) != MutRef(Place("%" + l)) or "%" + l not in self.muts]
        return self.muts + sorted(ls, key=lambda x: int(x[1:]))

    def fresh_params(self, local, ty, params):
        if ty.kind == "opaque":
            self.no("not_storable", ty.name[:90])
        if ty.kind == "mutref":
            self.no("mut_reference", "mutable borrow live across a join")
        base = self.body.names.get(local, "")
        base = base if re.fullmatch(r"[a-z]\w*", base) else "v"
        names = []
        for c in leaf_types(ty):
            self.count += 1
            names.append(f"{base}_{self.count}")
            params.append((names[-1], c))
        return build(ty, iter(names))

    def range_checks(self, v, ty):
        if ty.kind == "scalar":
            if ty.name == "char":
                self.stmt(f"assert(({v.x} < 55296) || ((57344 <= {v.x}) && ({v.x} <= 1114111)))")
            elif ty.name == "f64":
                self.stmt(f"assert((({v.x} % {sf.SIGN}) <= {sf.INF}) || ({v.x} == {sf.QNAN}))")
            elif ty.name in BITS and BITS[ty.name] < 64:
                self.stmt(f"assert({v.x} <= {(1 << BITS[ty.name]) - 1})")
        elif ty.kind in ("tuple", "array", "struct"):
            for x, t in zip(v.items, fields(ty)):
                self.range_checks(x, t)
        elif ty.kind == "enum":
            if len(ty.sub) != 2:
                self.stmt(f"assert({v.tag.x} < {len(ty.sub)})")
            for k, (_, ts, _) in enumerate(ty.sub):
                for x, t in zip(payload(v, k), ts):
                    self.range_checks(x, t)

    def jump(self, bb, blk):
        """Continue at bb from the end of blk."""
        stmts = self.body.blocks[bb]
        if bb in self.joins and not (len(stmts) == 1 and stmts[0] in ("return", "unreachable")) \
                and not self.threadable(bb):
            args = []
            for l in self.live_locals(bb):
                v = self.env[l] if l in self.env else self.get(l, ())
                if isinstance(v, MutRef):
                    self.no("mut_reference", "mutable borrow live across a join")
                if isinstance(v, Opaque):
                    self.no("not_storable", "format arguments live across a join")
                args += [e for _, e in flatten(v, self.lty(l))]
            if bb not in self.seen:
                self.seen.add(bb)
                self.queue.append(bb)
            self.used["loops" if bb in self.headers else "joins"] = True
            blk.tail = ("jump", bb, args)
            return
        self.walk(bb, blk)

    def threadable(self, bb):
        """A join that only switches on a flag this path has just fixed."""
        stmts = self.body.blocks[bb]
        m = re.match(r"switchInt\((?:copy|move) (_\d+)\) ", stmts[-1])
        if bb in self.headers or len(stmts) != 1 or not m:
            return False
        v = self.env.get(m[1])
        return isinstance(v, S) and v.const

    def walk(self, bb, blk, entered=False):
        self.out = blk.stmts
        while True:
            stmts = self.body.blocks[bb]
            t, fused = stmts[-1], False
            for i, s in enumerate(stmts[:-1]):
                fused = self.assign(s, t if i == len(stmts) - 2 else "")
            if t == "return":
                out = []
                if self.ret_ty.kind != "never" and leaves(self.ret_ty):
                    out += self.canonical(self.env.get("_0"), self.ret_ty)
                for l in self.muts:
                    out += self.canonical(self.env[l], self.lty(l))
                blk.tail = ("ret", out or [("bool", "true")])
                return
            if t == "unreachable":
                blk.tail = ("trap", "unreachable")
                return
            if t.startswith("goto") or fused:
                nxt = successors(t)[0]
            elif t.startswith("assert"):
                cond, nxt = parse_assert(self, t)
                self.require(cond)
            elif t.startswith("switchInt"):
                return self.switch(t, blk)
            elif t.startswith("drop"):
                self.no("drop", t[:60])
            elif " = " in t:
                nxt = self.call(t)
                if nxt is None:
                    blk.tail = ("trap", "panic")
                    return
            else:
                self.no("terminator_unsupported", t[:60])
            if nxt in self.joins:
                return self.jump(nxt, blk)
            bb = nxt

    def switch(self, t, blk):
        v, cases, other = parse_switch(self, t)
        if v.const:
            return self.jump(next((b for k, b in cases if k == v.pat), other), blk)
        two = v.cond if v.cond else v.x if v.ty == "bool" else None
        if v.ty == "f64":
            self.no("internal", "switch on float")
        if two:
            to = dict(cases)
            f, tr = to.get(0, other), to.get(1, other)
            chain, last = [(two, tr)], f
        else:
            v = S(v.ty, tuple(self.let(p, "key") for p in v.parts))
            chain = [(self.cmp("Eq", v, mk(v.ty, k)).x, b) for k, b in cases]
            last = other
        env = self.env
        for cond, target in chain:
            yes, no = Block(), Block()
            blk.tail = ("if", cond, yes, no)
            self.env = dict(env)
            self.out = yes.stmts
            self.jump(target, yes)
            blk = no
        self.env, self.out = dict(env), blk.stmts
        self.jump(last, blk)

    def canonical(self, v, ty):
        """Flatten a result; inactive payloads read as zero."""
        if ty.kind == "enum":
            tag = v.tag if v.tag.const else S(v.tag.ty, (self.let(v.tag.x, "tag"),))
            out = [("bool" if tag.ty == "bool" else "u64", tag.x)]
            for k, (_, ts, _) in enumerate(ty.sub):
                on = mk("bool", tag.pat == k) if tag.const else \
                    S("bool", ((tag.x if k else f"(!{tag.x})") if tag.ty == "bool" else f"({tag.x} == {k})",))
                for x, tt in zip(payload(v, k), ts):
                    y = self.select(on, x, filler(tt), tt, "out")
                    out += self.canonical(y, tt)
            return out
        if ty.kind in ("tuple", "struct", "array"):
            return [y for x, tt in zip(v.items, fields(ty)) for y in self.canonical(x, tt)]
        return flatten(v, ty)

    def user_call(self, callee, body, vals, ty):
        if callee in self.prog.ambiguous:
            self.no("ambiguous_callee", callee[:90])
        self.calls.setdefault(callee, body)
        args, back = [], []
        for v, (_, t) in zip(vals, body.args):
            at = shape(t)
            if at.kind == "mutref":
                if not isinstance(v, MutRef):
                    self.no("mut_reference", f"argument of {callee[:60]}")
                at = shape(t[5:])
                back.append((v.place, at))
                v = self.get(v.place.local, v.place.proj)
            elif isinstance(v, MutRef):
                v = self.get(v.place.local, v.place.proj)
            if isinstance(v, Opaque):
                self.no("fmt", f"argument of {callee[:60]}")
            args += [e for _, e in flatten(v, at)]
        rt = shape(body.ret)
        if rt.kind == "never":
            self.no("diverging_call", callee[:80])
        n = leaves(rt) + sum(leaves(t) for _, t in back)
        name = mangle(callee)
        outs = []
        for k in range(max(n, 1)):
            self.count += 1
            outs.append((f"r_{self.count}", name + (f"__r{k}" if n > 1 else "")))
        self.out.append(["call", outs, args])
        names = iter([x for x, _ in outs][:n])
        r = build(rt, names)
        for place, t in back:
            self.put(place, build(t, names))
        return r


# ---------------------------------------------------------------- rendering
def _names(e):
    return {m for m in IDENT.findall(e) if m[0] != '"'}


def _prune(blk, k):
    """Drop unused total bindings for result scalar k -> (lines, used names)."""
    t = blk.tail
    if t[0] == "ret":
        used, tail = _names(t[1][k][1]), t
    elif t[0] == "jump":
        used, tail = set().union(*map(_names, t[2])) if t[2] else set(), t
    elif t[0] == "trap":
        used, tail = set(), t
    else:
        a, ua = _prune(t[2], k)
        b, ub = _prune(t[3], k)
        used, tail = _names(t[1]) | ua | ub, ("if", t[1], a, b)
    keep = []
    for s in reversed(blk.stmts):
        if s[0] == "let":
            if s[3] or s[1] in used:
                keep.append(s)
                used |= _names(s[2])
        elif s[0] == "do":
            keep.append(s)
            used |= _names(s[1])
        else:
            need = [o for o in s[1] if o[0] in used] or s[1][:1]
            keep.append(["call", need, s[2]])
            for a in s[2]:
                used |= _names(a)
    out = Block()
    out.stmts, out.tail = keep[::-1], tail
    return out, used


def _render(blk, k, name, multi, ind):
    pad, lines = "  " * ind, []
    for s in blk.stmts:
        if s[0] == "let":
            lines.append(f"{pad}let {s[1]} = {s[2]};")
        elif s[0] == "do":
            lines.append(f"{pad}{s[1]};")
        else:
            lines += [f"{pad}let {n} = {f}({', '.join(s[2])});" for n, f in s[1]]
    t = blk.tail
    if t[0] == "ret":
        lines.append(pad + t[1][k][1])
    elif t[0] == "jump":
        lines.append(f"{pad}{name}{'__r%d' % k if multi else ''}__bb{t[1]}({', '.join(t[2])})")
    elif t[0] == "trap":
        lines.append(f'{pad}trap("{t[1]}")')
    else:
        lines.append(f"{pad}if {t[1]} {{")
        lines += _render(t[2], k, name, multi, ind + 1)
        lines.append(pad + "} else {")
        lines += _render(t[3], k, name, multi, ind + 1)
        lines.append(pad + "}")
    return lines


def render(low):
    """Crust source of one lowered body, without helpers and callees."""
    name, n = mangle(low.body.path), len(low.results)
    types = low.results or ["bool"]
    out = []
    for k, rt in enumerate(types):
        base = name + (f"__r{k}" if n > 1 else "")
        for suffix, params, blk, *own in low.fns:      # iterator loops carry their own result type
            b, _ = _prune(blk, 0 if own else k)
            sig = ", ".join(f"{p}: {t}" for p, t in params)
            body = "\n".join(_render(b, 0 if own else k, name, n > 1, 1)).replace("@__it", base + "__it")
            out.append(f"fn {base}{suffix}({sig}) -> {own[0] if own else rt} {{\n{body}\n}}\n")
    return "\n".join(out)


def helpers_for(text):
    """Every rt_ helper reachable from the text, sorted by name."""
    need, stack = {}, sorted(set(re.findall(r"\brt_\w+", text)))
    while stack:
        h = stack.pop()
        if h in need:
            continue
        need[h] = helper_source(h)
        stack += sorted(set(re.findall(r"\brt_\w+", need[h])) - set(need))
    return "\n".join(need[h] for h in sorted(need))

"""Fixed-shape Rust types and how they flatten into Crust scalars.

A value is a tree: S (scalar), Tup (tuple / array / known struct), Enum
(tag plus payloads), MutRef (static alias of a local) or Opaque (panic
message pieces). `&T` has the same tree as T: nothing can change the
referent while a shared borrow is alive, and types with interior mutability
have no shape here, so reading through it later gives the same value.
"""
import re
from dataclasses import dataclass

from . import typedefs
from .mir import Reject, split_top
from .ops import BITS, S, SCALARS, mk

MAX_LEAVES = 256


@dataclass(frozen=True)
class Ty:
    kind: str                 # scalar tuple array enum struct opaque mutref never
    name: str
    sub: tuple = ()           # tuple/struct: types; enum: ((variant, types, discr), ...)
    n: int = 0
    names: tuple = ()         # field names of a crate struct


@dataclass(frozen=True)
class Tup:
    items: tuple


@dataclass(frozen=True)
class Enum:
    ty: Ty
    tag: S                    # bool (two variants, True = second) or u64 index
    payload: tuple            # per variant: tuple of trees, or None when never set


@dataclass(frozen=True)
class MutRef:
    place: object             # resolved Place without derefs


@dataclass(frozen=True)
class Opaque:
    what: str


OPAQUE = re.compile(r"^(&?\[?(core::fmt::rt::Argument|std::fmt::Arguments)\b.*|core::panicking::AssertKind|&?dyn std::fmt::(Debug|Display))$")

# Unsupported type classes, tested in order. Each is a reason code.
CLASSES = [
    ("nondeterministic_or_io", r"\brand::|std::time::|std::io::|std::env::|std::fs::"),
    ("float32", r"\bf32\b"),
    ("float", r"\bf(16|64|128)\b"),
    ("bigint", r"num_bigint|\bBigU?[Ii]nt\b"),
    ("string", r"\bString\b|std::str::|\bCow\b"),
    ("vec", r"\bVec\b|\bVecDeque\b"),
    ("collection", r"std::collections::|\b(BinaryHeap|HashMap|HashSet|BTreeMap|BTreeSet|LinkedList)\b"),
    ("heap_pointer", r"\b(Box|Rc|Arc|RefCell|Cell|NonNull|Weak)\b|std::ptr::|\*const|\*mut"),
    ("closure", r"\{closure@|\bdyn |\bfn\(|impl Fn|std::ops::Fn"),
    ("slice", r"\[[^\];]*\]$|&\[|std::slice::|\[[^;]*\]>"),
    ("mut_reference", r"^&mut "),
    ("fmt", r"std::fmt::|core::fmt::"),
    ("iterator_adapter", r"std::iter::"),
    ("aggregate_type", r"::"),
]


def classify(t):
    for code, rx in CLASSES:
        if re.search(rx, t):
            return code
    if re.fullmatch(r"&?(mut )?\[?[A-Z]\w*(; ?\w+)?\]?", t):
        return "generic"
    return "type_unsupported"


def option(t):
    return Ty("enum", f"std::option::Option<{t.name}>", (("None", (), 0), ("Some", (t,), 1)))


def generic_args(t, head):
    if t.startswith(head + "<") and t.endswith(">"):
        return split_top(t[len(head) + 1:-1])
    return None


ORDERING = Ty("enum", "std::cmp::Ordering", (("Less", (), -1), ("Equal", (), 0), ("Greater", (), 1)))
CLOSURES = {}          # closure type -> captured types, filled by emit.Program
_cache = {}


def shape(t):
    """Rust type text -> Ty, or Reject with the class of the obstacle."""
    if t not in _cache:
        try:
            _cache[t] = _shape(t)
        except Reject as exc:
            _cache[t] = exc
    r = _cache[t]
    if isinstance(r, Reject):
        raise Reject(r.code, r.detail)
    return r


def _shape(t):
    if t in SCALARS:
        return Ty("scalar", "&str" if t == "str" else t)
    if t == "!":
        return Ty("never", t)
    if OPAQUE.match(t):
        return Ty("opaque", t)
    if t.startswith("&mut "):
        shape(t[5:])
        return Ty("mutref", t)
    if t.startswith("&"):
        return shape(t[1:].strip())
    if t.startswith("(") and t.endswith(")"):
        return Ty("tuple", t, tuple(shape(x) for x in split_top(t[1:-1])))
    m = re.fullmatch(r"\[(.*); (\d+)\]", t)
    if m:
        el, n = shape(m[1]), int(m[2])
        if el.kind == "opaque":
            return Ty("opaque", t)
        if n * max(1, leaves(el)) > MAX_LEAVES:
            raise Reject("array_too_large", t)
        return Ty("array", t, (el,), n)
    a = generic_args(t, "std::option::Option")
    if a:
        return Ty("enum", t, (("None", (), 0), ("Some", (shape(a[0]),), 1)))
    a = generic_args(t, "std::result::Result")
    if a and len(a) == 2:
        return Ty("enum", t, (("Ok", (shape(a[0]),), 0), ("Err", (shape(a[1]),), 1)))
    if t == "std::cmp::Ordering":
        return Ty("enum", t, ORDERING.sub)
    if t == "std::num::TryFromIntError":
        return Ty("struct", t)
    a = generic_args(t, "std::num::Wrapping")
    if a and a[0] in BITS:
        return Ty("struct", t, (shape(a[0]),))
    if t in CLOSURES:
        return Ty("struct", t, tuple(shape(x) for x in CLOSURES[t]))
    a = generic_args(t, "std::iter::Filter")
    if a and a[0].startswith("std::ops::Range") and a[1] in CLOSURES:
        return Ty("struct", t, (shape(a[0]), shape(a[1])))
    a = generic_args(t, "std::ops::Range")
    if a:
        e = _index_type(a[0])
        return Ty("struct", t, (e, e))
    a = generic_args(t, "std::ops::RangeInclusive")
    if a:
        e = _index_type(a[0])
        return Ty("struct", t, (e, e, Ty("scalar", "bool")))
    a = generic_args(t, "std::iter::Rev")
    if a and a[0].startswith("std::ops::Range"):
        return Ty("struct", t, (shape(a[0]),))
    a = generic_args(t, "std::iter::StepBy")
    if a and a[0].startswith("std::ops::Range"):
        inner = shape(a[0])
        return Ty("struct", t, (inner, Ty("scalar", "usize")))
    if classify(t) == "aggregate_type" and re.fullmatch(r"\w+(::\w+)+", t) and typedefs.DEFS and not t.startswith(("std::", "core::", "alloc::")):
        kind, parts = typedefs.DEFS.get(t)
        if kind == "enum":
            names = tuple(tuple(n for n, _ in fs) for _, fs in parts)
            return Ty("enum", t, tuple((v, tuple(shape(x) for _, x in fs), i) for i, (v, fs) in enumerate(parts)), 0, names)
        r = Ty("struct", t, tuple(shape(x) for _, x in parts), 0, tuple(n for n, _ in parts))
        if leaves(r) > MAX_LEAVES:
            raise Reject("array_too_large", t)
        return r
    raise Reject(classify(t), t[:90])


def _index_type(t):
    if t in BITS and t != "char" or t == "f64":       # f64 ranges are only ever asked `contains`
        return shape(t)
    raise Reject(classify(t) if t not in SCALARS else "range_type", t[:90])


def leaves(ty):
    if ty.kind == "scalar":
        return 2 if BITS.get(ty.name) == 128 else 1
    if ty.kind in ("tuple", "struct"):
        return sum(leaves(x) for x in ty.sub)
    if ty.kind == "array":
        return ty.n * leaves(ty.sub[0])
    if ty.kind == "enum":
        return 1 + sum(leaves(x) for _, ts, _ in ty.sub for x in ts)
    raise Reject("mut_reference" if ty.kind == "mutref" else "not_storable", ty.name[:90])


def fields(ty):
    return ty.sub * ty.n if ty.kind == "array" else ty.sub


def filler(ty):
    """Canonical content of an inactive payload."""
    if ty.kind == "scalar":
        return S(ty.name, ('""',)) if ty.name == "&str" else S("f64", ("0",)) if ty.name == "f64" else mk(ty.name, 0)
    if ty.kind in ("tuple", "struct", "array"):
        return Tup(tuple(filler(x) for x in fields(ty)))
    if ty.kind == "enum":
        return Enum(ty, mk("bool" if len(ty.sub) == 2 else "u64", 0), tuple(None for _ in ty.sub))
    raise Reject("mut_reference" if ty.kind == "mutref" else "not_storable", ty.name[:90])


def variant(ty, name, items=()):
    k = [v[0] for v in ty.sub].index(name)
    tag = mk("bool", k == 1) if len(ty.sub) == 2 else mk("u64", k)
    return Enum(ty, tag, tuple(tuple(items) if i == k else None for i in range(len(ty.sub))))


def payload(e, k):
    return e.payload[k] if e.payload[k] is not None else tuple(filler(t) for t in e.ty.sub[k][1])


def flatten(tree, ty):
    """Tree -> [(crust type, expression)], in the order of leaf_types."""
    if ty.kind == "scalar":
        if not isinstance(tree, S):
            raise Reject("internal", f"flatten {tree} as {ty.name}")
        c = "bool" if ty.name == "bool" else "str" if ty.name == "&str" else "u64"
        return [(c, p) for p in tree.parts]
    if ty.kind in ("tuple", "struct", "array"):
        if not isinstance(tree, Tup) or len(tree.items) != len(fields(ty)):
            raise Reject("internal", f"flatten {ty.name}")
        return [x for v, t in zip(tree.items, fields(ty)) for x in flatten(v, t)]
    if ty.kind == "enum":
        out = [("bool" if tree.tag.ty == "bool" else "u64", tree.tag.x)]
        for k, (_, ts, _) in enumerate(ty.sub):
            for v, t in zip(payload(tree, k), ts):
                out += flatten(v, t)
        return out
    raise Reject("mut_reference" if ty.kind == "mutref" else "not_storable", ty.name[:90])


def leaf_types(ty):
    return [c for c, _ in flatten(filler(ty), ty)]


def build(ty, names):
    """Inverse of flatten: consume leaf names from an iterator."""
    if ty.kind == "scalar":
        return S(ty.name, tuple(next(names) for _ in range(leaves(ty))))
    if ty.kind in ("tuple", "struct", "array"):
        return Tup(tuple(build(t, names) for t in fields(ty)))
    if ty.kind == "enum":
        tag = S("bool" if len(ty.sub) == 2 else "u64", (next(names),))
        return Enum(ty, tag, tuple(tuple(build(t, names) for t in ts) for _, ts, _ in ty.sub))
    raise Reject("mut_reference" if ty.kind == "mutref" else "not_storable", ty.name[:90])


def describe(ty):
    """JSON form used by the differential harness."""
    if ty.kind == "scalar":
        return {"scalar": ty.name}
    if ty.kind in ("tuple", "struct"):
        d = {ty.kind: [describe(t) for t in ty.sub], "name": ty.name}
        return {**d, "fields": list(ty.names)} if ty.names else d
    if ty.kind == "array":
        return {"array": describe(ty.sub[0]), "len": ty.n}
    if ty.kind == "enum":
        return {"enum": [{"variant": v, "fields": [describe(t) for t in ts],
                          **({"names": list(ty.names[i])} if ty.names and ts else {})} for i, (v, ts, _) in enumerate(ty.sub)],
                "name": ty.name, "tag": "bool" if len(ty.sub) == 2 else "u64"}
    raise Reject("mut_reference" if ty.kind == "mutref" else "not_storable", ty.name[:90])

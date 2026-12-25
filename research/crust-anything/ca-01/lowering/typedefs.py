"""Struct and enum definitions of the pinned crate, read strictly from source.

MIR text does not print field lists, so they come from here. Only plain
definitions are accepted: no generics, no attributes on fields, no explicit
discriminants, one definition per name and file. emit.py cross-checks each
field access against the type rustc printed for it, and every struct literal
against the field order below.
"""
import re
from pathlib import Path

from .mir import Reject, split_top

NOISE = re.compile(r"""//[^\n]*|/\*.*?\*/|b?r(\#*)".*?"\1|b?"(?:\\.|[^"\\])*"|'(?:\\.|\\u\{[0-9a-fA-F]+\}|[^\\'])'""", re.S)


class TypeDefs:
    def __init__(self, source):
        self.root, self.files, self.cache = Path(source) / "src", {}, {}

    def text(self, module):
        """Comment- and literal-free text of a module file, or None."""
        if module not in self.files:
            rel = Path(*module.split("::"))
            hits = [p for p in (self.root / rel.with_suffix(".rs"), self.root / rel / "mod.rs") if p.is_file()]
            self.files[module] = NOISE.sub(" ", hits[0].read_text(encoding="utf-8")) if len(hits) == 1 else None
        return self.files[module]

    def get(self, path):
        """`a::b::Name` -> ("struct", [(field, type)]) or ("enum", [(variant, [(field, type)])])."""
        if path not in self.cache:
            try:
                self.cache[path] = self._get(path)
            except Reject as exc:
                self.cache[path] = exc
        r = self.cache[path]
        if isinstance(r, Reject):
            raise Reject(r.code, r.detail)
        return r

    def _get(self, path):
        module, _, name = path.rpartition("::")
        text = self.text(module) if module else None
        if text is None:
            raise Reject("aggregate_type", path)
        hits = [m for m in re.finditer(rf"\b(struct|enum|union|type)\s+{re.escape(name)}\b", text)
                if self._depth(text, m.start()) == 0]
        if len(hits) != 1 or hits[0][1] not in ("struct", "enum"):
            raise Reject("aggregate_type", path)
        kind, rest = hits[0][1], text[hits[0].end():].lstrip()
        if rest.startswith(";"):
            return kind, []
        if rest[0] not in "{(":
            lifetimes = re.match(r"<\s*'\w+(\s*,\s*'\w+)*\s*>", rest)
            raise Reject("aggregate_type" if lifetimes else "generic", f"{path}: lifetime parameter" if lifetimes else path)
        inner = rest[1:self._close(rest)]
        if "#" in inner or "=" in inner:
            raise Reject("aggregate_type", f"{path}: attribute or discriminant")
        parts = split_top(" ".join(inner.split()))
        if kind == "enum":
            out = []
            for p in parts:
                m = re.fullmatch(r"(\w+)\s*(?:([({])(.*)[)}])?", p)
                if not m:
                    raise Reject("aggregate_type", path)
                out.append((m[1], self._fields(split_top(m[3] or ""), m[2], module)))
            return kind, out
        return kind, self._fields(parts, rest[0], module)

    def _fields(self, parts, bracket, module):
        fields = []
        for i, p in enumerate(parts):
            p = re.sub(r"^pub(\s*\([^)]*\))?\s+", "", p)
            if bracket == "(":
                fields.append((str(i), self._type(p, module)))
            else:
                n, _, t = p.partition(":")
                fields.append((n.strip(), self._type(t.strip(), module)))
        return fields

    def _type(self, t, module, steps=0):
        """Qualify names defined in the same file or imported from this crate; leave everything else alone."""
        def one(m):
            w = m[0]
            if w[0].isupper() and re.search(rf"\b(struct|enum)\s+{w}\b", self.text(module)):
                return f"{module}::{w}"
            if w[0].isupper() and w != "Option":
                return self._imported(w, module, steps)
            return {"Option": "std::option::Option"}.get(w, w)
        return re.sub(r"(?<![\w:])[A-Za-z_]\w*(?!\w|::)", one, t)

    def _imported(self, name, module, steps=0):
        """Follow `use super::..`, `self::..` and `crate::..`, through re-exports, to the defining
        module. Any other name is returned as it is and gets blocked by its own class."""
        text, paths = self.text(module), []
        if text is None or steps > 4:
            raise Reject("aggregate_type", f"import of {name}")
        if re.search(rf"\b(struct|enum)\s+{name}\b", text):
            return f"{module}::{name}"
        alias = [m for m in re.finditer(rf"\btype\s+{name}\s*(<[^=]*)?=([^;]*);", text) if self._depth(text, m.start()) == 0]
        if len(alias) == 1 and not alias[0][1] and steps <= 4:
            return self._type(" ".join(alias[0][2].split()), module, steps + 1)
        for u in re.finditer(r"\buse\s+([^;]*);", text):
            if self._depth(text, u.start()) == 0 and re.search(rf"\b{name}\b", u[1]):
                m = re.fullmatch(rf"((?:\w+::)+)(?:{name}|\{{((?:\s*\w+\s*,?)+)\}})", u[1].strip())
                paths.append(m[1].split("::")[:-1] if m else [])
        if not paths or paths[0][:1] not in (["super"], ["self"], ["crate"], []):
            return name
        if len(paths) != 1 or not paths[0]:
            raise Reject("aggregate_type", f"import of {name}")
        at = [] if paths[0][0] == "crate" else module.split("::")
        for part in paths[0]:
            if part == "super":
                at = at[:-1]
            elif part not in ("self", "crate"):
                at.append(part)
        return self._imported(name, "::".join(at), steps + 1) if at else self.no_root(name)

    @staticmethod
    def no_root(name):
        raise Reject("aggregate_type", f"import of {name} from the crate root")

    @staticmethod
    def _depth(text, end):
        return text.count("{", 0, end) - text.count("}", 0, end)

    @staticmethod
    def _close(s):
        depth = 0
        for i, c in enumerate(s):
            depth += (c in "([{") - (c in ")]}")
            if depth == 0:
                return i
        raise Reject("aggregate_type", "unbalanced definition")


DEFS = None


def install(source):
    global DEFS
    DEFS = TypeDefs(source) if source else None

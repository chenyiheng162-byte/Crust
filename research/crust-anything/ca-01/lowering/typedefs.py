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
            raise Reject("generic", path)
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

    def _type(self, t, module):
        """Qualify names defined in the same file; leave everything else alone."""
        def one(m):
            w = m[0]
            if w[0].isupper() and re.search(rf"\b(struct|enum)\s+{w}\b", self.text(module)):
                return f"{module}::{w}"
            return {"Option": "std::option::Option"}.get(w, w)
        return re.sub(r"(?<![\w:])[A-Za-z_]\w*(?!\w|::)", one, t)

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

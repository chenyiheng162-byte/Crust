"""Strict reader for the textual MIR of one pinned rustc (`--emit=mir`).

Input is the compiler's own optimized MIR (mir-opt-level 1, overflow checks
on, spans on, untrimmed paths). Every type, overflow check, method resolution
and cfg decision in it was made by rustc. Anything this reader does not know
raises Reject with a reason code; nothing is guessed.
"""
import re
from dataclasses import dataclass, field


class Reject(Exception):
    def __init__(self, code, detail=""):
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code, self.detail = code, detail


@dataclass
class Body:
    path: str
    kind: str                      # fn | const
    args: list                     # [(local, type)]
    ret: str
    locals: dict = field(default_factory=dict)   # local -> type
    names: dict = field(default_factory=dict)    # local -> debug name
    blocks: dict = field(default_factory=dict)   # int -> [statement]; last is terminator
    file: str = None
    line_lo: int = None            # smallest / largest source line seen
    line_hi: int = None
    ctfe: bool = False
    text: str = ""
    simple: str = None             # `const X: T = const 9_usize;`
    mutable: bool = False          # static mut


COMMENT = re.compile(r"\s*// (?:in scope|scope|return place in scope) \d* ?.*$")
SPAN = re.compile(r" at (\S+?\.rs):(\d+):(\d+): (\d+):(\d+)")


def split_top(s, sep=","):
    """Split at top level, honouring brackets, strings and chars."""
    out, depth, cur, i, n = [], 0, [], 0, len(s)
    while i < n:
        c = s[i]
        if c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            cur.append(s[i:j + 1])
            i = j + 1
            continue
        if c == "'":
            m = re.match(r"'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^\\'])'", s[i:])
            if m:
                cur.append(m[0])
                i += len(m[0])
                continue
        if c in "([{<":
            depth += 1
        elif c in ")]}" or (c == ">" and s[i - 1] not in "-="):
            depth -= 1
        if c == sep and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1
    last = "".join(cur).strip()
    if last:
        out.append(last)
    return out


def norm_type(t):
    t = re.sub(r"for<[^>]*> ", "", t.strip())
    t = re.sub(r"'(?:static|_|[a-z]\w*|\{erased\}) ?,? ?", "", t)
    t = t.replace("<>", "")
    return t.strip()


def _signature(head):
    """`path(_1: T, ...) -> R` -> (path, args, ret)."""
    m = re.search(r"\((?=_1: |\) -> )", head)
    if not m:
        raise Reject("mir_syntax", head[:80])
    i, depth = m.start(), 0
    for j in range(i, len(head)):
        c = head[j]
        if c in "([{<":
            depth += 1
        elif c in ")]}" or (c == ">" and head[j - 1] not in "-="):
            depth -= 1
            if depth == 0:
                break
    args = []
    for part in split_top(head[i + 1:j]):
        k, _, t = part.partition(": ")
        args.append((k, norm_type(t)))
    rest = head[j + 1:]
    if not rest.startswith(" -> "):
        raise Reject("mir_syntax", head[:80])
    return head[:i], args, norm_type(rest[4:])


def parse(text):
    """Yield Body for each fn / const / static of the dump, in dump order."""
    lines = text.split("\n")
    i, n, ctfe = 0, len(lines), False
    while i < n:
        ln = lines[i]
        if ln.startswith("// MIR FOR CTFE"):
            ctfe = True
            i += 1
            continue
        code = COMMENT.sub("", ln)
        m = re.match(r"(const |static (?:mut )?|fn |const fn )", code)
        if not m or ln[0] in " \t":
            i += 1
            continue
        start = i
        if code.endswith("{"):
            j = i + 1
            while lines[j] != "}":
                j += 1
        else:
            j = i
        chunk = lines[i:j + 1]
        try:
            yield _body(code, chunk, ctfe)
        except Reject as exc:
            b = Body(path=code[:120], kind="bad", args=[], ret="", text="\n".join(chunk))
            b.simple = str(exc)
            yield b
        ctfe = False
        i = max(j, start) + 1


def statics(text):
    """`alloc12` -> path of the immutable static it stands for."""
    return dict(re.findall(r"^(alloc\d+) \(static: ([\w:]+), size", text, re.M))


def _body(code, chunk, ctfe):
    if code.startswith("fn "):
        path, args, ret = _signature(code[3:].rstrip("{").rstrip())
        b = Body(path=path, kind="fn", args=args, ret=ret, ctfe=ctfe)
    else:
        kind = "static" if code.startswith("static") else "const"
        m = re.match(r"(?:const |static mut |static )((?:<impl at [^>]*>|<(?!impl at )|[^<])*?)(?<!:): (.*?) = (.*)$", code)
        if not m:
            raise Reject("mir_syntax", code[:80])
        b = Body(path=m[1], kind=kind, args=[], ret=norm_type(m[2]), ctfe=ctfe,
                 mutable=code.startswith("static mut"))
        if not code.endswith("{"):
            b.simple = m[3].rstrip(";")
            b.text = code
            return b
    b.text = "\n".join(chunk)
    for a, t in b.args:
        b.locals[a] = t
    spans = []
    cur = None
    for ln in chunk[1:-1]:
        if re.match(r"\s*//", ln) or not ln.strip():
            continue
        for s in SPAN.finditer(ln):
            if not s[1].startswith("/"):
                spans.append((s[1], int(s[2]), int(s[4])))
        s = COMMENT.sub("", ln).strip()
        if not s:
            continue
        if cur is None:
            m = re.match(r"let (?:mut )?(_\d+): (.*);$", s)
            if m:
                b.locals[m[1]] = norm_type(m[2])
                continue
            m = re.match(r"debug (.*?) => (.*);$", s)
            if m:
                if re.fullmatch(r"_\d+", m[2]):
                    b.names.setdefault(m[2], m[1])
                continue
            if re.match(r"scope \d+.*\{$", s) or s == "}":
                continue
        m = re.match(r"bb(\d+)(?: \(cleanup\))?: \{$", s)
        if m:
            cur = b.blocks.setdefault(int(m[1]), [])
            continue
        if s == "}":
            continue
        if cur is None or not s.endswith(";"):
            raise Reject("mir_syntax", s[:80])
        s = s[:-1]
        if re.match(r"(StorageLive|StorageDead|ConstEvalCounter|nop|FakeRead|AscribeUserType|PlaceMention|Retag)\b", s):
            continue
        cur.append(s)
    if spans:
        b.file = spans[0][0]
        same = [x for x in spans if x[0] == b.file]
        b.line_lo = min(x[1] for x in same)
        b.line_hi = max(x[2] for x in same)
    return b


# ---------------------------------------------------------------- places
@dataclass(frozen=True)
class Place:
    local: str
    proj: tuple = ()               # ("deref",) ("field",i,ty) ("variant",name) ("index",local) ("const",i)


class _P:
    def __init__(self, s):
        self.s, self.i = s, 0

    def eat(self, t):
        if self.s.startswith(t, self.i):
            self.i += len(t)
            return True
        return False

    def need(self, t):
        if not self.eat(t):
            raise Reject("mir_syntax", self.s[:80])

    def place(self):
        if self.eat("("):
            if self.eat("*"):
                p = self.place()
                self.need(")")
                p = Place(p.local, p.proj + (("deref",),))
            else:
                p = self.place()
                if self.eat(" as "):
                    m = re.compile(r"(variant#)?\w+").match(self.s, self.i)
                    self.i = m.end()
                    self.need(")")
                    p = Place(p.local, p.proj + (("variant", m[0]),))
                elif self.eat("."):
                    m = re.compile(r"\d+").match(self.s, self.i)
                    self.i = m.end()
                    self.need(": ")
                    depth, j = 0, self.i
                    while True:
                        c = self.s[j]
                        if c in "([{<":
                            depth += 1
                        elif c in ")]}" or (c == ">" and self.s[j - 1] not in "-="):
                            if depth == 0:
                                break
                            depth -= 1
                        j += 1
                    ty = norm_type(self.s[self.i:j])
                    self.i = j
                    self.need(")")
                    p = Place(p.local, p.proj + (("field", int(m[0]), ty),))
                else:
                    raise Reject("mir_syntax", self.s[:80])
        else:
            m = re.compile(r"_\d+").match(self.s, self.i)
            if not m:
                raise Reject("mir_syntax", self.s[:80])
            self.i = m.end()
            p = Place(m[0])
        while self.eat("["):
            m = re.compile(r"(_\d+)\]").match(self.s, self.i)
            if m:
                p = Place(p.local, p.proj + (("index", m[1]),))
                self.i = m.end()
                continue
            m = re.compile(r"(\d+) of \d+\]").match(self.s, self.i)
            if m:
                p = Place(p.local, p.proj + (("const", int(m[1])),))
                self.i = m.end()
                continue
            raise Reject("slice_pattern", self.s[:80])
        return p


def parse_place(s):
    p = _P(s)
    r = p.place()
    if p.i != len(s):
        raise Reject("mir_syntax", s[:80])
    return r


def try_place(s):
    try:
        return parse_place(s)
    except (Reject, AttributeError, IndexError):
        return None


TERM_CALL = re.compile(r"^(.*?) = (.*) -> (?:\[return: bb(\d+), unwind.*\]|unwind .*)$", re.S)


def is_terminator(s):
    return bool(re.match(r"(goto|switchInt|return|unreachable|assert|drop|resume|abort|terminate|falseEdge|falseUnwind|tailcall|yield|asm)\b", s)
                or " -> [return: bb" in s or s.endswith("-> unwind continue")
                or re.search(r" -> unwind (bb\d+|unreachable|terminate.*)$", s))


def successors(s):
    """Non-unwind successor blocks of a terminator."""
    m = re.match(r"goto -> bb(\d+)$", s)
    if m:
        return [int(m[1])]
    m = re.match(r"switchInt\(.*\) -> \[(.*)\]$", s)
    if m:
        return [int(x) for x in re.findall(r": bb(\d+)", m[1])]
    m = re.search(r"-> \[(?:return|success): bb(\d+)(?:, unwind.*)?\]$", s)
    if m:
        return [int(m[1])]
    return []


def split_call(s):
    """`dest = callee(args) -> ...` -> (dest, callee, [args], return block | None)."""
    m = TERM_CALL.match(s)
    if not m:
        raise Reject("mir_syntax", s[:80])
    call = m[2]
    if not call.endswith(")"):
        raise Reject("mir_syntax", s[:80])
    # last top-level parenthesis group
    depth, i, instr = 0, len(call) - 1, False
    starts = []
    j = 0
    while j < len(call):
        c = call[j]
        if c == '"':
            j += 1
            while call[j] != '"':
                j += 2 if call[j] == "\\" else 1
        elif c == "'" and re.match(r"'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^\\'])'", call[j:]):
            j += len(re.match(r"'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^\\'])'", call[j:])[0]) - 1
        elif c in "([{<":
            if depth == 0 and c == "(":
                starts.append(j)
            depth += 1
        elif c in ")]}" or (c == ">" and call[j - 1] not in "-="):
            depth -= 1
        j += 1
    k = starts[-1]
    return m[1], call[:k], split_top(call[k + 1:-1]), int(m[3]) if m[3] else None

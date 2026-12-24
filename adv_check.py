# independent adversarial differential: interpreter vs generated Lean
import sys, itertools
sys.path.insert(0, ".")
from tests.test_codegen_lean_checked import mismatches, MAX
from compiler.interp import load_module
from compiler.errors import CompileError
from compiler.codegen_lean import generate_checked_module
SRC = """
fn def(Nat: u64, List: u64) -> u64 { let Unit: u64 = later(Nat, List); Unit }
fn later(if_: u64, then_: u64) -> u64 { if if_ > then_ { if_ - then_ } else { trap("x") } }
fn T(a: u64, b: u64) -> u64 { let x: u64 = if a == 0 { trap("z") } else { b / a }; x + a }
fn m(a: u64, b: u64) -> u64 { match a == b { true => ceildiv(a, b, 3), _ => muldiv(a, b, a - b) } }
fn s(a: u64, b: u64) -> bool { assert(a != b); a < b || a / b > 1 && a % b == 0 }
fn e(a: u64, b: u64) -> u64 { if a > b { if b == 0 { return a; }; return a / b; } else if a == b { return 7; }; let d: u64 = b - a; d * d }
fn max(max: u64, min: u64) -> u64 { let m: u64 = max % (min + 1); let min_: u64 = m + min; min_ }
fn o(a: u64, b: u64) -> u64 { def(a, b) + T(b, a) * m(a, b) }
"""
V = [0, 1, 2, 3, 10000, 2**32, 2**63, MAX - 1, MAX]
names = ["def", "later", "T", "m", "s", "e", "max", "o"]
try:
    load_module(SRC)
except CompileError as ex:
    print("source rejected by checker:", ex); sys.exit(2)
cases = [(n, list(p)) for n in names for p in itertools.product(V, repeat=2)]
bad = mismatches(SRC, cases)
print("cases", len(cases), "mismatches", len(bad), bad[:10])

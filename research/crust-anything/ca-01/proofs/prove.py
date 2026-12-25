#!/usr/bin/env python3
"""Theorems about some of the generated Crust functions.

    python3 proofs/prove.py            check Proofs.lean against out/ and audit it (needs Lean 4.36.0)
    python3 proofs/prove.py --write    regenerate its generated part first

Proofs.lean is compiler/codegen_lean.py's checked-u64 output for the Crust files
named in PROVED, followed by hand-written proofs. The generated part is made again
from out/ each time, so the theorems are always about the committed Crust. The
verdict comes from prover/lean_audit.py: Lean, a kernel replay, and the axioms.
Lean is $CRUST_LEAN, else the elan one, else `lean` on PATH.
"""
import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CA01 = HERE.parent
sys.path.insert(0, str(CA01.parents[2]))
from compiler.codegen_lean import generate_checked_module  # noqa: E402
from compiler.interp import load_module  # noqa: E402

LEAN = HERE / "Proofs.lean"
NAMESPACE = "Crust.CA01"
END = f"\nend {NAMESPACE}\n"
# file in out/ -> the theorem about it. A body counts as proved only if it is listed here.
PROVED = {
    "bit_manipulation__swap_odd_even_bits__swap_odd_even_bits": "swap_odd_even_bits_eq",
    "ciphers__tea__divide_u64": "divide_u64_eq",
    "ciphers__tea__from_block": "from_block_eq",
    "conversions__roman_numerals__char_to_value": "char_to_value_eq",
    "data_structures__b_tree__impl_b_tree_45__new": "b_tree_props_new_eq",
    "data_structures__fenwick_tree__lowbit": "lowbit_eq",
    "graph__strongly_connected_components__get_discover_time": "get_discover_time_eq",
    "graph__strongly_connected_components__is_in_stack": "is_in_stack_eq",
    "graph__strongly_connected_components__set_done": "set_done_eq",
    "graph__two_satisfiability__variable": "variable_eq",
    "hashing__blake2b__add": "blake2b_add_eq",
    "hashing__blake2b__ceil": "blake2b_ceil_eq",
    "hashing__sha1__ch": "sha1_ch_eq",
    "hashing__sha1__maj": "sha1_maj_eq",
    "hashing__sha1__parity": "sha1_parity_eq",
    "math__random__impl_random_22__next": "pcg32_next_eq",
    "math__square_pyramidal_numbers__square_pyramidal_number": "square_pyramidal_number_eq",
}


def merged(root=CA01):
    """The functions of the listed files, each once. A name with two different texts is refused."""
    fns = {}
    for name in PROVED:
        text = (root / "out" / f"{name}.crust").read_text()
        for fn in re.findall(r"(?ms)^fn .*?^\}$", text):
            head = fn.split("(")[0][3:]
            if fns.setdefault(head, fn) != fn:
                raise ValueError(f"two versions of {head}")
    return "\n\n".join(fns.values()) + "\n"


def generated(root=CA01):
    return generate_checked_module(load_module(merged(root)), NAMESPACE)


def problem(root=CA01):
    """What is wrong with Proofs.lean as text, or None. Lean itself is not run here."""
    text = (root / "proofs" / "Proofs.lean").read_text(encoding="utf-8")
    head, _, tail = text.partition(END)
    if head + END != generated(root):
        return "Proofs.lean is not about the committed Crust files"
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", tail):
        return "Proofs.lean uses a word that is not allowed in a proof"
    missing = [t for t in PROVED.values() if not re.search(rf"(?m)^theorem {t}\b", tail)]
    return f"no theorem {missing[0]}" if missing else None


def audit():
    """-> (Lean version, audit result) of the committed file."""
    from prover.engine import find_lean, lean_version
    from prover.lean_audit import audit as run
    lean = find_lean()
    if not lean:
        raise RuntimeError("Lean not found: set CRUST_LEAN")
    return lean_version(lean), run(lean, LEAN.read_text(encoding="utf-8"), [f"{NAMESPACE}.{t}" for t in PROVED.values()], timeout=600)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--write", action="store_true", help="rewrite the generated part")
    if p.parse_args(argv).write:
        tail = LEAN.read_text(encoding="utf-8").partition(END)[2] if LEAN.exists() else ""
        LEAN.write_text(generated() + tail, encoding="utf-8")
    bad = problem()
    if bad:
        print(f"FAIL: {bad}")
        return 1
    version, result = audit()
    print(version)
    if not result.accepted:
        print(f"{result.log}\nFAIL: {result.reason}")
        return 1
    for name, r in sorted(result.theorems.items()):
        print(f"{name}: {', '.join(r['axioms']) or 'no axioms'}")
    print(f"PASS: {len(PROVED)} generated functions have a theorem")
    return 0


if __name__ == "__main__":
    sys.exit(main())

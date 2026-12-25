# Automatic lowering to Crust

`lower.py` turns rustc's own MIR for the pinned TheAlgorithms/Rust commit into
Crust. No body is ported by hand. A construct without an exact rule is blocked
with a reason code, and the body stays in the denominator. The idea of a
fail-closed lowerer with receipts follows #511; no file of it is used here.

## Commands

    python3 lower.py mir   --source SRC --cargo-home HOME --mir pinned.mir
    python3 lower.py lower --source SRC --mir pinned.mir
    python3 lower.py check --source SRC --mir pinned.mir
    python3 tests/test_helpers.py
    python3 tests/test_lowering.py

Python 3.12 and rustc 1.97.1 are required. `HOME` is a cargo home that already
holds the locked crates; `mir` runs cargo offline. The comparison with the pinned
Rust crate is `../differential.py`.
`inventory.json` and `inventory/Cargo.lock` come from the inventory step.
`check` lowers again and compares every byte; it needs the MIR file, which is
rebuilt with `mir` (its SHA-256 is recorded in `lowering.json`).

Build scripts of dependencies never run: `stub_wrapper.sh` compiles
`stub_build.rs` in their place. Procedural macros of the dependencies do run
inside rustc; `inventory/reviewed-code.json` lists the reviewed ones.

## Method

- rustc decides types, overflow checks, `cfg` and method resolution.
- Every join block or loop header becomes a function over its live locals, so
  `while`, `for`, `break`, `continue` and early return are ordinary calls.
- Mutation becomes a fresh binding. `&mut` parameters come back as extra results.
- A result with k scalars gives k functions `__r0 ..`. Each keeps every
  operation that can panic, so all of them trap exactly when Rust panics.
- The value encoding is in the `encoding` field of `lowering.json`, and each
  entry's `interface` gives parameter order and result functions.
- f64 `+ - * /`, comparison, sqrt, rounding and casts run as integer software
  binary64. Functions whose precision Rust leaves open (`powi`, `sin`, `ln` ..)
  or whose signed-zero result is open (`max`, `min`) are blocked. So are f32,
  `%` on floats, and anything that reads the bits of a NaN.

## Limits

- Loops use recursion. The reference interpreter finishes 197 iterations at
  Python's default recursion limit of 1000 and 19,997 at 100,000. Running out
  of depth is an interpreter error, never a wrong value.
- A recursive body with k result scalars repeats its calls k times per level.
  `logarithmic_fibonacci` and `recursive_lucas_number` are exponential here.
- Bodies over 512 KiB of output are blocked (`output_too_large`, two sudoku bodies).
- `find` and `filter` accept a closure only if it does not change what it captured.
- `generic` bodies have no single monomorphic MIR and are not instantiated.
- Differential runs are samples, not proofs. `../proofs/` has theorems for a few bodies.

# CA-01: TheAlgorithms/Rust, automatic translation to Crust

Research for issue #512. Source: [TheAlgorithms/Rust](https://github.com/TheAlgorithms/Rust)
at `976f1cdcdab3fab85301c38b28c28e6c5c503e9a` (MIT).

## Result

The compiler lists 1,337 active function bodies. `lower.py` turned 196 of them
into Crust. The other 1,141 are blocked, each with a reason, and stay in the count.

| | bodies | without `f64` | with `f64` |
| --- | ---: | ---: | ---: |
| Generated | 196 | 128 | 68 |
| Type-checked | 196 | 128 | 68 |
| Executable: returned a value in the Crust interpreter | 196 | 128 | 68 |
| Runtime-tested: same outcome as the original Rust on every compared input | 194 | 126 | 68 |
| Proved: a theorem about the generated Crust for all inputs | 17 | 17 | 0 |

- No body was ported by hand. `lower.py` reads rustc's own MIR.
- 85,218 inputs were compared with the original Rust, overflow checks on: 76,548
  returned a value, 8,670 panicked and trapped, 0 differed. This is testing, not proof.
- On 2,137 more inputs the Crust interpreter hit its limit. They are counted apart
  and are not passes. Rust finished 1,373 of them; on 764 it also passed 300 ms or
  ran out of stack.
- Two generated bodies are nested inside other functions and cannot be called from
  outside, so they were not compared with Rust.
- 11 of 11 deliberately wrong translations were caught.
- "Proved" is about Crust's Lean model of the generated code against a separately
  written statement. It is not a proof that the Crust equals the Rust.

19 of the 196 only store or return their arguments or constants
(constructors, getters, conversions).

The 1,337 are named functions and methods. 359 closures and 261 derived trait
functions are listed in `inventory.json` apart and are not in the count, as in the
reference.

## Commands

Python 3.12. From this directory:

```sh
python3 verify.py
```

That checks every hash and count, type-checks all files, runs the Crust side again
and compares its transcripts with the hashes that the Rust side produced. It takes
about seven minutes and needs no Rust. It prints NOT RUN for the stages below.

To make everything again from the source (rustc 1.97.1 with `rustc-dev`, Lean 4.36.0):

```sh
rustup toolchain install 1.97.1 --component rustc-dev,llvm-tools   # Linux needs llvm-tools
python3 inventory/inventory.py fetch --source SRC --cargo-home CARGO     # network
python3 verify.py --source SRC --cargo-home CARGO --lean --all           # offline
```

Tests:

```sh
CA01_SOURCE=SRC CA01_CARGO_HOME=CARGO python3 inventory/test_inventory.py
python3 tests/test_helpers.py
python3 tests/test_lowering.py
CA01_SOURCE=SRC python3 tests/test_verify.py
```

`ci/` has an image and a workflow that do the same on Linux with no network.
It has not been run yet. The committed records were made on macOS arm64.

## Files

| | |
| --- | --- |
| `inventory.json`, `inventory/` | the 1,337 bodies and the rustc driver that lists them |
| `lower.py`, `lowering/` | MIR to Crust |
| `lowering.json`, `out/` | status, reason, hash and interface of every body; the 196 Crust files |
| `differential.py`, `differential.json` | both sides on the same inputs; wrong translations |
| `proofs/` | the generated Lean model and 17 theorems |
| `verify.py`, `receipt.json` | all checks; counts and the SHA-256 of every file |

## How the comparison works

A copy of the crate gets one dispatcher appended to each module; no function body is
edited. For each body the inputs are a small-value grid, a grid of type boundaries,
inputs where all parameters are equal, inputs with one NaN, and seeded random values,
some near the constants of the body. A returned value must
be equal bit for bit (every NaN counts as one value). A panic must be a trap in every
result function. Panic messages are not compared.

If the Rust process passes its time limit or runs out of stack, that input is
recorded as a limit, and the process starts again with the next input.

## Wrong translations

Each one is an edit of a real generated file.

| Edit | Inputs that catch it |
| --- | ---: |
| range check dropped | 122 of 636 |
| loop bound off by one | 46 of 343 |
| loop start off by one | 19 of 351 |
| operands swapped | 416 of 639 |
| wrapping treated as checked | 73 of 589 |
| checked treated as wrapping | 297 of 343 |
| break dropped | 156 of 313 |
| early return dropped | 14 of 353 |
| wrong callee | 301 of 358 |
| signed compared as unsigned | 178 of 360 |
| panic lost in one result | 1 of 349 |

844 random one-token edits were also tried; 707 were caught. The other 137 are
listed in `differential.json`. `python3 differential.py survivors` tries them on up to
1,000 more random inputs per body: none was caught. Many cannot change the result (dead
code, a mask that is already implied), but they were not all sorted by hand, so
some may still be gaps in the inputs.

The translator is also tested away from the pinned source. `tests/test_lowering.py`
compares it with rustc on small functions written for it (shifts past the width, signed
division, ranges that end at the largest value, evaluation order, labelled loops) and on
150 seeded random functions. It checks that 39 other functions are refused, each with
its reason, and that both sets catch ten wrong lowering rules.

`tests/test_verify.py` checks that `verify.py` refuses an edited receipt, a deleted or
invented inventory row, an edited program, an extra file, an edited proof, a forged
differential, and wrong Crust with every hash made to fit. With `CA01_SOURCE` it also
checks edited source.

## Blocked bodies

| Reason | Bodies | | Reason | Bodies |
| --- | ---: | --- | --- | ---: |
| generic | 405 | | array_too_large | 11 |
| vec | 251 | | fmt | 10 |
| string | 157 | | macro_expansion | 10 |
| float | 84 | | nondeterministic_or_io | 8 |
| slice | 83 | | dependency_blocked | 4 |
| heap_pointer | 32 | | float_signed_zero_choice | 2 |
| collection | 20 | | no_unique_mir_body | 2 |
| bigint | 16 | | output_too_large | 2 |
| float_unspecified_precision | 16 | | closure | 1 |
| float32 | 14 | | float_rem | 1 |
| aggregate_type | 11 | | iterator_adapter | 1 |

## Limits

- The count of 1,337 equals the Blood Anything reference. That reference has no
  per-body list, so the two sets may still differ. Only default features were listed.
- Loops become recursion. The interpreter finishes 197 iterations at Python's default
  recursion limit of 1000, 1,997 at 10,000 and 19,997 at 100,000. After that it stops
  with an error; it does not return a wrong value. The comparison allows 20,000 calls
  and a nesting of 4,000 for each result function.
- 20 bodies hit that limit on some inputs. Three are exponential in Crust and were
  compared on few inputs: `_logarithmic_fibonacci` and `logarithmic_fibonacci` on 16
  (`n` up to 15, so the high half of their `u128` results was always zero), and
  `recursive_lucas_number` on 19.
- `f64` runs as integer software binary64. Functions whose precision Rust leaves open
  are blocked.
- The build scripts of dependencies were reviewed. The inventory step runs them; the
  other two builds replace them with a stub. One procedural macro crate is loaded.
  The review was done with AI help and is not an independent audit.
- The local runs were offline: the inventory under a network-deny sandbox, the other
  builds with `cargo --offline`. They did not run in a container.
- The Lean theorems trust `compiler/codegen_lean.py` to model the interpreter.

## License

The Crust files in `out/` are translations of MIT code: Copyright (c) 2019 The
Algorithms, text in `inventory/LICENSE-TheAlgorithms`. The rest is Apache-2.0.
`REUSE.toml` in this directory records both. The root `REUSE.toml` still adds its
default proprietary label to everything under `research/`; that file was not changed.

The idea of a translator that refuses what it does not know and writes a receipt
follows #511. No file of #511 is used or changed. Written with AI assistance (Claude Code).

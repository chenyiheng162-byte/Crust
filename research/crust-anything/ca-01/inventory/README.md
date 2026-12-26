# CA-01 inventory

`../inventory.json` lists the function bodies of
[TheAlgorithms/Rust](https://github.com/TheAlgorithms/Rust) at commit
`976f1cdcdab3fab85301c38b28c28e6c5c503e9a` (MIT, license text in
`LICENSE-TheAlgorithms`) as rustc sees them after `cfg` resolution and macro
expansion. It is not a text scan: `driver.rs` reads `hir_body_owners()` from
the compiler. It approaches the problem the same way as the Blood Anything
typed driver (counting rule read from its public repository); no code from it
or from PR #511 is used.

Pinned: rustc 1.97.1 (stable), features `big-math` and `default`, profile
`cargo check --lib`, host `aarch64-apple-darwin` for the committed file.
Crate versions are fixed by `Cargo.lock` in this directory.

## Commands

From this directory. `SRC` and `CARGO` are any two empty or new locations.

```sh
rustup toolchain install 1.97.1 --component rustc-dev,llvm-tools   # Linux needs llvm-tools
python3 inventory.py fetch --source "$SRC" --cargo-home "$CARGO"   # network
python3 inventory.py run   --source "$SRC" --cargo-home "$CARGO"   # offline
python3 inventory.py check --source "$SRC"
CA01_SOURCE="$SRC" CA01_CARGO_HOME="$CARGO" python3 test_inventory.py -v
```

`run` builds the driver with `RUSTC_BOOTSTRAP=1` (it uses `rustc_private`),
copies only the pinned files to a temporary directory, and runs
`cargo check --offline --locked` with a cleared environment. Network access is
denied with `sandbox-exec` on macOS or `unshare -rn` on Linux when available;
`run` prints which guard was used.

## Counts

| | |
| --- | ---: |
| Active function bodies (the denominator) | 1337 |
| plain functions | 755 |
| methods with `self` | 312 |
| associated functions without `self` | 127 |
| trait impl functions | 136 |
| trait default functions | 7 |
| Of those: generic | 406 |
| Of those: produced by a local `macro_rules!` | 26 |
| Of those: nested inside another function | 9 |
| Listed separately, not counted: closures | 359 |
| Listed separately, not counted: derived impl functions | 261 (78 are `Debug::fmt`) |

The reference figure from Blood Anything `docs/status.md` for this library is
1337. The totals are equal. That document does not publish a per-body list, so
equal totals do not show that the two sets are identical.

How other ways of counting would differ:

- Closures have their own compiler body. Counting them gives 1696. A closure's
  calls are credited to the enclosing function.
- Derived implementations are excluded, including the `Debug::fmt` bodies that
  the reference driver can emit but also leaves out of its total.
- Test functions and `#[cfg(test)]` modules are not compiled in this profile.
  The number of test bodies was not measured: that needs the `quickcheck`
  procedural macros, which were not reviewed and were not run.
- `cfg` removes, for example, the 32-bit `generate_index` in `bogo_sort.rs`.
- Macro output is counted per generated function (`impl_kmeans!` yields four
  functions for `f32` and four for `f64` from the same text).
- Feature choice matters. Only the default feature set was inventoried.
- 228 bodies of constants, statics and anonymous constants are not functions.

All 421 `.rs` files under `src/` were read by the compiler. No function was
dropped because of a dependency: the whole library type-checked.

## Entry fields

`id` is `path@file:line_start:first 12 hex digits of sha256`. `sha256` covers
the source bytes `byte_start..byte_end` (after BOM removal and CRLF to LF).
For a macro-generated body that text is the macro template, so it can contain
`$name` variables and two instances can share a hash; check `expansion`.
`cfg_in_text` marks a body whose text mentions `cfg`, so a translator must not
treat the text as the compiled body. `reachable` means nameable from outside
the crate. `deps` are directly called local functions (including calls made in
closures); `derived_calls` are calls to derived functions.
`external_calls` are calls outside the crate and `unresolved_calls` are trait
calls with no single implementation at this point. Uses of constants, statics
and types are not listed, and neither is a function passed only through a
generic parameter.

## Code that runs at build time

`reviewed-code.json` holds the file hashes and one-line conclusion for every
crate that runs code during `cargo check`: six build scripts (and `autocfg`,
which two of them use) and one procedural macro, `nalgebra-macros`. On x86-64
there is a seventh build script, `cpufeatures`. `run`
refuses to start cargo's build if any other build script or procedural macro
appears, or if a reviewed file changed. The macro's own libraries (`syn`,
`quote`, `proc-macro2`, `unicode-ident`) are pinned by lock file checksum but
their sources were not read line by line. The review was done with AI
assistance; it is not an independent audit.

## Limits

- Byte-identical output is expected only on the same host triple with the same
  files in this directory; `toolchain` records the host's `cfg`.
- Linux replay (`../ci/`) is provided but has not been run yet.
- The local macOS run is sandboxed against network access; it is not a
  container.
- Changing `driver.rs`, `inventory.py` or `reviewed-code.json` changes the
  `producer` hashes, so the inventory must be regenerated.

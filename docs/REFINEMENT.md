# From `processor.rs` to `Model.step`

The program's Rust code and the Lean model are linked in two steps:

1. `formal/PqRegistry/Processor.lean` copies `process` line by line. This step is **read and tested**, not proved.
2. `formal/PqRegistry/Refinement.lean` proves that this copy agrees with `Model.step`.

Rust line numbers are those of `f22365ffcc93a55e98833fac0031b3d5feb89f4a`.

## Reproduce

```sh
python3 -m venv ../refinement-venv
../refinement-venv/bin/pip install solders==0.29.0
cd formal
lake build
lake exe conformance ../vectors/pq-key-registry-v1.json
lake env lean RefinementAudit.lean
lake env leanchecker PqRegistry.Refinement
cd ..
../refinement-venv/bin/python scripts/check_registry_refinement.py --mutants --check
```

The last command reads the mainnet program (two `getAccountInfo` calls, pinned by SHA-256) and sends nothing.
With `--elf FILE` it makes no network call.

## What is proved

For every instruction data, account list and bank, under the assumptions below. The one that restricts the bank is
`RecOk`: the record address is unused or holds a record that decodes.

| Theorem | Statement |
|---|---|
| `process_refines` | `process` returns the same error as `expected`, or succeeds with the same balances and records. `expected` is `Model.step` inside the three parts it skips: decoding, short account lists, u64 overflow |
| `process_ok` | a successful `process` is a successful `step`, so theorems about `step` carry over; `process_only_owner` is one example |
| `process_preserves` | `RecOk`, the condition on record accounts that `process_refines` needs, still holds afterwards, at every address |
| `unpackIx_eq` | the decoder written as in Rust (`chunks_exact(2)`) equals the model's `unpack` on every input |
| `process_decodes_first` | bad data is reported whatever the accounts are |
| `process_short`, `process_two`, `process_extra` | fewer than two accounts: `NotEnoughAccountKeys` before any other check. `Register` with two: the same error, after the checks on those two. Accounts after the third are ignored |
| `process_no_overflow` | no `ArithmeticOverflow` while the two balances together fit in a u64 |
| `process_no_panic` | `copy_from_slice` always gets slices of equal length |

### Where the model and the program differ

* **Overflow.** `Remove` returns `ArithmeticOverflow` exactly when `step` gives the authority 2^64 lamports or more.
  This is the only u64 operation that can fail. The supply of SOL, about 6·10^17 lamports, is far below 2^64.
  The top-up saturates at 0, as `Nat` subtraction does, and the record's balance ends at the larger of the deposit
  and what it already held.
* **Missing third account.** The model's `systemProgram = false` stands for two outcomes: `IncorrectProgramId` when
  another account is there, `NotEnoughAccountKeys` when none is.
* **One name for two errors.** The model's `invalidAccountData` is `ProgramError::InvalidAccountData` for a read-only
  account, while the program also has `Custom(7)` for a record that does not decode. Inside `RecOk` the second cannot
  occur, so in `step` the name always means the first.

### Assumptions

* `RecOk`: the record address is a system account without data, or a program account whose data decodes. Only the
  program can sign for that address, and `process_preserves` shows that it keeps the condition.
* `Runtime`: the program is not the System Program, the authority's key has 32 bytes, and a record address is never its
  own authority (a PDA is off-curve).
* Records are compared for every owner whose record address differs from the authority's. No injectivity of PDA
  derivation is assumed.
* `create_account`, `transfer`, `allocate` and `assign` have the effects written in `Processor.Sys`.
* `Rent::get` and `Clock::get` succeed. The deposit is an arbitrary u64 here: the arithmetic inside
  `Rent::minimum_balance` belongs to the SDK and is not modelled.

## Line by line

| `processor.rs` | `Processor.lean` | Note |
|---|---|---|
| 46 `unpack(data)` | `process`, `unpackIx` | before the account list is read |
| 47-49 `[authority, record, rest @ ..]` | `process`, last match | |
| 50-52 signer | `authority.signer` | |
| 53-57 PDA | `env.derive` | abstract function |
| 58-60 record writable | `record.writable` | `ProgramError`, not `Custom(7)` |
| 67-69 `[system, ..]` | `register`, `[]` | after the three checks above |
| 70-72 system id | `system.key` | |
| 73-75 owner, empty data | `alreadyRegistered` | also for an account of another program |
| 76-78 authority writable | `authority.writable` | |
| 79-90 rent, slot, `pack` | `r`, `validateSchemes`, `encode` | the scheme list was already checked by `unpack` |
| 95-109 balance 0 | `Sys.createAccount` | |
| 110-133 pre-funded | `satSub`, `Sys.transfer`, `Sys.allocate`, `Sys.assign` | transfer only when the top-up is positive |
| 134, 150 `copy_from_slice` | `copyFromSlice` | the panic is modelled |
| 142-149 replace | `replace` | |
| 155-158 | `remove` | `load` comes before the writable check |
| 159-163 `checked_add` | `checkedAdd` | Rust evaluates the right side of `=` first, so the borrow on the left does not conflict |
| 164-167 | `remove`, last `update` | |
| 174-187 `load` | `load` | owner, decode, authority |

`RegistryRecord::pack`/`unpack` and `validate_scheme_list` are the model's `encode`, `decode` and `validateSchemes`;
see [FORMAL-VERIFICATION.md](FORMAL-VERIFICATION.md).

## How the copy is tested

`scripts/check_registry_refinement.py` sends the same transactions to `Processor.process` and to the mainnet program
bytes in LiteSVM, and compares the exact error or the owner, data and balance of both accounts.
[The receipt](../receipts/registry-refinement-litesvm.json) has the counts.

* Inputs: every flag combination with 0 to 4 accounts, every prefix of a `Register`, every tag and key count, balances
  up to 2^64 - 1, a repeated account, record data with one bit flipped in each byte, record accounts of other owners,
  and random transactions with one to four instructions.
* The runtime refuses some transactions that `process` allows, for three reasons, each listed with an example: its rent
  rule, and an authority that holds data or belongs to another program.
* Seven single edits to `Processor.lean`, such as a wrapping add, are each noticed by the comparison and by the proof.
* An error in the copy that only shows outside `RecOk` cannot break the proof. Dropping the `data_is_empty` check in
  `register` is one: only the comparison notices it, on planted system accounts that hold data.

## Not covered

* Any proof about the Rust source, the compiler or the deployed bytes. The tests are a sample.
* The System Program's failure modes, beyond the three reasons above. They are the subject of a separate bounty.
* PDA derivation, compute units, logs, and the account-info borrow rules.
* Post-quantum signatures: the program does not verify any.

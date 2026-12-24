# Formal model of the PQ key registry (Lean 4)

The Lean 4 project in [`formal/`](../formal) models the on-chain program
`clawd-pq-key-registry-program` (deployed on Clawd Chain at
`ArWFpGyeMPSno5dVwcYoHoCuSR2qA8RMHn845AADPWvD`) and its wire formats in
`clawd-pq-key-registry-interface`. It is a hand-written model: a proof about it
is a proof about the model, and the links below plus the conformance test are
what tie it to the Rust code. It is not a proof about the deployed bytes.

* Toolchain: `leanprover/lean4:v4.36.0` (`formal/lean-toolchain`). No
  dependencies: core Lean only, no Mathlib.
* Build: `cd formal && lake build` (library + `conformance` executable).
* Conformance: `cargo test -p clawd-pq-key-registry-interface --test lean_conformance`
  (set `CLAWD_REQUIRE_LEAN=1` to fail instead of skip when `lake` is missing).

Line numbers refer to commit-time sources; search for the named item if they drift.

## Definitions ↔ Rust

| Lean (`formal/PqRegistry/…`) | Rust |
|---|---|
| `Bytes.leBytes`, `Bytes.readLe` | `u16/u32/u64::to_le_bytes` / `from_le_bytes` used throughout |
| `Bytes.Sha256.hash`, `sha256` (executable, conformance only) | `sha2::Sha256` |
| `Scheme.Err` | `interface/src/error.rs:5` `RegistryError`; `program/src/processor.rs:20` `error_code`; `ProgramError::IncorrectProgramId` (`processor.rs:70`) |
| `Scheme.publicKeyLen`, `registrable` | `interface/src/scheme.rs:84` `public_key_len`, `:121` `is_registrable` |
| `Scheme.validateSchemes`, `checkAscending` | `interface/src/commitment.rs:86` `validate_scheme_list` (same check order) |
| `Scheme.MAX_KEYS` | `interface/src/lib.rs:59` `MAX_KEYS` |
| `Record.Record`, `Record.WF` | `interface/src/state.rs:24` `RegistryRecord` (array/integer widths made explicit in `WF`) |
| `Record.RECORD_LEN`, `DISC`, `VERSION` | `state.rs:34-36` `DISCRIMINATOR`, `VERSION`, `LEN` |
| `Record.encode` | `state.rs:39` `RegistryRecord::pack` |
| `Record.decode` | `state.rs:58` `RegistryRecord::unpack` |
| `Instruction.Ix` | `interface/src/instruction.rs:28` `RegistryInstruction` |
| `Instruction.TAG_*` | `instruction.rs:44-46` |
| `Ix.pack` | `instruction.rs:49` `pack` |
| `Instruction.unpack` | `instruction.rs:74` `unpack` |
| `Commitment.leafHash`, `nodeHash` | `commitment.rs:51` `leaf_hash`, `:61` `node_hash` |
| `Commitment.nextLevel`, `merkleRoot` | `commitment.rs:113` `levels`, `:131` `merkle_root` |
| `Commitment.commitmentFromRoot`, `authorityCommitment` | `commitment.rs:147` `commitment_from_root`, `:138` `authority_commitment` |
| `Model.Env.derive` | `program/src/processor.rs:53-54` `Address::find_program_address([RECORD_SEED, authority], program_id)`; `interface/src/lib.rs:62` `find_record_address` (abstract, assumed) |
| `Model.Env.rentMin`, `Env.slot` | `processor.rs:79-81` `Rent::get()`, `Clock::get()` (abstract) |
| `Model.State.records` | the 120-byte account at the record PDA, owned by the program (`processor.rs:73`, `:179`) |
| `Model.State.lamports` | account lamports |
| `Model.Call` | accounts 0-2 and their `is_signer` / `is_writable` flags (`processor.rs:47`) |
| `Model.step` (signer, PDA, writable checks) | `processor.rs:50` signer, `:55` PDA, `:58` record writable; dispatch `:63`, `:138`, `:154` |
| `Model.stepRegister` | `processor.rs:63-137`: system program `:70`, already registered `:73`, writable `:76`, deposit `:79-80`, slot `:81`, `pack` `:90`, `create_account` when the PDA is empty `:95-109`, top-up/allocate/assign when pre-funded `:110-132`, data write `:133` |
| `Model.registerTopUp`, `move` | `deposit` (`:96`) or `deposit.saturating_sub(have)` (`:112`) moved authority → PDA by the system program |
| `Model.stepReplace` | `processor.rs:138-153` |
| `Model.stepRemove` | `processor.rs:154-171`: writable `:156`, refund all lamports `:159-164`, `resize(0)` `:166`, `assign(system)` `:167` |
| `Model.load` | `processor.rs:174-187`: owner `:179` (`NotRegistered`), `unpack` (`InvalidAccountData`), authority `:183` (`AuthorityMismatch`) |

Not in `step`: `RegistryInstruction::unpack` runs before the account checks
(`processor.rs:46`), so `step` takes an already decoded `Ix`; the
`NotEnoughAccountKeys` path; u64 overflow (lamports are `Nat`). `Processor.lean`
has these three, and `Refinement.lean` proves that it agrees with `step`: see
[REFINEMENT.md](REFINEMENT.md). Not modelled anywhere: CPI failure modes of the
system program; compute units.

## Theorems

Status as of this commit (✅ proved in Lean, ⏳ `sorry`, left for the prover).

| Theorem (`formal/PqRegistry/…`) | Property | Status |
|---|---|---|
| `Theorems.step_requires_signature` | nothing succeeds without the authority's signature | ✅ |
| `Theorems.step_requires_pda` | nothing succeeds on an account other than the authority's PDA | ✅ |
| `Theorems.step_ok_preconditions` | every success was signed, PDA-matched, record writable | ✅ |
| `Theorems.stepRegister_ok`, `stepReplace_ok`, `stepRemove_ok`, `step_ok_dispatch` | exact post-state of each successful transition | ✅ |
| `Theorems.step_frame_records` | no transition touches another owner's record | ✅ |
| `Theorems.only_owner_changes_record` | only the (signing) owner can create, modify or remove their record | ✅ |
| `Theorems.step_frame_lamports` | only the signer's and its PDA's lamports change | ✅ |
| `Theorems.register_creates` | Register stores exactly (authority, commitment, schemes, rent deposit, slot, slot) | ✅ |
| `Theorems.register_fails_if_registered`, `register_not_repeatable` | Register is not repeatable, by anyone | ✅ |
| `Theorems.register_rent_exempt` | after Register the PDA holds ≥ `rentMin 120` (needs PDA ≠ signer) | ✅ |
| `Theorems.register_requires_funds` | Register needs the deposit (or the top-up) in the authority's balance | ✅ |
| `Theorems.replace_preserves` | Replace keeps authority, deposit, `registered_slot`; sets `updated_slot := slot`; moves no lamports | ✅ |
| `Theorems.replace_updated_slot_monotone` | with a monotonic clock, `updated_slot` only increases | ✅ |
| `Theorems.remove_deletes` | Remove deletes the record | ✅ |
| `Theorems.remove_requires_record` | Remove needs an existing record naming the signer | ✅ |
| `Theorems.remove_transfers_entire_balance` | **Remove refund property:** Remove transfers the record account's entire balance to the owner, which is ≥ the stored deposit (record account ends at 0; uses the `DepositBacked` invariant) | ✅ (given `DepositBacked`, whose preservation is ✅ below) |
| `Theorems.remove_refunds_balance` | balance part: owner gains the record account's whole balance, record account ends at 0 | ✅ |
| `Theorems.remove_refunds_exactly_deposit` | corollary: refund = stored deposit exactly when the balance equals the deposit | ✅ |
| `Theorems.step_conserves_lamports` | lamports conserved between signer and PDA | ✅ |
| `Theorems.step_preserves_records_bound` | invariant: every record names its owner | ✅ |
| `Theorems.step_preserves_deposit_backed` | invariant: every record's PDA holds ≥ its deposit (PDA injective, PDAs never sign) | ✅ |
| `Serialization.leBytes_length`, `flatMap_leBytes_length`, `validateSchemes_length` | helper lemmas | ✅ |
| `Serialization.encode_length` | a well-formed record packs to exactly 120 bytes | ✅ |
| `Serialization.decode_length` | `unpack` accepts only 120-byte inputs | ✅ |
| `Serialization.readLe_leBytes` | little-endian round trip | ✅ |
| `Serialization.decode_encode` | `unpack(pack(r)) = r` for well-formed `r` | ✅ |
| `Serialization.encode_decode` | `pack(unpack(b)) = b` (canonical encoding) | ✅ |
| `Serialization.decode_wf` | decoded records are well formed | ✅ |
| `Serialization.unpack_pack` | instruction round trip | ✅ |

**Refund property.** Remove transfers the record account's entire balance to
the owner, which is ≥ the stored deposit (`processor.rs:159`). The balance can
exceed `deposit_lamports` because anyone can send lamports to the record
account (or pre-fund it before Register); closing with the full balance is the
standard, intended behaviour. The exact-deposit statement is kept as a
corollary under the hypothesis balance = deposit.

**Assumptions carried by the theorems:** PDA derivation is abstract
(`Env.derive`, with `derive a ≠ a` where needed: PDAs are off-curve, so never a
signer); the Rent and Clock sysvars are inputs; the clock is monotonic for the
`updated_slot` property; the system-program CPIs behave as their lamport effect.
The program does **not** verify PQ signatures or the commitment's contents; no
theorem claims it does.

## Vectors

`vectors/pq-key-registry-v1.json` is consumed unchanged by the Rust tests
(`tests/vectors.rs`), the stdlib Python checker (`scripts/clawd/check_vectors.py`),
and the Lean conformance runner (`formal/Conformance.lean`), which recomputes
leaf hashes, roots, commitments (its own SHA-256), record bytes and instruction
data, decodes and re-encodes records, and checks that every invalid
instruction-data vector is rejected with the same error as Rust.

## Aristotle

Aristotle verifies Rust sources directly and writes its own Lean; it does not
verify Lean-only projects. An Aristotle run over these Rust crates is recorded
in the clawd-chain-sdk history (run `53cc44c7`): **0 proved / 0 refuted / 12
unresolved** — that run neither proved nor refuted any property. The Lean model
in `formal/` is hand-written and is the standing proof artifact. It has no
`sorry` left: the six goals once marked ⏳ are proved, and
`scripts/check_lean_axioms.py` checks they use only standard Lean axioms.

---

*Provenance (clawd-pq): this document is carried over from
`Solizardking/clawd-chain-sdk` @ `a0c471a7`, where the model and crates
originate. Paths are unchanged in this repo: `formal/` and `vectors/` sit at
the root, and the Python checker is at `scripts/clawd/check_vectors.py`. The
Aristotle section above was updated for this repo to state the recorded run
result; the SDK original predates it.*

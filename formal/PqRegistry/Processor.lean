import PqRegistry.Model

/-!
# `processor.rs`, line by line

A transcription of `clawd-pq-key-registry-program/src/processor.rs` (`process`, `load`) and of
`RegistryInstruction::unpack`, in the order in which Rust evaluates them. Compared with `Model.step`
it keeps what the model leaves out:

* the instruction data is decoded before any account is looked at;
* the account list is a list, so it can be too short (`NotEnoughAccountKeys`);
* lamports, slots and the deposit are `UInt64`, with Rust's `saturating_sub` and `checked_add`;
* an account has an owner, data and a balance, and `copy_from_slice` can panic;
* `ProgramError::InvalidAccountData` and `Custom(7)` are different errors.

`Refinement.lean` proves that this agrees with `Model.step`. That this file says what the Rust code
says is checked by reading (table in `docs/REFINEMENT.md`) and by running both
(`scripts/check_registry_refinement.py`). It is not proved.

Still assumed: the four System Program calls do what `Sys` below says. When the runtime refuses such
a call, the transaction fails and nothing changes.
-/

namespace PqRegistry.Processor

/-- What `process` returns on failure. `custom e` is `ProgramError::Custom(error_code(e))`. -/
inductive PErr where
  | custom (e : Err)
  | notEnoughAccountKeys
  | incorrectProgramId
  | invalidAccountData
  | arithmeticOverflow
  /-- `copy_from_slice` on slices of different lengths. -/
  | panic
  deriving DecidableEq, Repr

/-- What the bank stores for an address. -/
structure Acct where
  owner : Bytes
  data : Bytes
  lamports : UInt64

abbrev Bank := Bytes → Acct

/-- The part of `AccountInfo` that comes from the instruction. The rest is read from the bank, so
two entries with the same key see the same account, as in the runtime. -/
structure Info where
  key : Bytes
  signer : Bool
  writable : Bool

structure REnv where
  programId : Bytes
  systemId : Bytes
  /-- `find_program_address(&[RECORD_SEED, a], program_id).0` -/
  derive : Bytes → Bytes
  /-- `Rent::get()?.minimum_balance(RegistryRecord::LEN)` -/
  deposit : UInt64
  /-- `Clock::get()?.slot` -/
  slot : UInt64

/-! ## u64 arithmetic -/

/-- `u64::saturating_sub` -/
def satSub (a b : UInt64) : UInt64 := if a < b then 0 else a - b

/-- `u64::checked_add` -/
def checkedAdd (a b : UInt64) : Option UInt64 :=
  if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none

/-! ## Instruction data -/

/-- `ids.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]]))` -/
def chunks2 : Bytes → List Nat
  | a :: b :: t => (a.toNat + 256 * b.toNat) :: chunks2 t
  | _ => []

/-- `RegistryInstruction::unpack` -/
def unpackIx (data : Bytes) : Except Err Ix :=
  match data with
  | [] => .error .invalidInstructionData
  | tag :: rest =>
    if tag = TAG_REMOVE then
      if rest.isEmpty then .ok .remove else .error .invalidInstructionData
    else if tag = TAG_REGISTER ∨ tag = TAG_REPLACE then
      if rest.length < 33 then .error .invalidInstructionData
      else
        let commitment := rest.take 32
        let n := (rest[32]!).toNat
        let ids := rest.drop 33
        if ids.length ≠ 2 * n then .error .invalidInstructionData
        else
          let schemes := chunks2 ids
          match validateSchemes schemes with
          | .error e => .error e
          | .ok () =>
            .ok (if tag = TAG_REGISTER then .register commitment schemes
                 else .replace commitment schemes)
    else .error .invalidInstructionData

/-! ## System Program calls (assumed effects) -/

namespace Sys

def transfer (b : Bank) (src dst : Bytes) (amt : UInt64) : Bank :=
  let b := update b src { b src with lamports := (b src).lamports - amt }
  update b dst { b dst with lamports := (b dst).lamports + amt }

def allocate (b : Bank) (k : Bytes) (space : Nat) : Bank :=
  update b k { b k with data := zeros space }

def assign (b : Bank) (k owner : Bytes) : Bank :=
  update b k { b k with owner }

def createAccount (b : Bank) (src dst : Bytes) (amt : UInt64) (space : Nat) (owner : Bytes) : Bank :=
  assign (allocate (transfer b src dst amt) dst space) dst owner

end Sys

/-! ## The processor -/

/-- `record.try_borrow_mut_data()?.copy_from_slice(&bytes)` -/
def copyFromSlice (b : Bank) (k bytes : Bytes) : Except PErr Bank :=
  if (b k).data.length ≠ bytes.length then .error .panic
  else .ok (update b k { b k with data := bytes })

/-- `load` -/
def load (env : REnv) (b : Bank) (authority record : Info) : Except PErr Record :=
  if (b record.key).owner ≠ env.programId then .error (.custom .notRegistered)
  else match decode (b record.key).data with
    | none => .error (.custom .invalidAccountData)
    | some r => if r.authority ≠ authority.key then .error (.custom .authorityMismatch) else .ok r

def register (env : REnv) (b : Bank) (authority record : Info) (rest : List Info)
    (commitment : Bytes) (schemes : List Nat) : Except PErr Bank :=
  match rest with
  | [] => .error .notEnoughAccountKeys
  | system :: _ =>
    if system.key ≠ env.systemId then .error .incorrectProgramId
    else if (b record.key).owner ≠ env.systemId ∨ (b record.key).data ≠ [] then
      .error (.custom .alreadyRegistered)
    else if authority.writable = false then .error .invalidAccountData
    else
      let r : Record := {
        authority := authority.key, commitment, schemes, deposit := env.deposit.toNat
        registeredSlot := env.slot.toNat, updatedSlot := env.slot.toNat }
      -- `rec.pack()`
      match validateSchemes r.schemes with
      | .error e => .error (.custom e)
      | .ok () =>
        let bytes := encode r
        let have_ := (b record.key).lamports
        if have_ = 0 then
          if (b authority.key).lamports < env.deposit then .error (.custom .insufficientDeposit)
          else
            copyFromSlice (Sys.createAccount b authority.key record.key env.deposit RECORD_LEN
              env.programId) record.key bytes
        else
          let topUp := satSub env.deposit have_
          if topUp > 0 ∧ (b authority.key).lamports < topUp then
            .error (.custom .insufficientDeposit)
          else
            let b := if topUp > 0 then Sys.transfer b authority.key record.key topUp else b
            let b := Sys.allocate b record.key RECORD_LEN
            let b := Sys.assign b record.key env.programId
            copyFromSlice b record.key bytes

def replace (env : REnv) (b : Bank) (authority record : Info)
    (commitment : Bytes) (schemes : List Nat) : Except PErr Bank :=
  match load env b authority record with
  | .error e => .error e
  | .ok old =>
    let r : Record := { old with commitment, schemes, updatedSlot := env.slot.toNat }
    match validateSchemes r.schemes with
    | .error e => .error (.custom e)
    | .ok () => copyFromSlice b record.key (encode r)

def remove (env : REnv) (b : Bank) (authority record : Info) : Except PErr Bank :=
  match load env b authority record with
  | .error e => .error e
  | .ok _ =>
    if authority.writable = false then .error .invalidAccountData
    else
      let refund := (b record.key).lamports
      match checkedAdd (b authority.key).lamports refund with
      | none => .error .arithmeticOverflow
      | some sum =>
        let b := update b authority.key { b authority.key with lamports := sum }
        .ok (update b record.key { owner := env.systemId, data := [], lamports := 0 })

/-- `process(program_id, accounts, data)` -/
def process (env : REnv) (b : Bank) (accounts : List Info) (data : Bytes) : Except PErr Bank :=
  match unpackIx data with
  | .error e => .error (.custom e)
  | .ok ix =>
    match accounts with
    | authority :: record :: rest =>
      if authority.signer = false then .error (.custom .missingAuthoritySignature)
      else if record.key ≠ env.derive authority.key then .error (.custom .wrongRecordAddress)
      else if record.writable = false then .error .invalidAccountData
      else match ix with
        | .register c s => register env b authority record rest c s
        | .replace c s => replace env b authority record c s
        | .remove => remove env b authority record
    | _ => .error .notEnoughAccountKeys

end PqRegistry.Processor

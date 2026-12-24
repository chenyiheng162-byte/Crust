import PqRegistry.Processor

/-!
# Run `Processor.process` on cases from a file

`lake exe registry_process FILE` reads one transaction per line:

    program system derived deposit slot key:owner:data:lamports[;...] key:signer:writable[;...] data[,data...]

Byte strings are hex, `-` is the empty one, and an empty account list is `none`. `derived` is the
record address of the first account. The instructions run in order and the first error stops them.
It prints `ok owner:data:lamports[;...]`, in the order of the accounts given, or `error index name`.
`scripts/check_registry_refinement.py` compares this with the program's bytes in LiteSVM.
-/

open PqRegistry PqRegistry.Processor

def bytes (s : String) : Except String Bytes :=
  if s == "-" then .ok [] else
  match ofHex s with
  | some b => .ok b
  | none => .error s!"bad hex {s}"

def word (s : String) : Except String UInt64 :=
  match s.toNat? with
  | some n => if n < 2 ^ 64 then .ok (UInt64.ofNat n) else .error s!"not a u64: {s}"
  | none => .error s!"bad number {s}"

def showBytes (b : Bytes) : String := if b.isEmpty then "-" else toHex b

def PErr.name : PErr → String
  | .custom e => "Custom:" ++ e.name
  | .notEnoughAccountKeys => "NotEnoughAccountKeys"
  | .incorrectProgramId => "IncorrectProgramId"
  | .invalidAccountData => "InvalidAccountData"
  | .arithmeticOverflow => "ArithmeticOverflow"
  | .panic => "panic"

def runAll (env : REnv) (accounts : List Info) (i : Nat) (b : Bank) : List Bytes → Except String Bank
  | [] => .ok b
  | d :: ds =>
    match process env b accounts d with
    | .error e => .error s!"error {i} {PErr.name e}"
    | .ok b => runAll env accounts (i + 1) b ds

def line (s : String) : Except String String := do
  let [prog, sys, derived, deposit, slot, bank, metas, ixs] := s.splitOn " " | throw s!"bad line {s}"
  let derived ← bytes derived
  let env : REnv := {
    programId := ← bytes prog, systemId := ← bytes sys, derive := fun _ => derived
    deposit := ← word deposit, slot := ← word slot }
  let planted ← (bank.splitOn ";").mapM fun a => do
    let [k, o, d, l] := a.splitOn ":" | throw s!"bad account {a}"
    return ((← bytes k), ({ owner := ← bytes o, data := ← bytes d, lamports := ← word l } : Acct))
  let b : Bank := planted.foldl (fun b (k, a) => update b k a)
    (fun _ => { owner := env.systemId, data := [], lamports := 0 })
  let accounts ← if metas == "none" then pure [] else (metas.splitOn ";").mapM fun m => do
    let [k, s, w] := m.splitOn ":" | throw s!"bad meta {m}"
    return ({ key := ← bytes k, signer := s == "1", writable := w == "1" } : Info)
  let ixs ← (ixs.splitOn ",").mapM bytes
  match runAll env accounts 0 b ixs with
  | .error e => return e
  | .ok b => return "ok " ++ ";".intercalate (planted.map fun (k, _) =>
      s!"{showBytes (b k).owner}:{showBytes (b k).data}:{(b k).lamports}")

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: registry_process FILE"; return 2
  for l in (← IO.FS.lines path) do
    match line l with
    | .ok s => IO.println s
    | .error e => IO.eprintln e; return 2
  return 0

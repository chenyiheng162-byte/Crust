import PqRegistry.Processor
import PqRegistry.Serialization
import PqRegistry.Theorems

/-!
# `Processor.process` refines `Model.step`

`expected` is `Model.step` with the parts it skips put around it: decoding first, then the length of
the account list, then `step`, then the one u64 overflow that can be reached. `process_refines` says
that `process` returns exactly that, for every input, on every bank in which the record account is
either untouched or holds a record (`RecOk`). `process_preserves` says that `process` keeps it so.
-/

namespace PqRegistry.Processor

/-! ## Reading the model's state out of the bank -/

/-- The model's error as the program returns it. The model has one name, `invalidAccountData`, for
`ProgramError::InvalidAccountData` and for `Custom(7)`. In `step` it always means the first. -/
def toPErr : Err → PErr
  | .incorrectProgramId => .incorrectProgramId
  | .invalidAccountData => .invalidAccountData
  | e => .custom e

def absEnv (env : REnv) : Env where
  derive := env.derive
  rentMin _ := env.deposit.toNat
  slot := env.slot.toNat

def absBank (env : REnv) (b : Bank) : State where
  records o :=
    if (b (env.derive o)).owner = env.programId then decode (b (env.derive o)).data else none
  lamports k := (b k).lamports.toNat

def absCall (env : REnv) (authority record : Info) (rest : List Info) : Call where
  authority := authority.key
  authoritySigned := authority.signer
  authorityWritable := authority.writable
  recordAddr := record.key
  recordWritable := record.writable
  systemProgram := match rest with
    | system :: _ => decide (system.key = env.systemId)
    | [] => false

/-- `Model.step`, extended by decoding, short account lists and u64 overflow. -/
def expected (env : REnv) (b : Bank) (accounts : List Info) (data : Bytes) : Except PErr State :=
  match unpack data with
  | .error e => .error (.custom e)
  | .ok ix =>
    match accounts with
    | authority :: record :: rest =>
      match step (absEnv env) (absBank env b) (absCall env authority record rest) ix with
      | .error e =>
        -- only `Register` looks at account 2
        if e = .incorrectProgramId ∧ rest = [] then .error .notEnoughAccountKeys
        else .error (toPErr e)
      | .ok s => if 2 ^ 64 ≤ s.lamports authority.key then .error .arithmeticOverflow else .ok s
    | _ => .error .notEnoughAccountKeys

/-- Same error, or same balances and same records. Records are compared for every owner whose
record address is not also the authority's (SHA-256 collisions are not excluded by the types). -/
def Agree (env : REnv) (accounts : List Info) :
    Except PErr Bank → Except PErr State → Prop
  | .error e, .error e' => e = e'
  | .ok b, .ok s =>
    (absBank env b).lamports = s.lamports ∧
    ∀ o, (∀ a ∈ accounts.head?, env.derive o = env.derive a.key → o = a.key) →
      (absBank env b).records o = s.records o
  | _, _ => False

/-- What the model assumes about a record address: a system account without data, or a record. -/
def RecOk (env : REnv) (b : Bank) (p : Bytes) : Prop :=
  ((b p).owner = env.systemId ∧ (b p).data = []) ∨
  ((b p).owner = env.programId ∧ ∃ r, decode (b p).data = some r)

/-- Facts about the runtime. `off` holds because a PDA is not on the curve. -/
structure Runtime (env : REnv) (accounts : List Info) : Prop where
  ids : env.programId ≠ env.systemId
  len : ∀ a ∈ accounts.head?, a.key.length = 32
  off : ∀ a ∈ accounts.head?, env.derive a.key ≠ a.key

/-! ## Decoding -/

theorem chunks2_eq (n : Nat) (l : Bytes) (h : l.length = 2 * n) :
    chunks2 l = (List.range n).map fun i => readLe ((l.drop (2 * i)).take 2) := by
  induction n generalizing l with
  | zero => simp at h; simp [h, chunks2]
  | succ n ih =>
    match l, h with
    | a :: b :: t, h =>
      have ht : t.length = 2 * n := by simp at h; omega
      rw [chunks2, ih t ht, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.cons.injEq]
      constructor
      · simp [readLe]
      · apply List.map_congr_left
        intro i _
        simp [Function.comp, Nat.mul_add]

/-- The decoder in Rust's shape is the model's decoder, on every input. -/
theorem unpackIx_eq (d : Bytes) : unpackIx d = unpack d := by
  unfold unpackIx unpack
  cases d with
  | nil => rfl
  | cons tag rest =>
    simp only
    split
    · rfl
    split
    · split
      · rfl
      split
      · rfl
      · rename_i h
        rw [chunks2_eq _ _ (Decidable.not_not.mp h)]
        generalize List.map _ _ = l
        cases validateSchemes l <;> rfl
    · rfl

theorem registrable_lt {s : Nat} (h : registrable s = true) : s < 2 ^ 16 := by
  unfold registrable publicKeyLen at h
  split at h <;> simp_all

theorem validateSchemes_lt {l : List Nat} (h : validateSchemes l = .ok ()) :
    ∀ s ∈ l, s < 2 ^ 16 := by
  unfold validateSchemes at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i hf
  intro s hs
  have := List.find?_eq_none.mp hf s hs
  exact registrable_lt (by simpa using this)

theorem validateSchemes_errors {l : List Nat} {e : Err} (h : validateSchemes l = .error e) :
    e ≠ .incorrectProgramId ∧ e ≠ .invalidAccountData := by
  have hc : ∀ {l : List Nat} {e : Err}, checkAscending l = .error e →
      e = .duplicateScheme ∨ e = .schemesNotSorted := by
    intro l
    induction l with
    | nil => intro e h; simp [checkAscending] at h
    | cons a t ih =>
      intro e h
      cases t with
      | nil => simp [checkAscending] at h
      | cons b t =>
        simp only [checkAscending] at h
        split at h; · simp at h; exact .inl h.symm
        split at h; · simp at h; exact .inr h.symm
        exact ih h
  unfold validateSchemes at h
  split at h; · simp at h; subst h; simp
  split at h; · simp at h; subst h; simp
  split at h; · simp at h; subst h; simp
  rcases hc h with rfl | rfl <;> simp

/-- What a decoded instruction carries: a 32-byte commitment and a valid scheme list. -/
theorem unpack_ok {d : Bytes} {ix : Ix} (h : unpack d = .ok ix) :
    ∀ c s, (ix = .register c s ∨ ix = .replace c s) →
      c.length = 32 ∧ validateSchemes s = .ok () := by
  unfold unpack at h
  split at h; · simp at h
  split at h
  · split at h <;> simp at h
    subst h; simp
  split at h
  · split at h; · simp at h
    rename_i hl
    simp only at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hv
    simp only [Except.ok.injEq] at h
    subst h
    intro c s hcs
    split at hcs <;> simp at hcs <;> obtain ⟨rfl, rfl⟩ := hcs <;>
      exact ⟨by simp; omega, by simpa using hv⟩
  · simp at h

/-! ## u64 -/

theorem satSub_toNat (a b : UInt64) : (satSub a b).toNat = a.toNat - b.toNat := by
  unfold satSub
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    simp; omega
  · rename_i h
    rw [UInt64.toNat_sub_of_le]
    exact UInt64.not_lt.mp h

theorem checkedAdd_some {a b c : UInt64} (h : checkedAdd a b = some c) :
    c.toNat = a.toNat + b.toNat := by
  unfold checkedAdd at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    rw [UInt64.toNat_add]; omega
  · simp at h

theorem checkedAdd_none {a b : UInt64} (h : checkedAdd a b = none) :
    2 ^ 64 ≤ a.toNat + b.toNat := by
  unfold checkedAdd at h
  split at h
  · simp at h
  · omega

/-- The deposit or top-up never overflows the record's balance: it ends at the larger of the two. -/
theorem topUp_no_overflow (deposit have_ : UInt64) :
    have_.toNat + (deposit.toNat - have_.toNat) < 2 ^ 64 := by
  have := deposit.toNat_lt; have := have_.toNat_lt; omega

/-! ## Banks -/

theorem update_same {β : Type} (f : Bytes → β) (k : Bytes) (v : β) : update f k v k = v := by
  simp [update]

theorem update_ne {β : Type} (f : Bytes → β) {k x : Bytes} (v : β) (h : x ≠ k) :
    update f k v x = f x := by simp [update, h]

/-- `transfer` between two accounts, when the source has enough. -/
theorem transfer_lamports {b : Bank} {src dst : Bytes} {amt : UInt64} (hne : dst ≠ src)
    (hs : amt.toNat ≤ (b src).lamports.toNat)
    (hd : (b dst).lamports.toNat + amt.toNat < 2 ^ 64) (x : Bytes) :
    (Sys.transfer b src dst amt x).lamports.toNat =
      move (fun k => (b k).lamports.toNat) src dst amt.toNat x := by
  unfold Sys.transfer move
  by_cases h1 : x = dst
  · subst h1
    simp only [update_same, update_ne _ _ hne, ite_eq_right hne, ite_true]
    rw [UInt64.toNat_add]; omega
  · by_cases h2 : x = src
    · subst h2
      simp only [update_ne _ _ h1, update_same, ite_true]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hs)]
    · simp only [update_ne _ _ h1, update_ne _ _ h2, ite_eq_right h1, ite_eq_right h2]

theorem transfer_owner (b : Bank) (src dst : Bytes) (amt : UInt64) (x : Bytes) :
    (Sys.transfer b src dst amt x).owner = (b x).owner := by
  unfold Sys.transfer update
  by_cases h1 : x = dst <;> by_cases h2 : x = src <;> simp [h1, h2] <;> split <;> simp_all

theorem transfer_data (b : Bank) (src dst : Bytes) (amt : UInt64) (x : Bytes) :
    (Sys.transfer b src dst amt x).data = (b x).data := by
  unfold Sys.transfer update
  by_cases h1 : x = dst <;> by_cases h2 : x = src <;> simp [h1, h2] <;> split <;> simp_all

/-- Only the authority's record can change if only its record account gets a new owner or new data. -/
theorem records_frame {env : REnv} {b b' : Bank} {a : Bytes} {v : Option Record}
    (hf : ∀ q, q ≠ env.derive a → (b' q).owner = (b q).owner ∧ (b' q).data = (b q).data)
    (hv : (absBank env b').records a = v) {o : Bytes} (ho : env.derive o = env.derive a → o = a) :
    (absBank env b').records o = update (absBank env b).records a v o := by
  by_cases h : o = a
  · subst h; rw [update_same, hv]
  · rw [update_ne _ _ h]
    obtain ⟨h1, h2⟩ := hf (env.derive o) (fun hc => h (ho hc))
    simp only [absBank, h1, h2]

/-- `load` finds what the model finds. -/
theorem load_eq {env : REnv} {b : Bank} {authority record : Info}
    (hids : env.programId ≠ env.systemId) (hp : record.key = env.derive authority.key)
    (hrec : RecOk env b (env.derive authority.key)) :
    load env b authority record =
      match PqRegistry.load (absBank env b) authority.key with
      | .error e => .error (toPErr e)
      | .ok r => .ok r := by
  unfold load PqRegistry.load
  rw [hp]
  rcases hrec with ⟨ho, -⟩ | ⟨ho, r, hr⟩
  · have : env.systemId ≠ env.programId := fun h => hids h.symm
    simp [absBank, ho, this, toPErr]
  · simp only [absBank, ho, hr, ite_true, ne_eq, not_true_eq_false, ite_false]
    by_cases h : r.authority = authority.key <;> simp [h, toPErr]

/-- The bank after `copyFromSlice`, when the lengths agree. -/
theorem copyFromSlice_ok {b : Bank} {k bytes : Bytes} (h : (b k).data.length = bytes.length) :
    copyFromSlice b k bytes = .ok (update b k { b k with data := bytes }) := by
  simp [copyFromSlice, h]

/-! ## The three instructions -/

section
variable {env : REnv} {b : Bank} {authority record : Info}

/-- The record that `Register` writes is well formed, so it reads back. -/
theorem new_record_wf {c : Bytes} {s : List Nat} {d t u : UInt64} {a : Bytes}
    (ha : a.length = 32) (hc : c.length = 32) (hs : validateSchemes s = .ok ()) :
    Record.WF { authority := a, commitment := c, schemes := s, deposit := d.toNat,
                registeredSlot := t.toNat, updatedSlot := u.toNat } :=
  ⟨ha, hc, by simp [validSchemes, hs]; rfl, validateSchemes_lt hs, d.toNat_lt, t.toNat_lt, u.toNat_lt⟩

/-- Everything `Register` does after its checks: the record account ends with the record, the
program as owner and the balance the model gives it. Used for both funding paths. -/
theorem register_write {r : Record} {b1 : Bank} {l : Bytes → Nat}
    (hp : record.key = env.derive authority.key) (hwf : r.WF)
    (howner : (b1 record.key).owner = env.programId)
    (hlen : (b1 record.key).data.length = RECORD_LEN)
    (hframe : ∀ q, q ≠ env.derive authority.key →
      (b1 q).owner = (b q).owner ∧ (b1 q).data = (b q).data)
    (hl : ∀ x, (b1 x).lamports.toNat = l x) :
    ∃ b', copyFromSlice b1 record.key (encode r) = .ok b' ∧ (absBank env b').lamports = l ∧
      ∀ o, (env.derive o = env.derive authority.key → o = authority.key) →
        (absBank env b').records o = update (absBank env b).records authority.key (some r) o := by
  refine ⟨_, copyFromSlice_ok (by rw [hlen, encode_length hwf]), ?_, ?_⟩
  · funext x
    rw [← hl x]
    simp only [absBank, update]
    split <;> simp_all
  · intro o ho
    refine records_frame (fun q hq => ?_) ?_ ho
    · rw [update_ne _ _ (by rw [hp]; exact hq)]; exact hframe q hq
    · simp only [absBank]
      rw [← hp, update_same]
      simp [howner, decode_encode hwf]

theorem register_refines {rest : List Info} {c : Bytes} {s : List Nat}
    (hids : env.programId ≠ env.systemId) (hlen : authority.key.length = 32)
    (hoff : env.derive authority.key ≠ authority.key) (hp : record.key = env.derive authority.key)
    (hrec : RecOk env b (env.derive authority.key)) (hc : c.length = 32)
    (hs : validateSchemes s = .ok ()) :
    match register env b authority record rest c s,
        stepRegister (absEnv env) (absBank env b) (absCall env authority record rest) c s with
    | .ok b', .ok s' =>
      s'.lamports authority.key < 2 ^ 64 ∧ (absBank env b').lamports = s'.lamports ∧
      ∀ o, (env.derive o = env.derive authority.key → o = authority.key) →
        (absBank env b').records o = s'.records o
    | .error e, .error e' =>
      e = if e' = .incorrectProgramId ∧ rest = [] then .notEnoughAccountKeys else toPErr e'
    | _, _ => False := by
  have hne : record.key ≠ authority.key := by rw [hp]; exact hoff
  have hids' : env.systemId ≠ env.programId := fun h => hids h.symm
  unfold register stepRegister
  cases rest with
  | nil => simp [absCall]
  | cons system rest =>
  simp only [absCall]
  by_cases h1 : system.key = env.systemId
  case neg => simp [h1, toPErr]
  simp only [h1, decide_true, ne_eq, not_true_eq_false, ite_false, Bool.true_eq_false]
  rcases hrec with ⟨ho, hd⟩ | ⟨ho, r, hr⟩
  case inr => simp [hp, ho, hr, hids, absBank, toPErr]
  have hnone : (absBank env b).records authority.key = none := by simp [absBank, ho, hids']
  rw [← hp] at ho hd
  simp only [ho, hd, hnone, not_true_eq_false, or_self, ite_false, Option.isSome_none,
    Bool.false_eq_true]
  by_cases h2 : authority.writable = false
  · simp [h2, toPErr]
  simp only [h2, hs]
  have hwf := new_record_wf (d := env.deposit) (t := env.slot) (u := env.slot) hlen hc hs
  have hz : ((b record.key).lamports = 0) ↔ ((b record.key).lamports.toNat = 0) := by
    rw [← UInt64.toNat_inj]; simp
  have hA := (b authority.key).lamports.toNat_lt
  by_cases h3 : (b record.key).lamports = 0
  · -- create_account
    have h3' := hz.mp h3
    by_cases h4 : (b authority.key).lamports < env.deposit
    · have h4' := UInt64.lt_iff_toNat_lt.mp h4
      simp [h3, h4, h4', absBank, absEnv, toPErr]
    · have h4' : ¬ (b authority.key).lamports.toNat < env.deposit.toNat :=
        fun h => h4 (UInt64.lt_iff_toNat_lt.mpr h)
      have hw := register_write (b := b) (r := _)
        (b1 := Sys.createAccount b authority.key record.key env.deposit RECORD_LEN env.programId)
        (l := move (absBank env b).lamports authority.key record.key env.deposit.toNat) hp hwf
        (by simp [Sys.createAccount, Sys.assign, update_same])
        (by simp [Sys.createAccount, Sys.assign, Sys.allocate, update_same, zeros])
        (fun q hq => by
          rw [← hp] at hq
          simp [Sys.createAccount, Sys.assign, Sys.allocate, update_ne _ _ hq, transfer_owner,
            transfer_data])
        (fun x => by
          have ht := transfer_lamports (b := b) (amt := env.deposit) hne (by omega)
            (by have := env.deposit.toNat_lt; omega) x
          simp only [absBank]
          rw [← ht]
          simp only [Sys.createAccount, Sys.assign, Sys.allocate, update]
          split <;> simp_all)
      obtain ⟨b', hb', hl, hr⟩ := hw
      simp only [h3, h4, ite_true, ite_false, hb', absBank, absEnv, h4', UInt64.toNat_zero]
      refine ⟨?_, hl, hr⟩
      simp only [move, ite_true]; omega
  · -- top up, allocate, assign
    have h3' : ¬ (b record.key).lamports.toNat = 0 := fun h => h3 (hz.mpr h)
    have htop := satSub_toNat env.deposit (b record.key).lamports
    generalize satSub env.deposit (b record.key).lamports = t at htop
    have hpos : t > 0 ↔ t.toNat > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; simp
    by_cases h4 : (b authority.key).lamports < t
    · have h4' := UInt64.lt_iff_toNat_lt.mp h4
      have h5 : t > 0 := hpos.mpr (by omega)
      rw [htop] at h4'
      simp [h3, h3', h4, h4', h5, absBank, absEnv, toPErr]
    · have h4' : ¬ (b authority.key).lamports.toNat < t.toNat :=
        fun h => h4 (UInt64.lt_iff_toNat_lt.mpr h)
      have hw := register_write (b := b) (r := _)
        (b1 := Sys.assign (Sys.allocate
          (if t > 0 then Sys.transfer b authority.key record.key t else b)
          record.key RECORD_LEN) record.key env.programId)
        (l := move (absBank env b).lamports authority.key record.key t.toNat) hp hwf
        (by simp [Sys.assign, update_same])
        (by simp [Sys.assign, Sys.allocate, update_same, zeros])
        (fun q hq => by
          rw [← hp] at hq
          simp only [Sys.assign, Sys.allocate, update_ne _ _ hq]
          split <;> simp [transfer_owner, transfer_data])
        (fun x => by
          have ht := transfer_lamports (b := b) (amt := t) hne (by omega)
            (by have := topUp_no_overflow env.deposit (b record.key).lamports; omega) x
          have hsame : (Sys.assign (Sys.allocate
              (if t > 0 then Sys.transfer b authority.key record.key t else b)
              record.key RECORD_LEN) record.key env.programId x).lamports =
              ((if t > 0 then Sys.transfer b authority.key record.key t else b) x).lamports := by
            simp only [Sys.assign, Sys.allocate, update]
            split <;> simp_all
          rw [hsame]
          simp only [absBank]
          by_cases h5 : t > 0
          · simp only [h5, ite_true]; exact ht
          · have h0 : t.toNat = 0 := by have := mt hpos.mpr h5; omega
            simp only [h5, ite_false, move, h0]
            split
            · simp_all <;> omega
            · split <;> simp_all)
      obtain ⟨b', hb', hl, hr⟩ := hw
      rw [htop] at h4' hl
      simp only [h3, h4, ite_false, and_false, hb', absBank, absEnv, h3', h4']
      refine ⟨?_, hl, hr⟩
      simp only [move, ite_true]; omega

theorem replace_refines {rest : List Info} {c : Bytes} {s : List Nat}
    (hids : env.programId ≠ env.systemId) (hp : record.key = env.derive authority.key)
    (hrec : RecOk env b (env.derive authority.key)) (hc : c.length = 32)
    (hs : validateSchemes s = .ok ()) :
    match replace env b authority record c s,
        stepReplace (absEnv env) (absBank env b) (absCall env authority record rest) c s with
    | .ok b', .ok s' =>
      s'.lamports authority.key < 2 ^ 64 ∧ (absBank env b').lamports = s'.lamports ∧
      ∀ o, (env.derive o = env.derive authority.key → o = authority.key) →
        (absBank env b').records o = s'.records o
    | .error e, .error e' => e = toPErr e' ∧ e' ≠ .incorrectProgramId
    | _, _ => False := by
  unfold replace stepReplace
  rw [load_eq hids hp hrec]
  simp only [absCall]
  cases hl : PqRegistry.load (absBank env b) authority.key with
  | error e =>
    simp only [true_and]
    unfold PqRegistry.load at hl
    split at hl
    · simp at hl; subst hl; simp
    · split at hl <;> simp at hl; subst hl; simp
  | ok r =>
    simp only [hs]
    have hr : (b record.key).owner = env.programId ∧ decode (b record.key).data = some r := by
      unfold PqRegistry.load at hl
      simp only [absBank, ← hp] at hl
      split at hl; · simp at hl
      rename_i r' hr'
      split at hl <;> simp at hl
      subst hl
      split at hr' <;> simp_all
    have hwf := decode_wf hr.2
    have hwf' : Record.WF { r with commitment := c, schemes := s, updatedSlot := env.slot.toNat } :=
      ⟨hwf.1, hc, by simp [validSchemes, hs]; rfl, validateSchemes_lt hs, hwf.2.2.2.2.1,
        hwf.2.2.2.2.2.1, env.slot.toNat_lt⟩
    obtain ⟨b', hb', hl', hr'⟩ := register_write (env := env) (authority := authority) (b := b)
      (b1 := b) (l := (absBank env b).lamports) hp hwf' hr.1 (decode_length hr.2)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl)
    simp only [hb', absEnv]
    exact ⟨(b authority.key).lamports.toNat_lt, hl', hr'⟩

theorem remove_refines {rest : List Info}
    (hids : env.programId ≠ env.systemId) (hoff : env.derive authority.key ≠ authority.key)
    (hp : record.key = env.derive authority.key)
    (hrec : RecOk env b (env.derive authority.key)) :
    match remove env b authority record,
        stepRemove (absBank env b) (absCall env authority record rest) with
    | .ok b', .ok s' =>
      s'.lamports authority.key < 2 ^ 64 ∧ (absBank env b').lamports = s'.lamports ∧
      ∀ o, (env.derive o = env.derive authority.key → o = authority.key) →
        (absBank env b').records o = s'.records o
    | .error e, .error e' => e = toPErr e' ∧ e' ≠ .incorrectProgramId
    | .error e, .ok s' => e = .arithmeticOverflow ∧ 2 ^ 64 ≤ s'.lamports authority.key
    | _, _ => False := by
  have hne : record.key ≠ authority.key := by rw [hp]; exact hoff
  have hids' : env.systemId ≠ env.programId := fun h => hids h.symm
  unfold remove stepRemove
  rw [load_eq hids hp hrec]
  simp only [absCall]
  cases hl : PqRegistry.load (absBank env b) authority.key with
  | error e =>
    simp only [true_and]
    unfold PqRegistry.load at hl
    split at hl
    · simp at hl; subst hl; simp
    · split at hl <;> simp at hl; subst hl; simp
  | ok r =>
    by_cases h1 : authority.writable = false
    · simp [h1, toPErr]
    simp only [h1]
    cases hsum : checkedAdd (b authority.key).lamports (b record.key).lamports with
    | none =>
      have := checkedAdd_none hsum
      simpa [absBank] using this
    | some sum =>
      have hs := checkedAdd_some hsum
      have hlt := sum.toNat_lt
      refine ⟨by simp only [absBank, ite_true]; omega, ?_, ?_⟩
      · funext x
        by_cases h2 : x = authority.key
        · subst h2
          simp [absBank, update_ne _ _ (Ne.symm hne), update_same, hs]
        · by_cases h3 : x = record.key
          · subst h3; simp [absBank, update_same, h2]
          · simp [absBank, update_ne _ _ h3, update_ne _ _ h2, h2, h3]
      · intro o ho
        refine records_frame (fun q hq => ?_) ?_ ho
        · rw [update_ne _ _ (by rw [hp]; exact hq)]
          by_cases h2 : q = authority.key
          · subst h2; simp [update_same]
          · simp [update_ne _ _ h2]
        · simp [absBank, ← hp, update_same, hids']

end

/-! ## Main theorems -/

/-- **Refinement.** For every bank, account list and instruction data, `process` returns the error
of `expected`, or succeeds with the same balances and the same records. -/
theorem process_refines {env : REnv} {b : Bank} {accounts : List Info} {data : Bytes}
    (rt : Runtime env accounts)
    (hrec : ∀ a ∈ accounts.head?, RecOk env b (env.derive a.key)) :
    Agree env accounts (process env b accounts data) (expected env b accounts data) := by
  unfold process expected
  rw [unpackIx_eq]
  cases hu : unpack data with
  | error e => simp [Agree]
  | ok ix =>
  have hix := unpack_ok hu
  match accounts, rt, hrec with
  | [], _, _ => simp [Agree]
  | [_], _, _ => simp [Agree]
  | authority :: record :: rest, rt, hrec =>
  have hlen := rt.len authority (by simp)
  have hoff := rt.off authority (by simp)
  have hrec := hrec authority (by simp)
  simp only [step]
  simp only [show (absCall env authority record rest).authoritySigned = authority.signer from rfl,
    show (absCall env authority record rest).recordAddr = record.key from rfl,
    show (absCall env authority record rest).authority = authority.key from rfl,
    show (absCall env authority record rest).recordWritable = record.writable from rfl,
    show (absEnv env).derive = env.derive from rfl]
  by_cases h1 : authority.signer = false
  · simp [h1, Agree, toPErr]
  by_cases hp : record.key = env.derive authority.key
  case neg => simp [h1, hp, Agree, toPErr]
  by_cases h3 : record.writable = false
  · simp [h1, hp, h3, Agree, toPErr]
  simp only [Bool.not_eq_false] at h1 h3
  simp only [h1, hp, h3, ite_false, ne_eq, not_true_eq_false, Bool.true_eq_false]
  cases ix with
  | register c s =>
    obtain ⟨hc, hs⟩ := hix c s (.inl rfl)
    have h := register_refines (rest := rest) rt.ids hlen hoff hp hrec hc hs
    simp only
    revert h
    cases register env b authority record rest c s <;>
      cases stepRegister (absEnv env) (absBank env b) (absCall env authority record rest) c s <;>
      simp only [false_implies, Agree]
    · rename_i e
      intro h; subst h
      by_cases he : e = .incorrectProgramId ∧ rest = [] <;> simp [he]
    · rintro ⟨h1, h2, h3⟩
      rw [ite_eq_right (by omega)]
      exact ⟨h2, by simpa using h3⟩
  | replace c s =>
    obtain ⟨hc, hs⟩ := hix c s (.inr rfl)
    have h := replace_refines (rest := rest) rt.ids hp hrec hc hs
    simp only
    revert h
    cases replace env b authority record c s <;>
      cases stepReplace (absEnv env) (absBank env b) (absCall env authority record rest) c s <;>
      simp only [false_implies, Agree]
    · rintro ⟨rfl, h⟩; simp [h]
    · rintro ⟨h1, h2, h3⟩
      rw [ite_eq_right (by omega)]
      exact ⟨h2, by simpa using h3⟩
  | remove =>
    have h := remove_refines (rest := rest) rt.ids hoff hp hrec
    simp only
    revert h
    cases remove env b authority record <;>
      cases stepRemove (absBank env b) (absCall env authority record rest) <;>
      simp only [false_implies, Agree]
    · rintro ⟨rfl, h⟩; simp [h]
    · rintro ⟨rfl, h⟩; simp [h]
    · rintro ⟨h1, h2, h3⟩
      rw [ite_eq_right (by omega)]
      exact ⟨h2, by simpa using h3⟩

/-- What a successful `process` leaves behind: nobody else's owner or data changes, and the record
account is a program account or an empty system account. -/
theorem process_touches {env : REnv} {b b' : Bank} {accounts : List Info} {data : Bytes}
    (h : process env b accounts data = .ok b') :
    ∃ authority record rest, accounts = authority :: record :: rest ∧
      record.key = env.derive authority.key ∧
      (∀ q, q ≠ record.key → (b' q).owner = (b q).owner ∧ (b' q).data = (b q).data) ∧
      ((b' record.key).owner = env.programId ∨
        ((b' record.key).owner = env.systemId ∧ (b' record.key).data = [])) := by
  have copy : ∀ {b1 : Bank} {k d : Bytes}, copyFromSlice b1 k d = .ok b' →
      (b' k).owner = (b1 k).owner ∧
      ∀ q, q ≠ k → (b' q).owner = (b1 q).owner ∧ (b' q).data = (b1 q).data := by
    intro b1 k d hc
    unfold copyFromSlice at hc
    split at hc <;> simp at hc
    subst hc
    exact ⟨by simp [update_same], fun q hq => by simp [update_ne _ _ hq]⟩
  unfold process at h
  split at h; · simp at h
  split at h
  case h_2 => simp at h
  rename_i authority record rest
  split at h; · simp at h
  split at h; · simp at h
  rename_i hp
  split at h; · simp at h
  refine ⟨authority, record, rest, rfl, Decidable.not_not.mp hp, ?_⟩
  split at h
  · unfold register at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only at h
    split at h; · simp at h
    split at h
    · split at h; · simp at h
      obtain ⟨h1, h2⟩ := copy h
      refine ⟨fun q hq => ?_, .inl ?_⟩
      · rw [(h2 q hq).1, (h2 q hq).2]
        simp [Sys.createAccount, Sys.assign, Sys.allocate, update_ne _ _ hq, transfer_owner,
          transfer_data]
      · rw [h1]; simp [Sys.createAccount, Sys.assign, update_same]
    · split at h; · simp at h
      obtain ⟨h1, h2⟩ := copy h
      refine ⟨fun q hq => ?_, .inl ?_⟩
      · rw [(h2 q hq).1, (h2 q hq).2]
        simp only [Sys.assign, Sys.allocate, update_ne _ _ hq]
        split <;> simp [transfer_owner, transfer_data]
      · rw [h1]; simp [Sys.assign, update_same]
  · unfold replace at h
    split at h; · simp at h
    rename_i hl
    simp only at h
    split at h; · simp at h
    obtain ⟨h1, h2⟩ := copy h
    refine ⟨h2, .inl ?_⟩
    rw [h1]
    unfold load at hl
    split at hl; · simp at hl
    rename_i ho
    exact Decidable.not_not.mp ho
  · unfold remove at h
    split at h; · simp at h
    split at h; · simp at h
    simp only at h
    split at h <;> simp at h
    subst h
    refine ⟨fun q hq => ?_, .inr (by simp [update_same])⟩
    rw [update_ne _ _ hq]
    by_cases h2 : q = authority.key
    · subst h2; simp [update_same]
    · simp [update_ne _ _ h2]

/-- A successful `process` is a `step` with the same balances and records. This is how the theorems
about `step` carry over to `process`. -/
theorem process_ok {env : REnv} {b b' : Bank} {accounts : List Info} {data : Bytes}
    (rt : Runtime env accounts)
    (hrec : ∀ a ∈ accounts.head?, RecOk env b (env.derive a.key))
    (h : process env b accounts data = .ok b') :
    ∃ ix authority record rest s', unpack data = .ok ix ∧ accounts = authority :: record :: rest ∧
      step (absEnv env) (absBank env b) (absCall env authority record rest) ix = .ok s' ∧
      (absBank env b').lamports = s'.lamports ∧
      ∀ o, (env.derive o = env.derive authority.key → o = authority.key) →
        (absBank env b').records o = s'.records o := by
  have hr := process_refines (data := data) rt hrec
  rw [h] at hr
  unfold expected at hr
  split at hr; · simp [Agree] at hr
  rename_i ix hu
  split at hr
  case h_2 => simp [Agree] at hr
  rename_i authority record rest
  split at hr
  · split at hr <;> simp [Agree] at hr
  rename_i s' hs
  split at hr
  · simp [Agree] at hr
  exact ⟨ix, authority, record, rest, s', hu, rfl, hs, hr.1, by simpa using hr.2⟩

/-- `RecOk` is an invariant: `process` keeps it at every address. So a chain on which it holds once
(every record address starts out unused) never leaves the scope of `process_refines`. -/
theorem process_preserves {env : REnv} {b b' : Bank} {accounts : List Info} {data : Bytes}
    (rt : Runtime env accounts)
    (hrec : ∀ a ∈ accounts.head?, RecOk env b (env.derive a.key))
    (h : process env b accounts data = .ok b') {q : Bytes} (hq : RecOk env b q) :
    RecOk env b' q := by
  obtain ⟨authority, record, rest, rfl, hp, hframe, hend⟩ := process_touches h
  by_cases hqr : q = record.key
  case neg =>
    obtain ⟨h1, h2⟩ := hframe q hqr
    unfold RecOk; rw [h1, h2]; exact hq
  subst hqr
  rcases hend with ho | ho
  case inr => exact .inl ho
  refine .inr ⟨ho, ?_⟩
  obtain ⟨ix, _, _, _, s', hu, heq, hs, -, hrecs⟩ := process_ok rt hrec h
  simp only [List.cons.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have ha := hrecs authority.key (fun _ => rfl)
  have hd := step_ok_dispatch hs
  simp only [absBank, ← hp, ho, ite_true] at ha
  cases ix with
  | register c sch =>
    rw [show s'.records authority.key = _ from register_creates hs] at ha
    exact ⟨_, ha⟩
  | replace c sch =>
    obtain ⟨_, r', -, hr', -⟩ := replace_preserves hs
    rw [show s'.records authority.key = _ from hr'] at ha
    exact ⟨_, ha⟩
  | remove =>
    -- `Remove` gives the account back to the System Program
    exfalso
    unfold process at h
    rw [unpackIx_eq, hu] at h
    simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    unfold remove at h
    split at h; · simp at h
    split at h; · simp at h
    simp only at h
    split at h <;> simp at h
    subst h
    rw [update_same] at ho
    exact rt.ids ho.symm

/-- `Remove` cannot overflow while the two balances together fit in a u64. The supply of SOL,
about 6 * 10^17 lamports, is far below 2^64. -/
theorem process_no_overflow {env : REnv} {b : Bank} {authority record : Info} {rest : List Info}
    {data : Bytes} (rt : Runtime env (authority :: record :: rest))
    (hrec : RecOk env b (env.derive authority.key))
    (hsum : (b authority.key).lamports.toNat + (b record.key).lamports.toNat < 2 ^ 64) :
    process env b (authority :: record :: rest) data ≠ .error .arithmeticOverflow := by
  intro h
  have hr := process_refines (data := data) rt (b := b) (by simpa using hrec)
  rw [h] at hr
  unfold expected at hr
  split at hr; · simp [Agree] at hr
  simp only at hr
  split at hr
  · rename_i e _
    split at hr
    · simp [Agree] at hr
    · cases e <;> simp [Agree, toPErr] at hr
  rename_i s' hs
  split at hr
  · rename_i hbig
    have hc := step_conserves_lamports hs (rt.off authority (by simp))
    simp only [absCall, absBank] at hc hbig
    omega
  · simp [Agree] at hr

/-- `copy_from_slice` never panics. -/
theorem process_no_panic {env : REnv} {b : Bank} {accounts : List Info} {data : Bytes}
    (rt : Runtime env accounts)
    (hrec : ∀ a ∈ accounts.head?, RecOk env b (env.derive a.key)) :
    process env b accounts data ≠ .error .panic := by
  intro h
  have hr := process_refines (data := data) rt hrec
  rw [h] at hr
  unfold expected at hr
  split at hr; · simp [Agree] at hr
  split at hr
  case h_2 => simp [Agree] at hr
  split at hr
  · rename_i e _
    split at hr
    · simp [Agree] at hr
    · cases e <;> simp [Agree, toPErr] at hr
  · split at hr <;> simp [Agree] at hr

/-- Bad data is reported first, whatever the accounts are. -/
theorem process_decodes_first {env : REnv} {b : Bank} {accounts : List Info} {data : Bytes} {e : Err}
    (h : unpack data = .error e) : process env b accounts data = .error (.custom e) := by
  simp [process, unpackIx_eq, h]

/-- With good data, fewer than two accounts give `NotEnoughAccountKeys`, before any other check. -/
theorem process_short {env : REnv} {b : Bank} {accounts : List Info} {data : Bytes} {ix : Ix}
    (h : unpack data = .ok ix) (hl : accounts.length < 2) :
    process env b accounts data = .error .notEnoughAccountKeys := by
  match accounts, hl with
  | [], _ | [_], _ => simp [process, unpackIx_eq, h]

/-- `Register` with exactly two accounts fails, but only after the checks on those two. `Replace`
and `Remove` never look at a third account. -/
theorem process_two {env : REnv} {b : Bank} {authority record : Info} {data : Bytes} {c : Bytes}
    {s : List Nat} (h : unpack data = .ok (.register c s)) (h1 : authority.signer = true)
    (h2 : record.key = env.derive authority.key) (h3 : record.writable = true) :
    process env b [authority, record] data = .error .notEnoughAccountKeys := by
  simp [process, unpackIx_eq, h, h1, h2, h3, register]

/-- Accounts after the third are ignored. -/
theorem process_extra {env : REnv} {b : Bank} {x y z : Info} {rest : List Info} {data : Bytes} :
    process env b (x :: y :: z :: rest) data = process env b [x, y, z] data := rfl

/-- Example of a carried-over theorem: whoever's record changed has signed as account 0. -/
theorem process_only_owner {env : REnv} {b b' : Bank} {accounts : List Info} {data : Bytes}
    (rt : Runtime env accounts)
    (hrec : ∀ a ∈ accounts.head?, RecOk env b (env.derive a.key))
    (h : process env b accounts data = .ok b') {o : Bytes}
    (hinj : ∀ a ∈ accounts.head?, env.derive o = env.derive a.key → o = a.key)
    (hchg : (absBank env b').records o ≠ (absBank env b).records o) :
    ∃ a ∈ accounts.head?, a.key = o ∧ a.signer = true := by
  obtain ⟨ix, authority, record, rest, s', -, rfl, hs, -, hrecs⟩ := process_ok rt hrec h
  rw [hrecs o (hinj authority (by simp))] at hchg
  obtain ⟨h1, h2⟩ := only_owner_changes_record hs hchg
  exact ⟨authority, by simp, h1.symm, h2⟩

end PqRegistry.Processor

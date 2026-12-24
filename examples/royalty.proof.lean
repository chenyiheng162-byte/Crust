import CrustSVM

/-! `crust-svm prove examples/royalty.crust` picks this file up by name. Three things need help:
rounding arithmetic, monotonicity of a share in the revenue, and the long body of `open`.
Anything not proved here is left to the automation. -/

crust_file "royalty.crust"

/-! ## Rounding -/

/-- Three shares, each rounded down, never add up to more than the revenue, and at most two
units are lost. -/
theorem floors (g a b : Nat) (h : a + b ≤ 10000) :
    g * a / 10000 + g * b / 10000 + g * (10000 - a - b) / 10000 ≤ g ∧
    g ≤ g * a / 10000 + g * b / 10000 + g * (10000 - a - b) / 10000 + 2 := by
  have e : g * a + g * b + g * (10000 - a - b) = g * 10000 := by
    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  omega

/-- The program subtracts in `u64`, the specification in the integers. Here they agree. -/
theorem rest_cast (g a b : Nat) (h : a + b ≤ 10000) :
    (g : Int) * (10000 - a - b) = ((g * (10000 - a - b) : Nat) : Int) := by
  have : ((10000 - a - b : Nat) : Int) = 10000 - (a : Int) - b := by omega
  rw [Int.natCast_mul, this]

/-- More revenue never makes a share smaller, so nobody becomes overpaid. -/
theorem share_mono {p g n s : Int} (hp : p ≤ g * s / 10000) (hn : 0 ≤ n) (hs : 0 ≤ s) :
    p ≤ (g + n) * s / 10000 := by
  have := Int.mul_nonneg hn hs
  rw [Int.add_mul]; omega

theorem royalty.record_revenue.split_artist_not_overpaid.proof :
    royalty.record_revenue.split_artist_not_overpaid := by
  crust_unfold royalty.record_revenue.split_artist_not_overpaid
  rw [Int.natCast_add]
  exact share_mono (by assumption) (by omega) (by omega)

theorem royalty.record_revenue.split_producer_not_overpaid.proof :
    royalty.record_revenue.split_producer_not_overpaid := by
  crust_unfold royalty.record_revenue.split_producer_not_overpaid
  rw [Int.natCast_add]
  exact share_mono (by assumption) (by omega) (by omega)

theorem royalty.record_revenue.split_platform_not_overpaid.proof :
    royalty.record_revenue.split_platform_not_overpaid := by
  crust_unfold royalty.record_revenue.split_platform_not_overpaid
  rw [Int.natCast_add]
  exact share_mono (by assumption) (by omega) (by omega)

/-- `floors` and `rest_cast` for a split in account 0: revenue in word 26, shares in 24 and 25. -/
theorem split_rounding (s : CrustSVM.NState)
    (h : (s.cells 0 24 : Int) + s.cells 0 25 ≤ 10000) :
    let g := s.cells 0 26; let a := s.cells 0 24; let b := s.cells 0 25
    (g * a / 10000 + g * b / 10000 + g * (10000 - a - b) / 10000 ≤ g ∧
      g ≤ g * a / 10000 + g * b / 10000 + g * (10000 - a - b) / 10000 + 2) ∧
    (g : Int) * (10000 - a - b) = ((g * (10000 - a - b) : Nat) : Int) :=
  ⟨floors _ _ _ (by omega), rest_cast _ _ _ (by omega)⟩

theorem royalty.claim_artist.solvent.proof : royalty.claim_artist.solvent := by
  crust_unfold royalty.claim_artist.solvent
  have := split_rounding _ (by assumption)
  omega

theorem royalty.claim_producer.solvent.proof : royalty.claim_producer.solvent := by
  crust_unfold royalty.claim_producer.solvent
  have := split_rounding _ (by assumption)
  omega

theorem royalty.claim_platform.paid_in_full.proof :
    royalty.claim_platform.paid_in_full := by
  crust_unfold royalty.claim_platform.paid_in_full
  have := split_rounding _ (by assumption)
  omega

theorem royalty.claim_platform.split_platform_not_overpaid.proof :
    royalty.claim_platform.split_platform_not_overpaid := by
  crust_unfold royalty.claim_platform.split_platform_not_overpaid
  have := split_rounding _ (by assumption)
  omega

theorem royalty.claim_platform.solvent.proof : royalty.claim_platform.solvent := by
  crust_unfold royalty.claim_platform.solvent
  have := split_rounding _ (by assumption)
  omega

theorem royalty.claim_platform.dust_bounded.proof : royalty.claim_platform.dust_bounded := by
  crust_unfold royalty.claim_platform.dust_bounded
  have := split_rounding _ (by assumption)
  omega

/-! ## `open`

`open` zeroes 18 words and then fills 14 of them. `crust_wp` copies the state at every store, which
is too slow for a chain this long. `open_effect` steps through the body once, naming each state,
and every clause of `open` follows from what it says about the last one. -/

section
open CrustSVM CrustSVM.Core

theorem cells_setCell (s : NState) (a w v a' w' : Nat) :
    (s.setCell a w v).cells a' w' = if a' = a ∧ w' = w then v else s.cells a' w' := rfl

theorem step_lit {a w v rest Q s} (h : ∀ s', s' = s.setCell a w v.toNat → wpL rest Q s') :
    wpL (.store a w (.lit v) :: rest) Q s := h _ rfl

theorem step_cell {a w b u rest Q s}
    (h : ∀ s', s' = s.setCell a w (s.cells b u) → wpL rest Q s') :
    wpL (.store a w (.cell b u) :: rest) Q s := fun _ => h _ rfl

theorem step_require {e c rest Q s} (h : wpB s e (wpL rest Q s) True) :
    wpL (.require e c :: rest) Q s := h

theorem step_done {Q s} (h : Q s) : wpL [] Q s := h

theorem sum_le {a b : Nat} (ha : a ≤ UInt64.toNat 10000) (hb : b ≤ UInt64.toNat 10000 - a) :
    a + b ≤ 10000 := by
  simp only [UInt64.reduceToNat] at ha hb; omega

theorem open_effect (goal : Fml)
    (h : ∀ s s' : NState,
      (s'.cells 0 12 = s.cells 2 2 ∧ s'.cells 0 13 = s.cells 2 3 ∧
        s'.cells 0 14 = s.cells 2 4 ∧ s'.cells 0 15 = s.cells 2 5) →
      (s'.cells 0 16 = s.cells 2 6 ∧ s'.cells 0 17 = s.cells 2 7 ∧
        s'.cells 0 18 = s.cells 2 8 ∧ s'.cells 0 19 = s.cells 2 9) →
      (s'.cells 0 20 = s.cells 1 1 ∧ s'.cells 0 21 = s.cells 1 2 ∧
        s'.cells 0 22 = s.cells 1 3 ∧ s'.cells 0 23 = s.cells 1 4) →
      (s'.cells 1 1 = s.cells 1 1 ∧ s'.cells 1 2 = s.cells 1 2 ∧
        s'.cells 1 3 = s.cells 1 3 ∧ s'.cells 1 4 = s.cells 1 4) →
      s'.cells 0 24 = s.cells 2 10 → s'.cells 0 25 = s.cells 2 11 →
      s'.cells 0 26 = 0 → s'.cells 0 27 = 0 → s'.cells 0 28 = 0 → s'.cells 0 29 = 0 →
      s.cells 2 10 + s.cells 2 11 ≤ 10000 → goal.holds s s') :
    Obligation royalty.open.body royalty.open.assumes goal := by
  refine obligation_of_wp (fun s _ _ => ?_)
  unfold royalty.open.body
  repeat with_reducible first
    | refine step_lit (fun s' hs' => ?_)
    | refine step_cell (fun s' hs' => ?_)
    | (refine step_require ?_
       simp only [wpB, wpV, wpArith, relNat, implies_true, and_true]
       intros)
  refine step_done (h s _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case refine_11 =>
    have := sum_le ‹NState.cells _ 2 10 ≤ _› ‹NState.cells _ 2 11 ≤ _ - _›
    revert this
    simp only [*, cells_setCell, Nat.reduceEqDiff, and_true, and_false, reduceIte, imp_self]
  all_goals
    simp only [*, cells_setCell, Nat.reduceEqDiff, and_true, and_false, reduceIte,
      and_self, UInt64.reduceToNat]

/-- Reads a clause of `open` off `open_effect`. -/
macro "by_open_effect" : tactic => `(tactic| (
  refine open_effect _ (fun s s' _ _ _ _ _ _ _ _ _ _ _ => ?_)
  simp [Fml.holds, Term.val, relInt, *] <;> omega))

theorem royalty.open.payees.proof : royalty.open.payees := by by_open_effect
theorem royalty.open.shares.proof : royalty.open.shares := by by_open_effect
theorem royalty.open.empty.proof : royalty.open.empty := by by_open_effect
theorem royalty.open.split_shares_fit.proof : royalty.open.split_shares_fit := by by_open_effect
theorem royalty.open.split_gross_bounded.proof : royalty.open.split_gross_bounded := by by_open_effect
theorem royalty.open.split_artist_not_overpaid.proof : royalty.open.split_artist_not_overpaid := by by_open_effect
theorem royalty.open.split_producer_not_overpaid.proof : royalty.open.split_producer_not_overpaid := by by_open_effect
theorem royalty.open.split_platform_not_overpaid.proof : royalty.open.split_platform_not_overpaid := by by_open_effect

end

crust_verify royalty

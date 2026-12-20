module

public import Merrillfront.Simulator.Ledger.TieDraw
public import Merrillfront.Simulator.Ledger.Flows

/-!
# What the accounts can spend, when they hold only cash

With no pretax account and nothing to sell, what the accounts can spend (`spendableV`) is the sum of
their cash.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

theorem worthV_zero_units (q : ℕ) : worthV 0 q = some 0 := by
  unfold worthV
  rw [Nat.zero_mul, ratioV_ne (by unfold perCent; omega)]
  simp [nearest]

theorem sumAllV_map_some (l : List ℕ) :
    ∀ t s, t ≤ top → sumAllV t (l.map some) = some s → s = t + l.sum ∧ s ≤ top := by
  induction l with
  | nil => intro t s ht h; simp only [List.map_nil, sumAllV, Option.some.injEq] at h; subst h; simpa using ht
  | cons x xs ih =>
    intro t s ht h
    simp only [List.map_cons, sumAllV, Option.bind_some] at h
    by_cases hf : t + x ≤ top
    · simp only [sumV, hf, ↓reduceIte, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih _ _ hf h
      simp only [List.sum_cons]; omega
    · simp [sumV, hf] at h

theorem u64_le_top (x : U64) : x.val ≤ top := by
  rw [top_eq]; scalar_tac

/-- **With nothing to sell and no pretax account, the accounts can spend their cash.** -/
theorem spendable_cash_only (A : List books.postings.Account) (tx : ℕ) (W quote : Array U64 2#usize)
    (pretax : List Bool) (withhold avail : ℕ)
    (hnp : ∀ b, b < A.length → pretax[b]! = false)
    (hW : ∀ s, s < 2 → W.val[s]!.val = 0)
    (hu : ∀ j, j < A.length → j ≠ tx → ∀ s, s < 2 → unitsOf A j s = 0)
    (h : spendableV A tx W quote pretax withhold = some avail) :
    avail = (A.map fun x => x.cash.val).sum ∧ avail ≤ top := by
  unfold spendableV at h
  have hxs : A.mapIdx (spendableAt tx W quote pretax withhold) = (A.map fun x => x.cash.val).map some := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < A.length := by simpa using h1
      simp only [List.getElem_mapIdx, List.getElem_map]
      unfold spendableAt
      rw [hnp i hi]
      have hr : rateV false withhold = 0 := by simp [rateV]
      rw [hr]
      have hs : ∀ s, s < 2 → sleeveAt (decide (i = tx)) W A[i].units quote s = some 0 := by
        intro s hs
        unfold sleeveAt sleeveV
        by_cases hit : i = tx
        · have hd : decide (i = tx) = true := decide_eq_true hit
          simp only [hd, ↓reduceIte]
          rw [hW s hs]
        · have := hu i hi hit s hs
          unfold unitsOf at this
          simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, unitsAt] at this
          have hd : decide (i = tx) = false := decide_eq_false hit
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          rw [this]
          exact worthV_zero_units _
      unfold spendableOfV sleevesOf
      rw [netV_eq (by unfold rate; omega) (u64_le_top _), netN_zero]
      simp only [Option.bind_some, hs 0 (by omega), hs 1 (by omega), List.map_cons, List.map_nil]
      rw [netV_eq (by unfold rate; omega) (by simp [top]), netN_zero]
      simp [sumAllV, sumV, u64_le_top]
  rw [hxs] at h
  simpa using sumAllV_map_some _ 0 _ (by simp [top]) h

end Merrillfront.Simulator.Ledger

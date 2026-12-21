module

public import Merrillfront.Simulator.Ledger.Amounts

/-!
# The greedy draw on cash

Accounts that hold only cash are drawn in the order given: each account in turn gives all its cash
or what is still needed, whichever is less (`greedyCash`). The payment from cash takes the bill
and the spending this way (`PayCash.lean`), and the specification spends from cash the same way
(`TieFund.lean`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

/-- **The greedy draw on cash**: the accounts in turn, each giving all its cash or what is still
needed, whichever is less. Gives the cash after and what is left needed. -/
def greedyCash {α : Type} [DecidableEq α] (c : α → ℕ) : List α → ℕ → (α → ℕ) × ℕ
  | [], n => (c, n)
  | a :: l, n => greedyCash (Function.update c a (c a - min n (c a))) l (n - min n (c a))

theorem greedyCash_zero {α : Type} [DecidableEq α] (l : List α) (c : α → ℕ) :
    greedyCash c l 0 = (c, 0) := by
  induction l generalizing c with
  | nil => rfl
  | cons a rest ih => simp [greedyCash, ih]

theorem greedyCash_apart {α : Type} [DecidableEq α] (l : List α) :
    ∀ (c : α → ℕ) (n : ℕ) (a : α), a ∉ l → (greedyCash c l n).1 a = c a := by
  induction l with
  | nil => intro c n a _; rfl
  | cons b rest ih =>
    intro c n a ha
    have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self ..)
    have har : a ∉ rest := fun e => ha (List.mem_cons_of_mem _ e)
    simp only [greedyCash]
    rw [ih _ _ a har, Function.update_of_ne hab]

theorem greedyCash_le {α : Type} [DecidableEq α] (l : List α) :
    ∀ (c : α → ℕ) (n : ℕ) (j : α), (greedyCash c l n).1 j ≤ c j := by
  induction l with
  | nil => intro c n j; simp [greedyCash]
  | cons a rest ih =>
    intro c n j
    refine (ih _ _ j).trans ?_
    by_cases hj : j = a
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- Two passes over the same accounts are one pass over the sum: the cash is the same and what is
left unpaid adds up. -/
theorem greedyCash_seq {α : Type} [DecidableEq α] (l : List α) (once : l.Nodup) :
    ∀ (c : α → ℕ) (n1 n2 : ℕ),
      (greedyCash (greedyCash c l n1).1 l n2).1 = (greedyCash c l (n1 + n2)).1 ∧
      (greedyCash c l n1).2 + (greedyCash (greedyCash c l n1).1 l n2).2 = (greedyCash c l (n1 + n2)).2 := by
  induction l with
  | nil => intro c n1 n2; simp [greedyCash]
  | cons a rest ih =>
    obtain ⟨ha, once'⟩ := List.nodup_cons.mp once
    intro c n1 n2
    by_cases hle : n1 ≤ c a
    · have p1 : min n1 (c a) = n1 := Nat.min_eq_left hle
      have h1 : greedyCash c (a :: rest) n1 = (Function.update c a (c a - n1), 0) := by
        simp only [greedyCash, p1, Nat.sub_self, greedyCash_zero]
      have p3 : min (n1 + n2) (c a) = n1 + min n2 (c a - n1) := by omega
      rw [h1]
      simp only [greedyCash, p3]
      have e1 : Function.update (Function.update c a (c a - n1)) a
          (Function.update c a (c a - n1) a - min n2 (c a - n1)) =
          Function.update c a (c a - (n1 + min n2 (c a - n1))) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hj]
      have e2 : min n2 (Function.update c a (c a - n1) a) = min n2 (c a - n1) := by simp
      rw [e2, e1]
      have e3 : n1 + n2 - (n1 + min n2 (c a - n1)) = n2 - min n2 (c a - n1) := by omega
      rw [e3]
      simp
    · have hlt : c a < n1 := by omega
      have p1 : min n1 (c a) = c a := Nat.min_eq_right hlt.le
      have p3 : min (n1 + n2) (c a) = c a := by omega
      set c' := Function.update c a 0 with hc'
      have h1 : greedyCash c (a :: rest) n1 = greedyCash c' rest (n1 - c a) := by
        simp only [greedyCash, p1, Nat.sub_self, hc']
      obtain ⟨i1, i2⟩ := ih once' c' (n1 - c a) n2
      have hzero : (greedyCash c' rest (n1 - c a)).1 a = 0 := by
        rw [greedyCash_apart rest _ _ a ha]; simp [hc']
      rw [h1]
      have h2 : greedyCash (greedyCash c' rest (n1 - c a)).1 (a :: rest) n2 =
          greedyCash (greedyCash c' rest (n1 - c a)).1 rest n2 := by
        simp only [greedyCash, hzero, Nat.min_zero, Nat.sub_zero]
        rw [Function.update_eq_self_iff.mpr hzero.symm]
      have h3 : greedyCash c (a :: rest) (n1 + n2) = greedyCash c' rest (n1 + n2 - c a) := by
        simp only [greedyCash, p3, Nat.sub_self, hc']
      rw [h2, h3]
      have e : n1 + n2 - c a = (n1 - c a) + n2 := by omega
      rw [e]
      exact ⟨i1, i2⟩

end Merrillfront.Simulator.Ledger

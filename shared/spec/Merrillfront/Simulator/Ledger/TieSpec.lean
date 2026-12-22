module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# Funding from one account above its floor

What the specification's funding from above a floor does when only one account holds anything above
it, a withdrawal the account can meet, and a deposit of nothing: the parts the payment's tie reads.
-/

@[expose] public section

namespace Merrillfront.Household

open Merrillfront

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

omit [DecidableEq Jurisdiction] in
theorem fundAbove_zero_excess (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (xs : List Account) (due : ℕ) (zero : ∀ j ∈ xs, b.holdings.cash j - floor j = 0) :
    b.fundAbove floor xs due = ([], due) := by
  induction xs generalizing due with
  | nil => rfl
  | cons a rest ih =>
    simp [Books.fundAbove, zero a List.mem_cons_self, ih _ (fun j hj => zero j (List.mem_cons_of_mem _ hj))]

omit [DecidableEq Jurisdiction] in
/-- Funding from above a floor, when only account `X` holds anything above its floor, draws from
`X` alone, what it holds above its floor or what is due, whichever is less. -/
theorem fundAbove_single (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (X : Account) (xs : List Account) (hX : X ∈ xs) (once : xs.Nodup)
    (zero : ∀ j ∈ xs, j ≠ X → b.holdings.cash j - floor j = 0) (due : ℕ) :
    b.fundAbove floor xs due =
      (if min due (b.holdings.cash X - floor X) = 0 then [] else [.withdraw X (min due (b.holdings.cash X - floor X))],
        due - min due (b.holdings.cash X - floor X)) := by
  induction xs generalizing due with
  | nil => simp at hX
  | cons a rest ih =>
    obtain ⟨a_out, rest_once⟩ := List.nodup_cons.mp once
    by_cases is : a = X
    · subst is
      have rest_zero : ∀ j ∈ rest, b.holdings.cash j - floor j = 0 := fun j hj =>
        zero j (List.mem_cons_of_mem _ hj) (fun e => a_out (e ▸ hj))
      simp [Books.fundAbove, fundAbove_zero_excess b floor rest _ rest_zero]
    · have a_zero := zero a List.mem_cons_self is
      have in_rest : X ∈ rest := by simpa [Ne.symm is] using hX
      have := ih in_rest rest_once (fun j hj ne => zero j (List.mem_cons_of_mem _ hj) ne) due
      simp only [Books.fundAbove, a_zero, Nat.min_zero, Nat.sub_zero, ite_true]
      exact this

/-- A withdrawal the account can meet leaves every other account's cash and takes the amount from its
own. -/
theorem run_withdraw_cash (b : Books Jurisdiction Person Account Security Wrapper) (X : Account) (p : ℕ)
    (hp : p ≤ b.holdings.cash X) :
    ∃ after, b.run [.withdraw X p] = some (after, 0) ∧
      after.holdings.cash = Function.update b.holdings.cash X (b.holdings.cash X - p) := by
  obtain ⟨drawn, hd⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome X p).mpr hp)
  have shape := (Books.withdraw_accepted b drawn X p hd).1
  simp only [Holdings.withdraw, hp, ↓reduceIte, Option.some.injEq] at shape
  exact ⟨drawn, by simp [Books.run, Books.step, hd, Change.zero_add'], by rw [← shape]⟩

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- A deposit of nothing changes no cash. -/
theorem depositIn_zero_cash (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) : (h.depositIn order 0).1.books.holdings.cash = h.books.holdings.cash := by
  cases first : order.accounts.head? with
  | none => simp [Household.depositIn, first, Books.run]
  | some other =>
    simp [Household.depositIn, first, Books.run, Books.step, Books.deposit, Holdings.deposit]

end Merrillfront.Household

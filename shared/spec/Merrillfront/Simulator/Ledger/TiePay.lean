module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# The payment phase against the specification: where the income is

A month whose income covers the bill and what is asked draws from no account in the ledger's
payment (`ledger_pay_laws`, clause (d)) and banks what is left in the taxable account. The
specification now pays tax and spending first out of the month's income (`Household.spendFrom`), so
it leaves the other accounts alone and what is left of the income where it was paid. Two accounts,
the order `[y, x]`, 1000 in `y`, wages into the taxable `x`: both months leave `y` with 1000.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.TiePay

open Merrillfront

variable {J P Acct Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Acct] [DecidableEq Sec]
  [Fintype Acct]

/-- **Wages that cover the spending are spent before the order is drawn on.** Wages `w` are deposited
in `x` and `s ≤ w` is to be paid, first from the income (`fundAbove`, from the cash before the wages):
all of it is paid, nothing is drawn from any other account, and `x` is left with what it held and the
wages less the spending. -/
theorem wages_pay_first (b : Books J P Acct Sec W) (x y : Acct) (hxy : x ≠ y) (w s : ℕ) (covers : s ≤ w) :
    let income := b.deposit x w
    let draw := income.fundAbove b.holdings.cash [x] s
    draw.2 = 0 ∧ ∃ after, income.run draw.1 = some (after, 0) ∧
      after.holdings.cash y = b.holdings.cash y ∧ after.holdings.cash x = b.holdings.cash x + w - s := by
  intro income draw
  have cx : income.holdings.cash x = b.holdings.cash x + w := by simp [income, Books.deposit, Holdings.deposit]
  have cy : income.holdings.cash y = b.holdings.cash y := by
    simp [income, Books.deposit, Holdings.deposit, Function.update_of_ne hxy.symm]
  have paid : min s (income.holdings.cash x - b.holdings.cash x) = s := by omega
  by_cases none : s = 0
  · subst none
    refine ⟨by simp [draw, Books.fundAbove], income, by simp [draw, Books.fundAbove, Books.run], cy, by omega⟩
  · have is : draw = ([.withdraw x s], 0) := by simp [draw, Books.fundAbove, paid, none]
    obtain ⟨drawn, hd⟩ := Option.isSome_iff_exists.mp ((income.withdraw_isSome x s).mpr (by omega))
    have shape := (Books.withdraw_accepted income drawn x s hd).1
    have hle : s ≤ income.holdings.cash x := by omega
    simp only [Holdings.withdraw, hle, ↓reduceIte, Option.some.injEq] at shape
    refine ⟨by rw [is], drawn, ?_, ?_, ?_⟩
    · rw [is]; simp [Books.run, Books.step, hd, Change.zero_add']
    · rw [← shape]; simp [Function.update_of_ne hxy.symm, cy]
    · rw [← shape]; simp [cx]

/-- Wages of 500 into the taxable `x`, spending 500, `y` first in the order with 1000: `y` keeps 1000
and `x`, empty before, ends at 0. -/
theorem wages_cover_exactly (b : Books J P Acct Sec W) (x y : Acct) (hxy : x ≠ y)
    (hy : b.holdings.cash y = 1000) (hx : b.holdings.cash x = 0) :
    ∃ after, (b.deposit x 500).run ((b.deposit x 500).fundAbove b.holdings.cash [x] 500).1 = some (after, 0) ∧
      after.holdings.cash y = 1000 ∧ after.holdings.cash x = 0 := by
  obtain ⟨-, after, ran, ky, kx⟩ := wages_pay_first b x y hxy 500 500 le_rfl
  exact ⟨after, ran, by rw [ky, hy], by rw [kx, hx]⟩

/-- The same with wages of 800: the 300 of the wages left stays in `x`. -/
theorem wages_exceed (b : Books J P Acct Sec W) (x y : Acct) (hxy : x ≠ y)
    (hy : b.holdings.cash y = 1000) (hx : b.holdings.cash x = 0) :
    ∃ after, (b.deposit x 800).run ((b.deposit x 800).fundAbove b.holdings.cash [x] 500).1 = some (after, 0) ∧
      after.holdings.cash y = 1000 ∧ after.holdings.cash x = 300 := by
  obtain ⟨-, after, ran, ky, kx⟩ := wages_pay_first b x y hxy 800 500 (by omega)
  exact ⟨after, ran, by rw [ky, hy], by rw [kx, hx]⟩

end Merrillfront.Simulator.Ledger.TiePay

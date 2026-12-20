module

public import Merrillfront.Simulator.Ledger.Corr
public import Merrillfront.Simulator.Ledger.TieLedger
public import Merrillfront.Simulator.Ledger.TieSpec

/-!
# The payment phase against the specification: where the income is

A month whose income covers the bill and what is asked draws from no account in the ledger's
payment (`ledger_pay_laws`, clause (d)) and banks what is left in the taxable account. The
specification now pays tax and spending first out of the month's income (`Household.spendFrom`), so
it leaves the other accounts alone and what is left of the income where it was paid. Two accounts,
the order `[y, x]`, 1000 in `y`, wages into the taxable `x`: both months leave `y` with 1000.
-/

@[expose] public section

open Aeneas Aeneas.Std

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

/-- **Income that is not all in the taxable account is not banked there.** Wages of 500 are deposited in
`y` and a payout of 300 in `x`, the order of payment `[y, x]`, and 400 is to be paid: the specification
pays it out of `y`'s income, so `y` ends 100 above its cash before the income and `x` 300 above. The
ledger's payment banks what the income leaves in the taxable account alone (`ledger_pay_surplus`: every
other account is as it was), so with `x` taxable it leaves `y` unchanged and `x` 400 above. -/
theorem income_in_two_accounts (b : Books J P Acct Sec W) (x y : Acct) (hxy : x ≠ y) :
    let income := (b.deposit y 500).deposit x 300
    ∃ after, income.run (income.fundAbove b.holdings.cash [y, x] 400).1 = some (after, 0) ∧
      after.holdings.cash y = b.holdings.cash y + 100 ∧ after.holdings.cash x = b.holdings.cash x + 300 := by
  intro income
  have cy : income.holdings.cash y = b.holdings.cash y + 500 := by
    simp [income, Books.deposit, Holdings.deposit, Function.update_of_ne hxy.symm]
  have cx : income.holdings.cash x = b.holdings.cash x + 300 := by
    simp [income, Books.deposit, Holdings.deposit, Function.update_of_ne hxy]
  have draw : income.fundAbove b.holdings.cash [y, x] 400 = ([.withdraw y 400], 0) := by
    simp [Books.fundAbove, cy, cx]
  obtain ⟨after, ran, kept⟩ := Household.run_withdraw_cash income y 400 (by omega)
  refine ⟨after, by rw [draw]; exact ran, ?_, ?_⟩
  · rw [kept]; simp [cy]
  · rw [kept, Function.update_of_ne hxy]; exact cx

section Slice

open Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.TieLedger
  Merrillfront.Simulator.Ledger.Tie

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-- **The payment phase, when the month's income covers the tax and the spending, tied to the
specification.** From a ledger whose cash stands for the household `h` (`CashCorr`), whose dues are
`dues`, and receipts that deposit exactly the ledger's income in the taxable account `X`, the ledger's
payment returns, pays the essentials and the flexible spending asked in full and nothing more, leaves
nothing unfunded, and leaves the real lots as they were. Its cash then stands for what the
specification leaves, the household that receives the pays, pays each of `dues` and then spends
`E + F`, each from the income first (`payTaxesFrom`, `spendFrom`): that pays everything, and leaves
the household with no tax owed. -/
theorem pay_slice_covered {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (X : Fin N) (sleeve : Fin 2 → Sec)
    (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), people.val[b]! = some q → q.val < 2)
    (hav : ∀ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) →
      ∃ avail, spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail)
    (hfit : (cashAt cash.accounts.val taxable.val : ℤ) + income.val - cash.bill.val ≤ top)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (corr : CashCorr X sleeve cash h dues) (nonneg : ∀ d ∈ dues, 0 ≤ d.amount)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (E F : ℕ)
    (hX : taxable.val = X.val) (hXo : X ∈ specOrder.accounts)
    (hasked : asked.val[0]!.val = E ∧ asked.val[1]!.val = F ∧ asked.val[2]!.val = 0)
    (hsrc : X ∈ Household.sourcesOf (h.receive pays payouts).2.1)
    (hrec : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
      h.books.holdings.cash j + if j = X then income.val.toNat else 0)
    (hcover : cash.bill.val + ((E + F : ℕ) : ℤ) ≤ income.val) :
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ pay, p.1 = .Ok pay ∧ p.2.2.2.2 = lots ∧ pay.essential.val = E ∧ pay.flexible.val = F ∧
        pay.extra.val = 0 ∧ pay.unfunded.val = 0 ∧ spent.2.2 = 0 ∧ (∀ q ∈ first.2.2.2, q.spent.unpaid = 0) ∧
        CashCorr X sleeve p.2.1 { spent.1 with owed := [] } [] ⦄ := by
  intro inc sources first spent
  obtain ⟨hE0, hF0, hX0⟩ := hasked
  have hsum' : (dues.map fun x => ((x.amount.toNat : ℕ) : ℤ)).sum = (dues.map (·.amount)).sum := by
    clear * - nonneg
    induction dues with
    | nil => simp
    | cons d rest ih =>
      have := nonneg d List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun e mem => nonneg e (List.mem_cons_of_mem _ mem))]
      omega
  have hsum : (((dues.map (·.amount.toNat)).sum : ℕ) : ℤ) = (dues.map (·.amount)).sum := by
    push_cast; simpa [List.map_map, Function.comp_def] using hsum'
  have hbill := corr.bill
  have hsur : cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) ≤ income.val := by
    rw [hE0, hF0, hX0]; simpa using hcover
  apply WP.spec_mono (ledger_pay_surplus I U hc cash who annual lots hI taxable month income asked order pretax
    withhold quote level people fee_rate htax hord hpre hpe hq hav hsur hfit)
  rintro p ⟨pay, hp1, hE, hF, hX1, hunf, hfee, hlots, hb, hov, hlen, hother, x, y, hx, hy, hunits, hcashY⟩
  have hXs := hsrc
  have once := Household.sourcesOf_nodup (Jurisdiction := J) (Person := P) (Account := Fin N) (Security := Sec)
    (h.receive pays payouts).2.1
  have zero : ∀ j, j ≠ X → inc.books.holdings.cash j - h.books.holdings.cash j = 0 := fun j ne => by
    rw [hrec j]; simp [ne]
  have hincX : inc.books.holdings.cash X = h.books.holdings.cash X + income.val.toNat := by rw [hrec X]; simp
  have covers₁ : (dues.map (·.amount.toNat)).sum ≤ inc.books.holdings.cash X - h.books.holdings.cash X := by
    rw [hincX]; omega
  obtain ⟨cash₁, unpaid₁⟩ := Household.payTaxesFrom_covered specOrder priced h.books.holdings.cash sources once X hXo
    hXs dues inc nonneg zero covers₁
  have zero₂ : ∀ j, j ≠ X → first.1.books.holdings.cash j - h.books.holdings.cash j = 0 := fun j ne => by
    rw [cash₁, Function.update_of_ne ne]; exact zero j ne
  have covers₂ : E + F ≤ first.1.books.holdings.cash X - h.books.holdings.cash X := by
    rw [cash₁, Function.update_self, hincX]; omega
  obtain ⟨unpaid₂, cash₂⟩ := Household.spendFrom_covered first.1 specOrder h.books.holdings.cash sources once X hXo hXs
    zero₂ (E + F) covers₂
  have call : Household.CashOnly h spent.1 :=
    ((Household.receive_cashOnly h pays payouts).trans
      (Household.payTaxesFrom_cashOnly specOrder priced h.books.holdings.cash sources once dues inc)).trans
      (Household.spendFrom_cashOnly first.1 specOrder h.books.holdings.cash sources once (E + F) .ordered)
  have hlotsEq : spent.1.books.holdings.lots = h.books.holdings.lots := by rw [call.1]; rfl
  refine ⟨pay, hp1, hlots, by rw [hE, hE0], by rw [hF, hF0], by rw [hX1, hX0], hunf, unpaid₂, unpaid₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact corr.accounts
  · intro a
    show spent.1.books.holdings.cash a = _
    rw [cash₂, cash₁]
    by_cases ea : a = X
    · subst ea
      have hxc : x.cash.val = h.books.holdings.cash a := by
        have := corr.cash a
        rw [this]; simp [cashOf, ← hX, hx]
      have hyc : cashOf p.2.1.accounts.val a.val = y.cash.val := by simp [cashOf, ← hX, hy]
      rw [hyc]
      have := hcashY
      rw [hE0, hF0, hX0] at this
      simp only [Function.update_self, hincX]
      omega
    · have ne : a.val ≠ taxable.val := fun e => ea (Fin.ext (by omega))
      simp only [Function.update_of_ne ea]
      rw [hrec a]
      simp only [ea, ↓reduceIte, Nat.add_zero]
      rw [corr.cash a]
      simp [cashOf, hother a.val ne]
  · intro a ne k
    have ne' : a.val ≠ taxable.val := fun e => ne (Fin.ext (by omega))
    show ledgerUnits p.2.1 a.val k.val = blockShares spent.1 a (sleeve k)
    have : ledgerUnits p.2.1 a.val k.val = ledgerUnits cash a.val k.val := by
      simp [ledgerUnits, hother a.val ne']
    rw [this, corr.units a ne k]
    simp only [blockShares, hlotsEq]
  · simpa using hb
  · simp [hov]
  · exact List.nil_prefix

end Slice

end Merrillfront.Simulator.Ledger.TiePay

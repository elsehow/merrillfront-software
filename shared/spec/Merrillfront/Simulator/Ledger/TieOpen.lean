module

public import Merrillfront.Simulator.Ledger.TieMonth

/-!
# The opening: the ledger's opening state stands for the specification's opening household

`TieMonth.quiet_month` carries the correspondence `Corr` (with the dues the household carries unpaid) and
the cover `Covered` from one month to the next. Here both are established at the opening.

The ledger has no opening function of its own: its shell builds the opening state. So the opening is
given as one definition, `OpeningIn`, in three parts: what the shell writes into the state (nothing
billed, nothing overdue, every figure and tally of the year zero), how it converts the opening balances
(each account's cash to the cent, each sheltered account's units of the two sleeves), and the scope of
the opening household (it owes nothing, its records hold nothing dated in the opening tax year, and its
register has nothing waiting). `opening_corr` gives `Corr` and `Covered` from it, and `first_month` the
first quiet month from the opening.

Not read at the opening, as `Corr` does not read them: the taxable lots (the books' side), the loss
carryforwards the shell writes into the tallies' banks, the gain tallies, and the years the opening
household holds as assessed.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieOpen

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.PayPosts
  Merrillfront.Simulator.Ledger.TieLedger Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.Figures Merrillfront.Simulator.Ledger.TieIncome
  Merrillfront.Simulator.Ledger.TieGrow Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. Figures of nothing -/

/-- A two-by-two table of zeros holds zero everywhere. -/
theorem zero_two (i k : Fin 2) :
    figureAt (Array.repeat 2#usize (Array.repeat 2#usize 0#u64)) i.val k.val = 0 := by
  rcases fin2 i with rfl | rfl <;> rcases fin2 k with rfl | rfl <;>
    simp [figureAt, rowsOf, Array.repeat]

/-- A two-by-four table of zeros holds zero everywhere. -/
theorem zero_four (i : Fin 2) (k : Fin 4) :
    figureAt (Array.repeat 2#usize (Array.repeat 4#usize 0#u64)) i.val k.val = 0 := by
  rcases fin2 i with rfl | rfl <;> rcases fin4 k with rfl | rfl | rfl | rfl <;>
    simp [figureAt, rowsOf, Array.repeat]

/-- Payments dated in other years add nothing to a year's figure of income. -/
theorem paidFigure_other_years [DecidableEq P] {B : Type} (read : Payment P B Item → ℕ) (year : TaxYear)
    (person : P) (l : List (Payment P B Item)) (other : ∀ x ∈ l, x.date.taxYear ≠ year) :
    paidFigure read year person l = 0 := by
  unfold paidFigure
  rw [List.filter_eq_nil_iff.mpr fun x mem => by simp [other x mem]]
  rfl

/-- Payments dated in other years add nothing to a year's figure of receipts. -/
theorem receivedFigure_other_years [DecidableEq P] {B : Type} (read : Payment P B Item → ℕ)
    (year : TaxYear) (person : P) (l : List (Payment P B Item)) (other : ∀ x ∈ l, x.date.taxYear ≠ year) :
    receivedFigure read year person l = 0 := by
  unfold receivedFigure
  rw [List.filter_eq_nil_iff.mpr fun x mem => by simp [other x mem]]
  rfl

/-- Amounts withheld in other years add nothing to a year's figure of withholding. -/
theorem withheldFigure_other_years (read : Withheld J P → ℕ) (year : TaxYear) (l : List (Withheld J P))
    (other : ∀ w ∈ l, w.date.taxYear ≠ year) : withheldFigure read year l = 0 := by
  unfold withheldFigure
  rw [List.filter_eq_nil_iff.mpr fun w mem => by simp [other w mem]]
  rfl

/-! ## 2. The opening -/

/-- **The opening on the two sides, and that they correspond**: the ledger's opening state `s`, as its
shell builds it, and the specification's opening household `h`, in the tax year `year` of the opening.

What the shell writes into the state:
* `no_bill`, `no_overdue`: nothing is billed and nothing is overdue.
* `no_pay`, `no_leave`, `no_benefits`, `no_withheld`: every pay, leave and benefit figure of the year is
  zero, and nothing is withheld.
* `no_payouts`: every payout tally is zero.

How the shell converts the opening balances:
* `accounts`: the ledger has exactly the household's accounts.
* `cash`: each account's cash is the household's, to the cent.
* `units`: each sheltered account holds, of each of the two sleeves, as many units as the household's
  blocks of the sleeve's security hold shares.

The scope of the opening household:
* `nothing_owed`: it carries no unpaid tax.
* `no_payment`, `no_withholding`: none of its payments and nothing withheld from it is dated in the
  opening tax year; records of earlier years are free.
* `no_acquisitions`, `no_losses`: its register has no acquisition and no loss waiting to be matched. -/
structure OpeningIn [DecidableEq P] [DecidableEq Sec] (M : Spec J P Sec W N L) (year : TaxYear)
    (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  no_bill : s.g.cash.bill = 0#i64
  no_overdue : s.g.cash.overdue = 0#u64
  no_pay : s.g.pay.total = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  no_leave : s.g.annual.leave = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  no_benefits : s.g.annual.benefits = Array.repeat 2#usize (Array.repeat 4#usize 0#u64)
  no_withheld : s.g.annual.withheld = 0#u64
  no_payouts : s.g.tallies.payouts = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  accounts : s.g.cash.accounts.val.length = N
  cash : ∀ a : Fin N, h.books.holdings.cash a = cashOf s.g.cash.accounts.val a.val
  units : ∀ a : Fin N, a ≠ M.taxable → ∀ k : Fin 2,
    ledgerUnits s.g.cash a.val k.val = blockShares h a (M.sleeve k)
  nothing_owed : h.owed = []
  no_payment : ∀ x ∈ h.paid, x.date.taxYear ≠ year
  no_withholding : ∀ w ∈ h.withheld, w.date.taxYear ≠ year
  no_acquisitions : ∀ j, h.register.acquisitions j = []
  no_losses : ∀ j, h.register.losses j = []

/-- **Establishment.** The ledger's opening state stands for the specification's opening household, with
the dues the household carries unpaid (none), in the opening tax year, whoever the two owners are and
however the readings read the records; and the ledger covers the household. -/
theorem opening_corr [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (year : TaxYear) (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry)
    (hin : OpeningIn M year s h) (person : Fin 2 → P) (R : Readings J P (Fin N) Item) :
    Tie.Corr M person year R s h h.owed ∧ Covered h := by
  refine ⟨⟨⟨hin.accounts, hin.cash, hin.units, ?_, ?_, List.prefix_refl _⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩,
    ⟨hin.no_acquisitions, hin.no_losses⟩⟩
  · rw [hin.no_bill, hin.nothing_owed]
    rfl
  · rw [hin.no_overdue, hin.nothing_owed]
    rfl
  · intro i k
    rw [hin.no_pay, zero_two, paidFigure_other_years _ _ _ _ hin.no_payment]
  · intro i k
    rw [hin.no_leave, zero_two, paidFigure_other_years _ _ _ _ hin.no_payment]
  · intro i k
    rw [hin.no_benefits, zero_four, paidFigure_other_years _ _ _ _ hin.no_payment]
  · rw [hin.no_withheld, withheldFigure_other_years _ _ _ hin.no_withholding]
    rfl
  · intro i k
    rw [hin.no_payouts, zero_two, receivedFigure_other_years _ _ _ _ hin.no_payment]

/-- **The first month from the opening.** From the opening (`OpeningIn`) and a first month whose inputs
correspond (`MonthIn`), the conclusions of `quiet_month` hold: the driver's review, settlement and close
return, the state after stands for the household `step` gives, which is covered, and the payment's
essentials, flexible spending and fee are what `step` reports. -/
theorem first_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : LotsJournal I U M)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv target closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayArgs)
    (opening : OpeningIn M year s h)
    (hin : MonthIn I U BI AI C s m lv closing sp mk person year R plans month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Payment),
      monthly.scheduled.settlement.review (modelBook I BI AI C) s m lv target =
        Result.ok (core.result.Result.Ok (), s) ∧
      monthly.scheduled.settlement.settle (modelBook I BI AI C) s m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      monthly.scheduled.settlement.close (modelBook I BI AI C) s' m closing false
        (C.receipt s' (C.report s2 paid)) = Result.ok (C.receipt s' (C.report s2 paid), s') ∧
      Tie.Corr M person year R s' (Merrillfront.step plans identical assess month law before h a o).1
        (Merrillfront.step plans identical assess month law before h a o).1.owed ∧
      Covered (Merrillfront.step plans identical assess month law before h a o).1 ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      paid.fee.val = (Merrillfront.step plans identical assess month law before h a o).2.fee ∧
      paid.extra.val = 0 :=
  quiet_month hj BI AI C s m lv target closing sp mk person year R plans identical assess month law before
    h a o u0 c0 u1 c1 f0 f1 fx pa (opening_corr year s h opening person R).1
    (opening_corr year s h opening person R).2 hin

end Merrillfront.Simulator.Ledger.TieOpen

module

public import Merrillfront.Simulator.Ledger.TieDeathLift

/-!
# A death keeps the whole correspondence

`death_keeps_corr` (in `TieDeath.lean`) carries the cash side of the correspondence (`Corr`) across a
death, and `death_keeps_lotsCorr_month` (in `TieDeathLift.lean`) the taxable lots (`LotsCorr`).
`corr_of_same` is the cash side for any two years: the tax year of the figures `Corr` reads and the tax
year of the law the death applies are kept apart, the month's law being the law of the month's tax year
and the figures' year the month tie's own parameter.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Aeneas Aeneas.Std Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Lots
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
  {L S : Type}

omit [DecidableEq J] in
/-- **`Corr` reads only the ledger's cash, figures and payout tallies, and the household's cash, shares,
what it owes, what it was paid and what was withheld.** Two states alike in the first and two households
alike in the second correspond alike. -/
theorem corr_of_same {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {s s' : MState M S} {g g' : Household J P (Fin N) Sec W Status Item Carry}
    {dues : List (TaxDue J)} {ow : books.ledger.Owing} (hc : Corr M person year R s g dues ow)
    (cash : s'.g.cash = s.g.cash) (pay : s'.g.pay = s.g.pay) (annual : s'.g.annual = s.g.annual)
    (payouts : s'.g.tallies.payouts = s.g.tallies.payouts) (owing : s'.g.owing = s.g.owing)
    (hcash : g'.books.holdings.cash = g.books.holdings.cash)
    (hsh : ∀ a sec, blockShares g' a sec = blockShares g a sec) (howed : g'.owed = g.owed)
    (hpaid : g'.paid = g.paid) (hwith : g'.withheld = g.withheld) :
    Corr M person year R s' g' dues ow := by
  obtain ⟨hc, hf, hp, hq⟩ := hc
  refine ⟨?_, ?_, ?_, by rw [owing]; exact hq⟩
  · show CashCorr M.taxable M.held s'.g.cash g' dues
    rw [cash]
    exact ⟨hc.accounts, fun a => by rw [hcash]; exact hc.cash a,
      fun a ha k => (hc.units a ha k).trans (hsh a _).symm, by rw [howed]; exact hc.bill,
      by rw [howed]; exact hc.overdue⟩
  · show FigureCorr person year R s'.g.pay s'.g.annual g'
    exact ⟨fun i k => by rw [pay, hpaid]; exact hf.pay i k,
      fun i k => by rw [annual, hpaid]; exact hf.leave i k,
      fun i k => by rw [annual, hpaid]; exact hf.benefits i k,
      fun i k => by rw [annual, hwith]; exact hf.withheld i k⟩
  · show PayoutCorr person year R s'.g.tallies g'
    exact ⟨fun i k => by rw [payouts, hpaid]; exact hp.payouts i k⟩

variable [FinEnum J] [FinEnum P] {Rates : J → Type} {Z : Type}

end Merrillfront.Simulator.Ledger.Tie

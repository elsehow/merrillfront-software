module

public import Merrillfront.Simulator.Ledger.Corr
public import Merrillfront.Simulator.Ledger.LotsBuy

/-!
# The taxable lots against a specification household

`Corr` (in `Corr.lean`) ties the ledger's cash, the sheltered accounts' units, the bill, what is
overdue and the year's pay, income and payout figures to a specification `Household`, and leaves the taxable lots to the books' side. This file is
that side: the household's books are read by the real lots (`Spec.Rep`, which for the real sleeves
(`inheritingSpec`) says the taxable account's blocks and the two countries' records are the shards'
(`Reading.Agree`) and the purchase holding apportions as the owners' does (`MapsParts`)), under the same account
numbering `Corr` uses (`M.taxable`, `M.sleeve`).

The ledger's own books (`journal.books s.g`) read the lots by the state's invariant (`s.rep`); this
says the household's do.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ} {L S : Type}

/-- **The household's books are read by the ledger's real lots.** -/
def LotsCorr (M : Spec J P Sec W N L) (s : MState M S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  M.Rep s.lots h.books

/-- **The ledger's state stands for the household `h`, whose tax demands for the coming payment are
`dues`**: the cash (`Corr`) and the taxable lots (`LotsCorr`). -/
def CorrAll (M : Spec J P Sec W N L) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (s : MState M S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (ow : books.ledger.Owing) : Prop :=
  Corr M person year R s h dues ow ∧ LotsCorr M s h

omit [DecidableEq J] in
/-- Setting the lots for an order (`MState.dated`) keeps the correspondence. -/
theorem CorrAll.dated {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {s : MState M S} {h : Household J P (Fin N) Sec W Status Item Carry}
    {dues : List (TaxDue J)} {ow : books.ledger.Owing} (corr : CorrAll M person year R s h dues ow)
    (a : OrderArgs) : CorrAll M person year R (s.dated a) h dues ow :=
  ⟨corr.1, M.dated_rep _ _ _ _ corr.2⟩

omit [DecidableEq J] in
/-- Setting the lots for a death (`MState.stepped`) keeps the correspondence. -/
theorem CorrAll.stepped {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {s : MState M S} {h : Household J P (Fin N) Sec W Status Item Carry}
    {dues : List (TaxDue J)} {ow : books.ledger.Owing} (corr : CorrAll M person year R s h dues ow)
    (a : DeathArgs) : CorrAll M person year R (s.stepped a) h dues ow :=
  ⟨corr.1, M.stepped_rep _ _ _ _ corr.2⟩

end Merrillfront.Simulator.Ledger.Tie

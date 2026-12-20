module

public import Merrillfront.Simulator.Ledger.Month
public import Merrillfront.Simulator.Step.Spec

/-!
# The ledger's state against a specification household

`Corr` says when the ledger's proved state (`MState`: the ghost with the ledger's cash, the real
lots and the shell) stands for a specification `Household`, for everything except the taxable
lots, which are the books' side (`Spec.Rep`) and are read elsewhere.

It is a start: it states the clauses the payment phase reads (cash, the sheltered accounts' units,
the bill and what is overdue). The clauses the other phases read (the year's tallies, the owners'
pay, the annual figures, the calendar) are not stated yet.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ} {L S : Type}

/-- What the ledger holds in account `a` of the sleeve `k`, in units of a share; none there is
none. -/
def ledgerUnits (s : MState (J := J) (P := P) (Sec := Sec) (W := W) (N := N) (L := L) M S) (a : ℕ) (k : ℕ) : ℕ :=
  ((s.g.cash.accounts.val[a]?).map fun x => x.units.val[k]!.val).getD 0

/-- What the specification's account `a` holds of the security `sec`, in units of a share: the shares
of its blocks of that security. -/
def blockShares (h : Household J P (Fin N) Sec W Status Item Carry) (a : Fin N) (sec : Sec) : ℕ :=
  (((h.books.holdings.lots a).filterMap id).filter (·.security = sec)).map (·.shares) |>.sum

/-- **The ledger's state stands for the household `h`, whose tax demands for the coming payment are
`dues`**, except for the taxable lots.

* `accounts`: the ledger has exactly the household's accounts.
* `cash`: each account's cash is the household's, to the cent.
* `units`: each sheltered (not taxable) account holds, of each of the two sleeves, as many units as
  its blocks of the sleeve's security hold shares.
* `bill`: what the ledger will settle in its payment, the bill, is the total of the demands the
  specification will make of the month: what was carried (`h.owed`) first, then the fresh dues.
* `overdue`: what the ledger carries as overdue is what the household carries as owed.
* `carried_first`: the carried dues are the first of the demands.

The household is one the ledger can stand for only if it keeps nothing the ledger lacks (`Covered`). -/
structure Corr (M : Spec J P Sec W N L) (s : MState M S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J)) : Prop where
  accounts : s.g.cash.accounts.val.length = N
  cash : ∀ a : Fin N, h.books.holdings.cash a = cashOf s.g.cash.accounts.val a.val
  units : ∀ a : Fin N, a ≠ M.taxable → ∀ k : Fin 2,
    ledgerUnits s a.val k.val = blockShares h a (M.sleeve k)
  bill : s.g.cash.bill.val = (dues.map (·.amount)).sum
  overdue : (s.g.cash.overdue.val : ℤ) = (h.owed.map (·.amount)).sum
  carried_first : h.owed <+: dues

/-- **The households the ledger covers**: the ledger keeps no wash register, so the household's has
no acquisition and no loss waiting to be matched. -/
structure Covered (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  no_acquisitions : ∀ j, h.register.acquisitions j = []
  no_losses : ∀ j, h.register.losses j = []

end Merrillfront.Simulator.Ledger.Tie

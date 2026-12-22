module

public import Merrillfront.Simulator.Ledger.Month
public import Merrillfront.Simulator.Ledger.Dues
public import Merrillfront.Simulator.Ledger.Figures
public import Merrillfront.Simulator.Step.Spec

/-!
# The ledger's state against a specification household

`Corr` says when the ledger's proved state (`MState`: the ghost with the ledger's cash, the real
lots and the shell) stands for a specification `Household`, for everything except the taxable
lots, which are the books' side (`Spec.Rep`) and are read elsewhere.

It states the clauses the payment phase reads (`CashCorr`: cash, the sheltered accounts' units, the
bill and what is overdue), the year's pay and income figures (`FigureCorr`: each owner's pay, leave
and benefits and the year's withholding) and the year's payout tallies (`PayoutCorr`: each owner's
dividends and interest), each figure a fold over the household's records of the year. The clauses the
other phases read (the year's gains and sale rows, the carried losses, the calendar) are not stated
yet.

## The year's figures as folds

The specification keeps every payment (`Household.paid`) and every amount withheld
(`Household.withheld`), each with its date, in the household's one unit of cash, and a year's return
reads those of the year. The ledger keeps running totals instead, in its own units: nominal cents, each
owner's pay once in US and once in Canadian cents, the two currencies added to each other at the
month's rate. What a payment comes to in those units is not in the specification's record of it, so it
is given: a reading of each record (`Readings`). Each of the ledger's figures is then the sum of one
reading over the year's records (`paidFigure`, `receivedFigure`, `withheldFigure`). With the reading
that takes a wage at its amount, an owner's US pay is the specification's own `wages` of the year
(`TieIncome.paidFigure_wage`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ} {L S : Type}

/-- What the ledger's cash `c` holds in account `a` of the sleeve `k`, in units of a share; none
there is none. -/
def ledgerUnits (c : books.ledger.Cash) (a : ℕ) (k : ℕ) : ℕ :=
  ((c.accounts.val[a]?).map fun x => x.units.val[k]!.val).getD 0

/-- What the specification's account `a` holds of the security `sec`, in units of a share: the shares
of its blocks of that security. -/
def blockShares (h : Household J P (Fin N) Sec W Status Item Carry) (a : Fin N) (sec : Sec) : ℕ :=
  (((h.books.holdings.lots a).filterMap id).filter (·.security = sec)).map (·.shares) |>.sum

/-- **The ledger's cash stands for the household `h`, whose tax demands for the coming payment are
`dues`.** `taxable` is the ledger's taxable account and `held a` the securities of the two sleeves
of account `a`.

* `accounts`: the ledger has exactly the household's accounts.
* `cash`: each account's cash is the household's, to the cent.
* `units`: each sheltered (not taxable) account holds, of each of the two sleeves, as many units as
  its blocks of the security it holds of the sleeve hold shares.
* `bill`: what the ledger will settle in its payment, the bill, is the total of the demands the
  specification will make of the month: what was carried (`h.owed`) first, then the fresh dues.
* `overdue`: what the ledger carries as overdue is what the household carries as owed.
* `carried_first`: the carried dues are the first of the demands.

The taxable lots are not here: they are the books' side, read elsewhere. -/
structure CashCorr (taxable : Fin N) (held : Fin N → Fin 2 → Sec) (c : books.ledger.Cash)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J)) : Prop where
  accounts : c.accounts.val.length = N
  cash : ∀ a : Fin N, h.books.holdings.cash a = cashOf c.accounts.val a.val
  units : ∀ a : Fin N, a ≠ taxable → ∀ k : Fin 2, ledgerUnits c a.val k.val = blockShares h a (held a k)
  bill : c.bill.val = (dues.map (·.amount)).sum
  overdue : (c.overdue.val : ℤ) = (h.owed.map (·.amount)).sum
  carried_first : h.owed <+: dues

/-- Whether a payment is income from outside the household (`Flow.income`): pay, a benefit, interest a
payer pays. What an account earns on its shares, a withdrawal, a contribution and a gift are not. -/
def isIncome {A : Type} (p : Payment P A Item) : Bool :=
  match p.flow with
  | .income _ _ => true
  | _ => false

/-- Whether a payment is a withdrawal from an account (`Flow.withdrawn`): out of a plan or a payout
the household ordered, or what its spending and its tax took of an account. -/
def isDrawn {A : Type} (p : Payment P A Item) : Bool :=
  match p.flow with
  | .withdrawn _ => true
  | _ => false

/-- **A year's figure of the household's withdrawals**: what `read` makes of each withdrawal paid to
`person` dated in `year`, added up. -/
def drawnFigure {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (paid : List (Payment P A Item)) : ℕ :=
  ((paid.filter fun x => decide (x.person = person ∧ x.date.taxYear = year) && isDrawn x).map read).sum

/-- **A year's figure of the household's payments**: what `read` makes of each payment of income to
`person` dated in `year`, added up. -/
def paidFigure {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (paid : List (Payment P A Item)) : ℕ :=
  ((paid.filter fun x => decide (x.person = person ∧ x.date.taxYear = year) && isIncome x).map read).sum

/-- Whether a payment is a receipt from outside the household: income (`Flow.income`) or what an account
earns on its shares (`Flow.earned`). A withdrawal, a contribution and a gift are not. -/
def isReceipt {A : Type} (p : Payment P A Item) : Bool :=
  match p.flow with
  | .income _ _ => true
  | .earned _ => true
  | _ => false

/-- **A year's figure of what the household received**: what `read` makes of each receipt of `person`
dated in `year`, income or earned on shares, added up. -/
def receivedFigure {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (paid : List (Payment P A Item)) : ℕ :=
  ((paid.filter fun x => decide (x.person = person ∧ x.date.taxYear = year) && isReceipt x).map read).sum

/-- **A year's figure of what was withheld at source from `person`**: what `read` makes of each amount
withheld from `person` on a date in `year`, toward any country, added up. -/
def withheldFigure (read : Withheld J P → ℕ) (year : TaxYear) (person : P)
    (withheld : List (Withheld J P)) : ℕ :=
  ((withheld.filter fun w => decide (w.person = person ∧ w.date.taxYear = year)).map read).sum

/-- The entry in row `i`, column `k` of one of the ledger's tables of figures; nothing where there is
none. -/
def figureAt {n m : Aeneas.Std.Usize} (t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U64 n) m)
    (i k : ℕ) : ℕ :=
  ((Figures.rowsOf t)[i]!)[k]!

/-- **How the ledger's units read the specification's records.** The ledger's figures are nominal
cents, and an owner's pay is kept once in US and once in Canadian cents; a record of the specification holds
one amount, in the household's cash. So what a record comes to in each of the ledger's figures is given:
`pay k` for the pay total in currency `k` (US, Canadian), `leave k` for the leave figure `k` (parental
insurance, qualifying top-up), `benefit k` for the benefit figure `k` (CPP, OAS, Social Security,
governmental plan), each read of a payment, and `drawn k` for what a withdrawal adds to it; `withheld k`
for the withholding toward country `k` (the US, Canada), read of an amount withheld; and `payout k` for
the payout tally `k`
(dividends, interest), read of a receipt. -/
structure Readings (J P A Item : Type) where
  pay : Fin 2 → Payment P A Item → ℕ
  leave : Fin 2 → Payment P A Item → ℕ
  benefit : Fin 4 → Payment P A Item → ℕ
  drawn : Fin 4 → Payment P A Item → ℕ
  withheld : Fin 2 → Withheld J P → ℕ
  payout : Fin 2 → Payment P A Item → ℕ
  country : Fin 2 → J

/-- **The ledger's pay and income figures stand for the household's records of the tax year `year`**,
as the readings `R` read them; `person i` is the ledger's owner `i`.

* `pay`: owner `i`'s pay total in currency `k` is what `R.pay k` makes of the year's income paid to
  `person i`.
* `leave`, `benefits`: the same for each leave figure and each benefit figure, a benefit figure also
  what `R.drawn k` makes of the year's withdrawals paid to `person i`.
* `withheld`: owner `i`'s withholding toward country `k` is what `R.withheld k` makes of every amount
  withheld from `person i` in the year. -/
structure FigureCorr (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (pay : books.ledger.Pay) (annual : books.ledger.Annual)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  pay : ∀ i k : Fin 2, figureAt pay.total i.val k.val = paidFigure (R.pay k) year (person i) h.paid
  leave : ∀ i k : Fin 2, figureAt annual.leave i.val k.val = paidFigure (R.leave k) year (person i) h.paid
  benefits : ∀ (i : Fin 2) (k : Fin 4),
    figureAt annual.benefits i.val k.val =
      paidFigure (R.benefit k) year (person i) h.paid + drawnFigure (R.drawn k) year (person i) h.paid
  withheld : ∀ i k : Fin 2,
    figureAt annual.withheld i.val k.val = withheldFigure (R.withheld k) year (person i) h.withheld

/-- **The ledger's payout tallies stand for the household's records of the tax year `year`**, as the
readings `R` read them: owner `i`'s tally `k` (dividends, interest) is what `R.payout k` makes of the
year's receipts of `person i`. -/
structure PayoutCorr (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (tallies : books.ledger.Tallies) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  payouts : ∀ i k : Fin 2,
    figureAt tallies.payouts i.val k.val = receivedFigure (R.payout k) year (person i) h.paid

/-- **The ledger's state stands for the household `h`, whose tax demands for the coming payment are
`dues`**, in the tax year `year`, except for the taxable lots: its cash does (`CashCorr`), and its pay and
income figures and its payout tallies are the household's records of the year as `R` reads them
(`FigureCorr`, `PayoutCorr`), `person i` being the ledger's owner `i`; and its tax owing is `ow`, which a
month's phases carry and the run's invariant relates to the household's tax (`DuesCorr`). The ledger has one place where income is paid, the taxable account, so the
households it covers receive their income in the taxable account. -/
def Corr (M : Spec J P Sec W N L) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (ow : books.ledger.Owing) : Prop :=
  CashCorr M.taxable M.held s.g.cash h dues ∧ FigureCorr person year R s.g.pay s.g.annual h ∧
    PayoutCorr person year R s.g.tallies h ∧ s.g.owing = ow

/-- **The households the ledger covers**: the ledger keeps no wash register, so the household's has
no acquisition and no loss waiting to be matched. -/
structure Covered (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  no_acquisitions : ∀ j, h.register.acquisitions j = []
  no_losses : ∀ j, h.register.losses j = []

end Merrillfront.Simulator.Ledger.Tie

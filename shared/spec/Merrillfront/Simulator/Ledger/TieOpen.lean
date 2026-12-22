module

public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Simulator.Ledger.LotsOpen

/-!
# The opening: the ledger's opening state stands for the specification's opening household

Each month of a run carries the correspondence `Corr` (with the dues the household carries unpaid) and a
clear register (`TieBasket.Clear`) from one month to the next. Here the correspondence and the cover
`Covered`, a register with nothing waiting and so clear (`Covered.clear`), are established at the
opening.

The ledger has no opening function of its own: its shell builds the opening state. So the opening is
given as one definition, `OpeningIn`, in three parts: what the shell writes into the state (nothing
billed, nothing overdue, every figure and tally of the year zero), how it converts the opening balances
(each account's cash to the cent, each sheltered account's units of the two sleeves), and the scope of
the opening household (it owes nothing, its records hold nothing dated in the opening tax year, and its
register has nothing waiting). `opening_corr` gives `Corr` and `Covered` from it.

The taxable lots (`LotsCorr`, the other half of `CorrAll`) are established for the real sleeves from the
shell's opening of the lots (`LotsOpeningIn`, read by `Lots.opening_reads`): `opening_corrAll` gives
`CorrAll` and `Covered`, the correspondence going into the first month of a run, which
`TieAny.opening_tied` takes from here.

Not read at the opening, as `CorrAll` does not read them: the loss carryforwards the shell writes into the
tallies' banks, the gain tallies, and the years the opening household holds as assessed.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieOpen

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.Figures
  Merrillfront.Simulator.Ledger.TieIncome Merrillfront.Simulator.Ledger.TieGrow
  Merrillfront.Simulator.Ledger.TieState Merrillfront.Simulator.Ledger.TieMonth
  Merrillfront.Simulator.Ledger.TieDeathMonth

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

/-- Payments dated in other years add nothing to a year's figure of withdrawals. -/
theorem drawnFigure_other_years [DecidableEq P] {B : Type} (read : Payment P B Item → ℕ)
    (year : TaxYear) (person : P) (l : List (Payment P B Item)) (other : ∀ x ∈ l, x.date.taxYear ≠ year) :
    drawnFigure read year person l = 0 := by
  unfold drawnFigure
  rw [List.filter_eq_nil_iff.mpr fun x mem => by simp [other x mem]]
  rfl

/-- Amounts withheld in other years add nothing to a year's figure of withholding. -/
theorem withheldFigure_other_years [DecidableEq P] (read : Withheld J P → ℕ) (year : TaxYear) (person : P)
    (l : List (Withheld J P)) (other : ∀ w ∈ l, w.date.taxYear ≠ year) :
    withheldFigure read year person l = 0 := by
  unfold withheldFigure
  rw [List.filter_eq_nil_iff.mpr fun w mem => by simp [other w mem]]
  rfl

/-! ## 2. The opening -/

/-- **The opening on the two sides, and that they correspond**: the ledger's opening state `s`, as its
shell builds it, and the specification's opening household `h`, in the tax year `year` of the opening.

What the shell writes into the state:
* `no_bill`, `no_overdue`: nothing is billed and nothing is overdue.
* `no_owing`: neither tax year's dues have anything of them yet (`ledger::EMPTY_DUES`, the default).
* `no_pay`, `no_leave`, `no_benefits`, `no_withheld`: every pay, leave and benefit figure of the year is
  zero, and nothing is withheld toward either country.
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
  no_owing : s.g.owing = { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES }
  no_pay : s.g.pay.total = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  no_leave : s.g.annual.leave = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  no_benefits : s.g.annual.benefits = Array.repeat 2#usize (Array.repeat 4#usize 0#u64)
  no_withheld : s.g.annual.withheld = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  no_payouts : s.g.tallies.payouts = Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
  accounts : s.g.cash.accounts.val.length = N
  cash : ∀ a : Fin N, h.books.holdings.cash a = cashOf s.g.cash.accounts.val a.val
  units : ∀ a : Fin N, a ≠ M.taxable → ∀ k : Fin 2,
    ledgerUnits s.g.cash a.val k.val = blockShares h a (M.held a k)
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
  refine ⟨⟨⟨hin.accounts, hin.cash, hin.units, ?_, ?_, List.prefix_refl _⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩, ?_⟩,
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
    rw [hin.no_benefits, zero_four, paidFigure_other_years _ _ _ _ hin.no_payment,
      drawnFigure_other_years _ _ _ _ hin.no_payment]
  · intro i k
    rw [hin.no_withheld, zero_two, withheldFigure_other_years _ _ _ _ hin.no_withholding]
  · intro i k
    rw [hin.no_payouts, zero_two, receivedFigure_other_years _ _ _ _ hin.no_payment]
  · rw [hin.no_owing]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold books.ledger.EMPTY_DUES <;> simp

/-! ## 3. The taxable lots at the opening -/

/-- **The opening of the taxable lots on the two sides**: the real lots of the ledger's opening state `s`
(the real sleeves, `inheritingSpec Rl pool`) are what the shell's opening returns, and the household's
books are its opening books with the opening lots acquired into them. `lots0` is the real lots before any
lot is received, `units` the units of the three holdings the shell opens each sleeve with, `os` the opening
lots in the order the shell receives them, and `title i` the household's owners of the `i`th holding.

What the shell does:
* `shell`: each sleeve is what the constructor `lots::open` returned for `units`, its shard copied as many
  times as it returned (`ShellOpening`).
* `purchase`: the purchase pool of sleeve `k` is `pool k`.
* `holdings`, `pools`, `days`: each opening lot is named to one of the three holdings and to one of its
  sleeve's pools, and its day is its date.
* `received`: the shell receives the opening lots in order and accepts each, and the state's real lots are
  what that leaves.

How it converts the opening lots:
* `titled`: the owners `title i` are the `i`th holding's units, each owner who has some, named by the
  persons.
* `opened`: the household's books are its opening books (`Books.opening` of its accounts and cash: no
  shares, every record empty) after the opening's operations (`openingOps`: each lot acquired for nothing
  at its basis into the taxable account retitled to its holding's owners, then the taxable account
  retitled to the purchase holding's).

The scope of the opening household:
* `us_lot`, `ca_pool`: its taxable account keys the US by lot and pools Canada. -/
structure LotsOpeningIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (lots0 : Lots.Inheriting) (units : Array (Array U64 2#usize) 3#usize)
    (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  shell : ∀ k, Lots.ShellOpening lots0 k units
  purchase : ∀ k, (lots0.sleeves k).index.purchase_pool.val = pool k
  holdings : ∀ o ∈ os, o.holding.val < 3
  pools : ∀ o ∈ os, o.pool.val < (lots0.sleeves o.sleeve).index.pools.val.length
  days : ∀ o ∈ os, o.day.val = o.acquired.days
  received : lots0.openLots os = Result.ok (core.result.Result.Ok (), s.lots)
  titled : ∀ i, i < 3 → (title i).owners = (Lots.titleOf (units.val[i]!)).map fun e => (Rl.who e.1, e.2)
  opened : ∃ k, (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash
    h.books.pools).run (Lots.openingOps Rl h.books.holdings.holding title os) = some (h.books, k)
  us_lot : h.books.pools Rl.us (h.books.holdings.wrapper Rl.taxable) = false
  ca_pool : h.books.pools Rl.canada (h.books.holdings.wrapper Rl.taxable) = true

/-- **Establishment of the whole correspondence.** The ledger's opening state stands for the
specification's opening household, cash and taxable lots (`CorrAll`), with the dues the household carries
unpaid (none), in the opening tax year, whoever the two owners are and however the readings read the
records; and the ledger covers the household. -/
theorem opening_corrAll [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (year : TaxYear) (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (hin : OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) year s h)
    (lin : LotsOpeningIn Rl pool lots0 units os title s h) (person : Fin 2 → P)
    (R : Readings J P (Fin N) Item) :
    CorrAll (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) person year R s h h.owed ∧ Covered h := by
  obtain ⟨corr, cov⟩ := opening_corr year s h hin person R
  obtain ⟨-, b', k, hrun, rep⟩ := Lots.opening_reads Rl pool lots0 units lin.shell lin.purchase
    (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash h.books.pools)
    lin.us_lot lin.ca_pool rfl title lin.titled os lin.holdings lin.days lin.pools s.lots lin.received
  obtain ⟨k', hk'⟩ := lin.opened
  have hb : h.books = b' := (Prod.mk.inj (Option.some.inj (hk'.symm.trans hrun))).1
  refine ⟨⟨corr, ?_⟩, cov⟩
  show (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool).Rep s.lots h.books
  rw [hb]
  exact rep

end Merrillfront.Simulator.Ledger.TieOpen

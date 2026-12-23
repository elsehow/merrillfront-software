module

public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Simulator.Ledger.LotsOpen
public import Merrillfront.Simulator.Ledger.TieShelter

/-!
# The opening: the ledger's opening state stands for the specification's opening household

Each month of a run carries the correspondence `Corr` (with the dues the household carries unpaid) and a
clear register (`TieBasket.Clear`) from one month to the next. Here the correspondence and the cover
`Covered`, a register with nothing waiting and so clear (`Covered.clear`), are established at the
opening.

The ledger has no opening function of its own: its shell builds the opening state. So the opening is
given as one definition, `OpeningIn`, in three parts: what the shell writes into the state (nothing
billed, nothing overdue, the year's figures and payout tallies as the opening states them of the months
before it, which stand for the household's records of the year), how it converts the opening balances
(each account's cash to the cent, each sheltered account's units of the two sleeves), and the scope of
the opening household (it owes nothing, and its register has nothing waiting). `opening_corr` gives
`Corr` and `Covered` from it; an opening with nothing of its year before it meets the figures' part
(`nothing_to_date`).

The taxable lots (`LotsCorr`, the other half of `CorrAll`) are established for the real sleeves from the
shell's opening of the lots (`LotsOpeningIn`, read by `Lots.opening_reads`), and kept by the sheltered
accounts' opening blocks, which the household's books acquire after them (`shelter_run`):
`opening_corrAll` gives `CorrAll` and `Covered`, the correspondence going into the first month of a run, which
`TieAny.opening_tied` takes from here.

Not read at the opening, as `CorrAll` does not read them: the loss carryforwards the shell writes into the
tallies' banks, the gain tallies and the years the opening household holds as assessed. The sale rows
(those of the months before the opening as stated) `TieAny.opening_tied` takes as `TieRows.RowsCorr`.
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
shell builds it, and the specification's opening household `h`, in the tax year `year` of the opening,
`person i` being the ledger's owner `i` and `R` the readings of the household's records.

What the shell writes into the state:
* `no_bill`, `no_overdue`: nothing is billed and nothing is overdue.
* `figures`, `payouts`: the year's pay, leave, benefit and withholding figures and its payout tallies, as
  the opening states them of the months before it (the shell's `YearToDate`), are the household's
  records of the year as `R` reads them (`FigureCorr`, `PayoutCorr`).

How the shell converts the opening balances:
* `accounts`: the ledger has exactly the household's accounts.
* `cash`: each account's cash is the household's, to the cent.
* `units`: each sheltered account holds, of each of the two sleeves, as many units as the household's
  blocks of the sleeve's security hold shares.

The scope of the opening household:
* `nothing_owed`: it carries no unpaid tax.
* `no_acquisitions`, `no_losses`: its register has no acquisition and no loss waiting to be matched. -/
structure OpeningIn [DecidableEq P] [DecidableEq Sec] (M : Spec J P Sec W N L) (year : TaxYear)
    (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry) (person : Fin 2 → P)
    (R : Readings J P (Fin N) Item) : Prop where
  no_bill : s.g.cash.bill = 0#i64
  no_overdue : s.g.cash.overdue = 0#u64
  figures : FigureCorr person year R s.g.pay s.g.annual h
  payouts : PayoutCorr person year R s.g.tallies h
  accounts : s.g.cash.accounts.val.length = N
  cash : ∀ a : Fin N, h.books.holdings.cash a = cashOf s.g.cash.accounts.val a.val
  units : ∀ a : Fin N, a ≠ M.taxable → ∀ k : Fin 2,
    ledgerUnits s.g.cash a.val k.val = blockShares h a (M.held a k)
  nothing_owed : h.owed = 0
  no_acquisitions : ∀ j, h.register.acquisitions j = []
  no_losses : ∀ j, h.register.losses j = []

/-- **Establishment.** The ledger's opening state stands for the specification's opening household, with
no fresh dues and nothing carried unpaid, in the opening tax year, whoever the two owners are and
however the readings read the records; and the ledger covers the household. -/
theorem opening_corr [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (year : TaxYear) (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry)
    {person : Fin 2 → P} {R : Readings J P (Fin N) Item} (hin : OpeningIn M year s h person R) :
    Tie.Corr M person year R s h [] s.g.owing ∧ Covered h := by
  refine ⟨⟨⟨hin.accounts, hin.cash, hin.units, ?_, ?_⟩, hin.figures, hin.payouts, rfl⟩,
    ⟨hin.no_acquisitions, hin.no_losses⟩⟩
  · rw [hin.no_bill, hin.nothing_owed]
    rfl
  · rw [hin.no_overdue, hin.nothing_owed]
    rfl

/-- **An opening with nothing of its year before it**: if every figure and payout tally of the year is
zero, and none of the household's payments and nothing withheld from it is dated in the opening year,
the figures stand for its records, whoever the owners are and however the readings read them. -/
theorem nothing_to_date [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (year : TaxYear)
    (pay : books.ledger.Pay) (annual : books.ledger.Annual) (tallies : books.ledger.Tallies) (h : Household J P (Fin N) Sec W Status Item Carry)
    (person : Fin 2 → P) (R : Readings J P (Fin N) Item)
    (no_pay : pay.total = Array.repeat 2#usize (Array.repeat 2#usize 0#u64))
    (no_leave : annual.leave = Array.repeat 2#usize (Array.repeat 2#usize 0#u64))
    (no_benefits : annual.benefits = Array.repeat 2#usize (Array.repeat 4#usize 0#u64))
    (no_withheld : annual.withheld = Array.repeat 2#usize (Array.repeat 2#usize 0#u64))
    (no_payouts : tallies.payouts = Array.repeat 2#usize (Array.repeat 2#usize 0#u64))
    (no_payment : ∀ x ∈ h.paid, x.date.taxYear ≠ year)
    (no_withholding : ∀ w ∈ h.withheld, w.date.taxYear ≠ year) :
    FigureCorr person year R pay annual h ∧ PayoutCorr person year R tallies h := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro i k
    rw [no_pay, zero_two, paidFigure_other_years _ _ _ _ no_payment]
  · intro i k
    rw [no_leave, zero_two, paidFigure_other_years _ _ _ _ no_payment]
  · intro i k
    rw [no_benefits, zero_four, paidFigure_other_years _ _ _ _ no_payment,
      drawnFigure_other_years _ _ _ _ no_payment]
  · intro i k
    rw [no_withheld, zero_two, withheldFigure_other_years _ _ _ _ no_withholding]
  · intro i k
    rw [no_payouts, zero_two, receivedFigure_other_years _ _ _ _ no_payment]

/-! ## 3. The lots at the opening -/

/-- **The sheltered blocks leave the taxable lots as they were.** Acquiring the sheltered blocks `xs`,
none in the account `t` and none in an account a country pools, leaves `t`'s blocks, the holdings'
owners, the wrappers, the pooling and every record under a key that is not another account's lot as they
were. -/
theorem shelter_run [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (t : Fin N) :
    ∀ (xs : List (Lots.ShelterLot J Sec N)) (b b' : Books J P (Fin N) Sec W) (ch : J → P → Change),
      b.run (Lots.shelterOps xs) = some (b', ch) → (∀ x ∈ xs, x.account ≠ t) →
      (∀ c, ∀ x ∈ xs, b'.pools c (b'.holdings.wrapper x.account) = false) →
      b'.holdings.lots t = b.holdings.lots t ∧ b'.holdings.holding = b.holdings.holding ∧
        b'.holdings.wrapper = b.holdings.wrapper ∧ b'.pools = b.pools ∧
        ∀ (c : J) (m : P) (k : Key (Fin N) Sec), (∀ a n, k = .lot a n → a = t) →
          (b'.records c m).get k = (b.records c m).get k
  | [], b, b', ch, ran, _, _ => by
    simp only [Lots.shelterOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | x :: rest, b, b', ch, ran, other, unpooled => by
    simp only [Lots.shelterOps, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨b1, c1, stepped, b2, c2, ran', e, -⟩ := ran
    rw [e] at ran'
    obtain ⟨_, paidFor, drawn, hh, hp, hr⟩ := TieShelter.acquire_facts stepped
    have lots_same : paidFor.lots = b.holdings.lots := Holdings.lots_withdraw _ _ _ _ drawn
    obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
    have hw1 : b1.holdings.wrapper = b.holdings.wrapper := by rw [hh, hpf]; rfl
    have hh1 : b1.holdings.holding = b.holdings.holding := by rw [hh, hpf]; rfl
    have hl1 : b1.holdings.lots t = b.holdings.lots t := by
      rw [hh]
      simp [Holdings.addBlock, Function.update_of_ne (other x List.mem_cons_self).symm, lots_same]
    obtain ⟨l2, h2, w2, p2, r2⟩ := shelter_run t rest b1 b' c2 ran'
      (fun y hy => other y (List.mem_cons_of_mem _ hy)) (fun c y hy => unpooled c y (List.mem_cons_of_mem _ hy))
    refine ⟨l2.trans hl1, h2.trans hh1, w2.trans hw1, p2.trans hp, fun c m k hk => ?_⟩
    rw [r2 c m k hk, hr]
    refine TieShelter.get_enter _ _ _ _ _ _ _ ?_
    rintro rfl
    have u := unpooled c x List.mem_cons_self
    rw [p2.trans hp, w2.trans hw1] at u
    simp only [Books.keyOf, Key.of, u] at hk
    exact other x List.mem_cons_self (hk _ _ rfl)

/-- **The opening of the lots on the two sides**: the real lots of the ledger's opening state `s` (the
real sleeves, `inheritingSpec Rl pool`) are what the shell's opening returns, and the household's books
are its opening books with the opening lots acquired into them and then the sheltered accounts' opening
blocks `xs`. `lots0` is the real lots before any lot is received, `units` the units of the three
holdings the shell opens each sleeve with, `os` the opening lots in the order the shell receives them,
and `title i` the household's owners of the `i`th holding. The sheltered blocks are the household's own:
the ledger holds of them only the units each sheltered account holds of each sleeve (`OpeningIn.units`).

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
  retitled to the purchase holding's, then each sheltered block acquired for nothing).

The scope of the opening household:
* `us_lot`, `ca_pool`: its taxable account keys the US by lot and pools Canada.
* `sheltered`, `unpooled`: each sheltered block is in an account other than the taxable one, which no
  country pools. -/
structure LotsOpeningIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (lots0 : Lots.Inheriting) (units : Array (Array U64 2#usize) 3#usize)
    (os : List Lots.OpenLot) (title : ℕ → Ownership P) (xs : List (Lots.ShelterLot J Sec N))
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
    h.books.pools).run (Lots.openingOps Rl h.books.holdings.holding title os xs) = some (h.books, k)
  us_lot : h.books.pools Rl.us (h.books.holdings.wrapper Rl.taxable) = false
  ca_pool : h.books.pools Rl.canada (h.books.holdings.wrapper Rl.taxable) = true
  sheltered : ∀ x ∈ xs, x.account ≠ Rl.taxable
  unpooled : ∀ c, ∀ x ∈ xs, h.books.pools c (h.books.holdings.wrapper x.account) = false

/-- **Establishment of the whole correspondence.** The ledger's opening state stands for the
specification's opening household, cash and taxable lots (`CorrAll`), with no fresh dues and nothing
carried unpaid, in the opening tax year, whoever the two owners are and however the readings read the
records; and the ledger covers the household. -/
theorem opening_corrAll [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (year : TaxYear) (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (xs : List (Lots.ShelterLot J Sec N))
    {person : Fin 2 → P} {R : Readings J P (Fin N) Item}
    (hin : OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) year s h person R)
    (lin : LotsOpeningIn Rl pool lots0 units os title xs s h) :
    CorrAll (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) person year R s h [] s.g.owing ∧
      Covered h := by
  obtain ⟨corr, cov⟩ := opening_corr year s h hin
  obtain ⟨-, b', k, hrun, rep⟩ := Lots.opening_reads Rl pool lots0 units lin.shell lin.purchase
    (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash h.books.pools)
    lin.us_lot lin.ca_pool rfl title lin.titled os lin.holdings lin.days lin.pools s.lots lin.received
  obtain ⟨k', hk'⟩ := lin.opened
  have hrun' : (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash
      h.books.pools).run (Lots.taxableOps Rl h.books.holdings.holding title os) = some (b', k) := hrun
  rw [Lots.openingOps, Books.run_append, hrun', Option.bind_some, Option.map_eq_some_iff] at hk'
  obtain ⟨⟨b'', ch⟩, ran, e⟩ := hk'
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  obtain ⟨hl, hh, hw, hp, hr⟩ := shelter_run Rl.taxable xs b' h.books ch ran lin.sheltered lin.unpooled
  refine ⟨⟨corr, ?_⟩, cov⟩
  exact (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool).rep_frame _ _ _ rep hl (by rw [hh]) hw hp hr

end Merrillfront.Simulator.Ledger.TieOpen

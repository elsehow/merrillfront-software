module

public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Simulator.Ledger.LedgerOpen
public import Merrillfront.Simulator.Ledger.TieShelter

/-!
# The opening: the ledger's opening state stands for the specification's opening household

Each month of a run carries the correspondence `Corr` (with the dues the household carries unpaid) and a
clear register (`TieBasket.Clear`) from one month to the next. Here the correspondence and the cover
`Covered`, a register with nothing waiting and so clear (`Covered.clear`), are established at the
opening.

The ledger opens by `ledger::open`, whose state is read off in `LedgerOpen` (`Lots.open_returns`): nothing
billed, nothing overdue, the accounts and the year's figures as the opening states them, and the stated lots
received. So the opening is what the request states (`books.ledger.Opening`) and that the state is what the
ledger opened (`Opened`). `OpeningIn` says the request states the household: its accounts' cash to the cent,
its sheltered accounts' units, its records of the year before the opening; and that the household owes
nothing and its register has nothing waiting. `opening_corr` gives `Corr` and `Covered` from it; an opening
with nothing of its year before it meets the figures' part (`nothing_to_date`).

The taxable lots (`LotsCorr`, the other half of `CorrAll`) are established for the real sleeves from the
lots the request states (`LotsOpeningIn`, read by `Lots.opening_reads`), and kept by the sheltered
accounts' opening blocks, which the household's books acquire after them (`shelter_run`):
`opening_corrAll` gives `CorrAll` and `Covered`, the correspondence going into the first month of a run, which
`TieAny.opening_tied` takes from here.

Not read at the opening, as `CorrAll` does not read them: the loss carryforwards the request states in the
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

/-- **The request `o` states the household `h`**, its cash and its year's figures, in the tax year `year` of
the opening, `person i` being the ledger's owner `i` and `R` the readings of the household's records.

* `cash`: its accounts are the household's, in order, each with the household's cash to the cent.
* `units`: each sheltered account holds, of each of the two sleeves, as many units as the household's
  blocks of the sleeve's security hold shares.
* `figures`, `payouts`: the year's pay, leave, benefit and withholding figures and its payout tallies in
  the months before the opening are the household's records of the year as `R` reads them (`FigureCorr`,
  `PayoutCorr`).

The scope of the opening household:
* `nothing_owed`: it carries no unpaid tax.
* `no_acquisitions`, `no_losses`: its register has no acquisition and no loss waiting to be matched. -/
structure OpeningIn [DecidableEq P] [DecidableEq Sec] (M : Spec J P Sec W N L) (year : TaxYear)
    (o : books.ledger.Opening) (h : Household J P (Fin N) Sec W Status Item Carry) (person : Fin 2 → P)
    (R : Readings J P (Fin N) Item) : Prop where
  cash : o.accounts.val.map (·.cash.val) = List.ofFn h.books.holdings.cash
  units : ∀ a : Fin N, a ≠ M.taxable → ∀ k : Fin 2,
    ledgerUnits ⟨o.accounts, 0#i64, 0#u64⟩ a.val k.val = blockShares h a (M.held a k)
  figures : FigureCorr person year R o.pay o.annual h
  payouts : PayoutCorr person year R o.tallies h
  nothing_owed : h.owed = 0
  no_acquisitions : ∀ j, h.register.acquisitions j = []
  no_losses : ∀ j, h.register.losses j = []

/-- **Establishment.** A ledger's state whose cash and year's figures are the request's, nothing billed or
overdue, stands for the household the request states, with no fresh dues and nothing carried unpaid, in the
opening tax year, whoever the two owners are and however the readings read the records; and the ledger
covers the household. -/
theorem opening_corr [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (year : TaxYear) (s : MState M S) (h : Household J P (Fin N) Sec W Status Item Carry)
    {person : Fin 2 → P} {R : Readings J P (Fin N) Item} {o : books.ledger.Opening}
    (hin : OpeningIn M year o h person R) (cash : s.g.cash = ⟨o.accounts, 0#i64, 0#u64⟩)
    (pay : s.g.pay = o.pay) (annual : s.g.annual = o.annual) (tallies : s.g.tallies = o.tallies) :
    Tie.Corr M person year R s h [] s.g.owing ∧ Covered h := by
  have len : o.accounts.val.length = N := by simpa using congrArg List.length hin.cash
  refine ⟨⟨⟨by rw [cash]; exact len, fun a => ?_, by rw [cash]; exact hin.units, ?_, ?_⟩,
    by rw [pay, annual]; exact hin.figures, by rw [tallies]; exact hin.payouts, rfl⟩,
    ⟨hin.no_acquisitions, hin.no_losses⟩⟩
  · have e := congrArg (·[a.val]?) hin.cash
    simp only [List.getElem?_map, List.getElem?_ofFn, a.isLt, ↓reduceDIte] at e
    rw [cash, cashOf, e]
    rfl
  · rw [cash, hin.nothing_owed]
    rfl
  · rw [cash, hin.nothing_owed]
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

/-- **The state `s` is the one the ledger opened** for the request `o`: `ledger::open` returned its figures
and the lots its sleeves hold. The lots' other fields (the day, the steps, the rate, the days last bought)
are the month's to set, before any is read. -/
def Opened [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {Rl : Lots.Reading J P Sec N} {pool : Fin 2 → ℕ}
    (o : books.ledger.Opening) (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S) : Prop :=
  ∃ held : Lots.Inheriting, books.ledger.open Lots.ofBooks Scheduled.poolBook Lots.intake o =
    Result.ok (core.result.Result.Ok (CloseOk.stateOf s.g, held)) ∧ s.lots.sleeves = held.sleeves

/-- **The request `o` states the household's lots**: the opening lots `os` of its taxable account, `title i`
the household's owners of a sleeve's `i`th holding, and the sheltered accounts' opening blocks `xs`, which
the ledger holds only as units (`OpeningIn.units`).

* `stated`: each lot of the request is the household's opening lot (`Lots.StatedLot`), in order.
* `purchase`: the household buys, for sleeve `k`, the pool `pool k`.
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
    (pool : Fin 2 → ℕ) (o : books.ledger.Opening) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (xs : List (Lots.ShelterLot J Sec N)) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  stated : List.Forall₂ (Lots.StatedLot o.pools.val) o.lots.val os
  purchase : ∀ k : Fin 2, (o.purchase.val[k.val]'(by simp; omega)).val = pool k
  titled : ∀ i, i < 3 → (title i).owners = (Lots.titleOf ((Lots.openUnits o).val[i]!)).map fun e => (Rl.who e.1, e.2)
  opened : ∃ k, (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash
    h.books.pools).run (Lots.openingOps Rl h.books.holdings.holding title os xs) = some (h.books, k)
  us_lot : h.books.pools Rl.us (h.books.holdings.wrapper Rl.taxable) = false
  ca_pool : h.books.pools Rl.canada (h.books.holdings.wrapper Rl.taxable) = true
  sheltered : ∀ x ∈ xs, x.account ≠ Rl.taxable
  unpooled : ∀ c, ∀ x ∈ xs, h.books.pools c (h.books.holdings.wrapper x.account) = false

/-- **Establishment of the whole correspondence.** The state the ledger opens for a request stands for the
household the request states, cash and taxable lots (`CorrAll`), with no fresh dues and nothing carried
unpaid, in the opening tax year, whoever the two owners are and however the readings read the records; and
the ledger covers the household. It owes what `ledger::opening_owing` makes of the request's tax position. -/
theorem opening_corrAll [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (year : TaxYear) (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (o : books.ledger.Opening) (os : List Lots.OpenLot)
    (title : ℕ → Ownership P) (xs : List (Lots.ShelterLot J Sec N))
    {person : Fin 2 → P} {R : Readings J P (Fin N) Item} (opened : Opened o s)
    (hin : OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) year o h person R)
    (lin : LotsOpeningIn Rl pool o os title xs h) :
    (CorrAll (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) person year R s h [] s.g.owing ∧
      Covered h) ∧ books.ledger.opening_owing o.month o.position = .ok (.Ok s.g.owing) := by
  obtain ⟨held, ran, same⟩ := opened
  obtain ⟨cash, pay, annual, tallies, owing, lots0, ys, shell, buys, pools, read, received⟩ :=
    Lots.open_returns ran lin.stated
  obtain ⟨corr, cov⟩ := opening_corr year s h hin cash pay annual tallies
  have each : ∀ y ∈ ys, y.holding.val < 3 ∧ y.day.val = y.acquired.days ∧ y.pool.val < o.pools.val.length :=
    fun y mem => by
      obtain ⟨len, all⟩ := List.forall₂_iff_get.mp read
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨day, cost, e, hd, hh, hp⟩ := all i (by omega) hi
      rw [List.get_eq_getElem] at e
      rw [e]
      exact ⟨hh, hd, hp⟩
  obtain ⟨-, b', k, hrun, rep⟩ := Lots.opening_reads Rl pool lots0 (Lots.openUnits o) shell
    (fun k => by rw [buys k]; exact lin.purchase k)
    (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash h.books.pools)
    lin.us_lot lin.ca_pool rfl title lin.titled ys (fun y m => (each y m).1) (fun y m => (each y m).2.1)
    (fun y m => by rw [pools]; exact (each y m).2.2) held received
  obtain ⟨k', hk'⟩ := lin.opened
  have hrun' : (Books.opening h.books.holdings.wrapper h.books.holdings.holding h.books.holdings.cash
      h.books.pools).run (Lots.taxableOps Rl h.books.holdings.holding title os) = some (b', k) := by
    rw [Lots.taxableOps, ← Lots.openOps_received Rl _ title read]
    exact hrun
  rw [Lots.openingOps, Books.run_append, hrun', Option.bind_some, Option.map_eq_some_iff] at hk'
  obtain ⟨⟨b'', ch⟩, ran, e⟩ := hk'
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  obtain ⟨hl, hh, hw, hp, hr⟩ := shelter_run Rl.taxable xs b' h.books ch ran lin.sheltered lin.unpooled
  refine ⟨⟨⟨corr, ?_⟩, cov⟩, owing⟩
  have rep' : (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool).Rep s.lots b' := Lots.rep_sleeves same rep
  exact (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool).rep_frame _ _ _ rep' hl (by rw [hh]) hw hp hr

end Merrillfront.Simulator.Ledger.TieOpen

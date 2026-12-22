module

public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Simulator.Ledger.LotsOpen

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

The taxable lots (`LotsCorr`, the other half of `CorrAll`) are established for the real sleeves from the
shell's opening of the lots (`LotsOpeningIn`, read by `Lots.opening_reads`): `opening_corrAll` gives
`CorrAll` and `Covered`, the correspondence going into the first month of `quiet_month`,
`quiet_month_lots` and `death_month`. `two_months` composes them: from the opening, a quiet month and then
a month with a death, with no correspondence assumed.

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
    rw [hin.no_benefits, zero_four, paidFigure_other_years _ _ _ _ hin.no_payment,
      drawnFigure_other_years _ _ _ _ hin.no_payment]
  · rw [hin.no_withheld, withheldFigure_other_years _ _ _ hin.no_withholding]
    rfl
  · intro i k
    rw [hin.no_payouts, zero_two, receivedFigure_other_years _ _ _ _ hin.no_payment]

/-- **The first month from the opening.** From the opening (`OpeningIn`), an empty order and a first
month whose inputs correspond (`MonthIn`), the conclusions of `quiet_month` hold: the book's `trade`,
the driver's settlement and close return, the state after stands for the household `step` gives, which
is covered, the payment's essentials and flexible spending are what `step` reports, and `step` charges
no fee. -/
theorem first_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv target closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    (opening : OpeningIn M year s h) (idle : C.order s m lv target sp = none)
    (hin : MonthIn I BI AI C { s with shell := C.afterOrder s } m lv closing sp mk person year R plans
      month law before h a o u0 c0 u1 c1 f0 f1 fx pa) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Spent),
      (modelBook I BI AI C).trade s m lv target sp =
        Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) ∧
      monthly.scheduled.settlement.settle (modelBook I BI AI C) { s with shell := C.afterOrder s } m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      monthly.scheduled.settlement.close (modelBook I BI AI C) s' m closing false
        (C.receipt s' (C.report s2 paid)) = Result.ok (C.receipt s' (C.report s2 paid), s') ∧
      Tie.Corr M person year R s' (Merrillfront.step plans identical assess month law before h a o).1
        (Merrillfront.step plans identical assess month law before h a o).1.owed ∧
      Covered (Merrillfront.step plans identical assess month law before h a o).1 ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      (Merrillfront.step plans identical assess month law before h a o).2.fee = 0 ∧
      paid.extra.val = 0 :=
  quiet_month I BI AI C s m lv target closing sp mk person year R plans identical assess month law before
    h a o u0 c0 u1 c1 f0 f1 fx pa (opening_corr year s h opening person R).1
    (opening_corr year s h opening person R).2 idle hin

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

/-! ## 4. Two months from the opening -/

/-- **From the opening, a quiet month and then a month with a death.** From the opening, cash
(`OpeningIn`) and taxable lots (`LotsOpeningIn`); a first month with an empty order whose inputs
correspond (`MonthIn`); and a second month with an empty order at the state the first month's settlement
returns, whose inputs correspond (`DeathIn`), the household being the one the first `step` gives: the
book's `trade`, the driver's settlement and close return in each month, and the state after the second
stands for the household the specification's two `step`s give, cash and taxable lots, whose bill is what
it carries unpaid; that household is covered.

Facts about the law of the second month (`nodeem`, `nostep`, `counts`), as `death_month` takes them. -/
theorem two_months [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S Level Spending Market Paid Receipt E A)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S) (person : Fin 2 → P)
    (year : TaxYear) (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (m1 : Usize) (lv1 target1 closing1 : Level) (sp1 : Spending) (mk1 : Market) (month1 : Month)
    (law1 : Laws J P W Status Rates month1.taxYear) (before1 : Laws J P W Status Rates month1.taxYear.before)
    (a1 : Action J (Fin N) Sec Election) (o1 : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa1 : PayCashArgs)
    (m2 : Usize) (lv2 target2 closing2 : Level) (sp2 : Spending) (mk2 : Market) (month2 : Month)
    (law2 : Laws J P W Status Rates month2.taxYear) (before2 : Laws J P W Status Rates month2.taxYear.before)
    (a2 : Action J (Fin N) Sec Election) (o2 : Outside J P (Fin N) Sec W Status Rates Item)
    (v0 d0 v1 d1 : U64) (g0 g1 : books.ledger.Facts) (gx : U64) (pa2 : PayCashArgs)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2)
    (opening : OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) year s h)
    (lin : LotsOpeningIn Rl pool lots0 units os title s h)
    (idle1 : C.order s m1 lv1 target1 sp1 = none)
    (first : MonthIn I Lots.inheritingBI AI C { s with shell := C.afterOrder s } m1 lv1 closing1 sp1 mk1
      person year R plans month1 law1 before1 h a1 o1 u0 c0 u1 c1 f0 f1 fx pa1)
    (second : ∀ (r : core.result.Result Receipt E) (s1 : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S),
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) { s with shell := C.afterOrder s }
        m1 lv1 sp1 mk1 = Result.ok (r, s1) →
      C.order s1 m2 lv2 target2 sp2 = none ∧
      DeathIn I Rl pool AI C { s1 with shell := C.afterOrder s1 } m2 lv2 closing2 sp2 mk2 person year R plans
        month2 law2 before2 (Merrillfront.step plans identical assess month1 law1 before1 h a1 o1).1 a2 o2
        v0 d0 v1 d1 g0 g1 gx pa2 da ev e dead)
    (nodeem : ∀ st sp, (law2 Rl.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law2 Rl.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law2 Rl.canada).counts holding owners (Rl.person dead) surv = owners) :
    ∃ (s1 s4 s' : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S) (r1 r2 : Receipt),
      (modelBook I Lots.inheritingBI AI C).trade s m1 lv1 target1 sp1 =
        Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) ∧
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) { s with shell := C.afterOrder s }
        m1 lv1 sp1 mk1 = Result.ok (core.result.Result.Ok r1, s1) ∧
      monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s1 m1 closing1 false r1 =
        Result.ok (r1, s1) ∧
      (modelBook I Lots.inheritingBI AI C).trade s1 m2 lv2 target2 sp2 =
        Result.ok (core.result.Result.Ok (), { s1 with shell := C.afterOrder s1 }) ∧
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) { s1 with shell := C.afterOrder s1 }
        m2 lv2 sp2 mk2 = Result.ok (core.result.Result.Ok r2, s4) ∧
      monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 m2 closing2 false r2 =
        Result.ok (r2, s') ∧
      CorrAll (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) person year R s'
        (Merrillfront.step plans identical assess month2 law2 before2
          (Merrillfront.step plans identical assess month1 law1 before1 h a1 o1).1 a2 o2).1
        (Merrillfront.step plans identical assess month2 law2 before2
          (Merrillfront.step plans identical assess month1 law1 before1 h a1 o1).1 a2 o2).1.owed ∧
      Covered (Merrillfront.step plans identical assess month2 law2 before2
        (Merrillfront.step plans identical assess month1 law1 before1 h a1 o1).1 a2 o2).1 := by
  obtain ⟨corr0, cov0⟩ := opening_corrAll Rl pool year s h lots0 units os title opening lin person R
  obtain ⟨s2, s1, paid, hrev1, hset1, hclose1, corr1, cov1, -⟩ := quiet_month I Lots.inheritingBI AI C s m1
    lv1 target1 closing1 sp1 mk1 person year R plans identical assess month1 law1 before1 h a1 o1
    u0 c0 u1 c1 f0 f1 fx pa1 corr0.1 cov0 idle1 first
  have lots1 := quiet_month_lots I Lots.inheritingBI AI C s m1 lv1 closing1 sp1 mk1 person year R plans
    identical assess month1 law1 before1 h a1 o1 u0 c0 u1 c1 f0 f1 fx pa1 corr0.1 corr0.2 cov0 first _ s1 hset1
  obtain ⟨idle2, second2⟩ := second _ s1 hset1
  obtain ⟨s2', s4, s', paid', hrev2, hset2, hclose2, corr2, cov2, -⟩ := death_month I Rl pool AI C s1 m2
    lv2 target2 closing2 sp2 mk2 person year R plans identical assess month2 law2 before2 _ a2 o2
    v0 d0 v1 d1 g0 g1 gx pa2 da ev e dead ⟨corr1, lots1⟩ cov1 idle2 second2 nodeem nostep counts
  exact ⟨s1, s4, s', _, _, hrev1, hset1, hclose1, hrev2, hset2, hclose2, corr2, cov2⟩

end Merrillfront.Simulator.Ledger.TieOpen

module

public import Merrillfront.Simulator.Ledger.TieTradeMonth
public import Merrillfront.Simulator.Ledger.TieOpen

/-!
# Any month without dues, assessment or close, and runs of them, of the ledger against the specification's `step`

The months tied so far are each one theorem: a quiet month (`TieMonth.quiet_month`, with the taxable
lots `TieDeathMonth.quiet_month_lots`), a month with a death (`TieDeathMonth.death_month`), a month whose
order only withdraws (`TieTradeMonth.drawing_month`) and one whose order trades
(`TieTradeMonth.trading_month`), all for the real lots (`Lots.inheritingSpec`). Each goes from a state that
stands for a household with a clear register to a state that stands for the household `step` gives, whose
register is clear. That is the invariant of a run (`Inv`): the ledger's state stands for the household,
cash and taxable lots, with the dues it carries unpaid (`CorrAll`), and nothing in its register can
replace anything (`TieBasket.Clear`).

* Section 1: what carries from one month to the next besides the invariant: which accounts are plans
  (`step_isPlan`), read by `IncomeIn.plans_pretax` and `TieDrawMonth.DrawIn`.
* Section 2: what one month is told (`Args`), what kind of month it is on the ledger's side (`Case`), what
  the specification's action must be told for it (`Case.For`), and **any month `Case.For` allows** (`month`).
* Section 3: **runs of months**: `Tied n s h` says that the next `n` months from `s` and `h` tie, for each
  month that `Case.For` allows (see below: today only months with no dues, assessment or close); `tied`
  proves it from the invariant by induction, and `opening_tied` from the opening.

**Which months this reaches today.** Every kind of month takes, through `Case.For`, that the month
assesses no year (`not_assessing`), that the law demands nothing fresh in it (`no_fresh_dues`: no
instalment, even of nothing, and no balance) and that the ledger does not close the year in it
(`C.closes s4 m = false`); and `Ran` closes every month as not the run's last. Under the encoded laws
(`Law.US.paying`, `Law.Canada.paying`: instalments in January, March, April, June, September and
December, balances in April, assessment on February 1, the close in December) that leaves May, July,
August, October and November, and not a run's last month. In any other month `Case.For` cannot hold, so
`month` and `Tied` say nothing of it: **a run of more than a few months is not yet tied.** The months with
dues, an assessment or a close, and the last month, are still to be proved.

What `month` takes of the ledger once for the run: the shell takes only an order carried out
(`judgedX`) and withdrawals made (`judged`), and the lots keep their contract for a listed order (`hj`,
which `Lots.inheritingListedJournal` gives for the real lots).

**What this does not reach yet.** Each kind of month is tied only when the month has no fresh dues, assesses
no year and closes none (the scope fields of `MonthIn`, `DeathIn`, `DrawingIn` and `TradeIn`). Under the
encoded laws the specification makes dues on each instalment day and each balance day, assesses the year
before in February, and the ledger closes its year in December, so `month` applies in May, July, August,
October and November only, and `Tied` says nothing of a run from its first other month on. The ledger and
the specification differ at the year's end (the ledger posts one bill at its December close; the
specification assesses in February and demands instalments and a balance on the law's days); the last
month of a life and a death in a month that trades, withdraws or closes a year are not tied either.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieAny

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieDeathMonth
  Merrillfront.Simulator.Ledger.TieTradeMonth

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {S Z : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. What carries from month to month -/

/-- **The month keeps which accounts are plans**: no month changes an account's wrapper
(`step_household`), so the household's plans among its accounts are the next month's as they are this
month's. -/
theorem step_isPlan [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) :
    (Merrillfront.step plans identical assess month law before h a o).1.isPlan plans = h.isPlan plans := by
  funext j
  simp only [Household.isPlan, (step_household (plans := plans) (identical := identical) (assess := assess)
    (month := month) (law := law) (before := before) (h := h) (a := a) (o := o)).2.2.2.1]

/-! ## 2. Any month -/

/-- **What one month is told on the two sides**: the ledger's month `m`, the levels, the spending and the
market the driver passes it; the specification's month, its laws and what comes from outside. -/
structure Args (J P Sec W Status : Type) (Rates : J → Type) (N : ℕ) (Item Level Spending Market : Type) where
  m : Usize
  lv : Level
  target : Level
  closing : Level
  sp : Spending
  market : Market
  month : Month
  law : Laws J P W Status Rates month.taxYear
  before : Laws J P W Status Rates month.taxYear.before
  o : Outside J P (Fin N) Sec W Status Rates Item

section Month

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
  (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
  (AI : books.ledger.Assessor A)
  (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
  (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item) (plans : Plans J W)
  (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)

/-- **The ledger's month ran from `s` to `s'`**: the book's `trade`, the driver's settlement and its close
returned in turn. -/
def Ran (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) : Prop :=
  ∃ (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (r : Receipt),
    (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3) ∧
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (core.result.Result.Ok r, s4) ∧
    monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 x.m x.closing false r =
      Result.ok (r, s')

/-- **The invariant of a run**: the ledger's state stands for the household, cash and taxable lots, with
the dues it carries unpaid, and the household's register is clear. -/
def Inv (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s h h.owed ∧
    TieBasket.Clear identical h.register

/-- **What kind of month it is, on the ledger's side**, at the state `s` the month starts at, for the
household `h`, with what the comparison fixes of it:
* `quiet`: the order is empty (`idle`) and nobody dies; the shell's pay, income facts, rate and payment
  arguments.
* `death`: the order is empty and someone dies: the same, the death's arguments and event, and facts about
  the month's law (`nodeem`, `nostep`, `counts`, as `death_month` takes them).
* `drawing`: the order only withdraws: the order, the accounts, owners and countries of its withdrawals,
  and the state `s3` the book's `trade` returned with `Ok`.
* `trading`: the order trades and withdraws: the same, what it carries out, its taxable index the books',
  and the order's day `date`, the charges `charges` and the sheltered accounts told as `ShelterGiven`
  says. -/
inductive Case (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) : Type where
  | quiet (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (idle : C.order s x.m x.lv x.target x.sp = none)
  | death (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2)
      (idle : C.order s x.m x.lv x.target x.sp = none)
      (nodeem : ∀ st sp, (x.law Rl.us).atDeath st sp ≠ .deemSale)
      (nostep : ∀ st sp, (x.law Rl.canada).atDeath st sp ≠ .stepUp)
      (counts : ∀ holding owners surv, (x.law Rl.canada).counts holding owners (Rl.person dead) surv = owners)
  | drawing (oa : OrderArgs) (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
      (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (horder : C.order s x.m x.lv x.target x.sp = some oa) (ho : oa.order = none)
      (traded : (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
        Result.ok (core.result.Result.Ok (), s3))
  | trading (oa : OrderArgs) (ord : books.ledger.Order) (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2)
      (countryOf : DrawArgs → J) (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (horder : C.order s x.m x.lv x.target x.sp = some oa) (ho : oa.order = some ord)
      (htax : oa.taxable.val = (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable.val)
      (traded : (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
        Result.ok (core.result.Result.Ok (), s3))
      (date : Date) (day : date.days = (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).day s.lots)
      (charges : Fin N → Sec → ℕ)
      (shelters : ShelterGiven (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) oa.quote h x.o.quote date charges)

/-- **What the specification's action must be told for the month, and that the two sides correspond**:
for each kind of month, the inputs its theorem takes (`MonthIn`, `DeathIn`, `DrawingIn`, `TradeIn`),
and for a month that trades, that the action has the order's charges and day. -/
def Case.For {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market} :
    Case I Rl pool AI C s h x → Action J (Fin N) Sec Election → Prop
  | .quiet u0 c0 u1 c1 f0 f1 fx pa _, a =>
    MonthIn I Lots.inheritingBI AI C { s with shell := C.afterOrder s } x.m x.lv x.closing x.sp x.market person year
      R plans x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa
  | .death u0 c0 u1 c1 f0 f1 fx pa da ev e dead _ _ _ _, a =>
    DeathIn I Rl pool AI C { s with shell := C.afterOrder s } x.m x.lv x.closing x.sp x.market person year R plans
      x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa da ev e dead
  | .drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _, a =>
    DrawingIn I Lots.inheritingBI AI C s3 x.m x.lv x.closing x.sp x.market person year R plans identical x.month
      x.law x.before h a x.o oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa
  | .trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _ _ date _ charges _, a =>
    a.charges = charges ∧ a.date = date ∧
      TradeIn I Lots.inheritingBI AI C s s3 x.m x.lv x.closing x.sp x.market person year R plans identical x.month
        x.law x.before h a x.o oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa

/-- **Any month of the ledger against the specification's `step`.** From a state that stands for a
household with a clear register (`Inv`), for any month and any kind of month (`Case`) in which `Case.For`
can hold (today: no dues, no assessment, no close; the module's note): there are sales
(none unless the order trades: those the order made) such that for any action of them told as the kind
of month asks (`Case.For`), the ledger's month runs (`Ran`) to a state that stands for the household
`step` gives, whose register is clear (`Inv` again). -/
theorem month
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (inv : Inv Rl pool person year R identical s h)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) (c : Case I Rl pool AI C s h x) :
    ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      c.For I Rl pool AI C person year R plans identical a →
      ∃ s', Ran I Rl pool AI C s x s' ∧
        Inv Rl pool person year R identical s'
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 := by
  obtain ⟨corr, clear⟩ := inv
  cases c with
  | quiet u0 c0 u1 c1 f0 f1 fx pa idle =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s', _, ht, hs, hc, corr', clear', -⟩ := quiet_month I Lots.inheritingBI AI C s x.m x.lv x.target
      x.closing x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx
      pa corr.1 clear idle hin
    have lots := quiet_month_lots I Lots.inheritingBI AI C s x.m x.lv x.closing x.sp x.market person year R plans
      identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa corr.1 corr.2 clear hin _ s' hs
    exact ⟨s', ⟨_, s', _, ht, hs, hc⟩, ⟨corr', lots⟩, clear'⟩
  | death u0 c0 u1 c1 f0 f1 fx pa da ev e dead idle nodeem nostep counts =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s4, s', _, ht, hs, hc, corr', clear', -⟩ := death_month I Rl pool AI C s x.m x.lv x.target x.closing
      x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa da ev e
      dead corr clear idle hin nodeem nostep counts
    exact ⟨s', ⟨_, s4, _, ht, hs, hc⟩, corr', clear'⟩
  | drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho traded =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s', _, hs, hc, corr', clear', -⟩ := drawing_month I Lots.inheritingBI AI C s s3 x.m x.lv x.target
      x.closing x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o oa planOf ownerOf
      countryOf u0 c0 u1 c1 f0 f1 fx pa judged corr clear horder ho traded hin
    exact ⟨s', ⟨s3, s', _, traded, hs, hc⟩, corr', clear'⟩
  | trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho htax traded date day charges
      shelters =>
    obtain ⟨sells, H⟩ := trading_month hj Lots.inheritingBI AI C s s3 x.m x.lv x.target x.closing x.sp x.market person
      year R plans identical assess x.month x.law x.before h x.o oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1
      fx pa judgedX judged corr clear horder ho htax traded date day charges shelters
    refine ⟨sells, fun a hs hin => ?_⟩
    obtain ⟨hch, hdate, hin⟩ := hin
    obtain ⟨_, s', _, hset, hc, corr', clear', -⟩ := H a hs hch hdate hin
    exact ⟨s', ⟨s3, s', _, traded, hset, hc⟩, corr', clear'⟩

/-! ## 3. Runs of months -/

/-- **The next `n` months from `s` and `h` tie**: the ledger's state stands for the household with a
clear register (`Inv`), and, unless no month is left, whatever the month is told (`Args`) and whatever
kind of month it is (`Case`), there are sales such that for any action of them told as the kind of month
asks (`Case.For`), the ledger's month runs (`Ran`) to a state from which the next `n - 1` months tie, for
the household `step` gives. A month in which `Case.For` cannot hold (today: one with dues, an assessment
or a close) satisfies this vacuously, so `Tied` is a whole run's tie only once every month can be told. -/
def Tied : ℕ → MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S →
    Household J P (Fin N) Sec W Status Item Carry → Prop
  | 0, s, h => Inv Rl pool person year R identical s h
  | n + 1, s, h => Inv Rl pool person year R identical s h ∧
    ∀ (x : Args J P Sec W Status Rates N Item Level Spending Market) (c : Case I Rl pool AI C s h x),
      ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
        c.For I Rl pool AI C person year R plans identical a →
        ∃ s', Ran I Rl pool AI C s x s' ∧
          Tied n s' (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1

/-- **Runs of months tie, by induction on the months.** From a state that stands for a household with a
clear register, every run of months ties (`Tied`): each month's conclusion is the next month's
invariant. `Tied` speaks only of months `Case.For` can hold in: today, months with no dues, no assessment
and no close, and not a run's last (the module's note), so this is not yet a whole run. -/
theorem tied
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool)) :
    ∀ (n : ℕ) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (h : Household J P (Fin N) Sec W Status Item Carry),
      Inv Rl pool person year R identical s h → Tied I Rl pool AI C person year R plans identical assess n s h
  | 0, _, _, inv => by unfold Tied; exact inv
  | n + 1, s, h, inv => by
    unfold Tied
    refine ⟨inv, fun x c => ?_⟩
    obtain ⟨sells, H⟩ := month I Rl pool AI C person year R plans identical assess judgedX judged hj s h inv x c
    refine ⟨sells, fun a hs hin => ?_⟩
    obtain ⟨s', ran, inv'⟩ := H a hs hin
    exact ⟨s', ran, tied judgedX judged hj n s' _ inv'⟩

end Month

/-- **Runs of months from the opening tie.** From the opening, cash (`OpeningIn`) and taxable lots
(`LotsOpeningIn`), every run of months ties (`Tied`), whoever the two owners are and however the
readings read the records; as `tied` says, only in months with no dues, assessment or close, and not a
run's last. -/
theorem opening_tied [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S Level Spending Market Paid Receipt E A)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (opening : TieOpen.OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) year s h)
    (lin : TieOpen.LotsOpeningIn Rl pool lots0 units os title s h) (n : ℕ) :
    Tied I Rl pool AI C person year R plans identical assess n s h := by
  obtain ⟨corr, cov⟩ := TieOpen.opening_corrAll Rl pool year s h lots0 units os title opening lin person R
  exact tied I Rl pool AI C person year R plans identical assess judgedX judged hj n s h ⟨corr, cov.clear identical⟩

end Merrillfront.Simulator.Ledger.TieAny

module

public import Merrillfront.Simulator.Ledger.TieTradeMonth
public import Merrillfront.Simulator.Ledger.TieOpen
public import Merrillfront.Simulator.Ledger.TieDues

/-!
# Any month without dues, assessment or close, and runs of them, of the ledger against the specification's `step`

The months tied so far are each one theorem: a quiet month (`TieMonth.quiet_month`, with the taxable
lots `TieDeathMonth.quiet_month_lots`), a month with a death (`TieDeathMonth.death_month`), a month whose
order only withdraws (`TieTradeMonth.drawing_month`) and one whose order trades
(`TieTradeMonth.trading_month`), all for the real lots (`Lots.inheritingSpec`). Each goes from a state that
stands for a household with a clear register to a state that stands for the household `step` gives, whose
register is clear. That is the invariant of a run at the start of a month (`Inv`): the ledger's state
stands for the household, cash and taxable lots, with the dues it carries unpaid (`CorrAll`), its tax owing
stands for the household's tax as the month reads it (`TieDues.DuesCorr`), and nothing in its register can
replace anything (`TieBasket.Clear`).

* Section 1: what carries from one month to the next besides the invariant: which accounts are plans
  (`step_isPlan`), read by `IncomeIn.plans_pretax` and `TieDrawMonth.DrawIn`.
* Section 2: what one month is told (`Args`), what kind of month it is on the ledger's side (`Case`), what
  the specification's action must be told for it (`Case.For`), and **any month `Case.For` allows** (`month`).
* Section 3: **runs of months**: `Tied n now s h` says that the next `n` months from the month `now`, `s`
  and `h` tie, for each month that `Case.For` allows (see below: today no assessment or close, and
  dues only in a quiet month); `tied` proves it from the invariant by induction, and `opening_tied` from the
  opening, its tax as `TieDues.OpeningIn` says.

**Which months this reaches today.** Every kind of month takes, through `Case.For`, that the month
assesses no year (`not_assessing`) and that the ledger does not close the year in it
(`C.closes s4 m = false`); and `Ran` closes every month as not the run's last. A quiet month (`MonthIn`)
may have fresh dues, instalments and balances, in any month but February and December
(`not_february`, `before_december`); a month with a death, a withdrawal or a trade still takes that it
has no tax day (`away`: May, July, August, October or November) and that the law demands nothing fresh
in it whatever was paid (`no_fresh_dues`). Under the encoded laws (`Law.US.paying`,
`Law.Canada.paying`: instalments in January, March, April, June, September and December, balances in
April, assessment on February 1, the close in December) a quiet month can be any but February and
December, and the other kinds May, July, August, October and November; none is a run's last. In any
other month `Case.For` cannot hold, so `month` and `Tied` say nothing of it: **a run of more than a few
months is not yet tied.** February, December, the other kinds of month with dues, and the last month,
are still to be proved.

What `month` takes of the ledger once for the run: the shell takes only an order carried out
(`judgedX`) and withdrawals made (`judged`), and the lots keep their contract for a listed order (`hj`,
which `Lots.inheritingListedJournal` gives for the real lots).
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

/-- **The invariant of a run, at the start of the month `now`**: the ledger's state stands for the
household, cash and taxable lots, with no fresh dues; its tax owing stands for the
household's tax (`TieDues.DuesCorr`, `R.country k` being the ledger's country `k`); and the household's
register is clear. -/
def Inv (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s h [] s.g.owing ∧
    TieDues.DuesCorr R.country now h s.g.owing ∧ TieBasket.Clear identical h.register

/-- **Nothing the month withholds is toward the year before**: what the specification's month withholds
toward each country's tax is toward this year's, as the ledger's close of the year before takes it. -/
def InYear (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election) : Prop :=
  ∀ k : Fin 2, Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).2.withheld
    (R.country k) x.month.taxYear.before = 0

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
household with a clear register at the start of the month (`Inv`), for any month and any kind of month (`Case`) in which `Case.For`
can hold (today: no assessment, no close, dues only in a quiet month; the module's note): there are sales
(none unless the order trades: those the order made) such that for any action of them told as the kind
of month asks (`Case.For`), whose month withholds nothing toward the year before (`InYear`), the ledger's
month runs (`Ran`) to a state that stands for the household
`step` gives, whose register is clear, at the start of the next month (`Inv` again). -/
theorem month
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (inv : Inv Rl pool person year R identical x.month s h) (c : Case I Rl pool AI C s h x) :
    ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      c.For I Rl pool AI C person year R plans identical a → InYear R plans identical assess x h a →
      ∃ s', Ran I Rl pool AI C s x s' ∧
        Inv Rl pool person year R identical (x.month + 1) s'
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 := by
  obtain ⟨corr, dc, clear⟩ := inv
  have next := fun a away hassess fresh kept =>
    TieDues.step_next plans identical assess x.month x.law x.before h a x.o dc away hassess fresh kept
  cases c with
  | quiet u0 c0 u1 c1 f0 f1 fx pa idle =>
    refine ⟨[], fun a _ hin _ => ?_⟩
    obtain ⟨_, s', _, _, ht, hs, hc, corr', dc', clear', -⟩ := quiet_month I Lots.inheritingBI AI C s x.m x.lv
      x.target x.closing x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o u0 c0 u1 c1
      f0 f1 fx pa corr.1 dc clear idle hin
    have lots := quiet_month_lots I Lots.inheritingBI AI C s x.m x.lv x.closing x.sp x.market person year R plans
      identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa corr.1 dc corr.2
      clear hin _ s' hs
    have e := corr'.2.2.2
    exact ⟨s', ⟨_, s', _, ht, hs, hc⟩, by rw [e]; exact ⟨corr', lots⟩, by rw [e]; exact dc', clear'⟩
  | death u0 c0 u1 c1 f0 f1 fx pa da ev e dead idle nodeem nostep counts =>
    refine ⟨[], fun a _ hin kept => ?_⟩
    obtain ⟨_, s4, s', _, ht, hs, hc, corr', clear', -⟩ := death_month I Rl pool AI C s x.m x.lv x.target x.closing
      x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa da ev e
      dead corr (dc.still hin.away) clear idle hin nodeem nostep counts
    have e := corr'.1.2.2.2
    exact ⟨s', ⟨_, s4, _, ht, hs, hc⟩, by rw [e]; exact corr', by
      rw [e]; exact next a hin.away hin.not_assessing hin.no_fresh_dues kept, clear'⟩
  | drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho traded =>
    refine ⟨[], fun a _ hin kept => ?_⟩
    obtain ⟨_, s', _, hs, hc, corr', clear', -⟩ := drawing_month I Lots.inheritingBI AI C s s3 x.m x.lv x.target
      x.closing x.sp x.market person year R plans identical assess x.month x.law x.before h a x.o oa planOf ownerOf
      countryOf u0 c0 u1 c1 f0 f1 fx pa judged corr (dc.still hin.away) clear horder ho traded hin
    have e := corr'.1.2.2.2
    exact ⟨s', ⟨s3, s', _, traded, hs, hc⟩, by rw [e]; exact corr', by
      rw [e]; exact next a hin.away hin.not_assessing hin.no_fresh_dues kept, clear'⟩
  | trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho htax traded date day charges
      shelters =>
    obtain ⟨sells, H⟩ := trading_month hj Lots.inheritingBI AI C s s3 x.m x.lv x.target x.closing x.sp x.market person
      year R plans identical assess x.month x.law x.before h x.o oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1
      fx pa judgedX judged corr dc.still clear horder ho htax traded date day charges shelters
    refine ⟨sells, fun a hs hin kept => ?_⟩
    obtain ⟨hch, hdate, hin⟩ := hin
    obtain ⟨_, s', _, hset, hc, corr', clear', -⟩ := H a hs hch hdate hin
    have e := corr'.1.2.2.2
    exact ⟨s', ⟨s3, s', _, traded, hset, hc⟩, by rw [e]; exact corr', by
      rw [e]; exact next a hin.away hin.not_assessing hin.no_fresh_dues kept, clear'⟩

/-! ## 3. Runs of months -/

/-- **The next `n` months from the month `now`, `s` and `h` tie**: the ledger's state stands for the
household with a clear register at the start of `now` (`Inv`), and, unless no month is left, whatever the
month `now` is told (`Args`) and whatever kind of month it is (`Case`), there are sales such that for any action of them told as the kind of month
asks (`Case.For`) and withholding nothing toward the year before (`InYear`), the ledger's month runs (`Ran`) to a state from which the next `n - 1` months from `now + 1` tie, for
the household `step` gives. A month in which `Case.For` cannot hold (today: one with an assessment or a
close, or with dues and an order or a death) satisfies this vacuously, so `Tied` is a whole run's tie only once every month can be told. -/
def Tied : ℕ → Month → MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S →
    Household J P (Fin N) Sec W Status Item Carry → Prop
  | 0, now, s, h => Inv Rl pool person year R identical now s h
  | n + 1, now, s, h => Inv Rl pool person year R identical now s h ∧
    ∀ (x : Args J P Sec W Status Rates N Item Level Spending Market) (c : Case I Rl pool AI C s h x),
      x.month = now →
      ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
        c.For I Rl pool AI C person year R plans identical a → InYear R plans identical assess x h a →
        ∃ s', Ran I Rl pool AI C s x s' ∧
          Tied n (now + 1) s' (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1

/-- **Runs of months tie, by induction on the months.** From a state that stands for a household with a
clear register, every run of months ties (`Tied`): each month's conclusion is the next month's
invariant. `Tied` speaks only of months `Case.For` can hold in: today, months with no assessment and no
close, dues only in a quiet month, and not a run's last (the module's note), so this is not yet a whole run. -/
theorem tied
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool)) :
    ∀ (n : ℕ) (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (h : Household J P (Fin N) Sec W Status Item Carry),
      Inv Rl pool person year R identical now s h →
        Tied I Rl pool AI C person year R plans identical assess n now s h
  | 0, _, _, _, inv => by unfold Tied; exact inv
  | n + 1, now, s, h, inv => by
    unfold Tied
    refine ⟨inv, fun x c hm => ?_⟩
    subst hm
    obtain ⟨sells, H⟩ := month I Rl pool AI C person year R plans identical assess judgedX judged hj s h x inv c
    refine ⟨sells, fun a hs hin kept => ?_⟩
    obtain ⟨s', ran, inv'⟩ := H a hs hin kept
    exact ⟨s', ran, tied judgedX judged hj n _ s' _ inv'⟩

end Month

/-- **Runs of months from the opening tie.** From the opening, cash (`OpeningIn`), taxable lots
(`LotsOpeningIn`) and tax (`TieDues.OpeningIn`, at the opening month `now`), every run of months from
`now` ties (`Tied`), whoever the two owners are and however the
readings read the records; as `tied` says, only in months with no assessment or close, dues only in a quiet
month, and not a run's last. -/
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
    (lin : TieOpen.LotsOpeningIn Rl pool lots0 units os title s h) (now : Month) (tax : TieDues.OpeningIn now h)
    (n : ℕ) :
    Tied I Rl pool AI C person year R plans identical assess n now s h := by
  obtain ⟨corr, cov⟩ := TieOpen.opening_corrAll Rl pool year s h lots0 units os title opening lin person R
  have dc := TieDues.opening R.country tax
  rw [← opening.no_owing] at dc
  exact tied I Rl pool AI C person year R plans identical assess judgedX judged hj n now s h
    ⟨corr, dc, cov.clear identical⟩

end Merrillfront.Simulator.Ledger.TieAny

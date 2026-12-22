module

public import Merrillfront.Simulator.Ledger.TieTradeMonth
public import Merrillfront.Simulator.Ledger.TieOpen
public import Merrillfront.Simulator.Ledger.TieDues

/-!
# Any month, and runs of months, of the ledger against the specification's `step`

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
* Section 2: **the month's close** (`close_month`): before December it leaves the book; in December it
  closes the year, and the state after stands for the household at the start of the next year.
* Section 3: what one month is told (`Args`), what kind of month it is on the ledger's side (`Case`), what
  the specification's action must be told for it (`Case.For`), and **any month `Case.For` allows** (`month`).
* Section 4: **runs of months**: `Tied n now s h` says that the next `n` months from the month `now`, `s`
  and `h` tie, for each month that `Case.For` allows (see below: today dues or an assessment only in a
  month with no death, and not a run's last); `tied` proves it from the invariant by induction, and
  `opening_tied` from the opening, its tax as `TieDues.OpeningIn` says.

**Which months this reaches today.** Every kind of month takes, through `Case.For`, that the law assesses
the year before in February only (`replacing`: each country's period is the encoded law's, so
`TieFallDue.assessing_february`), and that the month's pays and payouts are dated in its tax year; and
`Ran` closes every month as not the run's last. A quiet month, or one whose order withdraws or trades,
may have fresh dues, instalments and balances, in February the assessment of the year before, under the
forecast's assumption about its law (`indexed`: `IndexedLaw.TodaysLawIndexed`), and in December the
year's close (`CloseIn`: the ledger closes exactly in December, and the close returns); a month with a
death still takes that it has no tax day (`away`: May, July, August, October or November) and that the
law demands nothing fresh in it whatever was paid (`no_fresh_dues`). Under the encoded laws
(`Law.US.paying`, `Law.Canada.paying`: instalments in January, March, April, June, September and
December, balances in April, assessment on February 1, the close in December) a month with no death can
be any month, and one with a death May, July, August, October or November; none is a run's last. In any
other month `Case.For` cannot hold, so `month` and `Tied` say nothing of it. A death in a month with
dues or the close, and the last month, are still to be proved.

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


/-! ## 2. The month's close -/

section Close

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {L : Type} {M : Spec J P Sec W N L}

omit [DecidableEq J] [DecidableEq Sec] in
/-- Of records all dated no later than the tax year `Y`, a later year has no figure. -/
theorem none_later {X : Type} (paid : List X) (date : X → Date) (who : X → P) (Y Y' : TaxYear)
    (hY : Y.year < Y'.year) (d : ∀ p ∈ paid, (date p).taxYear.year ≤ Y.year) (person : P) (f : X → Bool) :
    paid.filter (fun x => decide (who x = person ∧ (date x).taxYear = Y') && f x) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
  have := d x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  rintro ⟨-, e⟩ -
  rw [e] at this
  omega

theorem figureAt_zeros {n : Usize} (i k : ℕ) (hi : i < 2) (hk : k < n.val) :
    figureAt (IndexedLaw.zeros 2#usize n) i k = 0 := by
  simp only [figureAt, IndexedLaw.zeros, Figures.rowsOf]
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl <;> simp [hk]

omit [DecidableEq J] in
/-- **What the year's close leaves stands for a household whose records are of the year closed or
before**: none of its figures of the next year, nor of its payouts. -/
theorem fresh_figures (person : Fin 2 → P) (Y : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (d : TieDues.Dated Y h) (tallies : books.ledger.Tallies)
    (hp : tallies.payouts = IndexedLaw.zeros 2#usize 2#usize) :
    FigureCorr person ⟨Y.year + 1⟩ R ⟨IndexedLaw.zeros 2#usize 2#usize⟩
      ⟨IndexedLaw.zeros 2#usize 4#usize, IndexedLaw.zeros 2#usize 2#usize, IndexedLaw.zeros 2#usize 2#usize⟩ h ∧
    PayoutCorr person ⟨Y.year + 1⟩ R tallies h := by
  have hY : Y.year < (⟨Y.year + 1⟩ : TaxYear).year := by simp
  have dp : ∀ p ∈ h.paid, p.date.taxYear.year ≤ Y.year := d.1
  have dw : ∀ w ∈ h.withheld, w.date.taxYear.year ≤ Y.year := d.2
  refine ⟨⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, fun i k => ?_⟩, ⟨fun i k => ?_⟩⟩
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure drawnFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i),
      none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold withheldFigure
    rw [show (h.withheld.filter fun w => decide (w.person = person i ∧ w.date.taxYear = ⟨Y.year + 1⟩)) = [] from
      List.filter_eq_nil_iff.mpr fun x hx => by
        have := dw x hx
        simp only [decide_eq_true_eq, not_and]
        intro _ e
        rw [e] at this
        simp at this]
    rfl
  · rw [hp, figureAt_zeros _ _ i.isLt k.isLt]
    unfold receivedFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl

/-- **The driver's close of a month, of the ledger against the specification.** From the state `s4` the
settlement leaves, standing for the household `h` the month's `step` gives, with its tax owing standing
for `h`'s tax at the month's end, `h`'s records dated no later than the month's tax year, what the readings
make of its withholding what it withheld toward each country, and the close told as `CloseIn` says: the
close returns, and the state after stands for `h` at the start of the next month, its tax owing for `h`'s
tax there. Before December the close leaves the book and the receipt; in December it closes the year
(`IndexedLaw.close_records`), the figures of the next year, none yet, and the year's close recorded for its
assessment in February (`TieDues.DuesAt.close`). -/
theorem close_month (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s4 : MState M S) (m : Usize) (closing : Level)
    (r : Receipt) (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (month : Month)
    (h : Household J P (Fin N) Sec W Status Item Carry) (ow : books.ledger.Owing)
    (corr : CorrAll M person month.taxYear R s4 h [] ow)
    (d : TieDues.DuesAt R.country (TieDues.calendar month + 1) month.taxYear h ow)
    (dated : TieDues.Dated month.taxYear h)
    (rw : ∀ k : Fin 2, withheldFigure (R.withheld k) month.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) month.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) month.taxYear)
    (cin : TieMonth.CloseIn AI C s4 m closing month) :
    ∃ s' r', monthly.scheduled.settlement.close (modelBook I BI AI C) s4 m closing false r = Result.ok (r', s') ∧
      CorrAll M person (month + 1).taxYear R s' h [] s'.g.owing ∧
      TieDues.DuesCorr R.country (month + 1) h s'.g.owing ∧ TieDues.Dated (month + 1).taxYear h := by
  have eo : s4.g.owing = ow := corr.1.2.2.2
  by_cases c12 : TieDues.calendar month = 12
  · have closes : C.closes s4 m = true := by
      rw [cin.closes]; unfold TieDues.calendar at c12; simp [c12]
    obtain ⟨closed, g', hg⟩ := cin.close_ok c12
    have hg' := hg
    unfold Journal.Ghost.close at hg'
    obtain ⟨⟨r0, st'⟩, hcl, hh⟩ := bind_returned hg'
    have e := Prod.mk.inj (Result.ok_injective hh)
    obtain ⟨hr0, hgg⟩ := e
    subst hr0
    obtain ⟨tax, cl, hfrom, hwv, howing, hcash, -, hpo, hann, hpay⟩ :=
      IndexedLaw.close_records AI _ _ m _ _ _ closed st' hcl
    obtain ⟨s', hkeep⟩ := keep_returns s4 g' (C.afterClose s4 closed) (by rw [← hgg])
    have hs'g := (keep_spec hkeep).1
    have gc : g'.cash = st'.cash := by rw [← hgg]
    have gt : g'.tallies = st'.tallies := by rw [← hgg]
    have gp : g'.pay = st'.pay := by rw [← hgg]
    have ga : g'.annual = st'.annual := by rw [← hgg]
    have go : g'.owing = st'.owing := by rw [← hgg]
    have hs'l : s'.lots = s4.lots := by
      have hl : g'.lots = s4.g.lots := by rw [← hgg]
      unfold keep at hkeep
      simp only [hl, ↓reduceDIte] at hkeep
      rw [← Result.ok_injective hkeep]
    refine ⟨s', C.estate s4 closed r, ?_, ?_, ?_, ?_⟩
    · simp [monthly.scheduled.settlement.close, modelBook, cin.alive, closes, hg, settleLast, hkeep]
    · obtain ⟨ec, ey⟩ := TieDues.december_next c12
      rw [ey]
      obtain ⟨fc, pc⟩ := fresh_figures person month.taxYear R h dated st'.tallies hpo
      refine ⟨⟨?_, ?_, ?_, rfl⟩, ?_⟩
      · rw [hs'g, gc, hcash]; exact corr.1.1
      · rw [hs'g, gp, ga, hpay, hann]; exact fc
      · rw [hs'g, gt]; exact pc
      · show M.Rep s'.lots h.books; rw [hs'l]; exact corr.2
    · obtain ⟨ec, ey⟩ := TieDues.december_next c12
      show TieDues.DuesAt R.country (TieDues.calendar (month + 1)) (month + 1).taxYear h s'.g.owing
      rw [ec, ey, hs'g, go, howing]
      have d13 : TieDues.DuesAt R.country 13 month.taxYear h s4.g.owing := by
        rw [eo, show (13 : ℕ) = TieDues.calendar month + 1 by omega]; exact d
      refine d13.close cl tax _ hfrom fun k => ?_
      have fw := corr.1.2.1.withheld
      dsimp only [Closes.withheldV] at hwv
      split at hwv
      · have e := Option.some.inj hwv
        simp only [Prod.mk.injEq] at e
        rcases TieDues.fin2 k with rfl | rfl
        · rw [← rw 0, ← fw 0 0, ← fw 1 0]
          simp only [figureAt]
          exact e.1.symm
        · rw [← rw 1, ← fw 0 1, ← fw 1 1]
          simp only [figureAt]
          exact e.2.symm
      · cases hwv
    · obtain ⟨-, ey⟩ := TieDues.december_next c12
      rw [ey]
      exact ⟨fun p hp => by have := dated.1 p hp; simp; omega, fun w hw => by have := dated.2 w hw; simp; omega⟩
  · have closes : C.closes s4 m = false := by
      rw [cin.closes]; unfold TieDues.calendar at c12; simp [c12]
    obtain ⟨-, ey⟩ := TieDues.next_month c12
    refine ⟨s4, r, TieMonth.close_skipped I BI AI C s4 m closing r cin.alive closes, ?_, ?_, ?_⟩
    · rw [ey, eo]; exact corr
    · rw [eo]; exact TieDues.DuesAt.next c12 d
    · rw [ey]; exact dated

end Close

/-! ## 3. Any month -/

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
  (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (plans : Plans J W)
  (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)

/-- **The ledger's month ran from `s` to `s'`**: the book's `trade`, the driver's settlement and its close
returned in turn, the close with its receipt. -/
def Ran (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) : Prop :=
  ∃ (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (r r' : Receipt),
    (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3) ∧
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (core.result.Result.Ok r, s4) ∧
    monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 x.m x.closing false r =
      Result.ok (r', s')

/-- **The invariant of a run, at the start of the month `now`**: the ledger's state stands for the
household, cash and taxable lots, with no fresh dues, its figures those of the month's tax year; its tax owing stands for the
household's tax (`TieDues.DuesCorr`, `R.country k` being the ledger's country `k`); the household's
register is clear; and its records are dated no later than the month's tax year. -/
def Inv (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person now.taxYear R s h [] s.g.owing ∧
    TieDues.DuesCorr R.country now h s.g.owing ∧ TieBasket.Clear identical h.register ∧
    TieDues.Dated now.taxYear h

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
    MonthIn I Lots.inheritingBI AI C { s with shell := C.afterOrder s } x.m x.lv x.closing x.sp x.market person x.month.taxYear
      R plans assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa
  | .death u0 c0 u1 c1 f0 f1 fx pa da ev e dead _ _ _ _, a =>
    DeathIn I Rl pool AI C { s with shell := C.afterOrder s } x.m x.lv x.closing x.sp x.market person x.month.taxYear R plans
      assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa da ev e dead
  | .drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _, a =>
    DrawingIn I Lots.inheritingBI AI C s3 x.m x.lv x.closing x.sp x.market person x.month.taxYear R plans identical assess x.month
      x.law x.before h a x.o oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa
  | .trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _ _ date _ charges _, a =>
    a.charges = charges ∧ a.date = date ∧
      TradeIn I Lots.inheritingBI AI C s s3 x.m x.lv x.closing x.sp x.market person x.month.taxYear R plans identical assess x.month
        x.law x.before h a x.o oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa

/-- **Any month of the ledger against the specification's `step`.** From a state that stands for a
household with a clear register at the start of the month (`Inv`), for any month and any kind of month (`Case`) in which `Case.For`
can hold (today: dues, an assessment and the close only in a month with no death; the module's note): there are sales
(none unless the order trades: those the order made) such that for any action of them told as the kind
of month asks (`Case.For`), the ledger's month runs (`Ran`) to a state that stands for the household
`step` gives, whose register is clear, at the start of the next month (`Inv` again). -/
theorem month
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (inv : Inv Rl pool person R identical x.month s h) (c : Case I Rl pool AI C s h x) :
    ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      c.For I Rl pool AI C person R plans identical assess a →
      ∃ s', Ran I Rl pool AI C s x s' ∧
        Inv Rl pool person R identical (x.month + 1) s'
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 := by
  obtain ⟨corr, dc, clear, dated⟩ := inv
  cases c with
  | quiet u0 c0 u1 c1 f0 f1 fx pa idle =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s4, _, ow', ht, hs, corr', dc', rw', clear', -⟩ := quiet_month I Lots.inheritingBI AI C s x.m x.lv
      x.target x.closing x.sp x.market person x.month.taxYear R plans identical assess x.month x.law x.before h a x.o u0
      c0 u1 c1 f0 f1 fx pa corr.1 dc clear idle hin
    have lots := quiet_month_lots I Lots.inheritingBI AI C s x.m x.lv x.closing x.sp x.market person x.month.taxYear R
      plans identical assess x.month x.law x.before h a x.o u0 c0 u1 c1 f0 f1 fx pa corr.1 dc corr.2
      clear hin _ s4 hs
    have dt := TieDues.step_dated plans identical assess x.month x.law x.before h a x.o hin.pays_year
      hin.payouts_year dated
    obtain ⟨s', r', hc, cA, dA, dt'⟩ := close_month I Lots.inheritingBI AI C s4 x.m x.closing _ person R x.month _ ow'
      ⟨corr', lots⟩ dc' dt rw' (hin.closing _ s4 hs)
    exact ⟨s', ⟨_, s4, _, _, ht, hs, hc⟩, cA, dA, clear', dt'⟩
  | death u0 c0 u1 c1 f0 f1 fx pa da ev e dead idle nodeem nostep counts =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s4, s', _, ht, hs, hc, corr', dc', clear', -⟩ := death_month I Rl pool AI C s x.m x.lv x.target
      x.closing x.sp x.market person x.month.taxYear R plans identical assess x.month x.law x.before h a x.o u0 c0 u1
      c1 f0 f1 fx pa da ev e dead corr dc clear idle hin nodeem nostep counts
    have e := corr'.1.2.2.2
    have hy := (TieDues.next_month (month := x.month) (by unfold TieDues.calendar; have := hin.away; omega)).2
    have dt := TieDues.step_dated plans identical assess x.month x.law x.before h a x.o hin.pays_year
      hin.payouts_year dated
    exact ⟨s', ⟨_, s4, _, _, ht, hs, hc⟩, by rw [e, hy]; exact corr', by rw [e]; exact dc', clear',
      by rw [hy]; exact dt⟩
  | drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho traded =>
    refine ⟨[], fun a _ hin => ?_⟩
    obtain ⟨_, s4, _, ow', hs, cA4, dc', rw', clear', -⟩ := drawing_month I Lots.inheritingBI AI C s s3 x.m x.lv
      x.target x.closing x.sp x.market person x.month.taxYear R plans identical assess x.month x.law x.before h a x.o
      oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa judged corr dc clear horder ho traded hin
    have dt := TieDues.step_dated plans identical assess x.month x.law x.before h a x.o hin.pays_year
      hin.payouts_year dated
    obtain ⟨s', r', hc, cA, dA, dt'⟩ := close_month I Lots.inheritingBI AI C s4 x.m x.closing _ person R x.month _ ow'
      cA4 dc' dt rw' (hin.closing _ s4 hs)
    exact ⟨s', ⟨s3, s4, _, _, traded, hs, hc⟩, cA, dA, clear', dt'⟩
  | trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho htax traded date day charges
      shelters =>
    obtain ⟨sells, H⟩ := trading_month hj Lots.inheritingBI AI C s s3 x.m x.lv x.target x.closing x.sp x.market person
      x.month.taxYear R plans identical assess x.month x.law x.before h x.o oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1
      fx pa judgedX judged corr dc clear horder ho htax traded date day charges shelters
    refine ⟨sells, fun a hs hin => ?_⟩
    obtain ⟨hch, hdate, hin⟩ := hin
    obtain ⟨_, s4, _, ow', hset, cA4, dc', rw', clear', -⟩ := H a hs hch hdate hin
    have dt := TieDues.step_dated plans identical assess x.month x.law x.before h a x.o hin.pays_year
      hin.payouts_year dated
    obtain ⟨s', r', hc, cA, dA, dt'⟩ := close_month I Lots.inheritingBI AI C s4 x.m x.closing _ person R x.month _ ow'
      cA4 dc' dt rw' (hin.closing _ s4 hset)
    exact ⟨s', ⟨s3, s4, _, _, traded, hset, hc⟩, cA, dA, clear', dt'⟩

/-! ## 4. Runs of months -/

/-- **The next `n` months from the month `now`, `s` and `h` tie**: the ledger's state stands for the
household with a clear register at the start of `now` (`Inv`), and, unless no month is left, whatever the
month `now` is told (`Args`) and whatever kind of month it is (`Case`), there are sales such that for any action of them told as the kind of month
asks (`Case.For`), the ledger's month runs (`Ran`) to a state from which the next `n - 1` months from `now + 1` tie, for
the household `step` gives. A month in which `Case.For` cannot hold (today: one with a close, or
with dues or an assessment and a death) satisfies this vacuously, so `Tied` is a whole run's tie only once every month can be told. -/
def Tied : ℕ → Month → MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S →
    Household J P (Fin N) Sec W Status Item Carry → Prop
  | 0, now, s, h => Inv Rl pool person R identical now s h
  | n + 1, now, s, h => Inv Rl pool person R identical now s h ∧
    ∀ (x : Args J P Sec W Status Rates N Item Level Spending Market) (c : Case I Rl pool AI C s h x),
      x.month = now →
      ∃ sells : List (Sell (Fin N)), ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
        c.For I Rl pool AI C person R plans identical assess a →
        ∃ s', Ran I Rl pool AI C s x s' ∧
          Tied n (now + 1) s' (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1

/-- **Runs of months tie, by induction on the months.** From a state that stands for a household with a
clear register, every run of months ties (`Tied`): each month's conclusion is the next month's
invariant. `Tied` speaks only of months `Case.For` can hold in: today, dues, an assessment and the close
only in a month with no death, and not a run's last (the module's note), so this is not yet a whole run. -/
theorem tied
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool)) :
    ∀ (n : ℕ) (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (h : Household J P (Fin N) Sec W Status Item Carry),
      Inv Rl pool person R identical now s h →
        Tied I Rl pool AI C person R plans identical assess n now s h
  | 0, _, _, _, inv => by unfold Tied; exact inv
  | n + 1, now, s, h, inv => by
    unfold Tied
    refine ⟨inv, fun x c hm => ?_⟩
    subst hm
    obtain ⟨sells, H⟩ := month I Rl pool AI C person R plans identical assess judgedX judged hj s h x inv c
    refine ⟨sells, fun a hs hin => ?_⟩
    obtain ⟨s', ran, inv'⟩ := H a hs hin
    exact ⟨s', ran, tied judgedX judged hj n _ s' _ inv'⟩

end Month

/-- **Runs of months from the opening tie.** From the opening, cash (`OpeningIn`), taxable lots
(`LotsOpeningIn`) and tax (`TieDues.OpeningIn`, at the opening month `now`), every run of months from
`now` ties (`Tied`), whoever the two owners are and however the
readings read the records; as `tied` says, with dues, an assessment and the close only in a month with no
death, and not a run's last. -/
theorem opening_tied [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S Level Spending Market Paid Receipt E A)
    (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (judgedX : ∀ s s1 r sh, C.executed s s1 r = core.result.Result.Ok sh → ∃ ex, r = core.result.Result.Ok ex)
    (judged : ∀ s1 d r sh, C.drawn s1 d r = core.result.Result.Ok sh → ∃ x, r = core.result.Result.Ok (some x))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (now : Month) (opening : TieOpen.OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) now.taxYear s h)
    (lin : TieOpen.LotsOpeningIn Rl pool lots0 units os title s h) (tax : TieDues.OpeningIn now h)
    (n : ℕ) :
    Tied I Rl pool AI C person R plans identical assess n now s h := by
  obtain ⟨corr, cov⟩ := TieOpen.opening_corrAll Rl pool now.taxYear s h lots0 units os title opening lin person R
  have dc := TieDues.opening R.country tax
  rw [← opening.no_owing] at dc
  exact tied I Rl pool AI C person R plans identical assess judgedX judged hj n now s h
    ⟨corr, dc, cov.clear identical, tax.dated⟩

end Merrillfront.Simulator.Ledger.TieAny

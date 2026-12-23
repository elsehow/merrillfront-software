module

public import Merrillfront.Simulator.Step.Rebalance
public import Merrillfront.Simulator.Step.Gifts
public import Merrillfront.Simulator.Step.Passenger

/-! # The monthly step and its accounting -/

@[expose] public section

namespace Merrillfront


variable {Jurisdiction Person Account Security Wrapper Status Item Carry Election : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

/-- The longest period any country's law of a year gives a loss to be replaced
in, before or after its sale (`Replacing.days`). -/
def Laws.window {year : TaxYear} (law : Laws Jurisdiction Person Wrapper Status Rates year) : ℕ :=
  ((FinEnum.toList Jurisdiction).map fun j => (law j).replacing.days).foldr max 0

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Person] [FinEnum Account] in
theorem Laws.days_le_window {year : TaxYear} (law : Laws Jurisdiction Person Wrapper Status Rates year) (j : Jurisdiction) :
    (law j).replacing.days ≤ Laws.window law := by
  unfold Laws.window
  have mem := FinEnum.mem_toList j
  generalize FinEnum.toList Jurisdiction = js at mem
  induction js with
  | nil => cases mem
  | cons k rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left _ _
    · exact (ih later).trans (Nat.le_max_right _ _)

/-- **Every loss of `year` is decided by `date`**, under the year's law: the
date is past the end of the longest period of a sale on the year's last day,
so every replacement of any of the year's losses was acquired before it, and
every period has ended (`Replacing.replaces`). -/
def Laws.closedBy {year : TaxYear} (law : Laws Jurisdiction Person Wrapper Status Rates year) (date : Date) : Bool :=
  yearStart (year.year + 1) + Laws.window law ≤ date.days

/-- **Whether a month assesses the year before**, under that year's law: the
month's start is the first by which every loss of that year is decided. For
the US and Canada, whose periods are 30 days, that is February's, on February
1. -/
def Laws.assessing (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before) : Bool :=
  Laws.closedBy before month.first && !Laws.closedBy before (⟨month.index - 1⟩ : Month).first

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Person] [FinEnum Account] in
/-- **No loss of a year is decided after the year is assessed.** If `law`
closes `year` by `date`, then for every country, every sale on a date in the
year and every acquisition that could replace it, as decided on any day, the
acquisition was made before `date`, and the period it had to be held to has
ended before it. So the settling on `date`, which matches every loss to every
acquisition that may replace it (`Loss.replacedBy`, `matchAll`), has decided
every loss of the year, and none is matched later. -/
theorem Laws.closedBy_decided {year : TaxYear} (law : Laws Jurisdiction Person Wrapper Status Rates year) (date : Date)
    (closed : Laws.closedBy law date = true) (j : Jurisdiction) (sold acquired now : Date)
    (inYear : sold.taxYear = year) (replaces : (law j).replacing.replaces sold acquired now = true) :
    acquired.days < date.days ∧ ((law j).replacing.periodEnd sold).days < date.days := by
  obtain ⟨within, -, -⟩ := (Replacing.replaces_iff _ _ _ _).mp replaces
  have gap := (Date.within_iff _ _ _).mp within
  have inside := (Date.days_in_year sold).2
  have year_eq : sold.year = year.year := by rw [← inYear]; rfl
  have le := Laws.days_le_window law j
  simp only [Laws.closedBy, decide_eq_true_eq] at closed
  rw [year_eq] at inside
  simp only [Replacing.periodEnd, Date.days_addDays]
  omega

/-- **The instalments due in `month`**, toward each country's tax: for the
year before, under its law `before`, and for the month's year, under `law`,
each instalment whose day is in the month (`Paying.owing`): the shares of the
base `assessed` for the year before its own scheduled up to its day, nothing
if that year was not assessed, or the household's `estimate` of its year's tax
if that is less, less what was demanded on account of its year before the
month (`demanded`), paid or still owed, and, if its law counts it, what was
`withheld` toward the year so far, the whole month's included, whatever its
day: the forecast resolves time to the month. -/
def Laws.instalments (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (estimate : Jurisdiction → TaxYear → ℕ)
    (demanded : List (TaxDue Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).flatMap fun j =>
    let due : TaxYear → Paying → List (TaxDue Jurisdiction) := fun year paying =>
      (Paying.owing year ((assessed j year.before).elim 0 (·.base)) (fun _ => estimate j year)
          (fun _ => TaxDue.onAccount demanded j year +
            if paying.countsWithheld then Withheld.toward withheld j year else 0)
          paying.instalments 0).filterMap fun (day, amount) =>
        if day.toMonth = month then some ⟨j, year, day, false, amount⟩ else none
    due month.taxYear.before (before j).paying ++ due month.taxYear (law j).paying

/-- **The balances due in `month`**, of each country's tax for the year
before, under its law `before`: once the year is assessed (`now`), in the
month of its due day, or in the month it is assessed if that is later, and
not again (`was`, as the month began). The balance is the year's tax less
what it refunds and what was paid on account of it, its instalments
`demanded`, paid or still owed, and what was `withheld` toward it
(`paidOnAccount`), negative if the country refunds; it is dated its due day,
or the day of the assessment. -/
def Laws.balances (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (demanded : List (TaxDue Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).filterMap fun j =>
    let day := (before j).paying.due.on month.taxYear.before
    (now j month.taxYear.before).bind fun a =>
      if day.days < (month + 1).first.days ∧ ¬ ((was j month.taxYear.before).isSome ∧ day.days < month.first.days) then
        some ⟨j, month.taxYear.before, if month.first.days ≤ day.days then day else month.first, true,
          (a.due : ℤ) - a.refund - paidOnAccount demanded withheld j month.taxYear.before⟩
      else none

/-- **The month's fresh dues**: the instalments (`Laws.instalments`) and the
balances (`Laws.balances`), the balances reckoned with this month's
instalments counted as demanded. -/
def Laws.dues (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (estimate : Jurisdiction → TaxYear → ℕ)
    (demanded : List (TaxDue Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) : List (TaxDue Jurisdiction) :=
  let instalments := Laws.instalments month law before now estimate demanded withheld
  instalments ++ Laws.balances month before was now (demanded ++ instalments) withheld

/-- **What a year's assessment gives**: each country's tax for the year and
the tax of the year before it refunds, by what the year carries back; and
what each person carries into the next. -/
structure Assessed (Jurisdiction Carry : Type) where
  tax : Jurisdiction → Assessment
  carried : Carry

/-- **A year's tax engine**: from the law of a tax year, the household once
the year's losses are decided and its elections on the year's returns, what
is assessed. Given to the step once for
the run, as `identical` is; for the US and Canada it is `Household.assess`
(`Tax/Spec.lean`). -/
abbrev Assess (Jurisdiction Person Account Security Wrapper Status Item Carry Election : Type)
    (Rates : Jurisdiction → Type) [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] :=
  (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year →
    Household Jurisdiction Person Account Security Wrapper Status Item Carry → Election → Assessed Jurisdiction Carry

/-- **Each country's tax as assessed after a month**: as it was, with the year
before's from `assessed`, if the month assessed it. -/
def Assessed.record {Carry : Type} (month : Month) (assessed : Option (Assessed Jurisdiction Carry))
    (was : Jurisdiction → TaxYear → Option Assessment) : Jurisdiction → TaxYear → Option Assessment :=
  fun j year => match assessed with
    | some r => if year = month.taxYear.before then some (r.tax j) else was j year
    | none => was j year

/-- **The household's estimate of a country's tax for a year**, from the
household `h` as a month begins: the tax the year's engine assesses on it,
under the year's law, on the action's elections, less what it refunds, and,
unless the law counts withholding toward the instalments as paid, less what
`h` had withheld toward the year. It reads the books to date only: nothing of
the month's own records, pays, payouts or quotes is an argument. -/
def Household.estimate (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates)
    (year : TaxYear) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (elections : Election)
    (j : Jurisdiction) : ℕ :=
  let tax := (assess year law h elections).tax j
  tax.due - tax.refund - if (law j).paying.countsWithheld then 0 else Withheld.toward h.withheld j year

/-- **The household's estimates as a month begins**, of the month's year under
its law `law` and of the year before under `before` (`Household.estimate`).
The month's year is estimated only in a month in which one of its instalments
falls under its law (`Paying.fallsIn`), the only month that reads the
estimate; in any other it is nothing. Until the year before is assessed, in
February, the household's carry (`Household.carried`) is the one into the year
before, so an estimate of the month's year taken in January or February would
read a stale carry. For instance, a loss of 1,000,000 carried into the year
before and used up by a gain of 1,000,000 that year leaves nothing to carry
into this one; with a gain of 1,000,000 in January, February's estimate of the
year on the stale carry would be nothing, while the year's tax on the gain is
not. No instalment toward a year falls in its January or February, so no
figure of a month depends on this. -/
def Household.estimates (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates)
    (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (elections : Election) :
    Jurisdiction → TaxYear → ℕ :=
  fun j year => if year = month.taxYear then
      (if (law j).paying.fallsIn month.taxYear month then Household.estimate assess month.taxYear law h elections j
        else 0)
    else Household.estimate assess month.taxYear.before before h elections j

/-- **The step**: a month of the household, under the law of the month's tax
year. Which securities each country takes as identical is given once for the
run (`identical`), and so is the year's tax engine (`assess`); whose
acquisitions count against whose losses is read from the facts
(`Household.matching`). In order: when the month's start is the first by which
every loss of the year before is decided (`Laws.assessing`), that year's tax,
assessed under that year's law on the household as the month begins; the
basket, including its transfers and fee, if it is
permitted and the books accept it, and otherwise nothing; the contributions and then the
withdrawals, on the basket's day, if it is in the month, each withdrawal only
from a plan, or a payout withholding nothing (`Household.makes`), what is
withheld from it paid on account of the owners' tax; the month's income, from outside and from the shares held,
each deposited in its account, what is dated on or before the action's day
(`Action.day`) first; the month's tax, one net amount: what was carried unpaid from the months
before and the month's fresh dues, each country's instalments whose days are in the month
(`Laws.instalments`), the household paying by each no more than its estimate of the year's tax as the
month begins (`Household.estimates`), and each balance due in it (`Laws.balances`), a balance refunded counted
negative (`Laws.dues`); owed, it is paid first out of the income just deposited (each account it was
deposited into, in the order it was paid, gives what it holds above what it held before it,
`Household.spendFrom`) and then from the funding order, what is not paid left unpaid; refunded, it is
deposited in the account the action names (`Action.refundTo`, `Household.payTax`); the spending, essentials and flexible together, paid the same way, what is paid
going to essentials first, on that day; the rest of the month's income, so it
pays for the next month's spending; each life
event; and the settling on the first day of the next month.

**The forecast resolves time to the month.** A month has one action, so every due the law dates in
the month, whatever its day, is demanded and paid before the month's spending, and the withholding
recorded in the month counts toward the month's instalments: a due is paid in the month the law dates
it, never later, and possibly some days early. The law's days are as the statutes give them
(`Paying`); only the step reads them at the month. A household that is refunded and owes in the same
month uses the one toward the other. The estimate the instalments are reduced to is structurally
blind to the month: `Household.estimates` is given the household as the month begins and the action's
elections, and nothing of the month's outside (`Outside`), its records or its withholding; the
withholding the law counts as paid toward an instalment is credited against it, the month's included,
as the law says. What the payment leaves unpaid is carried, one amount, into the
next month's tax. The report gives what the whole month did to each member's record, each gain
realized, each kind of spending, each due and the month's tax, paid and left unpaid or refunded, and
each payment to or from each person, which the household keeps. -/
def step (plans : Plans Jurisdiction Wrapper) (identical : Jurisdiction → Security → Security → Bool)
    (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates) :
    Step (Laws Jurisdiction Person Wrapper Status Rates) (Household Jurisdiction Person Account Security Wrapper Status Item Carry)
      (Outside Jurisdiction Person Account Security Wrapper Status Rates Item) (Action Jurisdiction Account Security Election)
      (Reported Jurisdiction Person Account Item) :=
  fun month law before h a o =>
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let order := h.funding plans a.funding
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
    let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
    let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
    let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
    let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let died := received.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    let paid := given.2.2.1 ++ taken.2.2.1 ++ income.2.2.1 ++
      income.1.drawn (o.quote (a.day month)) (a.day month) first.2.1 ++
      first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++
      received.2.2.1
    let spending := h.plan.essentials month + a.flexible - spent.2.2
    let history := basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
      died.2 ++ settled.2
    ({ settled.1 with
        paid := h.paid ++ paid, carried := (assessed.map fun r => r.carried).getD h.carried, assessed := known,
        demanded := h.demanded ++ dues, owed := first.2.2.1.unpaid, withheld },
      ⟨((h.books.run history).map (·.2)).getD 0,
        fun j member => (settled.1.register.realized j member).drop (h.register.realized j member).length,
        ⟨min (h.plan.essentials month) spending, h.plan.essentials month - min (h.plan.essentials month) spending⟩,
        ⟨spending - min (h.plan.essentials month) spending, a.flexible - (spending - min (h.plan.essentials month) spending)⟩,
        ⟨traded.isNone, if a.date.toMonth = month then [] else a.contributions,
          a.withdrawals.filter (!h.makes plans month a ·)⟩,
        paid, dues, given.2.2.2, taken.2.2.2.2, if traded.isSome then a.fee else 0,
        taken.2.2.2.1 ++ income.2.2.2 ++ received.2.2.2, first.2.2.1, first.2.2.2,
        fun j => (history.map (Books.Op.received j)).sum,
        fun member => (settled.1.register.sold member).drop (h.register.sold member).length⟩)

/-! ## What the step does -/

variable (plans : Plans Jurisdiction Wrapper) (identical : Jurisdiction → Security → Security → Bool)
  (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates) (month : Month)
  (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
  (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
  (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (a : Action Jurisdiction Account Security Election) (o : Outside Jurisdiction Person Account Security Wrapper Status Rates Item)

omit [FinEnum Person] [FinEnum Account] in
/-- The basket, made or refused, moves the books by a history that pays for
what it acquires and brings nothing in, and leaves facts, heirs and holdings. -/
theorem basket_moved :
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    Household.Moved h basket.1 basket.2 0 (if traded.isSome then a.fee else 0) ∧
      basket.1.facts = h.facts ∧ basket.1.heirs = h.heirs ∧
      basket.1.books.holdings.holding = h.books.holdings.holding := by
  cases ok : h.executeBasket law identical month o.quote o.permissions plans a o.counted with
  | none => exact ⟨.refl h, rfl, rfl, rfl⟩
  | some result =>
    unfold Household.executeBasket at ok
    exact (h.rebalance_moved law identical month o.quote _ _ _ result.1 result.2 ok).2.2

/-- The month's parts, one after another, up to the settling: the month's tax
paid before the spending. -/
theorem step_moved :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let order := h.funding plans a.funding
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
    let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
    let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
    let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
    let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let died := received.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    Household.Moved h settled.1 (basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
          died.2 ++ settled.2)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (income.2.1.map Books.Op.deposited).sum +
          first.2.2.2 + (received.2.1.map Books.Op.deposited).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + first.2.2.1.paid +
          (h.plan.essentials month + a.flexible - spent.2.2)) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧
      settled.1.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ settled.1.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → settled.1.books.holdings.holding = h.books.holdings.holding) ∧
      first.2.2.1.due = (h.owed + (dues.map (·.amount)).sum).toNat ∧
      first.2.2.2 = (-(h.owed + (dues.map (·.amount)).sum)).toNat ∧
      (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum = (income.2.2.1.map Payment.paidIn).sum ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro assessed known early order traded basket given taken income later withheld dues first spent received died settled
  obtain ⟨moved₁, facts₁, heirs₁, holding₁⟩ := basket_moved plans identical month law h a o
  obtain ⟨moved₀, -, facts₀, heirs₀, holding₀⟩ := Household.contribute_moved a.date (a.contributionsIn month) basket.1
  obtain ⟨moved₆, net, -, paidIn, facts₆, heirs₆, holding₆⟩ :=
    Household.withdraw_moved (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a)) given.1
  obtain ⟨moved₈, gross₈, facts₈, heirs₈, holding₈⟩ := Household.receive_moved taken.1 (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
  obtain ⟨moved₇, -, -, holding₇, -, facts₇, heirs₇, owed₇, each₇, -⟩ :=
    Household.payTax_moved order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) a.refundTo (h.owed + (dues.map (·.amount)).sum) income.1
  obtain ⟨moved₂, le, facts₂, heirs₂, holding₂⟩ := first.1.spendFrom_moved order taken.1.books.holdings.cash
    (Household.sourcesOf income.2.1) (Household.sourcesOf_nodup _) (h.plan.essentials month + a.flexible) a.spending
  obtain ⟨moved₃, gross, facts₃, heirs₃, holding₃⟩ := Household.receive_moved spent.1 later.1 later.2
  obtain ⟨moved₄, facts₄, heirs₄, holding₄⟩ := Household.liveAll_moved law o.quote o.counted o.events received.1
  obtain ⟨moved₅, facts₅, heirs₅, holding₅⟩ := died.1.settle_moved law identical (month + 1).first
  replace moved₇ : Household.Moved income.1 first.1 first.2.1 first.2.2.2 first.2.2.1.paid := moved₇
  replace moved₂ : Household.Moved first.1 spent.1 spent.2.1 0 (h.plan.essentials month + a.flexible - spent.2.2) := moved₂
  replace moved₁ : Household.Moved h basket.1 basket.2 0 (if traded.isSome then a.fee else 0) := moved₁
  replace moved₀ : Household.Moved basket.1 given.1 given.2.1 given.2.2.2 given.2.2.2 := moved₀
  replace moved₆ : Household.Moved given.1 taken.1 taken.2.1 (taken.2.1.map Books.Op.deposited).sum taken.2.2.2.2 := moved₆
  replace net : (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 := net
  replace paidIn : (taken.2.2.1.map Payment.paidIn).sum = 0 := paidIn
  replace le : spent.2.2 ≤ h.plan.essentials month + a.flexible := le
  replace moved₃ : Household.Moved spent.1 received.1 received.2.1 (received.2.1.map Books.Op.deposited).sum 0 := moved₃
  replace gross : (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum =
    (received.2.2.1.map Payment.paidIn).sum := gross
  replace moved₄ : Household.Moved received.1 died.1 died.2 0 0 := moved₄
  replace moved₈ : Household.Moved taken.1 income.1 income.2.1 (income.2.1.map Books.Op.deposited).sum 0 := moved₈
  replace gross₈ : (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum =
    (income.2.2.1.map Payment.paidIn).sum := gross₈
  refine ⟨by
      refine ((((((((moved₁.trans moved₀).trans moved₆).trans moved₈).trans moved₇).trans moved₂).trans moved₃).trans
        moved₄).trans moved₅).congr ?_ ?_ <;> omega,
    le, ?_, heirs₅.trans (heirs₄.trans (heirs₃.trans (heirs₂.trans (heirs₇.trans (heirs₈.trans
      (heirs₆.trans (heirs₀.trans heirs₁))))))), fun none => ?_, owed₇, each₇, gross₈, gross, net, paidIn⟩
  · rw [facts₅, facts₄, facts₃, facts₂, facts₇, facts₈, facts₆, facts₀, facts₁]
  · rw [holding₅, holding₄ none, holding₃, holding₂, holding₇, holding₈, holding₆, holding₀, holding₁]

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [FinEnum Person] [FinEnum Account] in
theorem Laws.instalments_balance (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (estimate : Jurisdiction → TaxYear → ℕ)
    (demanded : List (TaxDue Jurisdiction)) (withheld : List (Withheld Jurisdiction Person)) :
    ∀ d ∈ Laws.instalments month law before assessed estimate demanded withheld, d.balance = false := by
  intro d mem
  simp only [Laws.instalments, List.mem_flatMap, List.mem_append, List.mem_filterMap] at mem
  obtain ⟨j, -, (⟨⟨day, amount⟩, -, is⟩ | ⟨⟨day, amount⟩, -, is⟩)⟩ := mem <;> simp only at is <;> split at is <;>
    cases is <;> rfl

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [FinEnum Person]
  [FinEnum Account] in
theorem Laws.balances_balance (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (demanded : List (TaxDue Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) :
    ∀ d ∈ Laws.balances month before was now demanded withheld, d.balance = true := by
  intro d mem
  simp only [Laws.balances, List.mem_filterMap, Option.bind_eq_some_iff] at mem
  obtain ⟨j, -, x, -, is⟩ := mem
  split at is <;> cases is
  rfl

omit [FinEnum Jurisdiction] in
theorem TaxDue.onAccount_append (xs ys : List (TaxDue Jurisdiction)) (j : Jurisdiction) (year : TaxYear) :
    TaxDue.onAccount (xs ++ ys) j year = TaxDue.onAccount xs j year + TaxDue.onAccount ys j year := by
  simp [TaxDue.onAccount, List.filter_append]

omit [FinEnum Jurisdiction] in
/-- A balance is not owed on account. -/
theorem TaxDue.onAccount_balances (xs : List (TaxDue Jurisdiction)) (balances : ∀ d ∈ xs, d.balance = true) (j : Jurisdiction)
    (year : TaxYear) : TaxDue.onAccount xs j year = 0 := by
  unfold TaxDue.onAccount
  rw [List.filter_eq_nil_iff.mpr (fun d mem => by simp [balances d mem])]
  rfl

/-- The whole month, the year's tax with it. -/
theorem step_taxed :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let order := h.funding plans a.funding
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
    let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
    let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
    let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
    let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let died := received.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    let after := (step plans identical assess month law before h a o).1
    let r := (step plans identical assess month law before h a o).2
    Household.Moved h after (basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
          died.2 ++ settled.2)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (income.2.1.map Books.Op.deposited).sum +
          first.2.2.2 + (received.2.1.map Books.Op.deposited).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + first.2.2.1.paid +
          (h.plan.essentials month + a.flexible - spent.2.2)) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧ after.register = settled.1.register ∧
      after.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ after.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → after.books.holdings.holding = h.books.holdings.holding) ∧
      r.taxes = dues ∧ r.tax = first.2.2.1 ∧ r.tax.due = (h.owed + (dues.map (·.amount)).sum).toNat ∧
      r.refunded = (-(h.owed + (dues.map (·.amount)).sum)).toNat ∧
      after.withheld = withheld ∧
      (r.paid.map Payment.paidIn).sum = (income.2.2.1.map Payment.paidIn).sum + (received.2.2.1.map Payment.paidIn).sum ∧
      r.refunded = first.2.2.2 ∧
      r.taxPaid = first.2.2.1.paid + (r.withheld.map (·.amount)).sum ∧
      (r.withheld.map (·.amount)).sum =
        (taken.2.2.2.1.map (·.amount)).sum + (income.2.2.2.map (·.amount)).sum + (received.2.2.2.map (·.amount)).sum ∧
      r.essentials.paid + r.flexible.paid = h.plan.essentials month + a.flexible - spent.2.2 ∧
      r.fee = (if traded.isSome then a.fee else 0) ∧ r.contributed = given.2.2.2 ∧ r.withdrawn = taken.2.2.2.2 ∧
      (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum = (income.2.2.1.map Payment.paidIn).sum ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro assessed known early order traded basket given taken income later withheld dues first spent received died settled after r
  obtain ⟨moved, le, facts, heirs, holding, owed₁, each, gross₁, gross, net, drawn⟩ := step_moved plans identical assess month law before h a o
  have whole := moved.books (h₂ := after) rfl rfl rfl
  have paidIs : r.paid = given.2.2.1 ++ taken.2.2.1 ++ income.2.2.1 ++
      income.1.drawn (o.quote (a.day month)) (a.day month) first.2.1 ++
      first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++
      received.2.2.1 := rfl
  have g0 : (given.2.2.1.map Payment.paidIn).sum = 0 :=
    (Household.contribute_moved a.date (a.contributionsIn month) basket.1).2.1
  have f0 : ((income.1.drawn (o.quote (a.day month)) (a.day month) first.2.1).map Payment.paidIn).sum = 0 :=
    Household.drawn_paidIn _ _ _ _
  have d0 : ((first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1).map Payment.paidIn).sum = 0 :=
    Household.drawn_paidIn _ _ _ _
  have c0 : ((first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1).map
      Payment.paidIn).sum = 0 := Household.cashGifts_paidIn _ _ _ _ _
  replace drawn : (taken.2.2.1.map Payment.paidIn).sum = 0 := drawn
  refine ⟨whole, le, rfl, facts, heirs, holding, rfl, rfl, owed₁, each, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl,
    gross₁, gross, net, drawn⟩
  · rw [paidIs]
    simp only [List.map_append, List.sum_append]
    omega
  · show ((taken.2.2.2.1 ++ income.2.2.2 ++ received.2.2.2).map (·.amount)).sum = _
    simp only [List.map_append, List.sum_append]
  · show min (h.plan.essentials month) (h.plan.essentials month + a.flexible - spent.2.2) +
      (h.plan.essentials month + a.flexible - spent.2.2 - min (h.plan.essentials month) (h.plan.essentials month + a.flexible - spent.2.2)) = _
    omega

/-- **The books move by one history, as reported.** In a month the books run
one history: the basket's trades and the matches settled before each, the
contributions and the withdrawals from plans, the spending's withdrawals, the
income's deposits, each death's step-ups, deemed sales and passing, the
matches settled at the month's end, and each tax payment's withdrawals and
each refund's deposit. It deposits exactly the income
reported paid in, the tax refunded, what was contributed and what was
withdrawn from plans, less what was withheld at source; withdraws exactly the
spending, the tax paid, what was contributed and what was withdrawn from
plans, less what was withheld, which left with its payer; counts, in each country, what its
purchases and sales are beyond the cash they moved (`translated`); and reports, for each country and
member, what the step reports; and each member's record grows by exactly the
gains reported, which add up to what the history reports them realizing. -/
theorem step_books :
    let after := step plans identical assess month law before h a o
    ∃ ops, h.books.run ops = some (after.1.books, after.2.changes) ∧
      (∀ op ∈ ops, op.acquires h.plan.forbidden = false) ∧
      (∀ j, (ops.map (Books.Op.received j)).sum = after.2.translated j) ∧
      (ops.map Books.Op.deposited).sum + (after.2.withheld.map (·.amount)).sum =
        (after.2.paid.map Payment.paidIn).sum + after.2.refunded + after.2.contributed + after.2.withdrawn ∧
      (ops.map Books.Op.withdrawn).sum + (after.2.withheld.map (·.amount)).sum =
        after.2.essentials.paid + after.2.flexible.paid + after.2.fee + after.2.taxPaid + after.2.contributed + after.2.withdrawn ∧
      (∀ j member, after.1.register.realized j member = h.register.realized j member ++ after.2.realized j member ∧
        ((after.2.realized j member).map (·.gain)).sum = (after.2.changes j member).gain) ∧
      ∀ member, after.1.register.sold member = h.register.sold member ++ after.2.sold member := by
  obtain ⟨⟨⟨changes, ran, each, sold⟩, inside, deposited, paid, -⟩, -, register, -, -, -, -, -, -, -, -, pays, refunded, taxPaid, withheld,
      essentials, fee, contributed, withdrawn, gross₁, gross, net, drawn⟩ :=
    step_taxed plans identical assess month law before h a o
  have changed : (step plans identical assess month law before h a o).2.changes = changes := by
    have : (step plans identical assess month law before h a o).2.changes = ((h.books.run _).map (·.2)).getD 0 := rfl
    rw [this, ran]
    rfl
  refine ⟨_, by rw [changed]; exact ran, inside, fun j => rfl, ?_, ?_, fun j member => ?_, fun member => ?_⟩
  · rw [deposited]
    omega
  · rw [paid]
    omega
  · obtain ⟨added, is, sum⟩ := each j member
    have real : (step plans identical assess month law before h a o).2.realized j member =
        ((step plans identical assess month law before h a o).1.register.realized j member).drop
          (h.register.realized j member).length := by
      rw [register]
      rfl
    have is' : (step plans identical assess month law before h a o).1.register.realized j member =
        h.register.realized j member ++ added := is
    rw [real, is', List.drop_left, changed]
    exact ⟨rfl, sum⟩
  · obtain ⟨added, is⟩ := sold member
    have real : (step plans identical assess month law before h a o).2.sold member =
        ((step plans identical assess month law before h a o).1.register.sold member).drop
          (h.register.sold member).length := by
      rw [register]
      rfl
    have is' : (step plans identical assess month law before h a o).1.register.sold member =
        h.register.sold member ++ added := is
    rw [real, is', List.drop_left]

/-- **The books balance**, month by month. Each country's cash plus every
member's cost there moves by exactly what the step reports: what it stepped
up and realized and the income paid in, gross, less what it denied and the
spending, basket fee and tax paid, what was withheld at source included, the tax
refunded counted in. -/
theorem step_balances [Fintype Person] (j : Jurisdiction) :
    let after := step plans identical assess month law before h a o
    (after.1.books.holdings.totalCash : ℤ) + ∑ member, ((after.1.books.records j member).basis : ℤ)
      = h.books.holdings.totalCash + ∑ member, ((h.books.records j member).basis : ℤ) + after.2.net j := by
  obtain ⟨ops, ran, -, translated, deposited, paid, -⟩ := step_books plans identical assess month law before h a o
  have balances := Books.run_balances _ _ ops _ ran j
  have zero := translated j
  have cast : ∀ f : Books.Op Jurisdiction Person Account Security → ℕ,
      (ops.map fun op => (f op : ℤ)).sum = ((ops.map f).sum : ℕ) := fun f => by simp [Function.comp_def]
  simp only [Reported.net]
  rw [cast, cast] at balances
  generalize (ops.map Books.Op.deposited).sum = deposits at balances deposited
  generalize (ops.map Books.Op.withdrawn).sum = withdrawals at balances paid
  generalize ((step plans identical assess month law before h a o).2.paid.map Payment.paidIn).sum = income at deposited ⊢
  push_cast at balances ⊢
  omega

/-- **What is due is paid or reported unpaid, essentials first.** Of each kind
of spending, what was paid and what was left unpaid add up to what was due:
the month's essentials, as the household's plan sets them, and the flexible
spending the action sets out. If anything flexible was paid, every essential
was. -/
theorem step_paid :
    let r := (step plans identical assess month law before h a o).2
    r.essentials.due = h.plan.essentials month ∧ r.flexible.due = a.flexible ∧
      (0 < r.flexible.paid → r.essentials.unpaid = 0) := by
  obtain ⟨-, le, -⟩ := step_moved plans identical assess month law before h a o
  simp only [step, Spent.due] at le ⊢
  refine ⟨by omega, by omega, fun _ => by omega⟩

/-- **The household keeps every due reported, and every amount withheld.** -/
theorem step_taxKept :
    (step plans identical assess month law before h a o).1.demanded =
        h.demanded ++ (step plans identical assess month law before h a o).2.taxes ∧
      (step plans identical assess month law before h a o).1.withheld =
        h.withheld ++ (step plans identical assess month law before h a o).2.withheld :=
  ⟨rfl, rfl⟩

/-- **What is still owed is carried, one amount.** What the household owes after the month is what
the month left unpaid of its tax. -/
theorem step_owed :
    (step plans identical assess month law before h a o).1.owed =
      (step plans identical assess month law before h a o).2.tax.unpaid :=
  rfl

/-- **The month's tax is paid or reported unpaid, or refunded, as the law schedules it.**
A month's tax is one amount: what it carried and each country's fresh dues, its
instalments whose days are in the month, then each balance due in it, as each
country's tax stands once the month has assessed the year before, if it does
(`Laws.assessing`), on the household as the month began, each read with what
was demanded on account before it and, as its law says, withheld at source
(`Laws.dues`), a refund negative, all paid before the spending: the forecast resolves time to the
month. What is owed of it is paid or left unpaid, and what is refunded is deposited whole, in the
account the action names (`Action.refundTo`). Each country's tax for each year assessed changes only by the
year the month assesses, as the engine says, and so does what each person carries. -/
theorem step_tax :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let r := (step plans identical assess month law before h a o).2
    let after := (step plans identical assess month law before h a o).1
    r.tax.due = (h.owed + (r.taxes.map (·.amount)).sum).toNat ∧
      r.refunded = (-(h.owed + (r.taxes.map (·.amount)).sum)).toNat ∧
      r.taxes = Laws.dues month law before h.assessed after.assessed
        (Household.estimates assess month law before h a.elections) h.demanded after.withheld ∧
      after.assessed = Assessed.record month assessed h.assessed ∧
      after.carried = (assessed.map fun r => r.carried).getD h.carried := by
  intro assessed r after
  obtain ⟨-, -, -, -, -, -, taxes, -, due, refunded, -⟩ := step_taxed plans identical assess month law before h a o
  rw [taxes]
  exact ⟨due, refunded, rfl, rfl, rfl⟩

/-- **A year's withholding, instalments and balance make its tax, less what
it refunds.** In the month a country's balance for a year falls due, what was
withheld at source toward that year's tax, plus every instalment demanded on
account of it, paid or still owed, plus the balance, is the year's tax as
assessed less the tax of the year before it refunds. -/
theorem step_balance :
    ∀ d ∈ (step plans identical assess month law before h a o).2.taxes, d.balance = true →
      ∃ tax, (step plans identical assess month law before h a o).1.assessed d.jurisdiction d.year = some tax ∧
        (Withheld.toward (step plans identical assess month law before h a o).1.withheld d.jurisdiction d.year : ℤ) +
          TaxDue.onAccount (step plans identical assess month law before h a o).1.demanded d.jurisdiction d.year +
          d.amount = (tax.due : ℤ) - tax.refund := by
  intro d mem balance
  obtain ⟨-, -, taxes, -⟩ := step_tax plans identical assess month law before h a o
  have kept := (step_taxKept plans identical assess month law before h a o).1
  generalize (step plans identical assess month law before h a o).1 = after at taxes kept ⊢
  generalize (step plans identical assess month law before h a o).2.taxes = ds at mem taxes kept
  subst taxes
  have listed : d ∈ Laws.balances month before h.assessed after.assessed
      (h.demanded ++ Laws.instalments month law before after.assessed
        (Household.estimates assess month law before h a.elections) h.demanded after.withheld) after.withheld := by
    simp only [Laws.dues, List.mem_append] at mem
    rcases mem with m | m
    · have := Laws.instalments_balance month law before _ _ _ _ d m
      rw [balance] at this
      cases this
    · exact m
  have sums : TaxDue.onAccount after.demanded d.jurisdiction d.year =
      TaxDue.onAccount (h.demanded ++ Laws.instalments month law before after.assessed
        (Household.estimates assess month law before h a.elections) h.demanded after.withheld)
        d.jurisdiction d.year := by
    rw [kept]
    simp only [Laws.dues, TaxDue.onAccount_append]
    rw [TaxDue.onAccount_balances _ (Laws.balances_balance month before _ _ _ _) _ _]
    omega
  simp only [Laws.balances, List.mem_filterMap, Option.bind_eq_some_iff] at listed
  obtain ⟨j, -, tax, found, is⟩ := listed
  split at is
  · cases is
    refine ⟨tax, found, ?_⟩
    simp only at sums ⊢
    rw [sums, paidOnAccount]
    push_cast
    omega
  · cases is

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Person] [FinEnum Account] in
/-- **No loss of a year is decided after the year is assessed.** A month that
assesses the year before does so at its start, and by then, under that year's law, every acquisition that could
replace any of the year's losses in any country was made, and every period it
had to be held to has ended (`Laws.closedBy_decided`): the household
as the month begins has decided every loss of the year, realized back on its
sale's date, and the year's tax reads them. -/
theorem step_assessed_decided (assessing : Laws.assessing month before = true) (j : Jurisdiction)
    (sold acquired now : Date) (inYear : sold.taxYear = month.taxYear.before)
    (replaces : (before j).replacing.replaces sold acquired now = true) :
    acquired.days < month.first.days ∧ ((before j).replacing.periodEnd sold).days < month.first.days := by
  simp only [Laws.assessing, Bool.and_eq_true] at assessing
  exact Laws.closedBy_decided before _ assessing.1 j sold acquired now inYear replaces




/-- **A year's tax changes no record.** Whatever the tax engine assesses, and
so whatever the household elects for its returns, the month leaves each
country's records, the register, each account's shares and how it is held as
they would be with any other assessment: paying the tax only withdraws
cash. -/
theorem step_records (assess' : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates) :
    let after := (step plans identical assess month law before h a o).1
    let after' := (step plans identical assess' month law before h a o).1
    after.books.records = after'.books.records ∧ after.register = after'.register ∧
      after.books.holdings.lots = after'.books.holdings.lots ∧
      after.books.holdings.holding = after'.books.holdings.holding := by
  intro after after'
  let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
  let order := h.funding plans a.funding
  let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
  let basket := traded.getD (h, [])
  let given := basket.1.contribute a.date (a.contributionsIn month)
  let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
  let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
  let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
  let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
  let known := Assessed.record month
    (if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none) h.assessed
  let known' := Assessed.record month
    (if Laws.assessing month before then some (assess' month.taxYear.before before h a.elections) else none) h.assessed
  let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
  let dues' := Laws.dues month law before h.assessed known' (Household.estimates assess' month law before h a.elections)
      h.demanded withheld
  let rest := fun (ds : List (TaxDue Jurisdiction)) =>
    Household.afterIncome income.1 order o.quote o.counted taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      a.refundTo (h.plan.essentials month + a.flexible) a.spending later.1 later.2
      law o.events identical (month + 1).first (h.owed + (ds.map (·.amount)).sum)
  have e : after.books = (rest dues).books ∧ after.register = (rest dues).register := ⟨rfl, rfl⟩
  have e' : after'.books = (rest dues').books ∧ after'.register = (rest dues').register := ⟨rfl, rfl⟩
  obtain ⟨c, books, register, -⟩ := Household.afterIncome_alike income.1 order o.quote o.counted taken.1.books.holdings.cash
    (Household.sourcesOf income.2.1) (Household.sourcesOf_nodup _) a.refundTo (h.plan.essentials month + a.flexible)
    a.spending later.1 later.2 law o.events identical (month + 1).first (h.owed + (dues.map (·.amount)).sum)
    (h.owed + (dues'.map (·.amount)).sum)
  have books : (rest dues').books = (rest dues).books.withCash c := books
  have register : (rest dues').register = (rest dues).register := register
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e.1, e'.1, books]; rfl
  · rw [e.2, e'.2, register]
  · rw [e.1, e'.1, books]; rfl
  · rw [e.1, e'.1, books]; rfl

/-- **Every refused action is reported.** The basket is reported refused
exactly when it cannot be executed. `Household.rebalance_iff` gives the
date, permission, funding and trade conditions for acceptance. Every
contribution and every withdrawal is reported refused when the action is
dated outside its month; and otherwise each withdrawal from an account that
is neither a plan nor a payout withholding nothing, or withholding toward a
country less than it requires (`Household.makes_iff`), and no other. -/
theorem step_refused :
    ((step plans identical assess month law before h a o).2.refused.basket = true ↔
      h.executeBasket law identical month o.quote o.permissions plans a o.counted = none) ∧
      (step plans identical assess month law before h a o).2.refused.contributions =
        (if a.date.toMonth = month then [] else a.contributions) ∧
      (step plans identical assess month law before h a o).2.refused.withdrawals =
        a.withdrawals.filter (!h.makes plans month a ·) := by
  refine ⟨?_, rfl, rfl⟩
  exact Option.isNone_iff_eq_none

/-- **A refused action changes nothing.** When the basket is refused, the month
goes as it would with no basket; and it goes as it would without the
contributions and withdrawals it refused: the same household at its end, and the same report
of every record, of the spending, of every payment and of the tax. -/
theorem step_refused_unchanged :
    let r := (step plans identical assess month law before h a o).2
    (r.refused.basket = true →
      let unbasketed := { a with sells := [], buys := [], transfers := [], fee := 0 }
      let r' := (step plans identical assess month law before h unbasketed o).2
      (step plans identical assess month law before h a o).1 = (step plans identical assess month law before h unbasketed o).1 ∧
        r.changes = r'.changes ∧ r.realized = r'.realized ∧ r.essentials = r'.essentials ∧ r.flexible = r'.flexible ∧
        r.paid = r'.paid ∧ r.taxes = r'.taxes ∧ r.fee = r'.fee) ∧
      let made :=
        { a with contributions := a.contributionsIn month, withdrawals := a.withdrawals.filter (h.makes plans month a) }
      let r' := (step plans identical assess month law before h made o).2
      (step plans identical assess month law before h a o).1 = (step plans identical assess month law before h made o).1 ∧
        r.changes = r'.changes ∧ r.realized = r'.realized ∧ r.essentials = r'.essentials ∧ r.flexible = r'.flexible ∧
        r.paid = r'.paid ∧ r.taxes = r'.taxes ∧ r.contributed = r'.contributed ∧ r.withdrawn = r'.withdrawn ∧
        r.withheld = r'.withheld := by
  refine ⟨fun refused => ?_, ?_⟩
  swap
  · have same : ∀ x : Action Jurisdiction Account Security Election, x.date = a.date → x.sells = a.sells → x.buys = a.buys →
        x.transfers = a.transfers → x.fee = a.fee → x.charges = a.charges →
        x.spending = a.spending → x.charity = a.charity →
        x.flexible = a.flexible → x.funding = a.funding → x.refundTo = a.refundTo → x.feeFrom = a.feeFrom →
        x.elections = a.elections →
        x.contributionsIn month = a.contributionsIn month →
        x.withdrawals.filter (h.makes plans month x) = a.withdrawals.filter (h.makes plans month a) →
        (step plans identical assess month law before h x o).1 = (step plans identical assess month law before h a o).1 ∧
          { (step plans identical assess month law before h x o).2 with refused := ⟨false, [], []⟩ } =
            { (step plans identical assess month law before h a o).2 with refused := ⟨false, [], []⟩ } := by
      intro x date sells buys transfers fee charges spending charity flexible funding refundTo feeFrom elections
        contributions withdrawals
      have day : x.day month = a.day month := by simp only [Action.day, date]
      simp only [step, contributions, withdrawals, day, date, sells, buys, transfers, fee, charges, spending,
        charity, Household.executeBasket, flexible, funding, refundTo, feeFrom, elections]
      exact ⟨trivial, rfl⟩
    obtain ⟨household, report⟩ := same
      { a with contributions := a.contributionsIn month, withdrawals := a.withdrawals.filter (h.makes plans month a) }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cases dated : a.date.toMonth = month <;> simp [Action.contributionsIn, dated])
      (by rw [List.filter_filter]; exact List.filter_congr fun w _ => by simp [Household.makes])
    have field := fun {β : Type} (f : Reported Jurisdiction Person Account Item → β) => (congrArg f report).symm
    exact ⟨household.symm, field (·.changes), field (·.realized), field (·.essentials), field (·.flexible),
      field (·.paid), field (·.taxes), field (·.contributed), field (·.withdrawn), field (·.withheld)⟩
  have traded : (h.executeBasket law identical month o.quote o.permissions plans a o.counted) = none := by
    simpa [step] using refused
  have empty : (h.executeBasket law identical month o.quote o.permissions plans
      { a with sells := [], buys := [], transfers := [], fee := 0 } o.counted).getD (h, []) = (h, []) := by
    by_cases dated : a.date.toMonth = month <;>
      simp [Household.executeBasket, Household.rebalance, Rebalance.allowed, dated, Household.trade,
        Household.priced, Books.runTrades, Household.routes, Books.run, Household.spend, Books.fundBy, Books.fund_zero]
  have contributions : ({ a with sells := [], buys := [], transfers := [], fee := 0 } : Action Jurisdiction Account Security Election).contributionsIn month =
    a.contributionsIn month := rfl
  have makes : h.makes plans month { a with sells := [], buys := [], transfers := [], fee := 0 } = h.makes plans month a := rfl
  have day : ({ a with sells := [], buys := [], transfers := [], fee := 0 } : Action Jurisdiction Account Security Election).day month = a.day month := rfl
  simp only [step, traded, empty, contributions, makes, day, Option.getD_none, and_self, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

omit [FinEnum Person] in
/-- **Plans stay out of funding orders.** The step pays the month's spending
and tax from the action's funding order without the plans it names
(`FundingOrder.skip`), the rest in their order; so every plan keeps its cash
through the spending and the tax payments, and pays out only by the
withdrawals the household orders. A refund goes to the account the action
names (`Action.refundTo`), and only there. -/
theorem step_plans :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let order := h.funding plans a.funding
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
    let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
    let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
    let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
    let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    (∀ account, account ∈ (h.funding plans a.funding).accounts ↔
      account ∈ a.funding.accounts ∧ h.isPlan plans account = false) ∧
      ∀ account, h.isPlan plans account = true →
        (account ≠ a.refundTo → first.1.books.holdings.cash account = income.1.books.holdings.cash account) ∧
          spent.1.books.holdings.cash account = first.1.books.holdings.cash account := by
  intro assessed known early order traded basket given taken income later withheld dues first spent
  have out : ∀ account, h.isPlan plans account = true → account ∉ (h.funding plans a.funding).accounts :=
    fun account plan mem => by
      have := ((FundingOrder.mem_skip _ _ _).mp mem).2
      simp_all
  refine ⟨fun account => FundingOrder.mem_skip _ _ _, fun account plan => ⟨fun ne => ?_, ?_⟩⟩
  · exact (Household.payTax_moved order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) a.refundTo (h.owed + (dues.map (·.amount)).sum) income.1).2.2.2.2.2.2.2.2.2
      account (out account plan) ne
  · exact Household.spendFrom_reserved first.1 order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) (h.plan.essentials month + a.flexible) a.spending account (out account plan)

omit [FinEnum Person] [FinEnum Account] in
/-- **Every withdrawal the step makes meets its minimum.** The withdrawals the
step makes of an action are those it does not refuse (`step_refused`,
`step_refused_unchanged`), and each withholds toward each country at least
what that country requires of a withdrawal of its gross from its plan
(`Plans.minimum`). -/
theorem step_minimum :
    ∀ w ∈ a.withdrawals.filter (h.makes plans month a), ∀ j,
      plans.minimum (h.books.holdings.wrapper w.plan) w.amount j ≤ w.toward j :=
  fun w mem => ((Household.makes_iff h plans month a w).mp (List.mem_filter.mp mem).2).2.2

/-- **Spending is dated on the action's day.** Each payment the month's
spending reports is dated the action's day in the month (`Action.day`), the
day its contributions and withdrawals are made, after them; so what they
deposit that day, and the income dated by it, pays for it, and each account's
worth just before the spending counts what they deposited. -/
theorem step_spending_day :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let order := h.funding plans a.funding
    let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
    let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
    let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
    let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections)
      h.demanded withheld
    let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let drawn := first.1.drawn (Item := Item) (o.quote (a.day month)) (a.day month) spent.2.1
    (∀ p ∈ drawn, p.date = a.day month) ∧ (∀ p ∈ drawn, p ∈ (step plans identical assess month law before h a o).2.paid) ∧
      (a.day month).toMonth = month ∧ (a.date.toMonth = month → a.day month = a.date) := by
  intro assessed known early order traded basket given taken income later withheld dues first spent drawn
  refine ⟨fun p mem => ?_, fun p mem => ?_, Action.day_toMonth a month⟩
  · obtain ⟨op, -, found⟩ := List.mem_flatMap.mp mem
    cases op <;> simp only [List.not_mem_nil, List.mem_map] at found
    obtain ⟨_, -, rfl⟩ := found
    rfl
  · simp only [step, List.mem_append]
    exact Or.inl (Or.inl (Or.inr mem))

/-- **The household changes only as its parts change it.** Facts change only
by life events: after the month they are as the month's events leave them,
one after another. No heirs change, and no account's wrapper; and only a death
changes how an account is held (`Household.die_spec`), so a month with no
death leaves every holding as it was. -/
theorem step_household :
    let after := (step plans identical assess month law before h a o).1
    after.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ after.heirs = h.heirs ∧ after.plan = h.plan ∧
      after.books.holdings.wrapper = h.books.holdings.wrapper ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → after.books.holdings.holding = h.books.holdings.holding) := by
  obtain ⟨⟨⟨_, ran, -⟩, -, -, -, plan⟩, -, -, facts, heirs, holding, -⟩ :=
    step_taxed plans identical assess month law before h a o
  exact ⟨facts, heirs, plan, Books.wrapper_run _ _ _ _ ran, holding⟩

/-- **A forbidden security never enters.** After the month the household
forbids what it did, and holds no more shares of a forbidden security than it
did: a basket that would acquire one is refused, and income, spending, life
events, settling and the tax acquire nothing. -/
theorem step_forbidden :
    let after := (step plans identical assess month law before h a o).1
    after.plan = h.plan ∧
      after.books.holdings.sharesOf after.plan.forbidden ≤ h.books.holdings.sharesOf h.plan.forbidden := by
  obtain ⟨⟨⟨_, ran, -⟩, inside, -, -, forbidden⟩, -⟩ := step_taxed plans identical assess month law before h a o
  have plan : (step plans identical assess month law before h a o).1.plan = h.plan := forbidden
  refine ⟨plan, ?_⟩
  rw [plan]
  exact Books.sharesOf_run _ _ _ _ ran _ fun op mem => inside op mem

/-- **The household keeps every payment reported.** -/
theorem step_kept : (step plans identical assess month law before h a o).1.paid = h.paid ++ (step plans identical assess month law before h a o).2.paid :=
  rfl

/-! ## The end of a horizon -/

/-- **What `h` holds that could pay**, at `price`: each account's worth, a plan's
less what each country requires its payer to withhold of it (`Plans.minimum`). -/
def Household.resources (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (plans : Plans Jurisdiction Wrapper) (price : Security → ℕ) : ℕ :=
  ((FinEnum.toList Account).map fun account =>
    let w := h.worth price account
    if h.isPlan plans account then
      w - ((FinEnum.toList Jurisdiction).map (plans.minimum (h.books.holdings.wrapper account) w)).sum
    else w).sum

/-- **What is left owing at the end of a horizon**: at the end everything owed
is owed. Each year not yet assessed, the last month's and the year before it
if that was not either, is assessed early as if it ended with the month, the
year before first; each
country's balance for it, and for the year before if that was assessed but
its balance has not yet fallen due (`Laws.balances`: its due day is after the
last month), is dated the first day after; and what of those balances, net,
what the household holds cannot pay (`unpaid`). What it carried unpaid
(`Household.owed`) was reported unpaid when it was first left so, and is not
counted again: the instalments are already taken off the balances as they
were demanded, and the household pays it first from what it holds,
so only what is left of its resources (`Household.resources`) meets the
balances. -/
structure Ending (Jurisdiction Carry : Type) where
  assessed : List (TaxYear × Assessed Jurisdiction Carry)
  balances : List (TaxDue Jurisdiction)
  unpaid : ℕ

/-- **The household the end of a horizon assesses its last year on**: `h`, but
while no country has assessed the year before (a run ending in January, or in
February before that year's assessment), carrying what the year before's
assessment, under its law `before` and the ending's `elections`, carries out of
it: the ending settles the year before first. Until the year before is assessed,
in February, the household's carry (`Household.carried`) is the one into the
year before, which the last year would otherwise read stale. For instance, a
loss of $10,000 carried into 2030 and used up by a gain of $10,000 that year
leaves nothing to carry into 2031; with another gain of $10,000 in January 2031
and the run ending in that month, the last year read on the stale carry would
net the January gain against the $10,000 loss and leave it untaxed, while the
year's tax on the gain is not nothing. -/
def Household.atEnd (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates)
    (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (elections : Election) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry :=
  if (FinEnum.toList Jurisdiction).all fun j => (h.assessed j month.taxYear.before).isNone then
    { h with carried := (assess _ before h elections).carried }
  else h

/-- **The end of a horizon** after `month`, the last: at `price`, the quote of the
first day after it, with the `elections` the household would make; the last year
assessed on the carry the year before leaves it (`Household.atEnd`). -/
def ending (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates)
    (plans : Plans Jurisdiction Wrapper) (month : Month)
    (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (elections : Election) : Ending Jurisdiction Carry :=
  let unassessed := fun year => (FinEnum.toList Jurisdiction).all fun j => (h.assessed j year).isNone
  let assessed :=
    (if unassessed month.taxYear.before then [(month.taxYear.before, assess _ before h elections)] else []) ++
    (if unassessed month.taxYear then
      [(month.taxYear, assess _ law (h.atEnd assess month before elections) elections)] else [])
  let balance := fun j year (a : Assessment) =>
    (⟨j, year, (month + 1).first, true, (a.due : ℤ) - a.refund -
      paidOnAccount h.demanded h.withheld j year⟩ : TaxDue Jurisdiction)
  let pending := (FinEnum.toList Jurisdiction).filterMap fun j =>
    (h.assessed j month.taxYear.before).bind fun a =>
      if (month + 1).first.days ≤ ((before j).paying.due.on month.taxYear.before).days then
        some (balance j month.taxYear.before a)
      else none
  let balances := (assessed.flatMap fun (year, r) => (FinEnum.toList Jurisdiction).map fun j =>
    balance j year (r.tax j)) ++ pending
  let carried : ℕ := h.owed
  ⟨assessed, balances, ((balances.map (fun d : TaxDue Jurisdiction => d.amount)).sum - ((h.resources plans price : ℤ) - carried).toNat).toNat⟩

omit [FinEnum Person] in
/-- **What is left unpaid is at most what is owed.** -/
theorem ending_unpaid_le (price : Security → ℕ) (elections : Election) :
    (ending assess plans month law before h price elections).unpaid ≤
      ((ending assess plans month law before h price elections).balances.map fun d : TaxDue Jurisdiction => d.amount).sum.toNat := by
  simp only [ending]
  omega

omit [FinEnum Person] in
/-- **What is held covers what is owed**: if what was carried and the balances
together are within what the household holds, nothing is left unpaid. -/
theorem ending_covered (price : Security → ℕ) (elections : Election)
    (covered : (h.owed : ℤ) +
      ((ending assess plans month law before h price elections).balances.map fun d : TaxDue Jurisdiction => d.amount).sum ≤ h.resources plans price) :
    (ending assess plans month law before h price elections).unpaid = 0 := by
  simp only [ending] at covered ⊢
  omega

/-! ## Over a whole run -/

namespace Run

variable (law : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year)
  (policy : Policy (Laws Jurisdiction Person Wrapper Status Rates) (Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (Outside Jurisdiction Person Account Security Wrapper Status Rates Item)
    (Action Jurisdiction Account Security Election) (Reported Jurisdiction Person Account Item))
  (start : Month) (opening : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (scenario : Scenario (Outside Jurisdiction Person Account Security Wrapper Status Rates Item))

/-- **The end of a run** of `months + 1` months: after its last month, at the
quote of the first day after it, with the elections the policy would make. -/
def ending (months : ℕ) : Ending Jurisdiction Carry :=
  let now := soFar (step plans identical assess) Outside.enact law policy start opening scenario (months + 1)
  let last := start + months
  Merrillfront.ending assess plans last (now.law last.taxYear) (now.law last.taxYear.before) now.household
    ((scenario months).quote (last + 1).first) (policy now).elections

/-- **The books balance over a whole run.** For any policy and any scenario,
each country's cash plus every member's cost there at the start of month `t`
is the opening's, moved by what every month before it reported: what it
stepped up and realized, less what it denied and the spending paid. -/
theorem balances [Fintype Person] (t : ℕ) (j : Jurisdiction) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    (now.books.holdings.totalCash : ℤ) + ∑ member, ((now.books.records j member).basis : ℤ)
      = opening.books.holdings.totalCash + ∑ member, ((opening.books.records j member).basis : ℤ)
        + ∑ i ∈ Finset.range t, (path (step plans identical assess) Outside.enact law policy start opening scenario i).report.net j := by
  induction t with
  | zero => simp [soFar]
  | succ t ih =>
    obtain ⟨state, next, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    simp only at ih ⊢
    rw [Finset.sum_range_succ, next, report, ← add_assoc, ← ih, ← state]
    exact step_balances plans identical assess _ _ _ _ _ _ j

/-- **The plan stays the opening's.** For any policy and any scenario, the
household at the start of every month has the opening's plan. -/
theorem plan (t : ℕ) : (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household.plan
    = opening.plan := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨state, next, -⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    rw [next, ← ih, ← state]
    exact (step_household plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household
      _ _).2.2.1

/-- **No policy can change the essentials due.** For any policy and any
scenario, the essentials due in month `t`, paid or left unpaid, are what the
opening's plan sets for that month. -/
theorem essentials (t : ℕ) :
    (path (step plans identical assess) Outside.enact law policy start opening scenario t).report.essentials.due
      = opening.plan.essentials (start + t) := by
  obtain ⟨state, -, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
  rw [report, (step_paid plans identical assess _ _ _ _ _ _).1, state, plan]

/-- **No month holds a forbidden security**, if the opening holds none: for
any policy and any scenario, the household at the start of every month
forbids what the opening forbids and holds no shares of it. -/
theorem forbidden (t : ℕ) (clean : opening.books.holdings.sharesOf opening.plan.forbidden = 0) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    now.plan = opening.plan ∧ now.books.holdings.sharesOf now.plan.forbidden = 0 := by
  induction t with
  | zero => exact ⟨rfl, clean⟩
  | succ t ih =>
    obtain ⟨state, next, -⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    simp only at ih ⊢
    rw [next]
    rw [← state] at ih
    obtain ⟨same, fewer⟩ := step_forbidden plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household _ _
    exact ⟨same.trans ih.1, by omega⟩

/-- **Each member's record is every month's realized gains.** For any policy
and any scenario, each member's record in each country at the start of month
`t` is the opening's, followed by each month's realized gains as that month
reported them. -/
theorem recorded (t : ℕ) (j : Jurisdiction) (member : Person) :
    (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household.register.realized j member
      = opening.register.realized j member
        ++ (List.range t).flatMap fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report.realized j member := by
  induction t with
  | zero => simp [soFar]
  | succ t ih =>
    obtain ⟨state, next, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    obtain ⟨_, -, -, -, -, -, each, -⟩ := step_books plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household _ _
    rw [List.range_succ, List.flatMap_append, next, (each j member).1, ← report, state, ih]
    simp

/-- **Each member's sales are every month's reported sales.** For any policy
and any scenario, each member's sales kept at the start of month `t` are the
opening's, followed by each month's, as that month reported them. -/
theorem soldSoFar (t : ℕ) (member : Person) :
    (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household.register.sold member
      = opening.register.sold member
        ++ (List.range t).flatMap fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report.sold member := by
  induction t with
  | zero => simp [soFar]
  | succ t ih =>
    obtain ⟨state, next, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    obtain ⟨_, -, -, -, -, -, -, each⟩ := step_books plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household _ _
    rw [List.range_succ, List.flatMap_append, next, each member, ← report, state, ih]
    simp

/-- **Every payment is every month's reported payments.** For any policy and
any scenario, the payments the household keeps at the start of month `t` are
the opening's, followed by each month's, as that month reported them. -/
theorem paid (t : ℕ) :
    (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household.paid
      = opening.paid ++ (List.range t).flatMap fun i =>
          (path (step plans identical assess) Outside.enact law policy start opening scenario i).report.paid := by
  induction t with
  | zero => simp [soFar]
  | succ t ih =>
    obtain ⟨state, next, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    rw [List.range_succ, List.flatMap_append, next, step_kept, ← report, state, ih]
    simp

/-- **Every due is every month's reported dues.** For any policy and any scenario, the dues toward
each country's tax the household keeps at the start of month `t`, and the amounts withheld toward it,
are the opening's, followed by each month's, as that month reported them. So what was paid on account
of a year's tax by then is what the opening and every month reported demanded of its instalments and
withheld toward it. -/
theorem demanded (t : ℕ) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    let reported := fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report
    now.demanded = opening.demanded ++ (List.range t).flatMap (fun i => (reported i).taxes) ∧
      now.withheld = opening.withheld ++ (List.range t).flatMap fun i => (reported i).withheld := by
  induction t with
  | zero => simp [soFar]
  | succ t ih =>
    obtain ⟨state, next, report⟩ := path_step (step plans identical assess) Outside.enact law policy start opening scenario t
    simp only at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, next, (step_taxKept _ _ _ _ _ _ _ _ _).1,
      (step_taxKept _ _ _ _ _ _ _ _ _).2, ← report, state, ih.1, ih.2]
    simp

/-- **What a country taxes of each person is read from the run's record.** For
any policy and any scenario, what any law for any tax year (the opening's, the
one in force at any month, or any other) taxes of a person's record in a
country at the start of month `t`, as it reads their facts `f`, is what it
taxes of the opening's record, plus what it taxes of each month's realized
gains, as reported; and nothing at all if it does not tax them. -/
theorem taxed {R : Type} (t : ℕ) (j : Jurisdiction) (member : Person) {year : TaxYear}
    (u : TaxTreatment year Person Wrapper Status R) (f : Facts Person Status) :
    u.taxedOf opening.books.holdings.wrapper f
        ((soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household.register.realized j member)
      = u.taxedOf opening.books.holdings.wrapper f (opening.register.realized j member)
        + ∑ i ∈ Finset.range t, u.taxedOf opening.books.holdings.wrapper f
          ((path (step plans identical assess) Outside.enact law policy start opening scenario i).report.realized j member) := by
  unfold TaxTreatment.taxedOf
  split
  · rw [recorded]
    induction t with
    | zero => simp [TaxTreatment.taxed]
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ← add_assoc, ← ih]
      simp [TaxTreatment.taxed, add_assoc]
  · simp

end Run

end Merrillfront

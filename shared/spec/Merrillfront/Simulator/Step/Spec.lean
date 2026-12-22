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
if that year was not assessed, less what was paid on account of its year
before the month (`paid`) and, if its law counts it, what was `withheld`
toward the year by the day; what is still owed of earlier instalments
(`owed`) counts as demanded. -/
def Laws.instalments (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (owed : List (TaxDue Jurisdiction)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).flatMap fun j =>
    let due : TaxYear → Paying → List (TaxDue Jurisdiction) := fun year paying =>
      (Paying.owing year ((assessed j year.before).elim 0 (·.base))
          (fun day => TaxPaid.onAccount paid j year + TaxDue.onAccount owed j year +
            if paying.countsWithheld then Withheld.toward (withheld.filter (·.date.days ≤ day.days)) j year else 0)
          paying.instalments 0).filterMap fun (day, amount) =>
        if day.toMonth = month then some ⟨j, year, day, false, amount⟩ else none
    due month.taxYear.before (before j).paying ++ due month.taxYear (law j).paying

/-- **The balances due in `month`**, of each country's tax for the year
before, under its law `before`: once the year is assessed (`now`), in the
month of its due day, or in the month it is assessed if that is later, and
not again (`was`, as the month began). The balance is the year's tax less
what it refunds and what was paid on account of it, its instalments `paid`
and what was `withheld` toward it (`paidOnAccount`), negative if the country
refunds, less what is still owed on account (`owed`); it is dated its due
day, or the day of the assessment. -/
def Laws.balances (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (owed : List (TaxDue Jurisdiction)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).filterMap fun j =>
    let day := (before j).paying.due.on month.taxYear.before
    (now j month.taxYear.before).bind fun a =>
      if day.days < (month + 1).first.days ∧ ¬ ((was j month.taxYear.before).isSome ∧ day.days < month.first.days) then
        some ⟨j, month.taxYear.before, if month.first.days ≤ day.days then day else month.first, true,
          (a.due : ℤ) - a.refund - paidOnAccount paid withheld j month.taxYear.before - TaxDue.onAccount owed j month.taxYear.before⟩
      else none

/-- **The month's fresh dues**: the instalments (`Laws.instalments`) and the
balances (`Laws.balances`), the balances reckoned with this month's
instalments, and what was `owed`, counted as demanded. -/
def Laws.dues (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (owed : List (TaxDue Jurisdiction)) : List (TaxDue Jurisdiction) :=
  let instalments := Laws.instalments month law before now paid withheld owed
  instalments ++ Laws.balances month before was now paid withheld (owed ++ instalments)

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
(`Action.day`) first; the month's tax payments, each on its day, paid first out of
the income just deposited (each account it was deposited into, in the order it was paid, gives what it
holds above what it held before it, `Household.spendFrom`) and then from the funding order, what is not
paid left unpaid: first what was carried unpaid from the
months before, then the fresh dues dated on or before that day, each
country's instalments whose days are in the month (`Laws.instalments`) and
each balance due in it (`Laws.balances`), a balance refunded deposited
(`Laws.dues`); the spending, essentials and flexible together, paid the same way, what is paid
going to essentials first, on that day; the rest of the month's income, so it
pays for the next month's spending; the rest of the month's tax payments; each life
event; and the settling on the first day of the next month. What a payment
leaves unpaid is carried to the next month, dated its first day. The
report gives what the whole month did to each member's record, each gain
realized, each kind of spending and each tax payment, paid and left unpaid,
what was carried and paid again, and each payment to or from each person,
which the household keeps. -/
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
    let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
    let first := income.1.payTaxesFrom order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.owed ++ dues.filter (early ·.date))
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let second := received.1.payTaxes order o.quote (dues.filter (!early ·.date))
    let died := second.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    let arrears := first.2.2.2.take h.owed.length
    let taxes := first.2.2.2.drop h.owed.length ++ second.2.2.2
    let paid := given.2.2.1 ++ taken.2.2.1 ++ income.2.2.1 ++ first.2.2.1 ++
      first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++
      received.2.2.1 ++ second.2.2.1
    let spending := h.plan.essentials month + a.flexible - spent.2.2
    let history := basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
      second.2.1 ++ died.2 ++ settled.2
    ({ settled.1 with
        paid := h.paid ++ paid, carried := (assessed.map fun r => r.carried).getD h.carried, assessed := known,
        taxPaid := h.taxPaid ++ (arrears ++ taxes), owed := (arrears ++ taxes).filterMap (TaxPaid.left (month + 1).first), withheld },
      ⟨((h.books.run history).map (·.2)).getD 0,
        fun j member => (settled.1.register.realized j member).drop (h.register.realized j member).length,
        ⟨min (h.plan.essentials month) spending, h.plan.essentials month - min (h.plan.essentials month) spending⟩,
        ⟨spending - min (h.plan.essentials month) spending, a.flexible - (spending - min (h.plan.essentials month) spending)⟩,
        ⟨traded.isNone, if a.date.toMonth = month then [] else a.contributions,
          a.withdrawals.filter (!h.makes plans month a ·)⟩,
        paid, taxes, given.2.2.2, taken.2.2.2.2, if traded.isSome then a.fee else 0,
        taken.2.2.2.1 ++ income.2.2.2 ++ received.2.2.2, arrears,
        fun j => (history.map (Books.Op.received j)).sum⟩)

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

/-- The month's parts, one after another, up to the settling: the tax first
paid before the spending, then after it. -/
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
    let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
    let first := income.1.payTaxesFrom order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.owed ++ dues.filter (early ·.date))
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let second := received.1.payTaxes order o.quote (dues.filter (!early ·.date))
    let died := second.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    Household.Moved h settled.1 (basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
          second.2.1 ++ died.2 ++ settled.2)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (income.2.1.map Books.Op.deposited).sum +
          (first.2.2.2.map (·.refunded)).sum + (received.2.1.map Books.Op.deposited).sum + (second.2.2.2.map (·.refunded)).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + (first.2.2.2.map (·.spent.paid)).sum +
          (h.plan.essentials month + a.flexible - spent.2.2) + (second.2.2.2.map (·.spent.paid)).sum) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧
      settled.1.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ settled.1.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → settled.1.books.holdings.holding = h.books.holdings.holding) ∧
      first.2.2.2.map (·.owed) = h.owed ++ dues.filter (early ·.date) ∧
      second.2.2.2.map (·.owed) = dues.filter (!early ·.date) ∧
      (∀ p ∈ first.2.2.2 ++ second.2.2.2, p.spent.due = p.owed.amount.toNat ∧
        (order.accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
      (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum = (income.2.2.1.map Payment.paidIn).sum ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro assessed known early order traded basket given taken income later withheld dues first spent received second died settled
  obtain ⟨moved₁, facts₁, heirs₁, holding₁⟩ := basket_moved plans identical month law h a o
  obtain ⟨moved₀, -, facts₀, heirs₀, holding₀⟩ := Household.contribute_moved a.date (a.contributionsIn month) basket.1
  obtain ⟨moved₆, net, -, paidIn, facts₆, heirs₆, holding₆⟩ :=
    Household.withdraw_moved (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a)) given.1
  obtain ⟨moved₈, gross₈, facts₈, heirs₈, holding₈⟩ := Household.receive_moved taken.1 (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
  obtain ⟨moved₇, -, -, holding₇, -, facts₇, heirs₇, owed₇, each₇, -⟩ :=
    Household.payTaxesFrom_moved order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) (h.owed ++ dues.filter (early ·.date)) income.1
  obtain ⟨moved₂, le, facts₂, heirs₂, holding₂⟩ := first.1.spendFrom_moved order taken.1.books.holdings.cash
    (Household.sourcesOf income.2.1) (Household.sourcesOf_nodup _) (h.plan.essentials month + a.flexible) a.spending
  obtain ⟨moved₃, gross, facts₃, heirs₃, holding₃⟩ := Household.receive_moved spent.1 later.1 later.2
  obtain ⟨moved₉, -, -, holding₉, -, facts₉, heirs₉, owed₉, each₉⟩ :=
    Household.payTaxes_moved order o.quote (dues.filter (!early ·.date)) received.1
  obtain ⟨moved₄, facts₄, heirs₄, holding₄⟩ := Household.liveAll_moved law o.quote o.counted o.events second.1
  obtain ⟨moved₅, facts₅, heirs₅, holding₅⟩ := died.1.settle_moved law identical (month + 1).first
  replace moved₇ : Household.Moved income.1 first.1 first.2.1 (first.2.2.2.map (·.refunded)).sum
    (first.2.2.2.map (·.spent.paid)).sum := moved₇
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
  replace moved₉ : Household.Moved received.1 second.1 second.2.1 (second.2.2.2.map (·.refunded)).sum
    (second.2.2.2.map (·.spent.paid)).sum := moved₉
  replace moved₄ : Household.Moved second.1 died.1 died.2 0 0 := moved₄
  replace moved₈ : Household.Moved taken.1 income.1 income.2.1 (income.2.1.map Books.Op.deposited).sum 0 := moved₈
  replace gross₈ : (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum =
    (income.2.2.1.map Payment.paidIn).sum := gross₈
  refine ⟨by
      refine (((((((((moved₁.trans moved₀).trans moved₆).trans moved₈).trans moved₇).trans moved₂).trans moved₃).trans
        moved₉).trans moved₄).trans moved₅).congr ?_ ?_ <;> omega,
    le, ?_, heirs₅.trans (heirs₄.trans (heirs₉.trans (heirs₃.trans (heirs₂.trans (heirs₇.trans (heirs₈.trans
      (heirs₆.trans (heirs₀.trans heirs₁)))))))), fun none => ?_, owed₇, owed₉, ?_, gross₈, gross, net, paidIn⟩
  · rw [facts₅, facts₄, facts₉, facts₃, facts₂, facts₇, facts₈, facts₆, facts₀, facts₁]
  · rw [holding₅, holding₄ none, holding₉, holding₃, holding₂, holding₇, holding₈, holding₆, holding₀, holding₁]
  · intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · exact each₇ p mem
    · exact each₉ p mem

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [FinEnum Person] [FinEnum Account] in
theorem Laws.instalments_balance (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (owed : List (TaxDue Jurisdiction)) :
    ∀ d ∈ Laws.instalments month law before assessed paid withheld owed, d.balance = false := by
  intro d mem
  simp only [Laws.instalments, List.mem_flatMap, List.mem_append, List.mem_filterMap] at mem
  obtain ⟨j, -, (⟨⟨day, amount⟩, -, is⟩ | ⟨⟨day, amount⟩, -, is⟩)⟩ := mem <;> simp only at is <;> split at is <;>
    cases is <;> rfl

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [FinEnum Person]
  [FinEnum Account] in
theorem Laws.balances_balance (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (owed : List (TaxDue Jurisdiction)) :
    ∀ d ∈ Laws.balances month before was now paid withheld owed, d.balance = true := by
  intro d mem
  simp only [Laws.balances, List.mem_filterMap, Option.bind_eq_some_iff] at mem
  obtain ⟨j, -, x, -, is⟩ := mem
  split at is <;> cases is
  rfl

omit [FinEnum Jurisdiction] in
theorem TaxPaid.onAccount_append (ps qs : List (TaxPaid Jurisdiction)) (j : Jurisdiction) (year : TaxYear) :
    TaxPaid.onAccount (ps ++ qs) j year = TaxPaid.onAccount ps j year + TaxPaid.onAccount qs j year := by
  simp [TaxPaid.onAccount, List.filter_append]

omit [FinEnum Jurisdiction] in
theorem TaxDue.onAccount_append (xs ys : List (TaxDue Jurisdiction)) (j : Jurisdiction) (year : TaxYear) :
    TaxDue.onAccount (xs ++ ys) j year = TaxDue.onAccount xs j year + TaxDue.onAccount ys j year := by
  simp [TaxDue.onAccount, List.filter_append]

omit [FinEnum Jurisdiction] in
/-- What is owed on account is the same split in two by any test. -/
theorem TaxDue.onAccount_split (xs : List (TaxDue Jurisdiction)) (q : TaxDue Jurisdiction → Bool) (j : Jurisdiction)
    (year : TaxYear) :
    TaxDue.onAccount (xs.filter q) j year + TaxDue.onAccount (xs.filter fun d => !q d) j year = TaxDue.onAccount xs j year := by
  induction xs with
  | nil => simp [TaxDue.onAccount]
  | cons d rest ih =>
    simp only [TaxDue.onAccount] at ih ⊢
    by_cases c : q d = true <;> by_cases e : (d.jurisdiction = j ∧ d.year = year ∧ d.balance = false) <;>
      simp [c, e] at ih ⊢ <;> omega

omit [FinEnum Jurisdiction] in
/-- A balance is not owed on account. -/
theorem TaxDue.onAccount_balances (xs : List (TaxDue Jurisdiction)) (balances : ∀ d ∈ xs, d.balance = true) (j : Jurisdiction)
    (year : TaxYear) : TaxDue.onAccount xs j year = 0 := by
  unfold TaxDue.onAccount
  rw [List.filter_eq_nil_iff.mpr (fun d mem => by simp [balances d mem])]
  rfl

omit [FinEnum Jurisdiction] in
/-- What was paid on account is read from the instalments alone. -/
theorem TaxPaid.onAccount_filter (ps : List (TaxPaid Jurisdiction)) (j : Jurisdiction) (year : TaxYear) :
    TaxPaid.onAccount (ps.filter (!·.owed.balance)) j year = TaxPaid.onAccount ps j year := by
  unfold TaxPaid.onAccount
  rw [List.filter_filter]
  congr 2
  exact List.filter_congr fun p _ => by cases p.owed.balance <;> simp

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- Instalments, then balances: the instalments are the payments that are not
a balance, and the balances those that are. -/
theorem TaxPaid.split {xs ys : List (TaxPaid Jurisdiction)} (instalments : ∀ p ∈ xs, p.owed.balance = false)
    (balances : ∀ p ∈ ys, p.owed.balance = true) :
    (xs ++ ys).filter (!·.owed.balance) = xs ∧ (xs ++ ys).filter (·.owed.balance) = ys := by
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using instalments),
    List.filter_eq_nil_iff.mpr (by simpa using balances), List.filter_eq_nil_iff.mpr (by simpa using instalments),
    List.filter_eq_self.mpr (by simpa using balances)]
  simp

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
    let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
    let first := income.1.payTaxesFrom order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.owed ++ dues.filter (early ·.date))
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let second := received.1.payTaxes order o.quote (dues.filter (!early ·.date))
    let died := second.1.liveAll law o.quote o.counted o.events
    let settled := died.1.settle law identical (month + 1).first
    let arrears := first.2.2.2.take h.owed.length
    let taxes := first.2.2.2.drop h.owed.length ++ second.2.2.2
    let after := (step plans identical assess month law before h a o).1
    let r := (step plans identical assess month law before h a o).2
    Household.Moved h after (basket.2 ++ given.2.1 ++ taken.2.1 ++ income.2.1 ++ first.2.1 ++ spent.2.1 ++ received.2.1 ++
          second.2.1 ++ died.2 ++ settled.2)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (income.2.1.map Books.Op.deposited).sum +
          (first.2.2.2.map (·.refunded)).sum + (received.2.1.map Books.Op.deposited).sum + (second.2.2.2.map (·.refunded)).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + (first.2.2.2.map (·.spent.paid)).sum +
          (h.plan.essentials month + a.flexible - spent.2.2) + (second.2.2.2.map (·.spent.paid)).sum) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧ after.register = settled.1.register ∧
      after.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ after.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → after.books.holdings.holding = h.books.holdings.holding) ∧
      arrears.map (·.owed) = h.owed ∧ taxes.map (·.owed) = dues.filter (early ·.date) ++ dues.filter (!early ·.date) ∧
      (∀ p ∈ arrears ++ taxes, p.spent.due = p.owed.amount.toNat ∧
        (order.accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
      arrears ++ taxes = first.2.2.2 ++ second.2.2.2 ∧ after.withheld = withheld ∧
      (r.paid.map Payment.paidIn).sum = (income.2.2.1.map Payment.paidIn).sum + (received.2.2.1.map Payment.paidIn).sum ∧
      r.refunded = (first.2.2.2.map (·.refunded)).sum + (second.2.2.2.map (·.refunded)).sum ∧
      r.taxPaid = (first.2.2.2.map (·.spent.paid)).sum + (second.2.2.2.map (·.spent.paid)).sum + (r.withheld.map (·.amount)).sum ∧
      (r.withheld.map (·.amount)).sum =
        (taken.2.2.2.1.map (·.amount)).sum + (income.2.2.2.map (·.amount)).sum + (received.2.2.2.map (·.amount)).sum ∧
      r.essentials.paid + r.flexible.paid = h.plan.essentials month + a.flexible - spent.2.2 ∧
      r.fee = (if traded.isSome then a.fee else 0) ∧ r.contributed = given.2.2.2 ∧ r.withdrawn = taken.2.2.2.2 ∧
      (income.2.1.map Books.Op.deposited).sum + (income.2.2.2.map (·.amount)).sum = (income.2.2.1.map Payment.paidIn).sum ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro assessed known early order traded basket given taken income later withheld dues first spent received second died settled arrears taxes after r
  obtain ⟨moved, le, facts, heirs, holding, owed₁, owed₂, each, gross₁, gross, net, drawn⟩ := step_moved plans identical assess month law before h a o
  have whole := moved.books (h₂ := after) rfl rfl rfl
  replace owed₁ : first.2.2.2.map (·.owed) = h.owed ++ dues.filter (early ·.date) := owed₁
  replace owed₂ : second.2.2.2.map (·.owed) = dues.filter (!early ·.date) := owed₂
  have split : arrears ++ taxes = first.2.2.2 ++ second.2.2.2 := by
    simp only [arrears, taxes, ← List.append_assoc, List.take_append_drop]
  have paidIs : r.paid = given.2.2.1 ++ taken.2.2.1 ++ income.2.2.1 ++ first.2.2.1 ++
      first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++
      received.2.2.1 ++ second.2.2.1 := rfl
  have g0 : (given.2.2.1.map Payment.paidIn).sum = 0 :=
    (Household.contribute_moved a.date (a.contributionsIn month) basket.1).2.1
  have f0 : (first.2.2.1.map Payment.paidIn).sum = 0 := Household.payTaxesFrom_paidIn _ _ _ _ _ _
  have s0 : (second.2.2.1.map Payment.paidIn).sum = 0 := Household.payTaxes_paidIn _ _ _ _
  have d0 : ((first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1).map Payment.paidIn).sum = 0 :=
    Household.drawn_paidIn _ _ _ _
  have c0 : ((first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1).map
      Payment.paidIn).sum = 0 := Household.cashGifts_paidIn _ _ _ _ _
  replace drawn : (taken.2.2.1.map Payment.paidIn).sum = 0 := drawn
  refine ⟨whole, le, rfl, facts, heirs, holding, ?_, ?_, split ▸ each, split, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
    gross₁, gross, net, drawn⟩
  · simp only [arrears, List.map_take, owed₁, List.take_left]
  · simp only [taxes, List.map_append, List.map_drop, owed₁, List.drop_left, owed₂]
  · rw [paidIs]
    simp only [List.map_append, List.sum_append]
    omega
  · show (((arrears ++ taxes).map (·.refunded)).sum) = _
    rw [split]; simp only [List.map_append, List.sum_append]
  · show ((arrears ++ taxes).map (·.spent.paid)).sum + (r.withheld.map (·.amount)).sum = _
    rw [split]; simp only [List.map_append, List.sum_append]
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
      ∀ j member, after.1.register.realized j member = h.register.realized j member ++ after.2.realized j member ∧
        ((after.2.realized j member).map (·.gain)).sum = (after.2.changes j member).gain := by
  obtain ⟨⟨⟨changes, ran, each⟩, inside, deposited, paid, -⟩, -, register, -, -, -, -, -, -, -, -, pays, refunded, taxPaid, withheld,
      essentials, fee, contributed, withdrawn, gross₁, gross, net, drawn⟩ :=
    step_taxed plans identical assess month law before h a o
  have changed : (step plans identical assess month law before h a o).2.changes = changes := by
    have : (step plans identical assess month law before h a o).2.changes = ((h.books.run _).map (·.2)).getD 0 := rfl
    rw [this, ran]
    rfl
  refine ⟨_, by rw [changed]; exact ran, inside, fun j => rfl, ?_, ?_, fun j member => ?_⟩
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

/-- **The household keeps every tax payment reported, and every amount
withheld**: what was carried, paid again, and the month's fresh dues; and what
of them is still owed. -/
theorem step_taxKept :
    (step plans identical assess month law before h a o).1.taxPaid =
        h.taxPaid ++ ((step plans identical assess month law before h a o).2.arrears ++
          (step plans identical assess month law before h a o).2.taxes) ∧
      (step plans identical assess month law before h a o).1.withheld =
        h.withheld ++ (step plans identical assess month law before h a o).2.withheld :=
  ⟨rfl, rfl⟩

/-- **What is carried is demanded again first, and what is still owed is
carried.** The payments of what was carried are those of what the household
owed, and what it owes after is what the month left unpaid of them and of its
own, each dated the first day of the next month. -/
theorem step_owed :
    let r := (step plans identical assess month law before h a o).2
    r.arrears.map (·.owed) = h.owed ∧
      (step plans identical assess month law before h a o).1.owed =
        (r.arrears ++ r.taxes).filterMap (TaxPaid.left (month + 1).first) := by
  intro r
  obtain ⟨-, -, -, -, -, -, arrears, -⟩ := step_taxed plans identical assess month law before h a o
  exact ⟨arrears, rfl⟩

/-- **Each tax payment is paid or reported unpaid, as the law schedules it.**
A month first pays what it carried, then each country's fresh dues: its
instalments whose days are in the month, then each balance due in it, as each
country's tax stands once the month has assessed the year before, if it does
(`Laws.assessing`), on the household as the month began, each read with what
was demanded on account before it and, as its law says, withheld at source
(`Laws.dues`). Those dated on or before the spending's day are paid before the
spending, the rest after it. Of each payment,
what was paid and what was left unpaid add up to what was due, and a balance
the country refunds is deposited whole, in the first account of the funding
order. Each country's tax for each year assessed changes only by the year the
month assesses, as the engine says, and so does what each person carries. -/
theorem step_tax :
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
    let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
    let r := (step plans identical assess month law before h a o).2
    let after := (step plans identical assess month law before h a o).1
    (∀ p ∈ r.arrears ++ r.taxes, p.spent.due = p.owed.amount.toNat ∧
      ((h.funding plans a.funding).accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
      r.taxes.map (·.owed) =
        (Laws.dues month law before h.assessed after.assessed h.taxPaid after.withheld h.owed).filter (early ·.date) ++
        (Laws.dues month law before h.assessed after.assessed h.taxPaid after.withheld h.owed).filter (!early ·.date) ∧
      after.assessed = Assessed.record month assessed h.assessed ∧
      after.carried = (assessed.map fun r => r.carried).getD h.carried := by
  intro assessed early r after
  obtain ⟨-, -, -, -, -, -, -, taxes, each, -⟩ := step_taxed plans identical assess month law before h a o
  exact ⟨each, taxes, rfl, rfl⟩

/-- **A year's withholding, instalments and balance make its tax, less what
it refunds.** In the month that pays country `j`'s balance for a year, what
was withheld at source toward that year's tax, plus every instalment the
household paid on account of it, plus what is still owed of them, plus the
balance, what was due of it less what was refunded, is the year's tax as
assessed less the tax of the year before it refunds. Instalments demanded this
month count as demanded: what was demanded on account replaces what was paid
on account at the month's end. -/
theorem step_balance (named : (h.funding plans a.funding).accounts ≠ []) :
    ∀ p ∈ (step plans identical assess month law before h a o).2.taxes, p.owed.balance = true →
      ∃ tax, (step plans identical assess month law before h a o).1.assessed p.owed.jurisdiction p.owed.year = some tax ∧
        (Withheld.toward (step plans identical assess month law before h a o).1.withheld p.owed.jurisdiction p.owed.year : ℤ) +
          TaxPaid.onAccount h.taxPaid p.owed.jurisdiction p.owed.year +
          TaxDue.onAccount (h.owed ++ (step plans identical assess month law before h a o).2.taxes.map (·.owed))
            p.owed.jurisdiction p.owed.year +
          p.spent.due - p.refunded = (tax.due : ℤ) - tax.refund := by
  intro p mem balance
  obtain ⟨each, taxes, known, -⟩ := step_tax plans identical assess month law before h a o
  have inDues : p.owed ∈ Laws.dues month law before h.assessed (step plans identical assess month law before h a o).1.assessed
      h.taxPaid (step plans identical assess month law before h a o).1.withheld h.owed := by
    have := List.mem_map_of_mem (f := (·.owed)) mem
    rw [taxes] at this
    rcases List.mem_append.mp this with m | m
    · exact (List.mem_filter.mp m).1
    · exact (List.mem_filter.mp m).1
  have listed : p.owed ∈ Laws.balances month before h.assessed (step plans identical assess month law before h a o).1.assessed
      h.taxPaid (step plans identical assess month law before h a o).1.withheld
      (h.owed ++ Laws.instalments month law before (step plans identical assess month law before h a o).1.assessed h.taxPaid
        (step plans identical assess month law before h a o).1.withheld h.owed) := by
    simp only [Laws.dues, List.mem_append] at inDues
    rcases inDues with m | m
    · have := Laws.instalments_balance month law before _ _ _ _ _ m
      rw [balance] at this
      cases this
    · exact m
  have sums : TaxDue.onAccount (h.owed ++ (step plans identical assess month law before h a o).2.taxes.map (·.owed))
        p.owed.jurisdiction p.owed.year =
      TaxDue.onAccount (h.owed ++ Laws.instalments month law before (step plans identical assess month law before h a o).1.assessed
        h.taxPaid (step plans identical assess month law before h a o).1.withheld h.owed) p.owed.jurisdiction p.owed.year := by
    rw [taxes, TaxDue.onAccount_append, TaxDue.onAccount_append,
      TaxDue.onAccount_split (Laws.dues month law before h.assessed (step plans identical assess month law before h a o).1.assessed
        h.taxPaid (step plans identical assess month law before h a o).1.withheld h.owed) (fun d => decide (d.date.days ≤ (a.day month).days))]
    simp only [Laws.dues, TaxDue.onAccount_append]
    rw [TaxDue.onAccount_balances _ (Laws.balances_balance month before _ _ _ _ _) _ _]
    omega
  obtain ⟨due, refunded⟩ := each p (List.mem_append_right _ mem)
  obtain ⟨owed, spent, refund⟩ := p
  simp only [Laws.balances, List.mem_filterMap, Option.bind_eq_some_iff] at listed
  obtain ⟨j, -, tax, found, is⟩ := listed
  split at is
  · cases is
    refine ⟨tax, found, ?_⟩
    simp only at due refunded sums ⊢
    generalize hA : (tax.due : ℤ) - tax.refund - paidOnAccount h.taxPaid
      (step plans identical assess month law before h a o).1.withheld j month.taxYear.before -
      TaxDue.onAccount (h.owed ++ Laws.instalments month law before (step plans identical assess month law before h a o).1.assessed
        h.taxPaid (step plans identical assess month law before h a o).1.withheld h.owed) j month.taxYear.before = A at due refunded
    have key := Int.toNat_sub_toNat_neg A
    rw [paidOnAccount] at hA
    rw [sums, due, refunded named]
    push_cast at hA ⊢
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
  let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
  let dues' := Laws.dues month law before h.assessed known' h.taxPaid withheld h.owed
  let rest := fun (ds : List (TaxDue Jurisdiction)) =>
    Household.afterIncome income.1 order o.quote o.counted taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending later.1 later.2
      law o.events identical (month + 1).first (h.owed ++ ds.filter (early ·.date)) (ds.filter (!early ·.date))
  have e : after.books = (rest dues).books ∧ after.register = (rest dues).register := ⟨rfl, rfl⟩
  have e' : after'.books = (rest dues').books ∧ after'.register = (rest dues').register := ⟨rfl, rfl⟩
  obtain ⟨c, books, register, -⟩ := Household.afterIncome_alike income.1 order o.quote o.counted taken.1.books.holdings.cash
    (Household.sourcesOf income.2.1) (Household.sourcesOf_nodup _) (h.plan.essentials month + a.flexible)
    a.spending later.1 later.2 law o.events identical (month + 1).first (h.owed ++ dues.filter (early ·.date))
    (h.owed ++ dues'.filter (early ·.date)) (dues.filter (!early ·.date)) (dues'.filter (!early ·.date))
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
        x.flexible = a.flexible → x.funding = a.funding → x.elections = a.elections →
        x.contributionsIn month = a.contributionsIn month →
        x.withdrawals.filter (h.makes plans month x) = a.withdrawals.filter (h.makes plans month a) →
        (step plans identical assess month law before h x o).1 = (step plans identical assess month law before h a o).1 ∧
          { (step plans identical assess month law before h x o).2 with refused := ⟨false, [], []⟩ } =
            { (step plans identical assess month law before h a o).2 with refused := ⟨false, [], []⟩ } := by
      intro x date sells buys transfers fee charges spending charity flexible funding elections contributions
        withdrawals
      have day : x.day month = a.day month := by simp only [Action.day, date]
      simp only [step, contributions, withdrawals, day, date, sells, buys, transfers, fee, charges, spending,
        charity, Household.executeBasket, flexible, funding, elections]
      exact ⟨trivial, rfl⟩
    obtain ⟨household, report⟩ := same
      { a with contributions := a.contributionsIn month, withdrawals := a.withdrawals.filter (h.makes plans month a) }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cases dated : a.date.toMonth = month <;> simp [Action.contributionsIn, dated])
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
through the spending and the tax payments, a refund included, and pays out
only by the withdrawals the household orders. -/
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
    let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
    let first := income.1.payTaxesFrom order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.owed ++ dues.filter (early ·.date))
    let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive later.1 later.2
    let second := received.1.payTaxes order o.quote (dues.filter (!early ·.date))
    (∀ account, account ∈ (h.funding plans a.funding).accounts ↔
      account ∈ a.funding.accounts ∧ h.isPlan plans account = false) ∧
      ∀ account, h.isPlan plans account = true →
        first.1.books.holdings.cash account = income.1.books.holdings.cash account ∧
          spent.1.books.holdings.cash account = first.1.books.holdings.cash account ∧
          second.1.books.holdings.cash account = received.1.books.holdings.cash account := by
  intro assessed known early order traded basket given taken income later withheld dues first spent received second
  have out : ∀ account, h.isPlan plans account = true → account ∉ (h.funding plans a.funding).accounts :=
    fun account plan mem => by
      have := ((FundingOrder.mem_skip _ _ _).mp mem).2
      simp_all
  refine ⟨fun account => FundingOrder.mem_skip _ _ _, fun account plan => ⟨?_, ?_, ?_⟩⟩
  · exact (Household.payTaxesFrom_moved order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) (h.owed ++ dues.filter (early ·.date)) income.1).2.2.2.2.2.2.2.2.2 account (out account plan)
  · exact Household.spendFrom_reserved first.1 order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (Household.sourcesOf_nodup _) (h.plan.essentials month + a.flexible) a.spending account (out account plan)
  · show (received.1.payTaxes _ _ _).1.books.holdings.cash account = _
    rw [Household.payTaxes_reserved _ _ _ _ account (out account plan)]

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
    let dues := Laws.dues month law before h.assessed known h.taxPaid withheld h.owed
    let first := income.1.payTaxesFrom order o.quote taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
      (h.owed ++ dues.filter (early ·.date))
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
    exact Or.inl (Or.inl (Or.inl (Or.inr mem)))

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
if that was not either, is assessed early as if it ended with the month; each
country's balance for it, and for the year before if that was assessed but
its balance has not yet fallen due (`Laws.balances`: its due day is after the
last month), is dated the first day after; and what of those balances, net,
what the household holds cannot pay (`unpaid`). What it carried unpaid
(`Household.owed`) was reported unpaid when it was first left so, and is not
counted again: the instalments among it are already taken off the balances,
as they were demanded, and the household pays it first from what it holds,
so only what is left of its resources (`Household.resources`) meets the
balances. -/
structure Ending (Jurisdiction Carry : Type) where
  assessed : List (TaxYear × Assessed Jurisdiction Carry)
  balances : List (TaxDue Jurisdiction)
  unpaid : ℕ

/-- **The end of a horizon** after `month`, the last: at `price`, the quote of the
first day after it, with the `elections` the household would make. -/
def ending (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates)
    (plans : Plans Jurisdiction Wrapper) (month : Month)
    (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (elections : Election) : Ending Jurisdiction Carry :=
  let unassessed := fun year => (FinEnum.toList Jurisdiction).all fun j => (h.assessed j year).isNone
  let assessed :=
    (if unassessed month.taxYear.before then [(month.taxYear.before, assess _ before h elections)] else []) ++
    (if unassessed month.taxYear then [(month.taxYear, assess _ law h elections)] else [])
  let balance := fun j year (a : Assessment) =>
    (⟨j, year, (month + 1).first, true, (a.due : ℤ) - a.refund -
      paidOnAccount h.taxPaid h.withheld j year - TaxDue.onAccount h.owed j year⟩ : TaxDue Jurisdiction)
  let pending := (FinEnum.toList Jurisdiction).filterMap fun j =>
    (h.assessed j month.taxYear.before).bind fun a =>
      if (month + 1).first.days ≤ ((before j).paying.due.on month.taxYear.before).days then
        some (balance j month.taxYear.before a)
      else none
  let balances := (assessed.flatMap fun (year, r) => (FinEnum.toList Jurisdiction).map fun j =>
    balance j year (r.tax j)) ++ pending
  let carried : ℕ := (h.owed.map fun d : TaxDue Jurisdiction => d.amount.toNat).sum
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
    (covered : (((h.owed.map fun d : TaxDue Jurisdiction => d.amount.toNat).sum : ℕ) : ℤ) +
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
    obtain ⟨_, -, -, -, -, -, each⟩ := step_books plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household _ _
    rw [List.range_succ, List.flatMap_append, next, (each j member).1, ← report, state, ih]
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

/-- **Every tax payment is every month's reported tax payments.** For any
policy and any scenario, the payments toward each country's tax the household
keeps at the start of month `t`, and the amounts withheld toward it, are the
opening's, followed by each month's, as that month reported them. So what
was paid on account of a year's tax by then is what the opening and every
month reported paid of its instalments and withheld toward it. -/
theorem taxPaid (t : ℕ) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    let reported := fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report
    now.taxPaid = opening.taxPaid ++ (List.range t).flatMap (fun i => (reported i).arrears ++ (reported i).taxes) ∧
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

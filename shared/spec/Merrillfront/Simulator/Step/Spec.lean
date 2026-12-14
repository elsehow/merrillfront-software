module

public import Merrillfront.Simulator.Step.Rebalance
public import Merrillfront.Simulator.Step.Gifts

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

/-- **Whether a month assesses the year before**, under that year's law: its
settling, on the first day of the next month, is the first by which every
loss of that year is decided. For the US and Canada, whose periods are 30
days, that is January's, on February 1. -/
def Laws.assessing (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before) : Bool :=
  Laws.closedBy before (month + 1).first && !Laws.closedBy before month.first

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
toward the year by the day. -/
def Laws.instalments (month : Month) (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).flatMap fun j =>
    let due : TaxYear → Paying → List (TaxDue Jurisdiction) := fun year paying =>
      (Paying.owing year ((assessed j year.before).elim 0 (·.base))
          (fun day => TaxPaid.onAccount paid j year +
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
refunds; it is dated its due day, or the day of the assessment. -/
def Laws.balances (month : Month) (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) : List (TaxDue Jurisdiction) :=
  (FinEnum.toList Jurisdiction).filterMap fun j =>
    let day := (before j).paying.due.on month.taxYear.before
    (now j month.taxYear.before).bind fun a =>
      if day.days < (month + 1).first.days ∧ ¬ ((was j month.taxYear.before).isSome ∧ day.days < month.first.days) then
        some ⟨j, month.taxYear.before, if month.first.days ≤ day.days then day else (month + 1).first, true,
          (a.due : ℤ) - a.refund - paidOnAccount paid withheld j month.taxYear.before⟩
      else none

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
(`Household.matching`). In order: the basket, including its transfers and fee, if it is
permitted and the books accept it, and otherwise nothing; the contributions and then the
withdrawals, on the basket's day, if it is in the month, each withdrawal only
from a plan (`Household.makes`), what is withheld from it paid on account of
the owners' tax; the spending, essentials and
flexible together, what is paid going to essentials first, on the action's
day in the month (`Action.day`); the month's income, from outside and from the shares held, each
deposited in its account, so it pays the next month's spending; each life
event; the settling on the first day of the next month; when that settling is
the first by which every loss of the year before is decided
(`Laws.assessing`), that year's tax, assessed under that year's law on the
household as it then stands; then the month's tax payments, each from the
funding order on its day, what is not paid left unpaid: each country's
instalments whose days are in the month (`Laws.instalments`), then each
balance due in it (`Laws.balances`), a balance refunded deposited. The
report gives what the whole month did to each member's record, each gain
realized, each kind of spending and each tax payment, paid and left unpaid,
and each payment to or from each person, which the household keeps. -/
def step (plans : Plans Jurisdiction Wrapper) (identical : Jurisdiction → Security → Security → Bool)
    (assess : Assess Jurisdiction Person Account Security Wrapper Status Item Carry Election Rates) :
    Step (Laws Jurisdiction Person Wrapper Status Rates) (Household Jurisdiction Person Account Security Wrapper Status Item Carry)
      (Outside Jurisdiction Person Account Security Wrapper Status Rates Item) (Action Jurisdiction Account Security Election)
      (Reported Jurisdiction Person Account Item) :=
  fun month law before h a o =>
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive o.pays o.payouts
    let died := received.1.liveAll law o.quote o.events
    let settled := died.1.settle law identical (month + 1).first
    let paid := given.2.2.1 ++ taken.2.2.1 ++ taken.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      taken.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++ received.2.2.1
    let closing := { settled.1 with paid := h.paid ++ paid, withheld := h.withheld ++ (taken.2.2.2.1 ++ received.2.2.2) }
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before closing a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let instalments := closing.payTaxes (h.funding plans a.funding) o.quote (Laws.instalments month law before known h.taxPaid closing.withheld)
    let balances := instalments.1.payTaxes (h.funding plans a.funding) o.quote
      (Laws.balances month before h.assessed known (h.taxPaid ++ instalments.2.2.2) closing.withheld)
    let spending := h.plan.essentials month + a.flexible - spent.2.2
    let reported := paid ++ instalments.2.2.1 ++ balances.2.2.1
    let carried := (assessed.map fun r => r.carried).getD h.carried
    ({ balances.1 with
        paid := h.paid ++ reported, carried, assessed := known, taxPaid := h.taxPaid ++ (instalments.2.2.2 ++ balances.2.2.2),
        withheld := closing.withheld },
      ⟨((h.books.run (basket.2 ++ given.2.1 ++ taken.2.1 ++ spent.2.1 ++ received.2.1 ++ died.2 ++ settled.2 ++
          instalments.2.1 ++ balances.2.1)).map (·.2)).getD 0,
        fun j member => (settled.1.register.realized j member).drop (h.register.realized j member).length,
        ⟨min (h.plan.essentials month) spending, h.plan.essentials month - min (h.plan.essentials month) spending⟩,
        ⟨spending - min (h.plan.essentials month) spending, a.flexible - (spending - min (h.plan.essentials month) spending)⟩,
        ⟨traded.isNone, if a.date.toMonth = month then [] else a.contributions,
          a.withdrawals.filter (!h.makes plans month a ·)⟩, reported, instalments.2.2.2 ++ balances.2.2.2, given.2.2.2, taken.2.2.2.2,
        if traded.isSome then a.fee else 0, taken.2.2.2.1 ++ received.2.2.2⟩)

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
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    Household.Moved h basket.1 basket.2 0 (if traded.isSome then a.fee else 0) ∧
      basket.1.facts = h.facts ∧ basket.1.heirs = h.heirs ∧
      basket.1.books.holdings.holding = h.books.holdings.holding := by
  cases ok : h.executeBasket law identical month o.quote o.permissions plans a with
  | none => exact ⟨.refl h, rfl, rfl, rfl⟩
  | some result =>
    unfold Household.executeBasket at ok
    exact (h.rebalance_moved law identical month o.quote _ _ result.1 result.2 ok).2.2

/-- The month's parts, one after another, up to the settling. -/
theorem step_moved :
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive o.pays o.payouts
    let died := received.1.liveAll law o.quote o.events
    let settled := died.1.settle law identical (month + 1).first
    Household.Moved h settled.1 (basket.2 ++ given.2.1 ++ taken.2.1 ++ spent.2.1 ++ received.2.1 ++ died.2 ++ settled.2)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (received.2.1.map Books.Op.deposited).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + (h.plan.essentials month + a.flexible - spent.2.2)) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧
      settled.1.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ settled.1.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → settled.1.books.holdings.holding = h.books.holdings.holding) ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro traded basket given taken spent received died settled
  obtain ⟨moved₁, facts₁, heirs₁, holding₁⟩ := basket_moved plans identical month law h a o
  obtain ⟨moved₀, -, facts₀, heirs₀, holding₀⟩ := Household.contribute_moved a.date (a.contributionsIn month) basket.1
  obtain ⟨moved₆, net, -, paidIn, facts₆, heirs₆, holding₆⟩ :=
    Household.withdraw_moved (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a)) given.1
  obtain ⟨moved₂, le, facts₂, heirs₂, holding₂⟩ := taken.1.spend_moved (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
  obtain ⟨moved₃, gross, facts₃, heirs₃, holding₃⟩ := Household.receive_moved spent.1 o.pays o.payouts
  obtain ⟨moved₄, facts₄, heirs₄, holding₄⟩ := Household.liveAll_moved law o.quote o.events received.1
  obtain ⟨moved₅, facts₅, heirs₅, holding₅⟩ := died.1.settle_moved law identical (month + 1).first
  refine ⟨by simpa [Nat.add_assoc] using
      (((((moved₁.trans moved₀).trans moved₆).trans moved₂).trans moved₃).trans moved₄).trans moved₅, le, ?_,
    heirs₅.trans (heirs₄.trans (heirs₃.trans (heirs₂.trans (heirs₆.trans (heirs₀.trans heirs₁))))), fun none => ?_, gross,
    net, paidIn⟩
  · rw [facts₅, facts₄, facts₃, facts₂, facts₆, facts₀, facts₁]
  · rw [holding₅, holding₄ none, holding₃, holding₂, holding₆, holding₀, holding₁]

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [FinEnum Person] [FinEnum Account] in
theorem Laws.instalments_balance (law : Laws Jurisdiction Person Wrapper Status Rates month.taxYear)
    (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (assessed : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) :
    ∀ d ∈ Laws.instalments month law before assessed paid withheld, d.balance = false := by
  intro d mem
  simp only [Laws.instalments, List.mem_flatMap, List.mem_append, List.mem_filterMap] at mem
  obtain ⟨j, -, (⟨⟨day, amount⟩, -, is⟩ | ⟨⟨day, amount⟩, -, is⟩)⟩ := mem <;> simp only at is <;> split at is <;>
    cases is <;> rfl

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [FinEnum Person]
  [FinEnum Account] in
theorem Laws.balances_balance (before : Laws Jurisdiction Person Wrapper Status Rates month.taxYear.before)
    (was now : Jurisdiction → TaxYear → Option Assessment) (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) :
    ∀ d ∈ Laws.balances month before was now paid withheld, d.balance = true := by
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
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive o.pays o.payouts
    let died := received.1.liveAll law o.quote o.events
    let settled := died.1.settle law identical (month + 1).first
    let paid := given.2.2.1 ++ taken.2.2.1 ++ taken.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      taken.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++ received.2.2.1
    let closing := { settled.1 with paid := h.paid ++ paid, withheld := h.withheld ++ (taken.2.2.2.1 ++ received.2.2.2) }
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before closing a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let instalments := closing.payTaxes (h.funding plans a.funding) o.quote (Laws.instalments month law before known h.taxPaid closing.withheld)
    let balances := instalments.1.payTaxes (h.funding plans a.funding) o.quote
      (Laws.balances month before h.assessed known (h.taxPaid ++ instalments.2.2.2) closing.withheld)
    let taxes := instalments.2.2.2 ++ balances.2.2.2
    let after := (step plans identical assess month law before h a o).1
    Household.Moved h after
        (basket.2 ++ given.2.1 ++ taken.2.1 ++ spent.2.1 ++ received.2.1 ++ died.2 ++ settled.2 ++ instalments.2.1 ++
          balances.2.1)
        (given.2.2.2 + (taken.2.1.map Books.Op.deposited).sum + (received.2.1.map Books.Op.deposited).sum +
          (taxes.map (·.refunded)).sum)
        ((if traded.isSome then a.fee else 0) + given.2.2.2 + taken.2.2.2.2 + (h.plan.essentials month + a.flexible - spent.2.2) +
          (taxes.map (·.spent.paid)).sum) ∧
      spent.2.2 ≤ h.plan.essentials month + a.flexible ∧
      after.books = balances.1.books ∧ after.register = settled.1.register ∧
      balances.1.books.records = settled.1.books.records ∧ balances.1.books.holdings.lots = settled.1.books.holdings.lots ∧
      balances.1.books.holdings.holding = settled.1.books.holdings.holding ∧
      after.facts = o.events.foldl (fun facts e => e.apply facts) h.facts ∧ after.heirs = h.heirs ∧
      ((∀ e ∈ o.events, e.kind ≠ .died) → after.books.holdings.holding = h.books.holdings.holding) ∧
      (taxes.filter (!·.owed.balance)).map (·.owed) = Laws.instalments month law before known h.taxPaid closing.withheld ∧
      (taxes.filter (·.owed.balance)).map (·.owed) =
        Laws.balances month before h.assessed known (h.taxPaid ++ taxes.filter (!·.owed.balance)) closing.withheld ∧
      (∀ p ∈ taxes, p.spent.due = p.owed.amount.toNat ∧ ((h.funding plans a.funding).accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
      after.withheld = closing.withheld ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum = (received.2.2.1.map Payment.paidIn).sum ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map Payment.paidIn).sum = 0 := by
  intro traded basket given taken spent received died settled paid closing assessed known instalments balances taxes after
  obtain ⟨moved, le, facts, heirs, holding, gross, net, drawn⟩ := step_moved plans identical month law h a o
  have closed : Household.Moved h closing _ _ _ := moved.books rfl rfl rfl
  obtain ⟨moved₁, records₁, lots₁, holding₁, register₁, facts₁, heirs₁, owed₁, each₁⟩ :=
    Household.payTaxes_moved (h.funding plans a.funding) o.quote (Laws.instalments month law before known h.taxPaid closing.withheld) closing
  obtain ⟨moved₂, records₂, lots₂, holding₂, register₂, facts₂, heirs₂, owed₂, each₂⟩ :=
    Household.payTaxes_moved (h.funding plans a.funding) o.quote
      (Laws.balances month before h.assessed known (h.taxPaid ++ instalments.2.2.2) closing.withheld) instalments.1
  have whole := ((closed.trans moved₁).trans moved₂).books (h₂ := after) rfl rfl rfl
  have split := TaxPaid.split (xs := instalments.2.2.2) (ys := balances.2.2.2)
    (fun p mem => Laws.instalments_balance month law before known _ _ p.owed (owed₁ ▸ List.mem_map_of_mem mem))
    (fun p mem => Laws.balances_balance month before h.assessed known _ _ p.owed (owed₂ ▸ List.mem_map_of_mem mem))
  refine ⟨whole.congr (by rw [show taxes = instalments.2.2.2 ++ balances.2.2.2 from rfl, List.map_append,
        List.sum_append]; exact Nat.add_assoc _ _ _)
      (by rw [show taxes = instalments.2.2.2 ++ balances.2.2.2 from rfl, List.map_append, List.sum_append]
          exact Nat.add_assoc _ _ _), le, rfl, register₂.trans register₁,
    records₂.trans records₁, lots₂.trans lots₁, holding₂.trans holding₁, ?_, ?_, fun none => ?_,
    by rw [split.1, owed₁], by rw [split.2, split.1, owed₂], fun p mem => ?_, rfl, gross, net, drawn⟩
  · show balances.1.facts = _
    rw [facts₂, facts₁]; exact facts
  · show balances.1.heirs = _
    rw [heirs₂, heirs₁]; exact heirs
  · show balances.1.books.holdings.holding = _
    rw [holding₂, holding₁]; exact holding none
  · rcases List.mem_append.mp mem with mem | mem
    · exact each₁ p mem
    · exact each₂ p mem

/-- **The books move by one history, as reported.** In a month the books run
one history: the basket's trades and the matches settled before each, the
contributions and the withdrawals from plans, the spending's withdrawals, the
income's deposits, each death's step-ups, deemed sales and passing, the
matches settled at the month's end, and each tax payment's withdrawals and
each refund's deposit. It receives nothing; deposits exactly the income
reported paid in, the tax refunded, what was contributed and what was
withdrawn from plans, less what was withheld at source; withdraws exactly the
spending, the tax paid, what was contributed and what was withdrawn from
plans, less what was withheld, which left with its payer; and reports, for each country and
member, what the step reports; and each member's record grows by exactly the
gains reported, which add up to what the history reports them realizing. -/
theorem step_books :
    let after := step plans identical assess month law before h a o
    ∃ ops, h.books.run ops = some (after.1.books, after.2.changes) ∧
      (∀ op ∈ ops, (∀ j, op.received j = 0) ∧ op.acquires h.plan.forbidden = false) ∧
      (ops.map Books.Op.deposited).sum + (after.2.withheld.map (·.amount)).sum =
        (after.2.paid.map Payment.paidIn).sum + after.2.refunded + after.2.contributed + after.2.withdrawn ∧
      (ops.map Books.Op.withdrawn).sum + (after.2.withheld.map (·.amount)).sum =
        after.2.essentials.paid + after.2.flexible.paid + after.2.fee + after.2.taxPaid + after.2.contributed + after.2.withdrawn ∧
      ∀ j member, after.1.register.realized j member = h.register.realized j member ++ after.2.realized j member ∧
        ((after.2.realized j member).map (·.gain)).sum = (after.2.changes j member).gain := by
  obtain ⟨⟨⟨changes, ran, each⟩, inside, deposited, paid, -⟩, -, -, register, -, -, -, -, -, -, -, -, -, -, gross, net,
      drawn⟩ :=
    step_taxed plans identical assess month law before h a o
  have changed : (step plans identical assess month law before h a o).2.changes = changes := by
    have : (step plans identical assess month law before h a o).2.changes = ((h.books.run _).map (·.2)).getD 0 := rfl
    rw [this, ran]
    rfl
  refine ⟨_, by rw [changed]; exact ran, inside, ?_, ?_, fun j member => ?_⟩
  · rw [deposited]
    have zero := (Household.contribute_moved a.date (a.contributionsIn month) ((h.executeBasket law identical month o.quote o.permissions plans a).getD (h, [])).1).2.1
    simp only [step, Reported.refunded, List.map_append, List.sum_append, Household.drawn_paidIn, Household.cashGifts_paidIn,
      Household.payTaxes_paidIn, Nat.zero_add, Nat.add_zero, zero, drawn]
    omega
  · simp only [step, Reported.taxPaid] at paid ⊢
    rw [paid]
    simp only [List.map_append, List.sum_append]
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
  obtain ⟨ops, ran, inside, deposited, paid, -⟩ := step_books plans identical assess month law before h a o
  have balances := Books.run_balances _ _ ops _ ran j
  have zero : (ops.map (Books.Op.received j)).sum = 0 := List.sum_eq_zero fun x mem => by
    obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    exact (inside op op_mem).1 j
  have cast : ∀ f : Books.Op Jurisdiction Person Account Security → ℕ,
      (ops.map fun op => (f op : ℤ)).sum = ((ops.map f).sum : ℕ) := fun f => by simp [Function.comp_def]
  simp only [Reported.net]
  rw [zero, cast, cast] at balances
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
  obtain ⟨-, le, -⟩ := step_moved plans identical month law h a o
  simp only [step, Spent.due] at le ⊢
  refine ⟨by omega, by omega, fun _ => by omega⟩

/-- **The household keeps every tax payment reported, and every amount
withheld.** -/
theorem step_taxKept :
    (step plans identical assess month law before h a o).1.taxPaid = h.taxPaid ++ (step plans identical assess month law before h a o).2.taxes ∧
      (step plans identical assess month law before h a o).1.withheld =
        h.withheld ++ (step plans identical assess month law before h a o).2.withheld :=
  ⟨rfl, rfl⟩

/-- **Each tax payment is paid or reported unpaid, as the law schedules it.**
A month's tax payments are each country's instalments whose days are in the
month, then each balance due in it, as each country's tax stands once the
month has assessed the year before, if it does (`Laws.assessing`), each read
with what was paid on account before it and, as its law says, withheld at
source (`Laws.instalments`, `Laws.balances`): of each,
what was paid and what was left unpaid add up to what was due, and a balance
the country refunds is deposited whole, in the first account of the funding
order. Each country's tax for each year assessed changes only by the year the
month assesses, as the engine says, and so does what each person carries. -/
theorem step_tax :
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive o.pays o.payouts
    let died := received.1.liveAll law o.quote o.events
    let settled := died.1.settle law identical (month + 1).first
    let closing := { settled.1 with
      paid := h.paid ++ (given.2.2.1 ++ taken.2.2.1 ++ taken.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      taken.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++ received.2.2.1),
      withheld := h.withheld ++ (taken.2.2.2.1 ++ received.2.2.2) }
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before closing a.elections) else none
    (∀ p ∈ (step plans identical assess month law before h a o).2.taxes, p.spent.due = p.owed.amount.toNat ∧
      ((h.funding plans a.funding).accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
      ((step plans identical assess month law before h a o).2.taxes.filter (!·.owed.balance)).map (·.owed) =
        Laws.instalments month law before (step plans identical assess month law before h a o).1.assessed h.taxPaid
          (step plans identical assess month law before h a o).1.withheld ∧
      ((step plans identical assess month law before h a o).2.taxes.filter (·.owed.balance)).map (·.owed) =
        Laws.balances month before h.assessed (step plans identical assess month law before h a o).1.assessed
          (h.taxPaid ++ (step plans identical assess month law before h a o).2.taxes.filter (!·.owed.balance))
          (step plans identical assess month law before h a o).1.withheld ∧
      (step plans identical assess month law before h a o).1.assessed = Assessed.record month assessed h.assessed ∧
      (step plans identical assess month law before h a o).1.carried = (assessed.map fun r => r.carried).getD h.carried := by
  intro traded basket given taken spent received died settled closing assessed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, instalments, balances, each, -⟩ := step_taxed plans identical assess month law before h a o
  exact ⟨each, instalments, balances, rfl, rfl⟩

/-- **A year's withholding, instalments and balance make its tax, less what
it refunds.** In the month that pays country `j`'s balance for a year, what
was withheld at source toward that year's tax, plus every instalment the
household paid on account of it, plus the balance, what was due of it less
what was refunded, is the year's tax as assessed less the tax of the year
before it refunds. -/
theorem step_balance (named : (h.funding plans a.funding).accounts ≠ []) :
    ∀ p ∈ (step plans identical assess month law before h a o).2.taxes, p.owed.balance = true →
      ∃ tax, (step plans identical assess month law before h a o).1.assessed p.owed.jurisdiction p.owed.year = some tax ∧
        (Withheld.toward (step plans identical assess month law before h a o).1.withheld p.owed.jurisdiction p.owed.year : ℤ) +
          TaxPaid.onAccount (step plans identical assess month law before h a o).1.taxPaid p.owed.jurisdiction p.owed.year +
          p.spent.due - p.refunded = (tax.due : ℤ) - tax.refund := by
  intro p mem balance
  obtain ⟨each, -, balances, -⟩ := step_tax plans identical assess month law before h a o
  have listed : p.owed ∈ Laws.balances month before h.assessed (step plans identical assess month law before h a o).1.assessed
      (h.taxPaid ++ (step plans identical assess month law before h a o).2.taxes.filter (!·.owed.balance))
      (step plans identical assess month law before h a o).1.withheld := by
    rw [← balances]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, balance⟩)
  obtain ⟨due, refunded⟩ := each p mem
  obtain ⟨owed, spent, refund⟩ := p
  simp only [Laws.balances, List.mem_filterMap, Option.bind_eq_some_iff] at listed
  obtain ⟨j, -, tax, found, is⟩ := listed
  split at is
  · cases is
    refine ⟨tax, found, ?_⟩
    simp only at due refunded
    generalize hA : (tax.due : ℤ) - tax.refund - paidOnAccount (h.taxPaid ++
      (step plans identical assess month law before h a o).2.taxes.filter (!·.owed.balance))
      (step plans identical assess month law before h a o).1.withheld j month.taxYear.before = A at due refunded
    have key := Int.toNat_sub_toNat_neg A
    rw [paidOnAccount, TaxPaid.onAccount_append, TaxPaid.onAccount_filter] at hA
    rw [(step_taxKept plans identical assess month law before h a o).1, TaxPaid.onAccount_append, due, refunded named]
    push_cast at hA ⊢
    omega
  · cases is

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Person] [FinEnum Account] in
/-- **No loss of a year is decided after the year is assessed.** A month that
assesses the year before does so after settling on the first day of the next
month, and by then, under that year's law, every acquisition that could
replace any of the year's losses in any country was made, and every period it
had to be held to has ended (`Laws.closedBy_decided`): the settling has
decided every loss of the year, realized back on its sale's date, and the
year's tax reads them. -/
theorem step_assessed_decided (assessing : Laws.assessing month before = true) (j : Jurisdiction)
    (sold acquired now : Date) (inYear : sold.taxYear = month.taxYear.before)
    (replaces : (before j).replacing.replaces sold acquired now = true) :
    acquired.days < (month + 1).first.days ∧ ((before j).replacing.periodEnd sold).days < (month + 1).first.days := by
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
  obtain ⟨-, -, books, register, records, lots, holding, -⟩ := step_taxed plans identical assess month law before h a o
  obtain ⟨-, -, books', register', records', lots', holding', -⟩ := step_taxed plans identical assess' month law before h a o
  exact ⟨((congrArg Books.records books).trans records).trans ((congrArg Books.records books').trans records').symm,
    register.trans register'.symm,
    ((congrArg (·.holdings.lots) books).trans lots).trans ((congrArg (·.holdings.lots) books').trans lots').symm,
    ((congrArg (·.holdings.holding) books).trans holding).trans
      ((congrArg (·.holdings.holding) books').trans holding').symm⟩

/-- **Every refused action is reported.** The basket is reported refused
exactly when it cannot be executed. `Household.rebalance_iff` gives the
date, permission, funding and trade conditions for acceptance. Every
contribution and every withdrawal is reported refused when the action is
dated outside its month; and otherwise each withdrawal from an account that
is not a plan, or withholding toward a country less than it requires
(`Household.makes_iff`), and no other. -/
theorem step_refused :
    ((step plans identical assess month law before h a o).2.refused.basket = true ↔
      h.executeBasket law identical month o.quote o.permissions plans a = none) ∧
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
        x.transfers = a.transfers → x.fee = a.fee → x.spending = a.spending → x.charity = a.charity →
        x.flexible = a.flexible → x.funding = a.funding → x.elections = a.elections →
        x.contributionsIn month = a.contributionsIn month →
        x.withdrawals.filter (h.makes plans month x) = a.withdrawals.filter (h.makes plans month a) →
        (step plans identical assess month law before h x o).1 = (step plans identical assess month law before h a o).1 ∧
          { (step plans identical assess month law before h x o).2 with refused := ⟨false, [], []⟩ } =
            { (step plans identical assess month law before h a o).2 with refused := ⟨false, [], []⟩ } := by
      intro x date sells buys transfers fee spending charity flexible funding elections contributions withdrawals
      have day : x.day month = a.day month := by simp only [Action.day, date]
      simp only [step, contributions, withdrawals, day, date, sells, buys, transfers, fee, spending, charity, Household.executeBasket, flexible, funding, elections]
      exact ⟨trivial, rfl⟩
    obtain ⟨household, report⟩ := same
      { a with contributions := a.contributionsIn month, withdrawals := a.withdrawals.filter (h.makes plans month a) }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cases dated : a.date.toMonth = month <;> simp [Action.contributionsIn, dated])
      (by rw [List.filter_filter]; exact List.filter_congr fun w _ => by simp [Household.makes])
    have field := fun {β : Type} (f : Reported Jurisdiction Person Account Item → β) => (congrArg f report).symm
    exact ⟨household.symm, field (·.changes), field (·.realized), field (·.essentials), field (·.flexible),
      field (·.paid), field (·.taxes), field (·.contributed), field (·.withdrawn), field (·.withheld)⟩
  have traded : (h.executeBasket law identical month o.quote o.permissions plans a) = none := by
    simpa [step] using refused
  have empty : (h.executeBasket law identical month o.quote o.permissions plans
      { a with sells := [], buys := [], transfers := [], fee := 0 }).getD (h, []) = (h, []) := by
    by_cases dated : a.date.toMonth = month <;>
      simp [Household.executeBasket, Household.rebalance, Rebalance.allowed, dated, Household.trade,
        Household.priced, Books.runTrades, Household.routes, Books.run, Household.spend, Books.fundBy, Books.fund_zero]
  have contributions : ({ a with sells := [], buys := [], transfers := [], fee := 0 } : Action Jurisdiction Account Security Election).contributionsIn month =
    a.contributionsIn month := rfl
  have makes : h.makes plans month { a with sells := [], buys := [], transfers := [], fee := 0 } = h.makes plans month a := rfl
  have day : ({ a with sells := [], buys := [], transfers := [], fee := 0 } : Action Jurisdiction Account Security Election).day month = a.day month := rfl
  simp only [step, traded, empty, contributions, makes, day, Option.getD_none, and_self, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- **Plans stay out of funding orders.** The step pays the month's spending
and tax from the action's funding order without the plans it names
(`FundingOrder.skip`), the rest in their order; so every plan keeps its cash
through the spending and the tax payments, a refund included, and pays out
only by the withdrawals the household orders. -/
theorem step_plans :
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let received := spent.1.receive o.pays o.payouts
    let died := received.1.liveAll law o.quote o.events
    let settled := died.1.settle law identical (month + 1).first
    let paid := given.2.2.1 ++ taken.2.2.1 ++ taken.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
      taken.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++ received.2.2.1
    let closing := { settled.1 with paid := h.paid ++ paid, withheld := h.withheld ++ (taken.2.2.2.1 ++ received.2.2.2) }
    let assessed := if Laws.assessing month before then some (assess month.taxYear.before before closing a.elections) else none
    let known := Assessed.record month assessed h.assessed
    let instalments := closing.payTaxes (h.funding plans a.funding) o.quote (Laws.instalments month law before known h.taxPaid closing.withheld)
    let balances := instalments.1.payTaxes (h.funding plans a.funding) o.quote
      (Laws.balances month before h.assessed known (h.taxPaid ++ instalments.2.2.2) closing.withheld)
    (∀ account, account ∈ (h.funding plans a.funding).accounts ↔
      account ∈ a.funding.accounts ∧ h.isPlan plans account = false) ∧
      ∀ account, h.isPlan plans account = true →
        spent.1.books.holdings.cash account = taken.1.books.holdings.cash account ∧
          balances.1.books.holdings.cash account = closing.books.holdings.cash account := by
  intro traded basket given taken spent received died settled paid closing assessed known instalments balances
  have out : ∀ account, h.isPlan plans account = true → account ∉ (h.funding plans a.funding).accounts :=
    fun account plan mem => by
      have := ((FundingOrder.mem_skip _ _ _).mp mem).2
      simp_all
  refine ⟨fun account => FundingOrder.mem_skip _ _ _, fun account plan => ⟨?_, ?_⟩⟩
  · obtain ⟨after, ran, kept, _⟩ := taken.1.books.run_fundBy a.spending (h.funding plans a.funding)
      (h.plan.essentials month + a.flexible)
    have : spent.1.books = after := by simp [spent, Household.spend, ran]
    rw [this, kept account (out account plan)]
  · show (instalments.1.payTaxes _ _ _).1.books.holdings.cash account = _
    rw [Household.payTaxes_reserved _ _ _ _ account (out account plan),
      Household.payTaxes_reserved _ _ _ _ account (out account plan)]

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
deposit that day pays for it, and each account's worth just before the
spending counts what they deposited. -/
theorem step_spending_day :
    let traded := h.executeBasket law identical month o.quote o.permissions plans a
    let basket := traded.getD (h, [])
    let given := basket.1.contribute a.date (a.contributionsIn month)
    let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
    let spent := taken.1.spend (h.funding plans a.funding) (h.plan.essentials month + a.flexible) a.spending
    let drawn := taken.1.drawn (Item := Item) (o.quote (a.day month)) (a.day month) spent.2.1
    (∀ p ∈ drawn, p.date = a.day month) ∧ (∀ p ∈ drawn, p ∈ (step plans identical assess month law before h a o).2.paid) ∧
      (a.day month).toMonth = month ∧ (a.date.toMonth = month → a.day month = a.date) := by
  intro traded basket given taken spent drawn
  refine ⟨fun p mem => ?_, fun p mem => ?_, Action.day_toMonth a month⟩
  · obtain ⟨op, -, found⟩ := List.mem_flatMap.mp mem
    cases op <;> simp only [List.not_mem_nil, List.mem_map] at found
    obtain ⟨_, -, rfl⟩ := found
    rfl
  · simp only [step, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr mem))))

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
  obtain ⟨⟨⟨_, ran, -⟩, -, -, -, plan⟩, -, -, -, -, -, -, facts, heirs, holding, -⟩ :=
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
  exact Books.sharesOf_run _ _ _ _ ran _ fun op mem => (inside op mem).2

/-- **The household keeps every payment reported.** -/
theorem step_kept : (step plans identical assess month law before h a o).1.paid = h.paid ++ (step plans identical assess month law before h a o).2.paid :=
  rfl

/-! ## Over a whole run -/

namespace Run

variable (law : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year)
  (policy : Policy (Laws Jurisdiction Person Wrapper Status Rates) (Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (Outside Jurisdiction Person Account Security Wrapper Status Rates Item)
    (Action Jurisdiction Account Security Election) (Reported Jurisdiction Person Account Item))
  (start : Month) (opening : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (scenario : Scenario (Outside Jurisdiction Person Account Security Wrapper Status Rates Item))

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
    obtain ⟨_, -, -, -, -, each⟩ := step_books plans identical assess _ _ _ (path (step plans identical assess) Outside.enact law policy start opening scenario t).household _ _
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
    now.taxPaid = opening.taxPaid ++ (List.range t).flatMap (fun i => (reported i).taxes) ∧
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

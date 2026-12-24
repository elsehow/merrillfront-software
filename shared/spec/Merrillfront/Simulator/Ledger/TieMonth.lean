module

public import Merrillfront.Simulator.Ledger.TieState
public import Merrillfront.Simulator.Ledger.TieBasket
public import Merrillfront.Simulator.Ledger.TieFallDue
public import Merrillfront.Simulator.Ledger.CloseOk
public import Merrillfront.Simulator.Step.Spec

/-!
# One quiet month of the ledger against the specification's `step`

A quiet month is one whose order is empty (the rule is not asked, or refuses), with no life event. Here the
ledger's month up to its close, as the driver runs it on the model book (the book's `trade`, then
`settlement.settle`: the order `Scheduled.phases` fixes), is set against the whole of the specification's
`step`; the close, the year's in December, is `TieAny.close_month`'s, from what the month is told of it
(`CloseIn`). The payment from cash may draw on any
account the order of payment lists that is not pretax, whether or not the month's income covers it.

* Section 1: each part of `step` the ledger has no counterpart for does nothing in such a month: the
  basket (`basket_nothing`), the contributions (`contributions_nothing`), the withdrawals
  (`withdrawals_nothing`), the life events
  (`events_nothing`), and the settling of the registers, where the wash sales are matched
  (`settle_nothing`), for a household whose register is clear (`TieBasket.Clear`).
* Section 2: so `step` is the receipt of the pays, the first tax payment, the spending and the receipt
  of the payouts (`step_quiet_household`), and reports the spending paid and no fee
  (`step_quiet_spending`, `step_quiet_fee`).
* Section 3: the driver's phases on the model book, when the order is empty; what the close is told
  (`CloseIn`).
* Section 4: what the month is told on the two sides (`MonthIn`, extending `SettleIn`, the clauses the
  months with an order share), and the month (`quiet_month`).

**The month's tax.** The month's fresh dues (`freshDues`: instalments on the law's days, the balance on
its due day once the year is assessed) are what the ledger's `fall_due` demands, from a tax owing that
stands for the household's tax (`TieDues.DuesCorr`, `TieFallDue.fall_due_posted`); the ledger adds them
to its bill and pays them with what was carried, as the specification's step pays them, and the tax
owing after stands for the household's tax at the month's end (`TieFallDue.step_posted`). In February
both assess the year before (`knownIn`), the ledger from its close of the year, the specification under
the year's law: the close is the year's assessment (`TieDues.Awaiting`), as December's close made it under
the year's law taken to be today's law indexed (`TieAny.Agrees`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.Figures
  Merrillfront.Simulator.Ledger.TieIncome Merrillfront.Simulator.Ledger.TieGrow
  Merrillfront.Simulator.Ledger.TieState

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The parts of `step` the ledger has no counterpart for -/

/-- **A basket of nothing does nothing**: with no sale, purchase or transfer and no fee, the household
is as it was and the history is empty, whether the basket is permitted or refused. -/
theorem basket_nothing [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] {year : TaxYear}
    (h : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year)
    (identical : J → Sec → Sec → Bool) (month : Month) (quote : Date → Sec → ℕ)
    (policy : Permissions (Fin N) Sec) (plans : Plans J W) (a : Action J (Fin N) Sec Election)
    (exchange : Date → J → ℕ → ℕ) (hs : a.sells = []) (hb : a.buys = []) (ht : a.transfers = [])
    (hf : a.fee = 0) :
    (h.executeBasket law identical month quote policy plans a exchange).getD (h, []) = (h, []) := by
  unfold Household.executeBasket Household.rebalance
  split
  · rfl
  · simp [hs, hb, ht, hf, Household.trade, Household.priced, Books.runTrades, Household.routes, Books.run,
      Household.spend, Books.fundBy, Books.fund_zero]

/-- **No contributions move nothing.** -/
theorem contributions_nothing [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election) (month : Month)
    (none : a.contributions = []) :
    h.contribute a.date (a.contributionsIn month) = (h, [], [], 0) := by
  have e : a.contributionsIn month = [] := by simp [Action.contributionsIn, none]
  rw [e]
  rfl

/-- **No withdrawals move nothing**, whichever of them the step would make. -/
theorem withdrawals_nothing [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (price : Sec → ℕ) (keep : Withdrawal J (Fin N) → Bool) (none : a.withdrawals = []) :
    h.withdraw price a.date (a.withdrawals.filter keep) = (h, [], [], [], 0) := by
  rw [none]
  rfl

/-- **With no life event, nobody's facts or shares change.** -/
theorem events_nothing [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {year : TaxYear} (h : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year)
    (quote : Date → Sec → ℕ) (exchange : Date → J → ℕ → ℕ) : h.liveAll law quote exchange [] = (h, []) :=
  rfl

/-- **The settling does nothing for a household whose register is clear**: no acquisition within the
period of a loss could replace it, so no wash sale is found, no cost moves and the history is empty. -/
theorem settle_nothing [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] {year : TaxYear}
    (h : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year)
    (identical : J → Sec → Sec → Bool) (date : Date) (clear : TieBasket.Clear identical h.register) :
    h.settle law identical date = (h, []) := by
  unfold Household.settle
  rw [TieBasket.Clear.settleAll (told := h.matching law identical) clear]
  rfl

/-- A household with the register of one whose register is clear has a clear register. -/
theorem clear_of_register [DecidableEq P] [DecidableEq Sec] {identical : J → Sec → Sec → Bool}
    {h h' : Household J P (Fin N) Sec W Status Item Carry} (clear : TieBasket.Clear identical h.register)
    (same : h'.register = h.register) : TieBasket.Clear identical h'.register := by
  rw [same]
  exact clear

/-- A register with nothing waiting is clear. -/
theorem _root_.Merrillfront.Simulator.Ledger.Tie.Covered.clear [DecidableEq P] [DecidableEq Sec] {h : Household J P (Fin N) Sec W Status Item Carry} (cov : Covered h)
    (identical : J → Sec → Sec → Bool) : TieBasket.Clear identical h.register := fun j l mem => by
  rw [cov.no_losses j] at mem
  cases mem

/-- The receipts, the tax payment and the spending of a quiet month leave the register. -/
theorem quiet_register [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N))
    (floor : Fin N → ℕ) (refundTo : Fin N) (net : ℤ) (due : ℕ) (method : FundingMethod) :
    ((((h.receive pays []).1.payTax order floor (Household.sourcesOf (h.receive pays []).2.1)
      refundTo net).1.spendFrom order floor (Household.sourcesOf (h.receive pays []).2.1) due method).1.receive []
        payouts).1.register = h.register :=
  ((Household.receive_cashOnly h pays []).trans
    ((Household.payTax_cashOnly order floor _ (Household.sourcesOf_nodup _) refundTo net _).trans
      ((Household.spendFrom_cashOnly _ order floor _ (Household.sourcesOf_nodup _) due method).trans
        (Household.receive_cashOnly _ [] payouts)))).2.1

/-! ## 2. The specification's quiet month -/

/-- The specification's first tax payment of a quiet month: what is carried unpaid, with no fresh due,
paid from the month's pays first. -/
def firstPaid [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (order : FundingOrder (Fin N)) (refundTo : Fin N) (dues : List (TaxDue J)) :=
  (h.receive pays []).1.payTax order h.books.holdings.cash
    (Household.sourcesOf (h.receive pays []).2.1) refundTo (h.owed + (dues.map (·.amount)).sum)

/-- The specification's spending of a quiet month, `due` asked, after the first tax payment. -/
def spentAfter [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (order : FundingOrder (Fin N)) (refundTo : Fin N) (dues : List (TaxDue J)) (due : ℕ) :=
  (firstPaid h pays order refundTo dues).1.spendFrom order h.books.holdings.cash
    (Household.sourcesOf (h.receive pays []).2.1) due

/-- The household after the payment and then the growth, written as `step` writes it: the household
after the last receipt, with the month's records. -/
theorem after_quiet [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N)) (refundTo : Fin N)
    (dues : List (TaxDue J)) (priced : Date → Sec → ℕ) (spendE spendF : ℕ) (day : Date) (gift : ℕ) :
    afterGrowth (afterPayment h pays [] order refundTo priced dues spendE spendF day gift) [] payouts =
      { ((spentAfter h pays order refundTo dues (spendE + spendF)).1.receive [] payouts).1 with
        owed := (firstPaid h pays order refundTo dues).2.2.1.unpaid
        paid := h.paid ++ ((h.receive pays []).2.2.1 ++
          (h.receive pays []).1.drawn (priced day) day (firstPaid h pays order refundTo dues).2.1 ++
          (firstPaid h pays order refundTo dues).1.drawn (priced day) day
            (spentAfter h pays order refundTo dues (spendE + spendF)).2.1 ++
          (firstPaid h pays order refundTo dues).1.cashGifts day spendE gift
            (spentAfter h pays order refundTo dues (spendE + spendF)).2.1 ++
          ((spentAfter h pays order refundTo dues (spendE + spendF)).1.receive [] payouts).2.2.1)
        withheld := h.withheld ++ (h.receive pays []).2.2.2
        demanded := h.demanded ++ dues } := by
  have e1 : ((afterPayment h pays [] order refundTo priced dues spendE spendF day gift).receive []
      payouts).2.2.2 = [] := rfl
  have e2 : (afterPayment h pays [] order refundTo priced dues spendE spendF day gift).paid ++
      ((afterPayment h pays [] order refundTo priced dues spendE spendF day gift).receive [] payouts).2.2.1 =
      h.paid ++ ((h.receive pays []).2.2.1 ++
        (h.receive pays []).1.drawn (priced day) day (firstPaid h pays order refundTo dues).2.1 ++
        (firstPaid h pays order refundTo dues).1.drawn (priced day) day
          (spentAfter h pays order refundTo dues (spendE + spendF)).2.1 ++
        (firstPaid h pays order refundTo dues).1.cashGifts day spendE gift
          (spentAfter h pays order refundTo dues (spendE + spendF)).2.1 ++
        ((afterPayment h pays [] order refundTo priced dues spendE spendF day gift).receive [] payouts).2.2.1) :=
    List.append_assoc _ _ _
  unfold afterGrowth
  rw [e1, List.append_nil, e2]
  rfl

/-- **The assessment the month makes**, as `step` makes it: if the month assesses (`Laws.assessing`), the
year before's, under its law, on the household as the month begins. -/
def assessedIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) : Option (Assessed J Carry) :=
  if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none

/-- **The assessments after the month**: the household's, with the month's (`assessedIn`) recorded. -/
def knownIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) : J → TaxYear → Option Assessment :=
  Assessed.record month (assessedIn assess month before h a) h.assessed

/-- **What is carried after the month**: what the month's assessment carries, if it makes one. -/
def carriedIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) : Carry :=
  ((assessedIn assess month before h a).map (·.carried)).getD h.carried

/-- A month that assesses nothing keeps the assessments. -/
theorem knownIn_quiet [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) (hassess : Laws.assessing month before = false) :
    knownIn assess month before h a = h.assessed := by
  unfold knownIn assessedIn
  rw [hassess]
  rfl

/-- The household after the specification's quiet month, as `step` writes it: the household after the
last receipt, with the month's records. -/
theorem step_quiet_raw [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (clear : TieBasket.Clear identical h.register)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed (knownIn assess month before h a)
      (Household.estimates assess month law before h a.elections) h.demanded (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered) (hevents : o.events = [])
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { ((spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).1.receive []
          o.payouts).1 with
        paid := h.paid ++ ((h.receive o.pays []).2.2.1 ++
          (h.receive o.pays []).1.drawn (o.quote (a.day month)) (a.day month)
            (firstPaid h o.pays (h.funding plans a.funding) a.refundTo dues).2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) a.refundTo dues).1.drawn (o.quote (a.day month)) (a.day month)
            (spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) a.refundTo dues).1.cashGifts (a.day month) (h.plan.essentials month)
            (min a.charity a.flexible)
            (spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).2.1 ++
          ((spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).1.receive []
            o.payouts).2.2.1)
        carried := carriedIn assess month before h a
        assessed := knownIn assess month before h a
        demanded := h.demanded ++ dues
        owed := (firstPaid h o.pays (h.funding plans a.funding) a.refundTo dues).2.2.1.unpaid
        withheld := h.withheld ++ (h.receive o.pays []).2.2.2 } := by
  have e1 := basket_nothing h law identical month o.quote o.permissions plans a o.counted hsells hbuys
    htransfers hfee
  have e2 : a.contributionsIn month = [] := by simp [Action.contributionsIn, hcontrib]
  have e4 : o.pays.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = o.pays :=
    List.filter_eq_self.mpr fun p mem => decide_eq_true (hpays p mem)
  have e5 : o.payouts.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpayouts p mem
  have e6 : o.pays.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpays p mem
  have e8 : Laws.dues month law before h.assessed
      (Assessed.record month (if Laws.assessing month before then
        some (assess month.taxYear.before before h a.elections) else none) h.assessed) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ (h.receive o.pays []).2.2.2) = dues := hdues
  have e7 : o.payouts.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = o.payouts :=
    List.filter_eq_self.mpr fun p mem => by simpa using hpayouts p mem
  have e9 := settle_nothing
    ((((h.receive o.pays []).1.payTax (h.funding plans a.funding) h.books.holdings.cash
      (Household.sourcesOf (h.receive o.pays []).2.1) a.refundTo
      (h.owed + (dues.map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
      h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
      (h.plan.essentials month + a.flexible)).1.receive [] o.payouts).1 law identical (month + 1).first
    (clear_of_register clear (quiet_register h o.pays o.payouts _ _ _ _ _ _))
  simp only [Merrillfront.step]
  simp only [e1, e2, hwithdraw,
    List.filter_nil, Household.contribute, Household.withdraw, e4, e5, e6, e7, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, hevents, Household.liveAll, hmethod,
    e9, firstPaid, spentAfter, carriedIn, assessedIn, knownIn]

/-- **The household after the specification's quiet month.** For a household the ledger covers, the
month's fresh dues being `dues`, with a basket of nothing, no
contribution, no withdrawal and no life event, every pay dated on or before the action's day and every
payout after it, `step` is the receipt of the pays, the payment of what is carried unpaid and the fresh
dues, the spending and the receipt of the payouts, with what the month assesses recorded. -/
theorem step_quiet_household [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (clear : TieBasket.Clear identical h.register)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed (knownIn assess month before h a)
      (Household.estimates assess month law before h a.elections) h.demanded (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered) (hevents : o.events = [])
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote dues
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts with
        carried := carriedIn assess month before h a, assessed := knownIn assess month before h a } := by
  rw [step_quiet_raw plans identical assess month law before h a o clear dues hdues hsells hbuys htransfers
    hfee hcontrib hwithdraw hmethod hevents hpays hpayouts]
  exact (congrArg
    (fun x : Household J P (Fin N) Sec W Status Item Carry =>
      ({ x with carried := carriedIn assess month before h a, assessed := knownIn assess month before h a } :
        Household J P (Fin N) Sec W Status Item Carry))
    (after_quiet h o.pays o.payouts (h.funding plans a.funding) a.refundTo dues o.quote (h.plan.essentials month)
      a.flexible (a.day month) (min a.charity a.flexible))).symm

/-- **What the specification's quiet month reports of the spending**: what was paid, essentials first. -/
theorem step_quiet_spending [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed (knownIn assess month before h a)
      (Household.estimates assess month law before h a.elections) h.demanded (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered)
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid =
      min (h.plan.essentials month) (h.plan.essentials month + a.flexible -
        (spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).2.2) ∧
    (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid =
      h.plan.essentials month + a.flexible -
        (spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).2.2 -
      min (h.plan.essentials month) (h.plan.essentials month + a.flexible -
        (spentAfter h o.pays (h.funding plans a.funding) a.refundTo dues (h.plan.essentials month + a.flexible)).2.2) := by
  have e1 := basket_nothing h law identical month o.quote o.permissions plans a o.counted hsells hbuys
    htransfers hfee
  have e2 : a.contributionsIn month = [] := by simp [Action.contributionsIn, hcontrib]
  have e4 : o.pays.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = o.pays :=
    List.filter_eq_self.mpr fun p mem => decide_eq_true (hpays p mem)
  have e5 : o.payouts.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpayouts p mem
  have e6 : o.pays.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpays p mem
  have e8 : Laws.dues month law before h.assessed
      (Assessed.record month (if Laws.assessing month before then
        some (assess month.taxYear.before before h a.elections) else none) h.assessed) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ (h.receive o.pays []).2.2.2) = dues := hdues
  simp only [Merrillfront.step]
  simp only [e1, e2, hwithdraw,
    List.filter_nil, Household.contribute, Household.withdraw, e4, e5, e6, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, hmethod]
  exact ⟨rfl, rfl⟩

/-- **The specification's quiet month reports no fee**, the basket being of nothing. -/
theorem step_quiet_fee [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (hfee : a.fee = 0) :
    (Merrillfront.step plans identical assess month law before h a o).2.fee = 0 := by
  show (if (h.executeBasket law identical month o.quote o.permissions plans a o.counted).isSome then a.fee
    else 0) = 0
  rw [hfee]
  exact ite_self _

/-! ## 3. The ledger's quiet month -/

/-- With the order empty, the book's `trade` changes only the shell's record of the month. -/
theorem trade_skipped [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending) (idle : C.order s m lv target sp = none) :
    (modelBook I BI AI C).trade s m lv target sp =
      Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) := by
  simp [modelBook, idle]

/-- The driver's settlement is the pay record, the income record, the payment, the growth and the
receipt, in that order. -/
theorem settle_runs [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s1 s2 s3 s4 : MState M S) (m : Usize)
    (lv : Level) (sp : Spending) (mk : Market) (report : Paid)
    (h1 : (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1)
    (h2 : (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2)
    (h3 : (modelBook I BI AI C).pay s2 m sp = Result.ok (core.result.Result.Ok report, s3))
    (h4 : (modelBook I BI AI C).grow s3 sp mk = Result.ok s4) :
    monthly.scheduled.settlement.settle (modelBook I BI AI C) s m lv sp mk =
      Result.ok (core.result.Result.Ok (C.receipt s4 report), s4) := by
  have h5 : (modelBook I BI AI C).mark s4 report = Result.ok (C.receipt s4 report) := rfl
  simp [monthly.scheduled.settlement.settle, h1, h2, h3, h4, h5,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- **The ledger's carry into a year**: each owner's carried losses (`tallies.banks`) and the Canadian
tax owing (`tallies.canada_owing`), which only the opening and the year's close write. -/
abbrev Carried := Array (Array U64 3#usize) 2#usize × Array U64 2#usize

/-- **What the run's engine reads besides the household**, for the month tie, of the assessor's
arguments `A`, the persons `P` and the households `H`: how it reads the ledger's carry into a year
(`carry`), the run's price level of each year (`level`, class (a)), what the ledger's assessor is told at
an assessment (`told`: of its arguments, the state, the exchange rate, the year and the household, and the
estimate the shell keeps of it, if any; class (b) for the simulator's shell, `ShellAssessor.ShellTold`),
when a year of a household fits the engine (`fits`, class (a)), the date it reads of a person's death
(`died p d`: the run dates the death of `p` on `d`, class (a)), and the day the ledger's month `m` dates a
death in it (`day m`). -/
structure Reads (A Carry P H : Type) where
  carry : Carried → Carry
  level : TaxYear → ℕ
  told : A → books.ledger.State → U64 → TaxYear → H → Option (Array U64 2#usize) → Prop
  fits : TaxYear → H → Prop
  died : P → Date → Prop
  day : Usize → Date

instance {A Carry P H : Type} : CoeFun (Reads A Carry P H) (fun _ => Carried → Carry) := ⟨Reads.carry⟩

/-- **What the driver's close of a month is told**, at the state `s5` the death phase leaves (the
settlement's if no one dies), the month `m`, the level `closing` there, of the specification's month
`month`, the readings `R` and the household `h` at the month's end:
* `closes`: the ledger closes the tax year exactly in December;
* `assesses`, `withheld_fits`, `month_fits`: in December the assessor's taxes fit the close, an
  estate's only if the close is given its marks (`CloseOk.Assesses`; of the shell's assessor, from bounds,
  `RealClose.real_assesses`), what the household withheld toward each country in the year fits `u64`, and the
  month is not the ledger's last, so that the year's close returns (`CloseOk.ghost_close_ok`);
* `level`: in December the level the close sets is the run's of the next year (class (a));
* `told`, `fits`: in December what the assessor is told of the state the close is made from, and the
  year of `h` fitting the engine (`Reads`), so that the year's assessment of `h` is the assessor's tax,
  indexed, and carries what it carries (`TieAny.Agrees`). -/
structure CloseIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L} (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s5 : MState M S) (m : Usize) (closing : Level)
    (month : Month) (R : Readings J P (Fin N) Item) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry : Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  closes : C.closes s5 m = decide (month.index % 12 + 1 = 12)
  assesses : month.index % 12 + 1 = 12 →
    CloseOk.Assesses AI s5.g (C.assessor s5 m closing) (C.closeArgs s5 m closing false).fx
      (C.closeArgs s5 m closing false).marks
  withheld_fits : month.index % 12 + 1 = 12 → ∀ k : Fin 2,
    Withheld.toward h.withheld (R.country k) month.taxYear ≤ top
  month_fits : month.index % 12 + 1 = 12 → m.val < Usize.max
  level : month.index % 12 + 1 = 12 → (C.closeArgs s5 m closing false).level.val = carry.level (month + 1).taxYear
  told : month.index % 12 + 1 = 12 →
    carry.told (C.assessor s5 m closing) (CloseOk.stateOf s5.g) (C.closeArgs s5 m closing false).fx month.taxYear h none
  fits : month.index % 12 + 1 = 12 → carry.fits month.taxYear h

/-! ## 4. The month -/

/-- The records `step` keeps beside those the correspondence reads do not matter to it. -/
theorem corr_passengers [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item) (s : MState M S)
    (g : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J)) (carried : Carry)
    (assessed : J → TaxYear → Option Assessment) {ow : books.ledger.Owing}
    (corr : Tie.Corr M person year R s g dues ow) :
    Tie.Corr M person year R s { g with carried := carried, assessed := assessed } dues ow :=
  ⟨⟨corr.1.accounts, corr.1.cash, corr.1.units, corr.1.bill, corr.1.overdue⟩,
    ⟨corr.2.1.pay, corr.2.1.leave, corr.2.1.benefits, corr.2.1.withheld⟩, ⟨corr.2.2.1.payouts⟩, corr.2.2.2⟩

/-- **The fresh dues of a month that withdraws nothing**: what the law demands in the month, with what the
month assesses (`knownIn`), on what the household withheld with the month's pays' withholding (`step`'s
`Laws.dues` in such a month). -/
def freshDues [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) : List (TaxDue J) :=
  Laws.dues month law before h.assessed (knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
    (h.withheld ++ o.pays.flatMap Pay.withholdings)

/-- Withholdings all dated in the tax year `Y'` withhold nothing toward another year. -/
theorem toward_none [DecidableEq J] (X : List (Withheld J P)) (j : J) (Y Y' : TaxYear)
    (dated : ∀ w ∈ X, w.date.taxYear = Y') (ne : Y ≠ Y') : Withheld.toward X j Y = 0 := by
  unfold Withheld.toward
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro w hw
    have := dated w hw
    simp only [decide_eq_true_eq, not_and]
    intro _ hY
    exact ne (hY.symm.trans this)

/-- What a month's pays withhold is dated on their days. -/
theorem pays_withheld_year (pays : List (Pay J P (Fin N) Item)) (Y : TaxYear)
    (dated : ∀ p ∈ pays, p.date.taxYear = Y) : ∀ w ∈ pays.flatMap Pay.withholdings, w.date.taxYear = Y := by
  intro w hw
  simp only [List.mem_flatMap, Pay.withholdings, List.mem_map] at hw
  obtain ⟨p, hp, _, -, rfl⟩ := hw
  exact dated p hp

/-- **The shell's estimate is the household's**: in a month in which an instalment of the open year falls
under its law (`Paying.fallsIn`), the only month that reads it, the shell's estimate of each country's tax
on the open year (made as the month began and read at the state the income records leave) is the
household's as the month began (`Household.estimate`): the year's engine's tax on the books to date, less
what it refunds and, toward Canada, what was withheld. `TieAny.settles` proves it from the run's pair
agreeing (`TieAny.Agrees`). -/
def Estimated [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending) (R : Readings J P (Fin N) Item)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (h : Household J P (Fin N) Sec W Status Item Carry) (el : Election) : Prop :=
  ∀ s1 s2, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → ∀ k : Fin 2,
      (law (R.country k)).paying.fallsIn month.taxYear month = true →
      ((C.estimate s2 m).val[k.val]!).val = Household.estimate assess month.taxYear law h el (R.country k)

/-- **What a month's settlement is told on the two sides, and that they correspond**: what `Outside`, the
action and the laws must be for the ledger's month inputs, the order, the close and the life events
aside. The ledger's side is the shell's conversions `C` at the state `s` the settlement starts from, the
month `m`, the level `lv`, the spending `sp` and the market `mk`; the specification's is the month
`month`, its laws, the action `a` and what comes from outside, `o`.

The specification's month:
* `year_two`: the month is of a year after the first two.
* `calendar`: the shell's calendar month of it, at the state the income records leave, is its own.
* `countries`, `paying`, `replacing`: the readings' two countries are the household's, each country's
  paying is the ledger's (`TieFallDue.PaysAs`), and its period around a sale in the year before is the
  encoded law's (`TieFallDue.replacingOf`), so that the law assesses the year before in February and in
  no other month, as the ledger does (`TieFallDue.assessing_february`).
* `read_withheld`, `pays_year`, `payouts_year`: what the readings make of the two owners' withholding
  toward each country is what the household withheld toward it, the month's pays' included, and the
  month's pays and payouts are dated in its tax year.
* `dues_fit`, `bill_fits`, `on_account_fit`: the month's fresh dues (`freshDues`), with what was carried,
  fit `i64`, and what was demanded on account of each year, theirs included, fits `u64`.
* `left_fits`: in February, each country's tax of the year before as assessed (`assess`), less its
  refund and what was withheld toward it, fits `i64` (that the assessment is the close's,
  `TieDues.Awaiting`, the month takes of the run).
* `fits_jan`: in January, as `left_fits` in February, and each country's tax of the year before fits
  `i64`, so that its close's estimate is the household's (`TieFallDue.estimate_before`).
* `no_sells`, `no_buys`, `no_transfers`, `no_fee`: the action's basket is of nothing.
* `no_contributions`, `no_withdrawals`: it contributes nothing and withdraws nothing from a plan.
* `ordered`: the spending is paid from the funding order in turn.

The month's parts correspond:
* `pays_early`, `payouts_late`: every pay is dated on or before the action's day, where the ledger
  records the wages and income before its payment; every payout is dated after it, where the ledger grows
  after its payment.
* `income`: the pay, the income and the payment correspond (`IncomeIn`), the specification's side being
  the month's pays, the action's funding order, the plan's essentials and the action's flexible
  spending, with the month's fresh dues.
* `growth`: at the state the payment returns, the growth corresponds (`GrowIn`), the specification's
  side being the month's payouts. -/
structure SettleIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop where
  year_two : 2 ≤ month.year
  calendar : ∀ s1 s2, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → (C.calendar s2 m).val = month.index % 12 + 1
  countries : Function.Bijective R.country
  paying : ∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (law (R.country k)).paying ∧
    TieFallDue.PaysAs (DuesFall.payingOf k.val) (before (R.country k)).paying
  replacing : ∀ k : Fin 2, (before (R.country k)).replacing = TieFallDue.replacingOf k
  read_withheld : ∀ k : Fin 2,
    withheldFigure (R.withheld k) year (person 0) (h.withheld ++ o.pays.flatMap Pay.withholdings) +
      withheldFigure (R.withheld k) year (person 1) (h.withheld ++ o.pays.flatMap Pay.withholdings) =
    Withheld.toward (h.withheld ++ o.pays.flatMap Pay.withholdings) (R.country k) month.taxYear
  pays_year : ∀ p ∈ o.pays, p.date.taxYear = month.taxYear
  payouts_year : ∀ x ∈ o.payouts, x.date.taxYear = month.taxYear
  dues_fit : -2 ^ 63 ≤ ((freshDues assess month law before h a o).map (·.amount)).sum ∧
    ((freshDues assess month law before h a o).map (·.amount)).sum < 2 ^ 63
  bill_fits : -2 ^ 63 ≤ (h.owed : ℤ) + ((freshDues assess month law before h a o).map (·.amount)).sum ∧
    (h.owed : ℤ) + ((freshDues assess month law before h a o).map (·.amount)).sum < 2 ^ 63
  on_account_fit : ∀ k : Fin 2,
    TaxDue.onAccount (h.demanded ++ freshDues assess month law before h a o) (R.country k) month.taxYear.before ≤
      2 ^ 64 - 1 ∧
    TaxDue.onAccount (h.demanded ++ freshDues assess month law before h a o) (R.country k) month.taxYear ≤ 2 ^ 64 - 1
  left_fits : month.index % 12 + 1 = 2 → ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before < 2 ^ 63
  fits_jan : month.index % 12 + 1 = 1 → ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before < 2 ^ 63 ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund < 2 ^ 64
  no_sells : a.sells = []
  no_buys : a.buys = []
  no_transfers : a.transfers = []
  no_fee : a.fee = 0
  no_contributions : a.contributions = []
  no_withdrawals : a.withdrawals = []
  ordered : a.spending = FundingMethod.ordered
  pays_early : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days
  payouts_late : ∀ p ∈ o.payouts, (a.day month).days < p.date.days
  income : IncomeIn I BI AI C s m lv sp person year R h (freshDues assess month law before h a o) o.pays [] plans
    a.funding a.refundTo (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa
  growth : ∀ (s1 s2 : MState M S) (r : core.result.Result Paid E) (s3 : MState M S),
    (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 →
    (modelBook I BI AI C).pay s2 m sp = Result.ok (r, s3) →
    GrowIn C s3 sp mk person year R
      (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote (freshDues assess month law before h a o)
        (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible)) [] o.payouts

/-- **What a quiet month is told on the two sides, and that they correspond**: the settlement's inputs
(`SettleIn`), and the month is quiet in its events:
* `no_events`: no life event comes from outside. -/
structure MonthIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop
    extends SettleIn I BI AI C s m lv sp mk person year R plans assess month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa where
  no_events : o.events = []

/-- **The household after a quiet month withheld what the month's pays did.** -/
theorem quiet_withheld [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N)) (refundTo : Fin N)
    (priced : Date → Sec → ℕ) (dues : List (TaxDue J)) (spendE spendF : ℕ) (day : Date) (gift : ℕ)
    (carried : Carry) (assessed : J → TaxYear → Option Assessment) :
    ({ afterGrowth (afterPayment h pays [] order refundTo priced dues spendE spendF day gift) [] payouts with
        carried := carried, assessed := assessed } : Household J P (Fin N) Sec W Status Item Carry).withheld =
      h.withheld ++ pays.flatMap Pay.withholdings ∧
    ({ afterGrowth (afterPayment h pays [] order refundTo priced dues spendE spendF day gift) [] payouts with
        carried := carried, assessed := assessed } : Household J P (Fin N) Sec W Status Item Carry).demanded =
      h.demanded ++ dues := by
  simp [afterGrowth, afterPayment, Household.receive]

/-- **One quiet month of the ledger against the specification's `step`.** From a state that stands for
a household whose register is clear (`TieBasket.Clear`), whose bill is what the household carries unpaid
(`Corr` with no fresh dues) and whose tax owing stands for the household's tax (`TieDues.DuesCorr`), an
empty order (`idle`: the rule is not asked, or refuses) and month inputs that correspond at the state the
book's `trade` leaves (`MonthIn`): the book's `trade` and the driver's settlement return in turn,
the `trade` changing only the shell's record; the month's fresh dues are paid with what was carried; the
state after stands for the household `step` gives, whose bill is again what it carries unpaid, and its tax
owing for that household's tax at the month's end; what the readings make of its withholding is what it
withheld toward each country in the month's tax year; that household's register is still clear; the payment's essentials and flexible spending are what `step` reports of
each, `step` charges no fee and nothing extra is paid; and the year before's close is the one the month's
dues read (`DuesFall.prepared`). Whether or not the month's income covers the payment, on any accounts. -/
theorem quiet_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv target : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow) (aw : TieDues.Awaiting R.country assess month h ow)
    (clear : TieBasket.Clear identical h.register)
    (idle : C.order s m lv target sp = none)
    (hin : MonthIn I BI AI C { s with shell := C.afterOrder s } m lv sp mk person year R plans
      assess month law before h a o u0 c0 u1 c1 f0 f1 fx pa)
    (est : Estimated I BI AI C { s with shell := C.afterOrder s } m lv sp R assess month law h a.elections) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Spent) (ow' : books.ledger.Owing),
      (modelBook I BI AI C).trade s m lv target sp =
        Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) ∧
      monthly.scheduled.settlement.settle (modelBook I BI AI C) { s with shell := C.afterOrder s } m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      Tie.Corr M person year R s' (Merrillfront.step plans identical assess month law before h a o).1 [] ow' ∧
      TieDues.DuesAt R.country (TieDues.calendar month + 1) month.taxYear
        (Merrillfront.step plans identical assess month law before h a o).1 ow' ∧
      (∀ k : Fin 2,
        withheldFigure (R.withheld k) year (person 0) (Merrillfront.step plans identical assess month law before h a o).1.withheld +
          withheldFigure (R.withheld k) year (person 1) (Merrillfront.step plans identical assess month law before h a o).1.withheld =
        Withheld.toward (Merrillfront.step plans identical assess month law before h a o).1.withheld (R.country k)
          month.taxYear) ∧
      TieBasket.Clear identical (Merrillfront.step plans identical assess month law before h a o).1.register ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      (Merrillfront.step plans identical assess month law before h a o).2.fee = 0 ∧
      paid.extra.val = 0 ∧
      ow'.before.closed = (DuesFall.prepared ow (TieDues.calendar month)).before.closed := by
  have hY1 : 1 ≤ month.year := by have := hin.year_two; omega
  have hne := TieFallDue.year_ne hY1
  have hnow : TieDues.calendar month ≠ 2 → knownIn assess month before h a = h.assessed := fun c2 =>
    knownIn_quiet assess month before h a (by rw [(TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1)]; simp only [decide_eq_false_iff_not]; exact c2)
  have kept : ∀ k : Fin 2, Withheld.toward (h.withheld ++ o.pays.flatMap Pay.withholdings) (R.country k)
      month.taxYear.before = Withheld.toward h.withheld (R.country k) month.taxYear.before := fun k => by
    rw [TieDues.toward_append, toward_none _ _ _ _ (pays_withheld_year _ _ hin.pays_year) hne, Nat.add_zero]
  have capB := TieFallDue.estimate_before assess month law before h a.elections R.country ow hY1 dc
    (fun k => (hin.paying k).2) aw hin.fits_jan
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, hext, hess, hflex, -, hW0, ⟨v0, hf0⟩, corr3⟩ :=
    income_phases I BI AI C { s with shell := C.afterOrder s } m lv sp person year R h (freshDues assess month law before h a o)
      corr o.pays []
      (fun s1 s2 h1 h2 hw => by
        obtain ⟨v, o', -, -, -, -, hf, hv, -⟩ := TieFallDue.fall_due_posted R.country hin.countries month law
          before h (knownIn assess month before h a) hnow (h.withheld ++ o.pays.flatMap Pay.withholdings)
          (Household.estimates assess month law before h a.elections) (C.estimate s2 m) ow
          s2.g.annual (C.calendar s2 m) (hin.calendar s1 s2 h1 h2) hY1 dc hin.paying
          (by rw [hw, hin.read_withheld 0, hin.read_withheld 1]) kept
          (TieFallDue.estimate_this assess month law before h a.elections R.country _ (est s1 s2 h1 h2))
          capB hin.dues_fit
        exact ⟨v, o', hf, hv⟩)
      hin.bill_fits plans a.funding a.refundTo o.quote (h.plan.essentials month) a.flexible (a.day month)
      (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hin.income
  obtain ⟨v, o', o1, w, d0, d1, hf, -, hwk, s0, st1⟩ := TieFallDue.fall_due_posted R.country hin.countries
    month law before h (knownIn assess month before h a) hnow (h.withheld ++ o.pays.flatMap Pay.withholdings)
    (Household.estimates assess month law before h a.elections) (C.estimate s2 m) ow
    s2.g.annual (C.calendar s2 m) (hin.calendar s1 s2 h1 h2) hY1 dc hin.paying
    (by rw [hW0, hin.read_withheld 0, hin.read_withheld 1]) kept
    (TieFallDue.estimate_this assess month law before h a.elections R.country _ (est s1 s2 h1 h2))
    capB hin.dues_fit
  rw [hf] at hf0
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hf0
  obtain ⟨-, ho⟩ := hf0
  rw [← ho] at corr3
  obtain ⟨s4, h4, corr4, -⟩ := grow_phase I BI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote (freshDues assess month law before h a o)
      (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hin.growth s1 s2 _ s3 h1 h2 h3)
  have hs := settle_runs I BI AI C { s with shell := C.afterOrder s } s1 s2 s3 s4 m lv sp mk
    (C.report s2 paid) h1 h2 h3 h4
  have eq := step_quiet_household plans identical assess month law before h a o clear
    _ rfl hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.no_events hin.pays_early hin.payouts_late
  obtain ⟨ess, flex⟩ := step_quiet_spending plans identical assess month law before h a o
    _ rfl hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  have fee := step_quiet_fee plans identical assess month law before h a o hin.no_fee
  obtain ⟨hwith0, hdem0⟩ := quiet_withheld h o.pays o.payouts (h.funding plans a.funding) a.refundTo o.quote
    (freshDues assess month law before h a o) (h.plan.essentials month) a.flexible (a.day month)
    (min a.charity a.flexible) h.carried h.assessed
  have hwith : (Merrillfront.step plans identical assess month law before h a o).1.withheld =
      h.withheld ++ o.pays.flatMap Pay.withholdings := by rw [eq]; exact hwith0
  have hdem : (Merrillfront.step plans identical assess month law before h a o).1.demanded =
      h.demanded ++ freshDues assess month law before h a o := by rw [eq]; exact hdem0
  have hrw : (Merrillfront.step plans identical assess month law before h a o).2.withheld =
      o.pays.flatMap Pay.withholdings := by
    have k := (step_taxKept plans identical assess month law before h a o).2
    rw [hwith] at k
    exact (List.append_cancel_left k).symm
  have dc' := TieFallDue.step_posted plans identical assess month law before h a o R.country ow o1 o'
    (C.estimate s2 m) w d0 d1
    hin.year_two (TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1) dc s0 st1 hin.paying
    (fun k => by rw [hwith]; exact hwk k)
    (fun k => by rw [hrw]; exact toward_none _ _ _ _ (pays_withheld_year _ _ hin.pays_year) hne)
    (fun k => by rw [hdem]; exact hin.on_account_fit k) (est s1 s2 h1 h2) aw hin.fits_jan hin.left_fits
  refine ⟨s2, s4, paid, o', trade_skipped I BI AI C s m lv target sp idle, hs, ?_, dc',
    fun k => by rw [hwith]; exact hin.read_withheld k, ?_, hess.trans ess.symm, hflex.trans flex.symm, fee, hext,
    (congrArg (·.closed) st1.before_rest).trans (congrArg (·.closed) s0.before_rest)⟩
  · rw [eq]
    exact corr_passengers person year R s4 _ _ _ _ corr4
  · refine clear_of_register clear ?_
    rw [eq]
    exact quiet_register h o.pays o.payouts (h.funding plans a.funding) h.books.holdings.cash a.refundTo
      (h.owed + ((freshDues assess month law before h a o).map (·.amount)).sum) (h.plan.essentials month + a.flexible)
      FundingMethod.ordered

end Merrillfront.Simulator.Ledger.TieMonth

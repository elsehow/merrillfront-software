module

public import Merrillfront.Simulator.Ledger.TieState
public import Merrillfront.Simulator.Ledger.TieBasket
public import Merrillfront.Simulator.Step.Spec

/-!
# One quiet month of the ledger against the specification's `step`

A quiet month is one whose order is empty (the rule is not asked, or refuses), with no death and not
the tax year's close. Here the ledger's whole month, as the driver runs it on the model book (the
book's `trade`, then `settlement.settle`, then `settlement.close`: the order `Scheduled.phases` fixes),
is set against the whole of the specification's `step`. The payment from cash may draw on any
account the order of payment lists that is not pretax, whether or not the month's income covers it.

* Section 1: each part of `step` the ledger has no counterpart for does nothing in such a month: the
  basket (`basket_nothing`), the contributions (`contributions_nothing`), the withdrawals
  (`withdrawals_nothing`), the life events
  (`events_nothing`), and the settling of the registers, where the wash sales are matched
  (`settle_nothing`), for a household whose register is clear (`TieBasket.Clear`).
* Section 2: so `step` is the receipt of the pays, the first tax payment, the spending and the receipt
  of the payouts (`step_quiet_household`), and reports the spending paid and no fee
  (`step_quiet_spending`, `step_quiet_fee`).
* Section 3: the driver's three phases on the model book, when the order is empty and no death or close
  is due.
* Section 4: what the month is told on the two sides (`MonthIn`, extending `SettleIn`, the clauses a
  month with a death shares), and the month (`quiet_month`).

**Where the two months differ.** `SettleIn.no_fresh_dues` asks that the law demand nothing fresh in the
month, and the correspondence going in (`Corr` with no fresh dues) that the ledger's bill be what the
household carries unpaid; the ledger's side, that nothing of its tax owing falls due (`Dues.Still`, which
the run's `TieDues.DuesCorr` gives in such a month). Neither is a matter of scope alone: the specification dates a year's tax by the
law's calendar (`Laws.dues`: instalments on the law's days, the balance on its due day once the year is
assessed), and the ledger posts a year's whole tax to its bill at the year's close and settles it in the
next payment. The month theorem holds where both are silent.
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

/-- The household after the specification's quiet month, as `step` writes it: the household after the
last receipt, with the month's records. -/
theorem step_quiet_raw [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (clear : TieBasket.Clear identical h.register)
    (hassess : Laws.assessing month before = false)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed h.assessed h.demanded
      (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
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
        carried := h.carried
        assessed := Assessed.record month (none : Option (Assessed J Carry)) h.assessed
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
      (Assessed.record month (none : Option (Assessed J Carry)) h.assessed) h.demanded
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
  simp only [hassess, Bool.false_eq_true, ↓reduceIte, e1, e2, hwithdraw,
    List.filter_nil, Household.contribute, Household.withdraw, e4, e5, e6, e7, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, hevents, Household.liveAll, hmethod,
    Option.map_none, Option.getD_none, e9, firstPaid, spentAfter]

/-- **The household after the specification's quiet month.** For a household the ledger covers, in a
month that assesses nothing and in which the law demands nothing fresh, with a basket of nothing, no
contribution, no withdrawal and no life event, every pay dated on or before the action's day and every
payout after it, `step` is the receipt of the pays, the payment of what is carried unpaid, the spending
and the receipt of the payouts. -/
theorem step_quiet_household [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (clear : TieBasket.Clear identical h.register)
    (hassess : Laws.assessing month before = false)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed h.assessed h.demanded
      (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered) (hevents : o.events = [])
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote dues
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts with carried := h.carried, assessed := h.assessed } := by
  rw [step_quiet_raw plans identical assess month law before h a o clear hassess dues hdues hsells hbuys htransfers
    hfee hcontrib hwithdraw hmethod hevents hpays hpayouts]
  exact (congrArg
    (fun x : Household J P (Fin N) Sec W Status Item Carry =>
      ({ x with carried := h.carried, assessed := h.assessed } :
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
    (hassess : Laws.assessing month before = false)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed h.assessed h.demanded
      (h.withheld ++ o.pays.flatMap Pay.withholdings) = dues)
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
      (Assessed.record month (none : Option (Assessed J Carry)) h.assessed) h.demanded
      (h.withheld ++ (h.receive o.pays []).2.2.2) = dues := hdues
  simp only [Merrillfront.step]
  simp only [hassess, Bool.false_eq_true, ↓reduceIte, e1, e2, hwithdraw,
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

/-- With no death and no year's close due, the driver's close leaves the book and the receipt. -/
theorem close_skipped [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize) (lv : Level)
    (receipt : Receipt) (alive : C.death s m lv = Result.ok none) (open_ : C.closes s m = false) :
    monthly.scheduled.settlement.close (modelBook I BI AI C) s m lv false receipt =
      Result.ok (receipt, s) := by
  simp [monthly.scheduled.settlement.close, modelBook, alive, open_]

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

/-- **What a month's settlement is told on the two sides, and that they correspond**: what `Outside`, the
action and the laws must be for the ledger's month inputs, the order, the close and the life events
aside. The ledger's side is the shell's conversions `C` at the state `s` the settlement starts from, the
month `m`, the level `lv`, the spending `sp` and the market `mk`; the specification's is the month
`month`, its laws, the action `a` and what comes from outside, `o`.

The specification's month:
* `not_assessing`: the month assesses no year.
* `away`, `calendar`: the month is one in which no country's tax has a day (May, July, August, October,
  November), and the shell's calendar month of it, at the state the income records leave, is its own.
* `no_fresh_dues`: the law demands nothing fresh in the month, instalment or balance, whatever was
  demanded and withheld before; what is paid is what the household carries unpaid.
* `no_sells`, `no_buys`, `no_transfers`, `no_fee`: the action's basket is of nothing.
* `no_contributions`, `no_withdrawals`: it contributes nothing and withdraws nothing from a plan.
* `ordered`: the spending is paid from the funding order in turn.

The month's parts correspond:
* `pays_early`, `payouts_late`: every pay is dated on or before the action's day, where the ledger
  records the wages and income before its payment; every payout is dated after it, where the ledger grows
  after its payment.
* `income`: the pay, the income and the payment correspond (`IncomeIn`), the specification's side being
  the month's pays, the action's funding order, the plan's essentials and the action's flexible
  spending, with no fresh dues.
* `growth`: at the state the payment returns, the growth corresponds (`GrowIn`), the specification's
  side being the month's payouts. -/
structure SettleIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop where
  not_assessing : Laws.assessing month before = false
  away : month.index % 12 + 1 = 5 ∨ month.index % 12 + 1 = 7 ∨ month.index % 12 + 1 = 8 ∨
    month.index % 12 + 1 = 10 ∨ month.index % 12 + 1 = 11
  calendar : ∀ s1 s2, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → (C.calendar s2 m).val = month.index % 12 + 1
  no_fresh_dues : ∀ demanded withheld, Laws.dues month law before h.assessed h.assessed demanded withheld = []
  no_sells : a.sells = []
  no_buys : a.buys = []
  no_transfers : a.transfers = []
  no_fee : a.fee = 0
  no_contributions : a.contributions = []
  no_withdrawals : a.withdrawals = []
  ordered : a.spending = FundingMethod.ordered
  pays_early : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days
  payouts_late : ∀ p ∈ o.payouts, (a.day month).days < p.date.days
  income : IncomeIn I BI AI C s m lv sp person year R h [] o.pays [] plans a.funding a.refundTo
    (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa
  growth : ∀ (s1 s2 : MState M S) (r : core.result.Result Paid E) (s3 : MState M S),
    (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 →
    (modelBook I BI AI C).pay s2 m sp = Result.ok (r, s3) →
    GrowIn C s3 sp mk person year R
      (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote [] (h.plan.essentials month)
        a.flexible (a.day month) (min a.charity a.flexible)) [] o.payouts

/-- **What a quiet month is told on the two sides, and that they correspond**: the settlement's inputs
(`SettleIn`), and the month is quiet at the close (`closing` is the level there) and in its events:
* `quiet_close`: at the state the settlement returns, no death is passed and the tax year does not close.
* `no_events`: no life event comes from outside. -/
structure MonthIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv closing : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop
    extends SettleIn I BI AI C s m lv sp mk person year R plans month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa where
  quiet_close : ∀ (r : core.result.Result Receipt E) (s4 : MState M S),
    monthly.scheduled.settlement.settle (modelBook I BI AI C) s m lv sp mk = Result.ok (r, s4) →
    C.death s4 m closing = Result.ok none ∧ C.closes s4 m = false
  no_events : o.events = []

/-- **One quiet month of the ledger against the specification's `step`.** From a state that stands for
a household whose register is clear (`TieBasket.Clear`), whose bill is what the household carries unpaid (`Corr` with no fresh
dues), an empty order (`idle`: the rule is not asked, or refuses) and month inputs that correspond
at the state the book's `trade` leaves (`MonthIn`): the book's `trade`, the driver's settlement and close
return in turn, the `trade` changing only the shell's record and the close leaving the book; the state
after stands for the household `step` gives, whose bill is again what it carries unpaid; that household's
register is still clear; the payment's essentials and flexible spending are what `step` reports of each, `step`
charges no fee and nothing extra is paid. Whether or not the month's income covers the payment, on any
accounts. -/
theorem quiet_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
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
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s h [] ow)
    (settled : ow.before.assessed = true → ∀ k : Fin 2, ow.before.settled.val[k.val]! = true)
    (clear : TieBasket.Clear identical h.register)
    (idle : C.order s m lv target sp = none)
    (hin : MonthIn I BI AI C { s with shell := C.afterOrder s } m lv closing sp mk person year R plans
      month law before h a o u0 c0 u1 c1 f0 f1 fx pa) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Spent),
      (modelBook I BI AI C).trade s m lv target sp =
        Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) ∧
      monthly.scheduled.settlement.settle (modelBook I BI AI C) { s with shell := C.afterOrder s } m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      monthly.scheduled.settlement.close (modelBook I BI AI C) s' m closing false
        (C.receipt s' (C.report s2 paid)) = Result.ok (C.receipt s' (C.report s2 paid), s') ∧
      Tie.Corr M person year R s' (Merrillfront.step plans identical assess month law before h a o).1 [] ow ∧
      TieBasket.Clear identical (Merrillfront.step plans identical assess month law before h a o).1.register ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      (Merrillfront.step plans identical assess month law before h a o).2.fee = 0 ∧
      paid.extra.val = 0 := by
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, hext, hess, hflex, -, hW0, ⟨v0, hf0⟩, corr3⟩ :=
    income_phases I BI AI C { s with shell := C.afterOrder s } m lv sp person year R h [] corr
      o.pays [] (fun s1 s2 h1 h2 hw => ⟨0#i64, ow, Dues.fall_due_still_eq ow _ _
        ⟨by rw [hin.calendar s1 s2 h1 h2]; exact hin.away, settled⟩ (by rw [hw]; rfl), by simp⟩)
      (quiet_fits corr)
      plans a.funding a.refundTo o.quote (h.plan.essentials month) a.flexible (a.day month)
      (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hin.income
  rw [quiet_owing ⟨by rw [hin.calendar s1 s2 h1 h2]; exact hin.away, settled⟩ (by rw [hW0]; rfl) hf0] at corr3
  obtain ⟨s4, h4, corr4, -⟩ := grow_phase I BI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote [] (h.plan.essentials month)
      a.flexible (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hin.growth s1 s2 _ s3 h1 h2 h3)
  have hs := settle_runs I BI AI C { s with shell := C.afterOrder s } s1 s2 s3 s4 m lv sp mk
    (C.report s2 paid) h1 h2 h3 h4
  obtain ⟨alive, open_⟩ := hin.quiet_close _ s4 hs
  have eq := step_quiet_household plans identical assess month law before h a o clear
    hin.not_assessing [] (hin.no_fresh_dues _ _) hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.no_events hin.pays_early hin.payouts_late
  obtain ⟨ess, flex⟩ := step_quiet_spending plans identical assess month law before h a o
    hin.not_assessing [] (hin.no_fresh_dues _ _) hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  have fee := step_quiet_fee plans identical assess month law before h a o hin.no_fee
  refine ⟨s2, s4, paid, trade_skipped I BI AI C s m lv target sp idle, hs,
    close_skipped I BI AI C s4 m closing _ alive open_, ?_, ?_, hess.trans ess.symm, hflex.trans flex.symm,
    fee, hext⟩
  · rw [eq]
    exact corr_passengers person year R s4 _ _ h.carried h.assessed corr4
  · refine clear_of_register clear ?_
    rw [eq]
    exact quiet_register h o.pays o.payouts (h.funding plans a.funding) h.books.holdings.cash a.refundTo
      (h.owed + (([] : List (TaxDue J)).map (·.amount)).sum) (h.plan.essentials month + a.flexible)
      FundingMethod.ordered

end Merrillfront.Simulator.Ledger.TieMonth

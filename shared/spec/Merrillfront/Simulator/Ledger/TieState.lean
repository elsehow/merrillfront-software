module

public import Merrillfront.Simulator.Ledger.TieGrow
public import Merrillfront.Simulator.Ledger.TiePayCash

/-!
# The month's phases on the model state, against the specification

`TiePayCash.pay_cash_slice` and `TieGrow.grow_slice` tie the ledger's integer functions to parts of
the specification's month. Here the same is said of the phases the month proof runs on the model state
(`MState`, of `Month.lean`), so that the statements speak of `Corr` itself:

* `income_phases`: `Month.wagesPhase`, `incomePhase` and `payPhase` (the month's dues posted,
  then the payment from cash), in that order, from a state that stands for the household `h` owing what
  it carried (`Corr`), return, and the state after stands for the household after the specification's
  receipt, first tax payment and spending (`TieIncome.afterPayment`), whether or not the income covers
  the payment. The month's fresh dues `dues` are what the ledger's `fall_due` demands
  (`TieFallDue.fall_due_posted` says when).
* `grow_phase`: `Month.growPhase`, from a state that stands for a household owing exactly its dues
  (the state a payment leaves), returns, and the state after stands for the household after the
  specification's receipt of the rest of the month (`TieGrow.afterGrowth`).

What each phase is told on the two sides, and that the two correspond, is one definition for each:
`IncomeIn` and `GrowIn`, of what the ledger's month is told (`Month.Run`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieState

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.PayCash Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.Figures Merrillfront.Simulator.Ledger.TieIncome
  Merrillfront.Simulator.Ledger.TieGrow

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ} {L : Type} {M : Spec J P Sec W N L} {A : Type}

/-! ## 1. What each model phase leaves of the state -/

omit [DecidableEq J] in
/-- A phase that keeps the lots returns the state with the new ghost and the same real lots. -/
theorem keep_state (s : MState M) (g' : Ghost J P Sec W N) (h1 : g'.lots = s.g.lots) :
    ∃ s', keep s g' = Result.ok s' ∧ s'.g = g' ∧ s'.lots = s.lots := by
  unfold keep
  simp only [h1, ↓reduceDIte]
  exact ⟨_, rfl, rfl, rfl⟩

omit [DecidableEq J] in
/-- The pay record changes only the pay totals. -/
theorem wages_state (C : Run A) (s : MState M) (pay' : books.ledger.Pay)
    (hr : books.ledger.record_pay s.g.pay C.told.wages C.told.fx = Result.ok (core.result.Result.Ok (), pay')) :
    ∃ s1, wagesPhase C s = Result.ok s1 ∧ s1.g = { s.g with pay := pay' } ∧ s1.lots = s.lots := by
  obtain ⟨s1, hk, h⟩ := keep_state s { s.g with pay := pay' } rfl
  exact ⟨s1, by simp [wagesPhase, accept, Ghost.recordPay, hr, hk], h⟩

omit [DecidableEq J] in
/-- The income record changes only the year's income figures. -/
theorem income_state (C : Run A) (s : MState M) (credits : Array U64 2#usize) (annual' : books.ledger.Annual)
    (hr : books.ledger.record_income s.g.annual C.told.facts C.told.fx =
      Result.ok (core.result.Result.Ok credits, annual')) :
    ∃ s1, incomePhase C s = Result.ok s1 ∧ s1.g = { s.g with annual := annual' } ∧ s1.lots = s.lots := by
  obtain ⟨s1, hk, h⟩ := keep_state s { s.g with annual := annual' } rfl
  exact ⟨s1, by simp [incomePhase, accept, Ghost.recordIncome, hr, hk], h⟩

/-- When the month's dues are posted (`Ghost.postDues` returns `v`, the bill `bill` and the tax owing `o'`),
the payment from cash is made from the state they leave. -/
theorem pay_state (C : Run A) (s : MState M) (v bill : I64) (o' : books.ledger.Owing)
    (hd : Ghost.postDues s.g (BeginMonth.monthOf C.terms.calendar C.month) (s.g.estimate) =
      Result.ok (.Ok v, { s.g with cash := { s.g.cash with bill := bill }, owing := o' })) :
    ∃ s1, s1.g = { s.g with cash := { s.g.cash with bill := bill }, owing := o' } ∧ s1.lots = s.lots ∧
      ∀ s' paid, payCashPhase s1 C.payArgs = Result.ok (core.result.Result.Ok paid, s') →
        payPhase C s = Result.ok (paid, s') := by
  obtain ⟨s1, hk, hg, hl⟩ := keep_state s
    { s.g with cash := { s.g.cash with bill := bill }, owing := o' } rfl
  refine ⟨s1, hg, hl, fun s' paid hp => ?_⟩
  simp [payPhase, accept, BeginMonth.month_of_eq, hd, hk, hp]

/-- **Each country's withholding of the year**, the two owners' toward it added, when they fit `u64`. -/
theorem withheldV_eq (w : Array (Array U64 2#usize) 2#usize)
    (h : ∀ k : Fin 2, figureAt w 0 k.val + figureAt w 1 k.val ≤ top) :
    Closes.withheldV (rowsOf w) =
      some (figureAt w 0 0 + figureAt w 1 0, figureAt w 0 1 + figureAt w 1 1) := by
  have h0 := h 0
  have h1 := h 1
  unfold figureAt at h0 h1 ⊢
  unfold Closes.withheldV
  simp only [Fin.val_zero, Fin.val_one, List.getElem!_eq_getElem?_getD] at h0 h1 ⊢
  exact ite_eq_left ⟨h0, h1⟩

omit [DecidableEq J] in
/-- The growth, when the ledger's goes through: the cash and the tallies are the growth's, the pay and
income figures and the real lots are as they were. -/
theorem grow_state (C : Run A) (s : MState M) (cash' : books.ledger.Cash) (tallies' : books.ledger.Tallies)
    (hg : books.ledger.grow s.g.cash s.g.tallies (C.growArgs s).taxable (C.growArgs s).units
      (C.growArgs s).quote (C.growArgs s).rates (C.growArgs s).weights =
        Result.ok (core.result.Result.Ok (), cash', tallies')) :
    ∃ s', growPhase C s = Result.ok s' ∧ s'.g.cash = cash' ∧
      s'.g.tallies = tallies' ∧ s'.g.pay = s.g.pay ∧ s'.g.annual = s.g.annual ∧ s'.g.owing = s.g.owing ∧
      s'.lots = s.lots := by
  obtain ⟨s', hk, hg', hl⟩ := keep_state s
    { s.g with
      cash := cash', tallies := tallies'
      posted := s.g.posted ++ growEntries s.g.cash.accounts.val (C.growArgs s).taxable.val
        (C.growArgs s).units (C.growArgs s).rates (C.growArgs s).quote } rfl
  refine ⟨s', ?_, by rw [hg'], by rw [hg'], by rw [hg'], by rw [hg'], by rw [hg'], hl⟩
  simp [growPhase, accept, Ghost.grow, hg, hk]

/-- An array of two is made of its two places. -/
theorem made2 {α : Type} (x : Array α 2#usize) :
    Array.make 2#usize [x.val[0]'(by simp), x.val[1]'(by simp)] = x := by
  apply (Std.Array.eq_iff _ _).mpr
  have len : x.val.length = 2 := x.property
  apply List.ext_getElem (by simp [Array.make, len])
  intro i h1 _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Array.make] at h1; omega
  all_goals rfl

/-- The payment from cash, under its preconditions: the integer payment returns, the phase returns its
result, and the state after has the payment's cash, the pay totals, the income figures and the tallies
as they were, and the same real lots. -/
theorem payCashPhase_state (s : MState M) (a : PayCashArgs) (hpre : PayCashPre M s a) :
    ∃ r cash' who' s',
      books.ledger.pay_cash s.g.cash s.g.who a.taxable a.month a.income a.asked a.order a.pretax =
        Result.ok (r, cash', who') ∧
      payCashPhase s a = Result.ok (r, s') ∧ s'.g.cash = cash' ∧ s'.g.annual = s.g.annual ∧
      s'.g.pay = s.g.pay ∧ s'.g.tallies = s.g.tallies ∧ s'.g.owing = s.g.owing ∧ s'.lots = s.lots := by
  obtain ⟨htl, hord, hlN⟩ := hpre
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (pay_cash_posts s.g.cash s.g.who a.taxable a.month a.income
    a.asked a.order a.pretax htl hord hlN (b := journal.books s.g) (lots := s.lots) ⟨s.inv, s.rep, rfl⟩)
  obtain ⟨r, cash', who'⟩ := out
  obtain ⟨e, b', k, hrun, ⟨hinv, hrep, hcash⟩, -⟩ := hpost
  obtain ⟨s', hs'⟩ := finish_returns s { s.g with cash := cash', who := who' } s.lots hinv
    (e, b') ⟨⟨k, hrun⟩, withCash_eq_self _ _ hcash, hrep⟩
  obtain ⟨-, p, -, hg, hl⟩ := finish_spec hs'
  refine ⟨r, cash', who', s', hout, ?_, by rw [hg], by rw [hg], by rw [hg], by rw [hg], by rw [hg], hl⟩
  unfold payCashPhase
  rw [hout]
  simp only [bind_ok]
  simp [hs']

/-! ## 2. The figures after the payment -/

/-- The year's pay and income figures after the two records and the payment stand for the household
after: each grew by the month's, the payment left them, and of the records `step` keeps of this part of
the month only the pays are income. -/
theorem figureCorr_after (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (pay pay' : books.ledger.Pay) (annual annual' annual'' : books.ledger.Annual)
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (specOrder : FundingOrder (Fin N)) (refundTo : Fin N) (priced : Date → Sec → ℕ)
    (dues : List (TaxDue J)) (E F : ℕ) (day : Date) (gift : ℕ)
    (fig : FigureCorr person year R pay annual h)
    (hpay : ∀ i k : Fin 2, figureAt pay'.total i.val k.val =
      figureAt pay.total i.val k.val + paidFigure (R.pay k) year (person i) (pays.map Pay.payment))
    (hla : ∀ i k : Fin 2, figureAt annual'.leave i.val k.val =
      figureAt annual.leave i.val k.val + paidFigure (R.leave k) year (person i) (pays.map Pay.payment))
    (hba : ∀ (i : Fin 2) (k : Fin 4), figureAt annual'.benefits i.val k.val =
      figureAt annual.benefits i.val k.val +
        paidFigure (R.benefit k) year (person i) (pays.map Pay.payment))
    (hwa : ∀ i k : Fin 2, figureAt annual'.withheld i.val k.val = figureAt annual.withheld i.val k.val +
      withheldFigure (R.withheld k) year (person i) (pays.flatMap Pay.withholdings))
    (hwp : rowsOf annual''.withheld = rowsOf annual'.withheld)
    (hlp : rowsOf annual''.leave = rowsOf annual'.leave)
    (hbp : rowsOf annual''.benefits = rowsOf annual'.benefits)
    (zero : ∀ (x : Payment P (Fin N) Item) (k : Fin 4), x.account ∈ specOrder.accounts → isDrawn x = true →
      R.drawn k x = 0) :
    FigureCorr person year R pay' annual''
      (afterPayment h pays payouts specOrder refundTo priced dues E F day gift) := by
  have fold : ∀ (read : Payment P (Fin N) Item → ℕ) (who : P),
      paidFigure read year who (afterPayment h pays payouts specOrder refundTo priced dues E F day gift).paid =
        paidFigure read year who h.paid + paidFigure read year who (pays.map Pay.payment) := fun read who =>
    month_figure read year who h (h.receive pays payouts).1 pays payouts specOrder
      h.books.holdings.cash (Household.sourcesOf (h.receive pays payouts).2.1) refundTo
      (h.owed + (dues.map (·.amount)).sum) (priced day) day E gift
      (((h.receive pays payouts).1.payTax specOrder h.books.holdings.cash
        (Household.sourcesOf (h.receive pays payouts).2.1) refundTo (h.owed + (dues.map (·.amount)).sum)).1.spendFrom
        specOrder h.books.holdings.cash
        (Household.sourcesOf (h.receive pays payouts).2.1) (E + F)).2.1 h.paid
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, fun i k => ?_⟩
  · rw [hpay i k, fig.pay i k, fold]
  · have same : figureAt annual''.leave i.val k.val = figureAt annual'.leave i.val k.val := by
      unfold figureAt; rw [hlp]
    rw [same, hla i k, fig.leave i k, fold]
  · have same : figureAt annual''.benefits i.val k.val = figureAt annual'.benefits i.val k.val := by
      unfold figureAt; rw [hbp]
    have drawn := month_drawn (R.drawn k) year (person i) h (h.receive pays payouts).1 pays payouts specOrder
      h.books.holdings.cash (Household.sourcesOf (h.receive pays payouts).2.1) refundTo
      (h.owed + (dues.map (·.amount)).sum) (priced day) day E
      gift (E + F) .ordered h.paid fun x m d => zero x k m d
    rw [same, hba i k, fig.benefits i k, fold]
    show _ = _ + drawnFigure (R.drawn k) year (person i) (h.paid ++ _)
    rw [drawn]
    omega
  · have same : figureAt annual''.withheld i.val k.val = figureAt annual'.withheld i.val k.val := by
      unfold figureAt; rw [hwp]
    show _ = withheldFigure _ _ _ (h.withheld ++ pays.flatMap Pay.withholdings)
    rw [same, hwa i k, fig.withheld i k, withheldFigure_append]

/-! ## 3. The inputs that correspond -/

/-- **What the month's pay, income and payment are told on the two sides, and that they correspond.**
The ledger's side is what it is told of the month; the
specification's side is the pays and payouts received before the spending, the action's funding order
`funding` (the step pays by it without the plans: `Household.funding`), the essentials `E` and the
flexible spending `F`.

* `taxable`, `pre`: the payment's taxable index is the books' taxable account, and its arguments are in
  range (`PayCashPre`).
* `refund_into` to `covered_fits`: what `TiePayCash.pay_cash_slice` asks: the account a net refund is
  received in (`refundTo`, as the action names it) is the taxable account, where the ledger banks it; the taxable
  account is in the funding order and among the receipt's sources, nothing extra is asked, the receipt
  deposits the ledger's income in the taxable account, the cash that can be spent fits 64 bits, and so
  does the taxable account's cash with what a covering income leaves over once the month's tax (what was
  carried and the fresh `dues`) is paid.
* `listed`, `plans_pretax`: the action's funding order is the ledger's order of payment, and the
  household's plans among its accounts are the ledger's pretax accounts. From them the two sides pay
  from the same accounts in the same order (`TiePayCash.payOrder_of_funding`).
* `no_drawn`: the readings read nothing in the benefit figures of a withdrawal from an account that is
  not pretax.
* `owner0`, `owner1`, `withheld`: each owner's amounts are what the readings make of the pays; what each
  owner's facts had withheld toward each country, in US cents, is what the readings make of what the pays
  withheld toward it.
* `fits`: the year's figures with the month's fit 64 bits.
* `quiet`: the receipts before the spending read nothing in the payout tallies. -/
structure IncomeIn (C : Run A) (s : MState M) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (plans : Plans J W) (funding : FundingOrder (Fin N)) (refundTo : Fin N) (spendE spendF : ℕ) : Prop where
  taxable : C.terms.taxable.val = M.taxable.val
  pre : PayCashPre M s C.payArgs
  refund_into : refundTo = M.taxable
  ordered : M.taxable ∈ (h.funding plans funding).accounts
  asked : C.told.asked.val[0]!.val = spendE ∧ C.told.asked.val[1]!.val = spendF ∧ C.told.asked.val[2]!.val = 0
  source : M.taxable ∈ Household.sourcesOf (h.receive pays payouts).2.1
  income_nonneg : 0 ≤ C.told.income.val
  received : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
    h.books.holdings.cash j + if j = M.taxable then C.told.income.val.toNat else 0
  cash_fits : cashIn s.g.cash.accounts.val C.terms.cash_order.val C.terms.pretax.val ≤ top
  covered_fits : (h.owed : ℤ) + (dues.map (·.amount)).sum + ((spendE + spendF : ℕ) : ℤ) ≤ C.told.income.val →
    (cashAt s.g.cash.accounts.val C.terms.taxable.val : ℤ) + C.told.income.val - (h.owed + (dues.map (·.amount)).sum) -
      ((spendE + spendF : ℕ) : ℤ) ≤ top
  listed : funding.accounts.map Fin.val = C.terms.cash_order.val.map (·.val)
  plans_pretax : ∀ j ∈ funding.accounts, h.isPlan plans j = C.terms.pretax.val[j.val]!
  no_drawn : ∀ (x : Payment P (Fin N) Item) (k : Fin 4), C.terms.pretax.val[x.account.val]! = false →
    isDrawn x = true → R.drawn k x = 0
  owner0 : OwnerIn R year (person 0) (C.pay 0 0) (C.pay 0 1) (C.facts 0) C.told.fx (pays.map Pay.payment)
  owner1 : OwnerIn R year (person 1) (C.pay 1 0) (C.pay 1 1) (C.facts 1) C.told.fx (pays.map Pay.payment)
  withheld : ∀ k : Fin 2,
    Year.credit (wv (C.facts 0) k.val 0) (wv (C.facts 0) k.val 1) C.told.fx.val =
      some (withheldFigure (R.withheld k) year (person 0) (pays.flatMap Pay.withholdings)) ∧
    Year.credit (wv (C.facts 1) k.val 0) (wv (C.facts 1) k.val 1) C.told.fx.val =
      some (withheldFigure (R.withheld k) year (person 1) (pays.flatMap Pay.withholdings))
  fits : FiguresFit person year R (h.paid ++ pays.map Pay.payment)
    (h.withheld ++ pays.flatMap Pay.withholdings)
  quiet : ∀ i k : Fin 2,
    receivedFigure (R.payout k) year (person i) (h.receive pays payouts).2.2.1 = 0

/-- **What the month's growth is told on the two sides, and that they correspond.** The ledger's side is
the growth's arguments at the state it is called on; the specification's side is the pays
and payouts received after the spending.

* `goes`: the integer growth is not refused (every receipt, the bill and the tallies fit).
* `receipts`: the receipt deposits in each account what the ledger computes for it.
* `tallies`: what the ledger adds to each owner's payout tallies is what the readings make of the
  receipt's records.
* `no_pay`, `no_leave`, `no_benefit`, `no_withheld`: the receipts after the spending are no pay, leave or
  benefit, and nothing is withheld from them. -/
structure GrowIn (C : Run A) (s : MState M) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) : Prop where
  goes : ∀ p, books.ledger.grow s.g.cash s.g.tallies (C.growArgs s).taxable
    (C.growArgs s).units (C.growArgs s).quote (C.growArgs s).rates
    (C.growArgs s).weights = Result.ok p →
    p.1 = core.result.Result.Ok ()
  receipts : ∀ (j : Fin N) (r : ℕ × ℕ × ℕ),
    receiptAt s.g.cash.accounts.val (C.growArgs s).taxable.val (C.growArgs s).units
      (C.growArgs s).rates (C.growArgs s).quote j.val = some r →
    (g.receive pays payouts).1.books.holdings.cash j = g.books.holdings.cash j + total r
  tallies : ∀ (got : books.postings.Got) (add : Fin 2 → Fin 2 → ℕ),
    receiptAt s.g.cash.accounts.val (C.growArgs s).taxable.val (C.growArgs s).units
      (C.growArgs s).rates (C.growArgs s).quote (C.growArgs s).taxable.val =
        some (got.interest.val, got.stock.val, got.bond.val) →
    TallyAdds got (C.growArgs s).weights add →
    ∀ i k : Fin 2, add i k = receivedFigure (R.payout k) year (person i) (g.receive pays payouts).2.2.1
  no_pay : ∀ i k : Fin 2, paidFigure (R.pay k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_leave : ∀ i k : Fin 2, paidFigure (R.leave k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_benefit : ∀ (i : Fin 2) (k : Fin 4),
    paidFigure (R.benefit k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_withheld : ∀ i k : Fin 2,
    withheldFigure (R.withheld k) year (person i) (g.receive pays payouts).2.2.2 = 0

/-! ## 4. The phases -/

/-- **The pay, income and payment phases against the specification's receipt, first tax
payment and spending.** From a state that stands for the household `h`, owing what it carried (`Corr` with
no fresh dues), and inputs that correspond (`IncomeIn`), `record_wages`, `record_income` and `pay` return
in turn, the payment is reported, and the state after stands for the household after (`afterPayment`),
which owes what the tax payment left unpaid. The month's fresh dues are `dues`: the ledger's `fall_due`,
from the tax owing `ow`, on the year's figures with the month's income (each country's withholding being
the two owners' figures added, as the conclusion says), demands their total (`due`), and the state after
holds the tax owing it leaves; their total with what was carried fits `i64` (`bill_fits`). What was paid of the essentials
and of the flexible spending is what the specification's `step` reports of each; nothing extra is paid.
This holds whether or not the income covers the payment, on any accounts: the payment from cash touches
neither the lots nor the sheltered units, nor the pretax accounts. -/
theorem income_phases (C : Run A) (s : MState M) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s h [] ow)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (due : ∀ s1 s2, wagesPhase C s = Result.ok s1 →
      incomePhase C s1 = Result.ok s2 →
      Closes.withheldV (rowsOf s2.g.annual.withheld) =
        some (withheldFigure (R.withheld 0) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
            withheldFigure (R.withheld 0) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings),
          withheldFigure (R.withheld 1) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
            withheldFigure (R.withheld 1) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings)) →
      ∃ (v : I64) (o' : books.ledger.Owing),
        books.ledger.fall_due ow s2.g.annual (BeginMonth.monthOf C.terms.calendar C.month) (s2.g.estimate) = Result.ok (.Ok v, o') ∧
        v.val = (dues.map (·.amount)).sum)
    (bill_fits : -2 ^ 63 ≤ (h.owed : ℤ) + (dues.map (·.amount)).sum ∧ (h.owed : ℤ) + (dues.map (·.amount)).sum < 2 ^ 63)
    (plans : Plans J W) (funding : FundingOrder (Fin N)) (refundTo : Fin N) (priced : Date → Sec → ℕ)
    (spendE spendF : ℕ) (day : Date) (gift : ℕ)
    (hin : IncomeIn C s person year R h dues pays payouts plans funding refundTo spendE spendF) :
    let specOrder := h.funding plans funding
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTax specOrder h.books.holdings.cash sources refundTo (h.owed + (dues.map (·.amount)).sum)
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (spendE + spendF)
    ∃ s1 s2 s3 paid,
      wagesPhase C s = Result.ok s1 ∧
      incomePhase C s1 = Result.ok s2 ∧
      payPhase C s2 =
        Result.ok (paid, s3) ∧
      s3.lots = s.lots ∧ paid.extra.val = 0 ∧
      paid.essential.val = min spendE (spendE + spendF - spent.2.2) ∧
      paid.flexible.val = spendE + spendF - spent.2.2 - min spendE (spendE + spendF - spent.2.2) ∧
      paid.unfunded.val = first.2.2.1.unpaid -
        olderV (h.owed + (dues.map (·.amount)).sum) h.owed first.2.2.1.unpaid ∧
      Closes.withheldV (rowsOf s2.g.annual.withheld) =
        some (withheldFigure (R.withheld 0) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
          withheldFigure (R.withheld 0) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings),
        withheldFigure (R.withheld 1) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
          withheldFigure (R.withheld 1) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings)) ∧
      (∃ v : I64, books.ledger.fall_due ow s2.g.annual (BeginMonth.monthOf C.terms.calendar C.month) (s2.g.estimate) = Result.ok (.Ok v, s3.g.owing)) ∧
      Tie.Corr M person year R s3
        (afterPayment h pays payouts specOrder refundTo priced dues spendE spendF day gift) [] s3.g.owing := by
  intro specOrder inc sources first spent
  have into := hin.refund_into
  subst into
  obtain ⟨hcash, hfig, htal, hquiet⟩ := corr
  let wt : Fin 2 → Fin 2 → ℕ := fun i k =>
    withheldFigure (R.withheld k) year (person i) (pays.flatMap Pay.withholdings)
  have fitPay : ∀ i k : Fin 2, figureAt s.g.pay.total i.val k.val +
      paidFigure (R.pay k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    rw [hfig.pay i k, ← paidFigure_append]
    exact hin.fits.pay i k
  have fitLeave : ∀ i k : Fin 2, figureAt s.g.annual.leave i.val k.val +
      paidFigure (R.leave k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    rw [hfig.leave i k, ← paidFigure_append]
    exact hin.fits.leave i k
  have fitBen : ∀ (i : Fin 2) (k : Fin 4), figureAt s.g.annual.benefits i.val k.val +
      paidFigure (R.benefit k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    have f := hin.fits.benefits i k
    have z : drawnFigure (R.drawn k) year (person i) (pays.map Pay.payment) = 0 :=
      drawnFigure_none _ _ _ _ fun x mem d => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
        simp [pay_not_drawn] at d
    rw [paidFigure_append, drawnFigure_append, z] at f
    rw [hfig.benefits i k]
    omega
  have fitw : ∀ i k : Fin 2, figureAt s.g.annual.withheld i.val k.val + wt i k ≤ top := fun i k => by
    have c := hin.fits.credit i
    rw [withheldFigure_append, withheldFigure_append] at c
    rw [hfig.withheld i k]
    rcases fin2 k with rfl | rfl <;> simp only [wt] <;> omega
  have fitc : ∀ i : Fin 2, wt i 0 + wt i 1 ≤ top := fun i => by
    have c := hin.fits.credit i
    rw [withheldFigure_append, withheldFigure_append] at c
    simp only [wt]
    omega
  -- the pay record
  have hw : Array.make 2#usize [Array.make 2#usize [C.pay 0 0, C.pay 0 1], Array.make 2#usize [C.pay 1 0, C.pay 1 1]] =
      C.told.wages := by
    have e : ∀ i : Fin 2, Array.make 2#usize [C.pay i 0, C.pay i 1] = C.told.wages.val[i.val]'(by simp; omega) :=
      fun i => made2 _
    rw [e 0, e 1]
    exact made2 _
  have hf : Array.make 2#usize [C.facts 0, C.facts 1] = C.told.facts := made2 _
  obtain ⟨⟨r1, pay'⟩, hrp, hr1, hpay⟩ := ok_of_spec (record_pay_adds s.g.pay (C.pay 0 0) (C.pay 0 1) (C.pay 1 0) (C.pay 1 1) C.told.fx
    (fun i k => paidFigure (R.pay k) year (person i) (pays.map Pay.payment))
    hin.owner0.us hin.owner0.canadian hin.owner1.us hin.owner1.canadian fitPay)
  simp only at hr1 hpay
  subst hr1
  rw [hw] at hrp
  obtain ⟨s1, hs1, hg1, hl1⟩ := wages_state C s pay' hrp
  -- the income record
  have ha1 : s1.g.annual = s.g.annual := by rw [hg1]
  obtain ⟨⟨r2, annual'⟩, hri, ⟨credits, hc2, -⟩, hwa, hla, hba⟩ := ok_of_spec (record_income_adds
    s.g.annual (C.facts 0) (C.facts 1) C.told.fx
    wt (fun i k => paidFigure (R.leave k) year (person i) (pays.map Pay.payment))
    (fun i k => paidFigure (R.benefit k) year (person i) (pays.map Pay.payment))
    (hin.withheld 0).1 (hin.withheld 1).1 (hin.withheld 0).2 (hin.withheld 1).2
    hin.owner0.parental hin.owner0.top_up hin.owner0.cpp hin.owner0.oas hin.owner0.social_security
    hin.owner0.governmental hin.owner1.parental hin.owner1.top_up hin.owner1.cpp hin.owner1.oas
    hin.owner1.social_security hin.owner1.governmental fitw fitc fitLeave fitBen)
  simp only at hc2 hwa hla hba
  subst hc2
  rw [hf] at hri
  obtain ⟨s2, hs2, hg2, hl2⟩ := income_state C s1 credits annual' (by rw [ha1]; exact hri)
  -- the month's dues, then the payment
  have eannual : s2.g.annual = annual' := by rw [hg2]
  have hW : ∀ i k : Fin 2, figureAt annual'.withheld i.val k.val =
      withheldFigure (R.withheld k) year (person i) (h.withheld ++ pays.flatMap Pay.withholdings) :=
    fun i k => by rw [hwa i k, hfig.withheld i k, withheldFigure_append]
  have toward : Closes.withheldV (rowsOf s2.g.annual.withheld) =
      some (withheldFigure (R.withheld 0) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
          withheldFigure (R.withheld 0) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings),
        withheldFigure (R.withheld 1) year (person 0) (h.withheld ++ pays.flatMap Pay.withholdings) +
          withheldFigure (R.withheld 1) year (person 1) (h.withheld ++ pays.flatMap Pay.withholdings)) := by
    have e00 := hW 0 0
    have e10 := hW 1 0
    have e01 := hW 0 1
    have e11 := hW 1 1
    simp only [Fin.val_zero, Fin.val_one] at e00 e10 e01 e11
    rw [eannual, withheldV_eq _ fun k => ?_, e00, e10, e01, e11]
    have a0 := hW 0 k
    have a1 := hW 1 k
    simp only [Fin.val_zero, Fin.val_one] at a0 a1
    rw [a0, a1]
    exact hin.fits.toward k
  have eowing : s2.g.owing = ow := by rw [hg2, hg1, hquiet]
  obtain ⟨v, ow', hf, posted⟩ := due s1 s2 hs1 hs2 toward
  obtain ⟨bill, hpd, hbv⟩ := Dues.Ghost.postDues_ok s2.g (BeginMonth.monthOf C.terms.calendar C.month) (s2.g.estimate) v ow' (by rw [eowing]; exact hf)
  obtain ⟨sd, hgd, hld, hpayd⟩ := pay_state C s2 v bill ow' hpd
  have ecash : sd.g.cash = { s.g.cash with bill := bill } := by rw [hgd, hg2, hg1]
  have ewho : sd.g.who = s.g.who := by rw [hgd, hg2, hg1]
  have eannuald : sd.g.annual = annual' := by rw [hgd, hg2]
  have epay : sd.g.pay = pay' := by rw [hgd, hg2, hg1]
  have etal : sd.g.tallies = s.g.tallies := by rw [hgd, hg2, hg1]
  have elots : sd.lots = s.lots := hld.trans (hl2.trans hl1)
  have hbill : bill.val = (h.owed : ℤ) + (dues.map (·.amount)).sum := by
    have ec2 : s2.g.cash = s.g.cash := by rw [hg2, hg1]
    rw [hbv, ec2, hcash.bill, posted]
    unfold clampV lo hi
    simp only [List.map_nil, List.sum_nil, add_zero]
    omega
  have hcashd : CashCorr M.taxable M.held { s.g.cash with bill := bill } h dues :=
    ⟨hcash.accounts, hcash.cash, hcash.units, hbill, hcash.overdue⟩
  have pre2 : PayCashPre M sd C.payArgs := by
    unfold PayCashPre
    rw [ecash]
    exact hin.pre
  obtain ⟨htl, hord, -⟩ := hin.pre
  obtain ⟨r, cash', who', s3, hpayeq, hphase, hc3, ha3, hp3, ht3, ho3, hl3⟩ := payCashPhase_state sd C.payArgs pre2
  rw [ecash, ewho] at hpayeq
  change books.ledger.pay_cash _ _ C.terms.taxable C.month C.told.income C.told.asked C.terms.cash_order C.terms.pretax =
    _ at hpayeq
  have hlink := TiePayCash.payOrder_of_funding h plans funding C.terms.cash_order C.terms.pretax hin.listed hin.plans_pretax
  have hps := TiePayCash.pay_cash_slice M.taxable M.held { s.g.cash with bill := bill } s.g.who C.terms.taxable
    C.month C.told.income C.told.asked C.terms.cash_order C.terms.pretax htl hord h dues hcashd pays payouts specOrder spendE spendF
    hin.taxable hin.ordered hin.asked hlink hin.source hin.income_nonneg hin.received
    hin.cash_fits (by rw [hbill]; exact hin.covered_fits)
  rw [hpayeq] at hps
  obtain ⟨paid, hp1, hext, hess, hflex, hunf, hcorr, -⟩ := (WP.spec_ok _).mp hps
  simp only at hp1 hcorr
  subst hp1
  rw [hbill, hcash.overdue] at hunf
  refine ⟨s1, s2, s3, paid, hs1, hs2, hpayd s3 paid hphase, hl3.trans elots, hext, hess, hflex,
    hunf, toward, ⟨v, ?_⟩, ?_, ?_, ?_, rfl⟩
  · show books.ledger.fall_due ow s2.g.annual (BeginMonth.monthOf C.terms.calendar C.month) (s2.g.estimate) = Result.ok (.Ok v, s3.g.owing)
    rw [ho3, hgd]
    exact hf
  · show CashCorr M.taxable M.held s3.g.cash _ _
    rw [hc3]
    exact cashCorr_records hcorr rfl rfl
  · show FigureCorr person year R s3.g.pay s3.g.annual _
    rw [hp3, epay, ha3, eannuald]
    exact figureCorr_after person year R s.g.pay pay' s.g.annual annual' annual' h pays payouts specOrder
      M.taxable priced dues spendE spendF day gift hfig hpay hla hba hwa rfl rfl rfl
      fun x k mem d => by
        obtain ⟨inF, notPlan⟩ := (FundingOrder.mem_skip _ _ _).mp mem
        refine hin.no_drawn x k ?_ d
        rw [← hin.plans_pretax _ inF]
        simpa using notPlan
  · show PayoutCorr person year R s3.g.tallies _
    rw [ht3, etal]
    exact payout_kept person year R s.g.tallies h pays payouts specOrder M.taxable priced dues spendE spendF day
      gift htal hin.quiet

/-- **The growth against the specification's receipt of the rest of the month.** From a
state that stands for a household `g` owing exactly its dues (the state a payment leaves), and inputs
that correspond (`GrowIn`), `grow` returns, and the state after stands for the household after
(`afterGrowth`), still owing its dues; the real lots are as they were. -/
theorem grow_phase (C : Run A) (s : MState M) (taxable : C.terms.taxable.val = M.taxable.val) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (g : Household J P (Fin N) Sec W Status Item Carry)
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s g [] ow)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (hin : GrowIn C s person year R g pays payouts) :
    ∃ s', growPhase C s = Result.ok s' ∧
      Tie.Corr M person year R s' (afterGrowth g pays payouts) [] ow ∧ s'.lots = s.lots := by
  obtain ⟨hcash, hfig, htal, hquiet⟩ := corr
  obtain ⟨⟨r, cash', tallies'⟩, hgrow, -, -, -, -, -, hOk⟩ := ok_of_spec (grow_slice M.taxable M.held
    s.g.cash s.g.tallies (C.growArgs s).taxable (C.growArgs s).units (C.growArgs s).quote
    (C.growArgs s).rates (C.growArgs s).weights g hcash person year R htal pays payouts
    taxable hin.receipts hin.tallies)
  have ok : r = core.result.Result.Ok () := hin.goes _ hgrow
  subst ok
  obtain ⟨-, hcorr, hpayout⟩ := hOk rfl
  obtain ⟨s', hs', hc, ht, hp, ha, ho, hl⟩ := grow_state C s cash' tallies' hgrow
  refine ⟨s', hs', ⟨?_, ?_, ?_, by rw [ho]; exact hquiet⟩, hl⟩
  · show CashCorr M.taxable M.held s'.g.cash _ _
    rw [hc]
    exact hcorr
  · show FigureCorr person year R s'.g.pay s'.g.annual _
    rw [hp, ha]
    exact figures_kept person year R s.g.pay s.g.annual g pays payouts hfig hin.no_pay hin.no_leave
      hin.no_benefit hin.no_withheld
  · show PayoutCorr person year R s'.g.tallies _
    rw [ht]
    exact hpayout

end Merrillfront.Simulator.Ledger.TieState

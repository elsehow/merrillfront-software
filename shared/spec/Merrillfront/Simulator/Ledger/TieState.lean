module

public import Merrillfront.Simulator.Ledger.TieGrow
public import Merrillfront.Simulator.Ledger.TiePayCash

/-!
# The month's phases on the model state, against the specification

`TiePayCash.pay_cash_slice` and `TieGrow.grow_slice` tie the ledger's integer functions to parts of
the specification's month. Here the same is said of the phases the month proof runs on the model state
(`MState`, the model book of `Month.lean`), so that the statements speak of `Corr` itself:

* `income_phases`: the model book's `record_wages`, `record_income` and `pay` (the payment from cash),
  in that order, from a state that stands for the household `h` with the dues `dues` (`Corr`), return,
  and the state after stands for the household after the specification's receipt, first tax payment
  and spending (`TieIncome.afterPayment`), with the dues it carries, whether or not the income covers
  the payment.
* `grow_phase`: the model book's `grow`, from a state that stands for a household owing exactly its dues
  (the state a payment leaves), returns, and the state after stands for the household after the
  specification's receipt of the rest of the month (`TieGrow.afterGrowth`).

What each phase is told on the two sides, and that the two correspond, is one definition for each:
`IncomeIn` and `GrowIn`. The conversions of the shell are read at the state each phase is called on, so
the definitions name those states: the state `record_wages` returned, the state `record_income` returned.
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
  {N : ℕ} {L S : Type} {M : Spec J P Sec W N L} {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. What each model phase leaves of the state -/

omit [DecidableEq J] in
/-- A phase that keeps the lots returns the state with the new ghost, the same real lots and the shell
it is given. -/
theorem keep_state (s : MState M S) (g' : Ghost J P Sec W N) (sh : S) (h1 : g'.lots = s.g.lots) :
    ∃ s', keep s g' sh = Result.ok s' ∧ s'.g = g' ∧ s'.lots = s.lots ∧ s'.shell = sh := by
  unfold keep
  simp only [h1, ↓reduceDIte]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The model book's `record_wages`, when the shell gives pay and the integer record goes through:
only the pay totals change. -/
theorem record_wages_state (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending)
    (cents : Array (Array U64 2#usize) 2#usize) (fx : U64) (pay' : books.ledger.Pay)
    (hw : C.wages s m lv sp = Result.ok (some (cents, fx)))
    (hr : books.ledger.record_pay s.g.pay cents fx = Result.ok (core.result.Result.Ok (), pay')) :
    ∃ s1, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 ∧ s1.g = { s.g with pay := pay' } ∧
      s1.lots = s.lots ∧ s1.shell = s.shell := by
  obtain ⟨s1, hk, hg, hl, hsh⟩ := keep_state s { s.g with pay := pay' } s.shell rfl
  refine ⟨s1, ?_, hg, hl, hsh⟩
  simp [modelBook, hw, Ghost.recordPay, hr, hk]

/-- The model book's `record_income`, when the shell gives facts and the integer record goes through:
only the year's income figures change, and the shell takes the credits. -/
theorem record_income_state (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (lv : Level) (sp : Spending)
    (facts : Array books.ledger.Facts 2#usize) (fx : U64) (credits : Array U64 2#usize)
    (annual' : books.ledger.Annual)
    (hi : C.income s lv sp = Result.ok (some (facts, fx)))
    (hr : books.ledger.record_income s.g.annual facts fx =
      Result.ok (core.result.Result.Ok credits, annual')) :
    ∃ s1, (modelBook I BI AI C).record_income s lv sp = Result.ok s1 ∧
      s1.g = { s.g with annual := annual' } ∧ s1.lots = s.lots ∧ s1.shell = C.afterIncome s credits := by
  obtain ⟨s1, hk, hg, hl, hsh⟩ := keep_state s { s.g with annual := annual' } (C.afterIncome s credits) rfl
  refine ⟨s1, ?_, hg, hl, hsh⟩
  simp [modelBook, hi, Ghost.recordIncome, hr, hk]

/-- The model book's `pay`, when the payment from cash returned what was spent: the report of it, and
the shell takes it. -/
theorem pay_state (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s s' : MState M S) (m : Usize) (sp : Spending) (paid : books.ledger.Spent)
    (hp : payCashPhase s (C.payArgs s m sp) = Result.ok (core.result.Result.Ok paid, s')) :
    (modelBook I BI AI C).pay s m sp =
      Result.ok (core.result.Result.Ok (C.report s paid), { s' with shell := C.afterPay s paid }) := by
  simp [modelBook, hp]

/-- The model book's `grow`, when the integer growth goes through: the cash and the tallies are the
growth's, the pay and income figures and the real lots are as they were. -/
theorem grow_state (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (sp : Spending) (mk : Market) (cash' : books.ledger.Cash)
    (tallies' : books.ledger.Tallies)
    (hg : books.ledger.grow s.g.cash s.g.tallies (C.growArgs s sp mk).taxable (C.growArgs s sp mk).units
      (C.growArgs s sp mk).quote (C.growArgs s sp mk).rates (C.growArgs s sp mk).weights
      (C.growArgs s sp mk).before (C.growArgs s sp mk).after =
        Result.ok (core.result.Result.Ok (), cash', tallies')) :
    ∃ s', (modelBook I BI AI C).grow s sp mk = Result.ok s' ∧ s'.g.cash = cash' ∧
      s'.g.tallies = tallies' ∧ s'.g.pay = s.g.pay ∧ s'.g.annual = s.g.annual ∧ s'.lots = s.lots ∧
      s'.shell = C.growShell s sp mk := by
  obtain ⟨s', hk, hg', hl, hsh⟩ := keep_state s
    { s.g with
      cash := cash', tallies := tallies'
      posted := s.g.posted ++ growEntries s.g.cash.accounts.val (C.growArgs s sp mk).taxable.val
        (C.growArgs s sp mk).units (C.growArgs s sp mk).rates (C.growArgs s sp mk).quote }
    (C.growShell s sp mk) rfl
  refine ⟨s', ?_, by rw [hg'], by rw [hg'], by rw [hg'], by rw [hg'], hl, hsh⟩
  simp [modelBook, Ghost.grow, hg, hk]

/-- The payment from cash, under its preconditions: the integer payment returns, the phase returns its
result, and the state after has the payment's cash, the pay totals, the income figures and the tallies
as they were, the same real lots and the same shell. -/
theorem payCashPhase_state (s : MState M S) (a : PayCashArgs) (hpre : PayCashPre M s a) :
    ∃ r cash' who' s',
      books.ledger.pay_cash s.g.cash s.g.who a.taxable a.month a.income a.asked a.order a.pretax =
        Result.ok (r, cash', who') ∧
      payCashPhase s a = Result.ok (r, s') ∧ s'.g.cash = cash' ∧ s'.g.annual = s.g.annual ∧
      s'.g.pay = s.g.pay ∧ s'.g.tallies = s.g.tallies ∧ s'.lots = s.lots ∧ s'.shell = s.shell := by
  obtain ⟨htl, hord, hlN⟩ := hpre
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (pay_cash_posts s.g.cash s.g.who a.taxable a.month a.income
    a.asked a.order a.pretax htl hord hlN (b := journal.books s.g) (lots := s.lots) ⟨s.inv, s.rep, rfl⟩)
  obtain ⟨r, cash', who'⟩ := out
  obtain ⟨e, b', k, hrun, ⟨hinv, hrep, hcash⟩, -⟩ := hpost
  obtain ⟨s', hs'⟩ := finish_returns s { s.g with cash := cash', who := who' } s.lots hinv
    (e, b') ⟨⟨k, hrun⟩, withCash_eq_self _ _ hcash, hrep⟩
  obtain ⟨-, p, -, hg, hl, hsh⟩ := finish_spec hs'
  refine ⟨r, cash', who', s', hout, ?_, by rw [hg], by rw [hg], by rw [hg], by rw [hg], hl, hsh⟩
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
    (payouts : List (Payout Sec Item)) (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ)
    (dues : List (TaxDue J)) (E F : ℕ) (next day : Date) (gift w : ℕ)
    (fig : FigureCorr person year R pay annual h)
    (hpay : ∀ i k : Fin 2, figureAt pay'.total i.val k.val =
      figureAt pay.total i.val k.val + paidFigure (R.pay k) year (person i) (pays.map Pay.payment))
    (hla : ∀ i k : Fin 2, figureAt annual'.leave i.val k.val =
      figureAt annual.leave i.val k.val + paidFigure (R.leave k) year (person i) (pays.map Pay.payment))
    (hba : ∀ (i : Fin 2) (k : Fin 4), figureAt annual'.benefits i.val k.val =
      figureAt annual.benefits i.val k.val +
        paidFigure (R.benefit k) year (person i) (pays.map Pay.payment))
    (hwa : annual'.withheld.val = annual.withheld.val + w)
    (hw : w = withheldFigure R.withheld year (pays.flatMap Pay.withholdings))
    (hwp : annual''.withheld.val = annual'.withheld.val)
    (hlp : rowsOf annual''.leave = rowsOf annual'.leave)
    (hbp : rowsOf annual''.benefits = rowsOf annual'.benefits)
    (zero : ∀ (x : Payment P (Fin N) Item) (k : Fin 4), x.account ∈ specOrder.accounts → isDrawn x = true →
      R.drawn k x = 0) :
    FigureCorr person year R pay' annual''
      (afterPayment h pays payouts specOrder priced dues E F next day gift) := by
  have fold : ∀ (read : Payment P (Fin N) Item → ℕ) (who : P),
      paidFigure read year who (afterPayment h pays payouts specOrder priced dues E F next day gift).paid =
        paidFigure read year who h.paid + paidFigure read year who (pays.map Pay.payment) := fun read who =>
    month_figure read year who h (h.receive pays payouts).1 pays payouts specOrder priced
      h.books.holdings.cash (Household.sourcesOf (h.receive pays payouts).2.1) dues (priced day) day E gift
      (((h.receive pays payouts).1.payTaxesFrom specOrder priced h.books.holdings.cash
        (Household.sourcesOf (h.receive pays payouts).2.1) dues).1.spendFrom specOrder h.books.holdings.cash
        (Household.sourcesOf (h.receive pays payouts).2.1) (E + F)).2.1 h.paid
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, ?_⟩
  · rw [hpay i k, fig.pay i k, fold]
  · have same : figureAt annual''.leave i.val k.val = figureAt annual'.leave i.val k.val := by
      unfold figureAt; rw [hlp]
    rw [same, hla i k, fig.leave i k, fold]
  · have same : figureAt annual''.benefits i.val k.val = figureAt annual'.benefits i.val k.val := by
      unfold figureAt; rw [hbp]
    have drawn := month_drawn (R.drawn k) year (person i) h (h.receive pays payouts).1 pays payouts specOrder
      priced h.books.holdings.cash (Household.sourcesOf (h.receive pays payouts).2.1) dues (priced day) day E
      gift (E + F) .ordered h.paid fun x m d => zero x k m d
    rw [same, hba i k, fig.benefits i k, fold]
    show _ = _ + drawnFigure (R.drawn k) year (person i) (h.paid ++ _)
    rw [drawn]
    omega
  · show annual''.withheld.val = withheldFigure R.withheld year (h.withheld ++ pays.flatMap Pay.withholdings)
    rw [hwp, hwa, fig.withheld, hw, withheldFigure_append]

/-! ## 3. The inputs that correspond -/

/-- **What the month's pay, income and payment are told on the two sides, and that they correspond.**
The ledger's side is the shell's conversions, read at the state each phase is called on; the
specification's side is the pays and payouts received before the spending, the action's funding order
`funding` (the step pays by it without the plans: `Household.funding`), the essentials `E` and the
flexible spending `F`.

* `wages`, `income`, `args`: the shell gives each owner's pay (`u0`, `c0`; `u1`, `c1`) and income facts
  (`f0`, `f1`) at one rate `fx`, and the payment's arguments `a`.
* `taxable`, `pre`: the payment's taxable index is the books' taxable account, and its arguments are in
  range (`PayCashPre`).
* `nonneg` to `covered_fits`: what `TiePayCash.pay_cash_slice` asks: no due is a refund, the taxable
  account is in the funding order and among the receipt's sources, nothing extra is asked, the receipt
  deposits the ledger's income in the taxable account, the cash that can be spent fits 64 bits, and so
  does the taxable account's cash with what a covering income leaves over.
* `listed`, `plans_pretax`: the action's funding order is the ledger's order of payment, and the
  household's plans among its accounts are the ledger's pretax accounts. From them the two sides pay
  from the same accounts in the same order (`TiePayCash.payOrder_of_funding`).
* `no_drawn`: the readings read nothing in the benefit figures of a withdrawal from an account that is
  not pretax.
* `owner0`, `owner1`, `withheld`: each owner's amounts are what the readings make of the pays.
* `fits`: the year's figures with the month's fit 64 bits.
* `quiet`: the receipts before the spending read nothing in the payout tallies. -/
structure IncomeIn (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (plans : Plans J W) (funding : FundingOrder (Fin N)) (spendE spendF : ℕ)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (a : PayCashArgs) : Prop where
  wages : C.wages s m lv sp = Result.ok
    (some (Array.make 2#usize [Array.make 2#usize [u0, c0], Array.make 2#usize [u1, c1]], fx))
  income : ∀ s1, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    C.income s1 lv sp = Result.ok (some (Array.make 2#usize [f0, f1], fx))
  args : ∀ s1 s2, (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → C.payArgs s2 m sp = a
  taxable : a.taxable.val = M.taxable.val
  pre : PayCashPre M s a
  nonneg : ∀ d ∈ dues, 0 ≤ d.amount
  ordered : M.taxable ∈ (h.funding plans funding).accounts
  asked : a.asked.val[0]!.val = spendE ∧ a.asked.val[1]!.val = spendF ∧ a.asked.val[2]!.val = 0
  source : M.taxable ∈ Household.sourcesOf (h.receive pays payouts).2.1
  income_nonneg : 0 ≤ a.income.val
  received : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
    h.books.holdings.cash j + if j = M.taxable then a.income.val.toNat else 0
  cash_fits : cashIn s.g.cash.accounts.val a.order.val a.pretax.val ≤ top
  covered_fits : s.g.cash.bill.val + ((spendE + spendF : ℕ) : ℤ) ≤ a.income.val →
    (cashAt s.g.cash.accounts.val a.taxable.val : ℤ) + a.income.val - s.g.cash.bill.val -
      ((spendE + spendF : ℕ) : ℤ) ≤ top
  listed : funding.accounts.map Fin.val = a.order.val.map (·.val)
  plans_pretax : ∀ j ∈ funding.accounts, h.isPlan plans j = a.pretax.val[j.val]!
  no_drawn : ∀ (x : Payment P (Fin N) Item) (k : Fin 4), a.pretax.val[x.account.val]! = false →
    isDrawn x = true → R.drawn k x = 0
  owner0 : OwnerIn R year (person 0) u0 c0 f0 fx (pays.map Pay.payment)
  owner1 : OwnerIn R year (person 1) u1 c1 f1 fx (pays.map Pay.payment)
  withheld : ∃ w0 w1, Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val = some w0 ∧
    Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val = some w1 ∧
    w0 + w1 = withheldFigure R.withheld year (pays.flatMap Pay.withholdings)
  fits : FiguresFit person year R (h.paid ++ pays.map Pay.payment)
    (h.withheld ++ pays.flatMap Pay.withholdings)
  quiet : ∀ i k : Fin 2,
    receivedFigure (R.payout k) year (person i) (h.receive pays payouts).2.2.1 = 0

/-- **What the month's growth is told on the two sides, and that they correspond.** The ledger's side is
the shell's growth arguments at the state the growth is called on; the specification's side is the pays
and payouts received after the spending.

* `taxable`: the growth's taxable index is the books' taxable account.
* `goes`: the integer growth is not refused (every receipt, the bill and the tallies fit).
* `receipts`: the receipt deposits in each account what the ledger computes for it.
* `tallies`: what the ledger adds to each owner's payout tallies is what the readings make of the
  receipt's records.
* `no_pay`, `no_leave`, `no_benefit`, `no_withheld`: the receipts after the spending are no pay, leave or
  benefit, and nothing is withheld from them. -/
structure GrowIn (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (sp : Spending)
    (mk : Market) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) : Prop where
  taxable : (C.growArgs s sp mk).taxable.val = M.taxable.val
  goes : ∀ p, books.ledger.grow s.g.cash s.g.tallies (C.growArgs s sp mk).taxable
    (C.growArgs s sp mk).units (C.growArgs s sp mk).quote (C.growArgs s sp mk).rates
    (C.growArgs s sp mk).weights (C.growArgs s sp mk).before (C.growArgs s sp mk).after = Result.ok p →
    p.1 = core.result.Result.Ok ()
  receipts : ∀ (j : Fin N) (r : ℕ × ℕ × ℕ),
    receiptAt s.g.cash.accounts.val (C.growArgs s sp mk).taxable.val (C.growArgs s sp mk).units
      (C.growArgs s sp mk).rates (C.growArgs s sp mk).quote j.val = some r →
    (g.receive pays payouts).1.books.holdings.cash j = g.books.holdings.cash j + total r
  tallies : ∀ (got : books.postings.Got) (add : Fin 2 → Fin 2 → ℕ),
    receiptAt s.g.cash.accounts.val (C.growArgs s sp mk).taxable.val (C.growArgs s sp mk).units
      (C.growArgs s sp mk).rates (C.growArgs s sp mk).quote (C.growArgs s sp mk).taxable.val =
        some (got.interest.val, got.stock.val, got.bond.val) →
    TallyAdds got (C.growArgs s sp mk).weights (C.growArgs s sp mk).after (C.growArgs s sp mk).before add →
    ∀ i k : Fin 2, add i k = receivedFigure (R.payout k) year (person i) (g.receive pays payouts).2.2.1
  no_pay : ∀ i k : Fin 2, paidFigure (R.pay k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_leave : ∀ i k : Fin 2, paidFigure (R.leave k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_benefit : ∀ (i : Fin 2) (k : Fin 4),
    paidFigure (R.benefit k) year (person i) (g.receive pays payouts).2.2.1 = 0
  no_withheld : withheldFigure R.withheld year (g.receive pays payouts).2.2.2 = 0

/-! ## 4. The phases -/

/-- **The model book's pay, income and payment phases against the specification's receipt, first tax
payment and spending.** From a state that stands for the household `h` with the dues `dues`, and inputs
that correspond (`IncomeIn`), `record_wages`, `record_income` and `pay` return in turn, the payment is
reported, and the state after stands for the household after (`afterPayment`), with the dues it carries:
what the tax payments left unpaid. What was paid of the essentials and of the flexible spending is what
the specification's `step` reports of each; nothing extra is paid. This holds whether or not the income
covers the payment, on any accounts: the payment from cash touches neither the lots nor the sheltered
units, nor the pretax accounts. -/
theorem income_phases (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize) (lv : Level)
    (sp : Spending) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (corr : Tie.Corr M person year R s h dues)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (plans : Plans J W) (funding : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (spendE spendF : ℕ)
    (next day : Date) (gift : ℕ) (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64)
    (a : PayCashArgs)
    (hin : IncomeIn I BI AI C s m lv sp person year R h dues pays payouts plans funding spendE spendF
      u0 c0 u1 c1 f0 f1 fx a) :
    let specOrder := h.funding plans funding
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (spendE + spendF)
    ∃ s1 s2 s3 paid,
      (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 ∧
      (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 ∧
      (modelBook I BI AI C).pay s2 m sp =
        Result.ok (core.result.Result.Ok (C.report s2 paid), s3) ∧
      s3.lots = s.lots ∧ paid.extra.val = 0 ∧
      paid.essential.val = min spendE (spendE + spendF - spent.2.2) ∧
      paid.flexible.val = spendE + spendF - spent.2.2 - min spendE (spendE + spendF - spent.2.2) ∧
      paid.unfunded.val = (first.2.2.2.map (·.spent.unpaid)).sum -
        olderV s.g.cash.bill.val s.g.cash.overdue.val (first.2.2.2.map (·.spent.unpaid)).sum ∧
      Tie.Corr M person year R s3
        (afterPayment h pays payouts specOrder priced dues spendE spendF next day gift)
        (first.2.2.2.filterMap (TaxPaid.left next)) := by
  intro specOrder inc sources first spent
  obtain ⟨hcash, hfig, htal⟩ := corr
  obtain ⟨w0, w1, hw0, hw1, hw⟩ := hin.withheld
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
  have fitW : s.g.annual.withheld.val + (w0 + w1) ≤ top := by
    rw [hfig.withheld, hw, ← withheldFigure_append]
    exact hin.fits.withheld
  -- the pay record
  obtain ⟨⟨r1, pay'⟩, hrp, hr1, hpay⟩ := ok_of_spec (record_pay_adds s.g.pay u0 c0 u1 c1 fx
    (fun i k => paidFigure (R.pay k) year (person i) (pays.map Pay.payment))
    hin.owner0.us hin.owner0.canadian hin.owner1.us hin.owner1.canadian fitPay)
  simp only at hr1 hpay
  subst hr1
  obtain ⟨s1, hs1, hg1, hl1, hsh1⟩ := record_wages_state I BI AI C s m lv sp _ fx pay' hin.wages hrp
  -- the income record
  have ha1 : s1.g.annual = s.g.annual := by rw [hg1]
  obtain ⟨⟨r2, annual'⟩, hri, ⟨credits, hc2, -⟩, hwa, hla, hba⟩ := ok_of_spec (record_income_adds
    s.g.annual f0 f1 fx (fun i k => paidFigure (R.leave k) year (person i) (pays.map Pay.payment))
    (fun i k => paidFigure (R.benefit k) year (person i) (pays.map Pay.payment)) w0 w1 hw0 hw1
    hin.owner0.parental hin.owner0.top_up hin.owner0.cpp hin.owner0.oas hin.owner0.social_security
    hin.owner0.governmental hin.owner1.parental hin.owner1.top_up hin.owner1.cpp hin.owner1.oas
    hin.owner1.social_security hin.owner1.governmental fitW fitLeave fitBen)
  simp only at hc2 hwa hla hba
  subst hc2
  obtain ⟨s2, hs2, hg2, hl2, hsh2⟩ := record_income_state I BI AI C s1 lv sp _ fx credits annual'
    (hin.income s1 hs1) (by rw [ha1]; exact hri)
  -- the payment
  have hargs := hin.args s1 s2 hs1 hs2
  have ecash : s2.g.cash = s.g.cash := by rw [hg2, hg1]
  have ewho : s2.g.who = s.g.who := by rw [hg2, hg1]
  have eannual : s2.g.annual = annual' := by rw [hg2]
  have epay : s2.g.pay = pay' := by rw [hg2, hg1]
  have etal : s2.g.tallies = s.g.tallies := by rw [hg2, hg1]
  have elots : s2.lots = s.lots := hl2.trans hl1
  have pre2 : PayCashPre M s2 a := by
    unfold PayCashPre
    rw [ecash]
    exact hin.pre
  obtain ⟨htl, hord, -⟩ := hin.pre
  obtain ⟨r, cash', who', s3, hpayeq, hphase, hc3, ha3, hp3, ht3, hl3, -⟩ := payCashPhase_state s2 a pre2
  rw [ecash, ewho] at hpayeq
  have hlink := TiePayCash.payOrder_of_funding h plans funding a.order a.pretax hin.listed hin.plans_pretax
  have hps := TiePayCash.pay_cash_slice M.taxable M.held s.g.cash s.g.who a.taxable a.month a.income
    a.asked a.order a.pretax htl hord h dues hcash hin.nonneg pays payouts specOrder priced spendE spendF
    next hin.taxable hin.ordered hin.asked hlink hin.source hin.income_nonneg hin.received hin.cash_fits
    hin.covered_fits
  rw [hpayeq] at hps
  obtain ⟨paid, hp1, hext, hess, hflex, hunf, hcorr, -⟩ := (WP.spec_ok _).mp hps
  simp only at hp1 hcorr
  subst hp1
  refine ⟨s1, s2, { s3 with shell := C.afterPay s2 paid }, paid, hs1, hs2,
    pay_state I BI AI C s2 s3 m sp paid (by rw [hargs]; exact hphase), hl3.trans elots, hext, hess, hflex,
    hunf, ?_, ?_, ?_⟩
  · show CashCorr M.taxable M.held s3.g.cash _ _
    rw [hc3]
    exact cashCorr_records hcorr rfl rfl
  · show FigureCorr person year R s3.g.pay s3.g.annual _
    rw [hp3, epay, ha3, eannual]
    exact figureCorr_after person year R s.g.pay pay' s.g.annual annual' annual' h pays payouts specOrder
      priced dues spendE spendF next day gift (w0 + w1) hfig hpay hla hba hwa hw rfl rfl rfl
      fun x k mem d => by
        obtain ⟨inF, notPlan⟩ := (FundingOrder.mem_skip _ _ _).mp mem
        refine hin.no_drawn x k ?_ d
        rw [← hin.plans_pretax _ inF]
        simpa using notPlan
  · show PayoutCorr person year R s3.g.tallies _
    rw [ht3, etal]
    exact payout_kept person year R s.g.tallies h pays payouts specOrder priced dues spendE spendF next day
      gift htal hin.quiet

/-- **The model book's growth against the specification's receipt of the rest of the month.** From a
state that stands for a household `g` owing exactly its dues (the state a payment leaves), and inputs
that correspond (`GrowIn`), `grow` returns, and the state after stands for the household after
(`afterGrowth`), still owing its dues; the real lots are as they were. -/
theorem grow_phase (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (g : Household J P (Fin N) Sec W Status Item Carry)
    (corr : Tie.Corr M person year R s g g.owed)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (hin : GrowIn C s sp mk person year R g pays payouts) :
    ∃ s', (modelBook I BI AI C).grow s sp mk = Result.ok s' ∧
      Tie.Corr M person year R s' (afterGrowth g pays payouts) g.owed ∧ s'.lots = s.lots := by
  obtain ⟨hcash, hfig, htal⟩ := corr
  obtain ⟨⟨r, cash', tallies'⟩, hgrow, -, -, -, -, -, hOk⟩ := ok_of_spec (grow_slice M.taxable M.held
    s.g.cash s.g.tallies (C.growArgs s sp mk).taxable (C.growArgs s sp mk).units (C.growArgs s sp mk).quote
    (C.growArgs s sp mk).rates (C.growArgs s sp mk).weights (C.growArgs s sp mk).before
    (C.growArgs s sp mk).after g hcash person year R htal pays payouts hin.taxable hin.receipts hin.tallies)
  have ok : r = core.result.Result.Ok () := hin.goes _ hgrow
  subst ok
  obtain ⟨-, hcorr, hpayout⟩ := hOk rfl
  obtain ⟨s', hs', hc, ht, hp, ha, hl, -⟩ := grow_state I BI AI C s sp mk cash' tallies' hgrow
  refine ⟨s', hs', ⟨?_, ?_, ?_⟩, hl⟩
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

module

public import Merrillfront.Simulator.Ledger.TieDrawMonth
public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Household.BrokerLossCheck
public import Merrillfront.Household.BrokerBasketCheck

/-!
# A month whose order trades, against the specification's `step`

`TieMonth.quiet_month` ties a month whose order is empty. Here the order trades and withdraws: the
ledger's `trade` carries it out (`executePhase`, then the withdrawals, `drawAll`), and the
specification's `step` makes the action's basket and then its withdrawals; the rest of the month is
the quiet month's, from the household the order leaves.

* Section 1: the records the step keeps beside the books ride along (`relabel`): the parts of the
  month after the order read only the books, so a household with other records goes through them
  alike.
* Section 2: the specification's month that trades: the basket, the withdrawals, then the quiet
  month's parts from the household they leave (`step_trading_household`, and what it reports:
  `step_trading_report`); the month's settling finds nothing to match in the clear register the basket
  leaves (`TieMonth.settle_nothing`).
* Section 3: the ledger's order carried out, against the basket, the whole state (`execute_corr`).
* Section 4: the book's `trade` with an order that trades (`trade_ran`), what the month is told on the
  two sides after the basket (`OrderedIn`) and with it (`TradeIn`), the rest of the month after the
  basket (`ordered_month`), and the month (`trading_month`); the same for an order that only withdraws
  (`draw_ran`, `DrawingIn`, `drawing_month`).

The household's register is clear going in (`TieBasket.Clear`: no acquisition within the period of a
loss could replace it), as for a quiet month; the basket leaves it clear when its sales and purchases
leave nothing to match, which is what the month's settling needs: `gate_of_checks` gives it from what
`TradeIn.gate` tells of the rule's proved loss and purchase checks (`GateIn`).

The rest of the month after the basket is one theorem (`ordered_month`, told as `OrderedIn` says), so a
month whose order only withdraws (`drawing_month`, told as `DrawingIn` says) is the same month with the
basket empty.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieTradeMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.Figures
  Merrillfront.Simulator.Ledger.TieIncome Merrillfront.Simulator.Ledger.TieGrow
  Merrillfront.Simulator.Ledger.TieState Merrillfront.Simulator.Ledger.TieMonth

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The records ride along -/

section Relabel

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-- The household `g` with the records `paid` and `withheld` in place of its own. -/
def relabel (g : Household J P (Fin N) Sec W Status Item Carry) (paid : List (Payment P (Fin N) Item))
    (withheld : List (Withheld J P)) : Household J P (Fin N) Sec W Status Item Carry :=
  { g with paid := paid, withheld := withheld }

variable (paid : List (Payment P (Fin N) Item)) (withheld : List (Withheld J P))

theorem receive_relabel (g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) :
    (relabel g paid withheld).receive pays payouts =
      (relabel (g.receive pays payouts).1 paid withheld, (g.receive pays payouts).2) := rfl

theorem spendFrom_relabel (g : Household J P (Fin N) Sec W Status Item Carry) (order : FundingOrder (Fin N))
    (floor : Fin N → ℕ) (sources : List (Fin N)) (due : ℕ) (method : FundingMethod) :
    (relabel g paid withheld).spendFrom order floor sources due method =
      (relabel (g.spendFrom order floor sources due method).1 paid withheld,
        (g.spendFrom order floor sources due method).2) := rfl

omit [DecidableEq J] in
theorem drawn_relabel (g : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (ops : List (Books.Op J P (Fin N) Sec)) :
    (relabel g paid withheld).drawn price date ops = g.drawn (Item := Item) price date ops := rfl

theorem depositIn_relabel (g : Household J P (Fin N) Sec W Status Item Carry) (order : FundingOrder (Fin N))
    (amount : ℕ) :
    (relabel g paid withheld).depositIn order amount =
      (relabel (g.depositIn order amount).1 paid withheld, (g.depositIn order amount).2) := rfl

omit [DecidableEq J] in
theorem cashGifts_relabel (g : Household J P (Fin N) Sec W Status Item Carry) (date : Date) :
    ∀ (E gift : ℕ) (ops : List (Books.Op J P (Fin N) Sec)),
      (relabel g paid withheld).cashGifts date E gift ops = g.cashGifts date E gift ops
  | _, _, [] => rfl
  | E, gift, op :: rest => by
    cases op <;> simp only [Household.cashGifts, cashGifts_relabel g date _ _ rest]; rfl

theorem payTax_relabel (order : FundingOrder (Fin N)) (floor : Fin N → ℕ) (sources : List (Fin N))
    (refundTo : Fin N) (net : ℤ) (g : Household J P (Fin N) Sec W Status Item Carry) :
    (relabel g paid withheld).payTax order floor sources refundTo net =
      (relabel (g.payTax order floor sources refundTo net).1 paid withheld,
        (g.payTax order floor sources refundTo net).2) := by
  simp only [Household.payTax, spendFrom_relabel, depositIn_relabel]

end Relabel

/-! ## 2. The specification's month that trades -/

/-- A receipt of no pays withholds nothing. -/
theorem receive_nil_withheld [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (g : Household J P (Fin N) Sec W Status Item Carry) (payouts : List (Payout Sec Item)) :
    (g.receive [] payouts).2.2.2 = [] := rfl

/-- The withdrawals leave the register. -/
theorem withdraw_register [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (g : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (ws : List (Withdrawal J (Fin N))) : (g.withdraw price date ws).1.register = g.register := by
  obtain ⟨e, -, -⟩ := TieDrawMonth.withdraw_books price date ws g g rfl
  rw [e]

/-- **The household after the specification's month that trades**, as `step` writes it. For a household
whose basket the books accept (`basket`), leaving a clear register, the month's fresh dues being `dues`,
with no contribution and no life event, the withdrawals the step
makes being `ws`, every pay dated on or before the action's day and every payout after it: `step` is
the basket, the withdrawals, and then the quiet month's receipt of the pays, payment of what is carried
unpaid and the fresh dues, spending and receipt of the payouts, from the household the withdrawals leave
with their records kept (`TieDrawMonth.kept`), with what the month assesses recorded. -/
theorem step_trading_household [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (hb : Household J P (Fin N) Sec W Status Item Carry)
    (ops : List (Books.Op J P (Fin N) Sec)) (ws : List (Withdrawal J (Fin N)))
    (basket : (h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, []) =
      (hb, ops))
    (same : hb = { h with books := hb.books, register := hb.register })
    (clear : TieBasket.Clear identical hb.register)
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed
      (TieMonth.knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ ((hb.withdraw (o.quote a.date) a.date ws).2.2.2.1 ++ o.pays.flatMap Pay.withholdings))
      = dues)
    (hcontrib : a.contributions = []) (hws : a.withdrawals.filter (h.makes plans month a) = ws)
    (hmethod : a.spending = FundingMethod.ordered) (hevents : o.events = [])
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { afterGrowth (afterPayment (TieDrawMonth.kept hb (o.quote a.date) a.date ws) o.pays []
          (h.funding plans a.funding) a.refundTo o.quote dues (h.plan.essentials month) a.flexible
          (a.day month) (min a.charity a.flexible)) [] o.payouts with
        carried := TieMonth.carriedIn assess month before h a, assessed := TieMonth.knownIn assess month before h a } := by
  have e2 : a.contributionsIn month = [] := by simp [Action.contributionsIn, hcontrib]
  have e4 : o.pays.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = o.pays :=
    List.filter_eq_self.mpr fun p mem => decide_eq_true (hpays p mem)
  have e5 : o.payouts.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpayouts p mem
  have e6 : o.pays.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpays p mem
  have e7 : o.payouts.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = o.payouts :=
    List.filter_eq_self.mpr fun p mem => by simpa using hpayouts p mem
  set taken := hb.withdraw (o.quote a.date) a.date ws with htaken
  have e8 : Laws.dues month law before h.assessed
      (Assessed.record month (if Laws.assessing month before then
        some (assess month.taxYear.before before h a.elections) else none) h.assessed) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ (taken.2.2.2.1 ++ (taken.1.receive o.pays []).2.2.2)) = dues := hdues
  have e9 := TieMonth.settle_nothing
    ((((taken.1.receive o.pays []).1.payTax (h.funding plans a.funding)
      taken.1.books.holdings.cash (Household.sourcesOf (taken.1.receive o.pays []).2.1) a.refundTo (h.owed + (dues.map (·.amount)).sum)).1.spendFrom
      (h.funding plans a.funding) taken.1.books.holdings.cash (Household.sourcesOf (taken.1.receive o.pays []).2.1)
      (h.plan.essentials month + a.flexible)).1.receive [] o.payouts).1 law identical (month + 1).first
    (by rw [quiet_register, htaken, withdraw_register]; exact clear)
  have hp : hb.paid = h.paid := by rw [same]
  have hw : hb.withheld = h.withheld := by rw [same]
  have ht : hb.demanded = h.demanded := by rw [same]
  have ho : hb.owed = h.owed := by rw [same]
  have hk : TieDrawMonth.kept hb (o.quote a.date) a.date ws =
      relabel taken.1 (h.paid ++ taken.2.2.1) (h.withheld ++ taken.2.2.2.1) := by
    simp only [TieDrawMonth.kept, relabel, hp, hw, htaken]
  have htx : taken.1.demanded = h.demanded ∧ taken.1.owed = h.owed := by
    obtain ⟨e, -, -⟩ := TieDrawMonth.withdraw_books (o.quote a.date) a.date ws hb hb rfl
    rw [htaken, e]
    exact ⟨ht, ho⟩
  simp only [Merrillfront.step]
  simp only [basket, e2, hws,
    Household.contribute, e4, e5, e6, e7, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, hevents, Household.liveAll, hmethod,
    ← htaken, e9, TieMonth.carriedIn, TieMonth.assessedIn, TieMonth.knownIn]
  rw [hk]
  simp only [afterGrowth, afterPayment, receive_relabel, payTax_relabel, spendFrom_relabel,
    drawn_relabel, cashGifts_relabel]
  simp only [relabel, List.append_assoc, htx.1, htx.2, receive_nil_withheld, List.append_nil]
  rfl

/-- **What the specification's month that trades reports of the spending and the fee**, as
`step_trading_household` sets it: what was paid of the spending, essentials first, as the payment from
the household the withdrawals leave pays it, and the basket's fee when the basket is made. -/
theorem step_trading_report [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (hb : Household J P (Fin N) Sec W Status Item Carry)
    (ops : List (Books.Op J P (Fin N) Sec)) (ws : List (Withdrawal J (Fin N)))
    (basket : (h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, []) =
      (hb, ops))
    (same : hb = { h with books := hb.books, register := hb.register })
    (dues : List (TaxDue J)) (hdues : Laws.dues month law before h.assessed
      (TieMonth.knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ ((hb.withdraw (o.quote a.date) a.date ws).2.2.2.1 ++ o.pays.flatMap Pay.withholdings))
      = dues)
    (hcontrib : a.contributions = []) (hws : a.withdrawals.filter (h.makes plans month a) = ws)
    (hmethod : a.spending = FundingMethod.ordered)
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    let g := TieDrawMonth.kept hb (o.quote a.date) a.date ws
    let left := (((g.receive o.pays []).1.payTax (h.funding plans a.funding)
      g.books.holdings.cash (Household.sourcesOf (g.receive o.pays []).2.1) a.refundTo (h.owed + (dues.map (·.amount)).sum)).1.spendFrom
      (h.funding plans a.funding) g.books.holdings.cash (Household.sourcesOf (g.receive o.pays []).2.1)
      (h.plan.essentials month + a.flexible)).2.2
    let spending := h.plan.essentials month + a.flexible - left
    (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid =
        min (h.plan.essentials month) spending ∧
      (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid =
        spending - min (h.plan.essentials month) spending ∧
      (Merrillfront.step plans identical assess month law before h a o).2.fee =
        if (h.executeBasket law identical month o.quote o.permissions plans a o.counted).isSome then a.fee
        else 0 := by
  intro g left spending
  have e2 : a.contributionsIn month = [] := by simp [Action.contributionsIn, hcontrib]
  have e4 : o.pays.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = o.pays :=
    List.filter_eq_self.mpr fun p mem => decide_eq_true (hpays p mem)
  have e5 : o.payouts.filter (fun p => decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpayouts p mem
  set taken := hb.withdraw (o.quote a.date) a.date ws with htaken
  have e8 : Laws.dues month law before h.assessed
      (Assessed.record month (if Laws.assessing month before then
        some (assess month.taxYear.before before h a.elections) else none) h.assessed) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ (taken.2.2.2.1 ++ (taken.1.receive o.pays []).2.2.2)) = dues := hdues
  have hp : hb.paid = h.paid := by rw [same]
  have hw : hb.withheld = h.withheld := by rw [same]
  have hk : g = relabel taken.1 (h.paid ++ taken.2.2.1) (h.withheld ++ taken.2.2.2.1) := by
    simp only [g, TieDrawMonth.kept, relabel, hp, hw, htaken]
  have e6 : o.pays.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simpa using hpays p mem
  simp only [left, spending, hk, receive_relabel, payTax_relabel, spendFrom_relabel]
  simp only [Merrillfront.step]
  simp only [basket, e2, hws,
    Household.contribute, e4, e5, e6, List.flatMap_nil, List.append_nil, e8,
    hmethod, ← htaken]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- **A basket the books accept leaves the wrappers and the holdings.** -/
theorem basket_keeps [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] {year : TaxYear}
    (h : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year)
    (identical : J → Sec → Sec → Bool) (month : Month) (quote : Date → Sec → ℕ)
    (policy : Permissions (Fin N) Sec) (plans : Plans J W) (a : Action J (Fin N) Sec Election)
    (exchange : Date → J → ℕ → ℕ) (hb : Household J P (Fin N) Sec W Status Item Carry)
    (ops : List (Books.Op J P (Fin N) Sec))
    (ok : h.executeBasket law identical month quote policy plans a exchange = some (hb, ops)) :
    hb.books.holdings.wrapper = h.books.holdings.wrapper ∧
      hb.books.holdings.holding = h.books.holdings.holding := by
  unfold Household.executeBasket at ok
  obtain ⟨-, -, moved, -, -, holding⟩ := h.rebalance_moved law identical month quote _ _ _ hb ops ok
  obtain ⟨changes, ran, -⟩ := moved.1
  exact ⟨Books.wrapper_run _ _ _ _ ran, holding⟩

/-! ## 3. The ledger's order -/

section Order

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}

/-- **What an order carried out did**, read off the order's phase: as `ExecuteOk` and `Runs` say, with
only the accounts of the cash changed, and the year's figures, the pay, the tallies and the tax owing as
they were. -/
theorem executePhase_made {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : Execute.ListedJournal I U M)
    (s : MState M S) (taxable month : Usize) (quote : Array U64 2#usize) (o : books.ledger.Order)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < s.g.cash.accounts.val.length)
    (hlN : s.g.cash.accounts.val.length ≤ N) {ex : books.ledger.Executed} {s1 : MState M S}
    (run : executePhase I s taxable month quote o = Result.ok (core.result.Result.Ok ex, s1)) :
    Execute.ExecuteOk U taxable s.g.cash.accounts (M.lend s.lots s.g.tallies) quote o s1.g.cash.accounts
        s1.lots ex ∧
      Execute.Runs M I s.g.cash.accounts (M.lend s.lots s.g.tallies) quote o s1.g.cash.accounts s1.lots ex ∧
      s1.g.cash = { s.g.cash with accounts := s1.g.cash.accounts } ∧ s1.g.annual = s.g.annual ∧
      s1.g.pay = s.g.pay ∧ s1.g.tallies = M.kept s1.lots s.g.tallies ∧ s1.g.owing = s.g.owing := by
  unfold executePhase at run
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (Execute.execute_spec hj s.g.cash s.g.who (M.lend s.lots s.g.tallies)
    taxable month quote o (M.lend_inv _ _ s.inv) htax ha hlN)
  rw [hout] at run
  obtain ⟨r, cash', who', lots'⟩ := out
  obtain ⟨-, -, hc, -, hok, hruns, -⟩ := hpost
  simp only [bind_ok] at run
  cases hf : finish s { s.g with cash := cash', who := who', tallies := M.kept lots' s.g.tallies } lots' with
  | ret s1' =>
    simp [hf] at run
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨-, p, -, hg, hl, -⟩ := finish_spec hf
    have hok' := hok ex rfl
    have hruns' := hruns ex rfl
    rw [hg, hl]
    exact ⟨hok', hruns', hc, rfl, rfl, rfl, rfl⟩
  | vis e k => simp [hf] at run
  | div => simp [hf] at run

/-- **What the sheltered accounts are told at the order**: the inputs `TieOrder.ShelterStart` asks for
beyond the correspondence: each sheltered account holds two securities, one of each sleeve, priced at
the sleeve's quote and traded free; the sleeves' quotes are below a cent per unit; no pool is kept of a
sheltered account. -/
structure ShelterGiven (M : Spec J P Sec W N L) (quote : Array U64 2#usize)
    (h : Household J P (Fin N) Sec W Status Item Carry) (prices : Date → Sec → ℕ) (date : Date)
    (charges : Fin N → Sec → ℕ) : Prop where
  two : ∀ j, j ≠ M.taxable → M.held j 0 ≠ M.held j 1
  quoted : ∀ j s, j ≠ M.taxable → prices date (M.held j s) = quoteAt quote s.val
  small : ∀ s : Fin 2, quoteAt quote s.val < perCent
  free : ∀ j s, j ≠ M.taxable → charges j (M.held j s) = 0
  unpooled : ∀ c j, j ≠ M.taxable → h.books.pools c (h.books.holdings.wrapper j) = false

/-- **An order carried out against the specification's basket, the whole state.** From a state that
stands for the household `h` (`CorrAll`), an order the ledger
carried out (`executePhase` returned `Ok`), told as `TieOrder.order_basket` asks: there are the sales of
`order_basket`, such that any basket of them it allows, on a clear register and leaving nothing to
match, is accepted, the household after is the one before with other books and a clear register, and the state after the order stands for it, with the
same dues. -/
theorem execute_corr [FinEnum J] {ty : TaxYear} {I : books.postings.Lots L} {U : L → ℕ → ℕ}
    (hj : Execute.ListedJournal I U M) (s s1 : MState M S) (taxable month : Usize)
    (quote : Array U64 2#usize) (o : books.ledger.Order) (htax : taxable.val = M.taxable.val)
    (ha : taxable.val < s.g.cash.accounts.val.length) (hlN : s.g.cash.accounts.val.length ≤ N)
    {ex : books.ledger.Executed}
    (run : executePhase I s taxable month quote o = Result.ok (core.result.Result.Ok ex, s1))
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    {ow : books.ledger.Owing} (corr : CorrAll M person year R s h dues ow)
    (exchange : Date → J → ℕ → ℕ) (date : Date) (day : date.days = M.day (M.lend s.lots s.g.tallies))
    (prices : Date → Sec → ℕ) (charges : Fin N → Sec → ℕ)
    (given : ShelterGiven M quote h prices date charges) :
    ∃ sells : List (Sell (Fin N)),
      (∀ x ∈ sells, x.account = M.taxable ∨ x.account ∈ TieOrder.shelteredIn M o) ∧
      (∃ tx, TieOrder.TaxableSales M I h.books (M.lend s.lots s.g.tallies) quote o tx ∧
        sells = TieOrder.shelterOf M h.books s.g.cash.accounts quote o ++ tx) ∧
      ∀ (law : Laws J P W Status Rates ty) (identical : J → Sec → Sec → Bool) (mo : Month)
        (policy : Permissions (Fin N) Sec) (plans : Plans J W) (a : Action J (Fin N) Sec Election),
        a.sells = sells → a.charges = charges →
        TieExecute.OrderIn M (M.lend s.lots s.g.tallies) quote o h plans policy prices exchange date mo a law
          (TieOrder.shelterBuys M o s.g.cash.accounts s1.g.cash.accounts) → h.isPlan plans M.taxable = false →
        TieOrder.ShelterAllowed M h policy →
        TieBasket.Clear identical h.register →
        (∀ sold sales, ({ h with register := Books.Register.empty } : Household J P (Fin N) Sec W Status Item
            Carry).trade law identical a.date (prices a.date) exchange a.sells a.charges [] = some (sold, sales) →
          TieBasket.Apart identical sold.register.losses h.register.acquisitions ∧
          ∀ j, ∀ l ∈ h.register.losses j ++ sold.register.losses j, l.date.within l.replacing.days a.date →
            ∀ bu ∈ a.buys, (decide (bu.security = l.security) || identical j l.security bu.security) = false) →
        ∃ hb ops, h.executeBasket law identical mo prices policy plans a exchange = some (hb, ops) ∧
          hb = { h with books := hb.books, register := hb.register } ∧
          TieBasket.Clear identical hb.register ∧
          CorrAll M person year R s1 hb dues ow ∧ s1.g.tallies = M.kept s1.lots s.g.tallies ∧
          ((∀ p ∈ a.sells.zip (h.proceeds (prices a.date) a.charges a.sells [] a.sells), p.1.account = M.taxable →
              ∀ j x, x ≤ p.2 → exchange a.date j x = M.rowsExchange (M.lend s.lots s.g.tallies) j x) →
            ∃ fresh : P → List (Books.Sold J (Fin N)), M.SoldRows (M.lend s.lots s.g.tallies) s1.lots fresh ∧
              (∀ m, ∀ x ∈ fresh m, x.date = a.date ∧ x.account = M.taxable) ∧
              (∀ m, (fresh m).length ≤ a.sells.length) ∧
              ∀ m, (hb.register.sold m).filter (fun x => x.account = M.taxable) =
                (h.register.sold m).filter (fun x => x.account = M.taxable) ++ fresh m) ∧
          ((∀ j, exchange a.date j 0 = 0) → TieBasket.GrewBySales h.register hb.register) := by
  obtain ⟨hok, hruns, hc, han, hpay, htal, how⟩ := executePhase_made hj s taxable month quote o htax ha hlN run
  obtain ⟨⟨cc, fc, pc, oq⟩, lc⟩ := corr
  have tie : Execute.TaxTies M h.books s.g.cash.accounts (M.lend s.lots s.g.tallies) :=
    ⟨M.lend_inv _ _ s.inv, M.lend_rep _ _ _ lc, cc.cash M.taxable⟩
  have start : TieOrder.ShelterStart M s.g.cash.accounts quote h prices date charges :=
    ⟨fun j _ => cc.cash j, fun j ne k => (cc.units j ne k).symm, given.two, given.quoted, given.small,
      given.free, given.unpooled⟩
  obtain ⟨sells, hsells, hnamed, rest⟩ := TieOrder.order_basket M I taxable htax s.g.cash.accounts
    (M.lend s.lots s.g.tallies)
    quote o s1.g.cash.accounts s1.lots ex hruns hok h tie exchange date day prices charges start
  refine ⟨sells, hsells, hnamed, fun law identical mo policy plans a hs hch hin ordinary allowed clear gate => ?_⟩
  obtain ⟨hb, ops, hreb, heq, clear', ties, cashO, sharesO, rowsO, grew⟩ :=
    rest law identical mo policy plans a hs hch hin ordinary allowed clear gate
  have hpaid : hb.paid = h.paid := by rw [heq]
  have hwh : hb.withheld = h.withheld := by rw [heq]
  have howed : hb.owed = h.owed := by rw [heq]
  obtain ⟨A1, sold, -, -, -, hlen, -⟩ := hok
  have hbill : s1.g.cash.bill = s.g.cash.bill := by rw [hc]
  have hover : s1.g.cash.overdue = s.g.cash.overdue := by rw [hc]
  refine ⟨hb, ops, hreb, heq, clear', ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩,
    by rw [how]; exact oq⟩, ties.2.1⟩, htal, rowsO, grew⟩
  · rw [hlen]; exact cc.accounts
  · intro j
    by_cases hj' : j = M.taxable
    · subst hj'; exact ties.2.2
    · exact cashO j hj'
  · intro j ne k
    exact (sharesO j ne k).symm
  · rw [hbill, howed]; exact cc.bill
  · rw [hover, howed]; exact cc.overdue
  · intro i k; rw [hpay, hpaid]; exact fc.pay i k
  · intro i k; rw [han, hpaid]; exact fc.leave i k
  · intro i k; rw [han, hpaid]; exact fc.benefits i k
  · intro i k; rw [han, hwh]; exact fc.withheld i k
  · intro i k
    obtain ⟨g, r, hk⟩ := M.kept_other s1.lots s.g.tallies
    rw [htal, hk, hpaid]; exact pc.payouts i k

end Order

/-! ## 4. The month -/

section Month

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- A pair of lists related member for member: each member of the second is related to one of the
first. -/
theorem forall₂_mem_right {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, Rel a b
  | _, _, .nil, _, m => absurd m List.not_mem_nil
  | _, _, .cons r rest, b, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨a, am, ra⟩ := forall₂_mem_right rest b m
      exact ⟨a, List.mem_cons_of_mem _ am, ra⟩

/-- A withdrawal keeps the tallies and the lots. -/
theorem withdrawPhase_keeps {s s' : MState M S} {d : DrawArgs} {r : _}
    (h : withdrawPhase s d = Result.ok (r, s')) : s'.g.tallies = s.g.tallies ∧ s'.lots = s.lots := by
  unfold withdrawPhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', annual'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  obtain ⟨-, p, -, hg, hl, -⟩ := finish_spec hfin
  exact ⟨by rw [hg], hl⟩

/-- The order's withdrawals keep the tallies and the lots. -/
theorem drawAll_keeps (C : Conv M S Level Spending Market Paid Receipt E A) :
    ∀ (ds : List DrawArgs) (s s' : MState M S) (r : core.result.Result Unit E),
      drawAll C s ds = Result.ok (r, s') → s'.g.tallies = s.g.tallies ∧ s'.lots = s.lots
  | [], s, s', r, h => by
    simp only [drawAll] at h
    have := (Prod.mk.inj (Result.ok_injective h)).2
    subst this
    exact ⟨rfl, rfl⟩
  | d :: ds, s, s', r, h => by
    simp only [drawAll] at h
    obtain ⟨⟨r1, s1⟩, hw, h⟩ := bind_returned h
    have a1 := withdrawPhase_keeps hw
    have stop : ∀ e : E, Result.ok (core.result.Result.Err e, s1) = Result.ok (r, s') →
        s'.g.tallies = s.g.tallies ∧ s'.lots = s.lots := by
      intro e h
      have := (Prod.mk.inj (Result.ok_injective h)).2
      subst this
      exact a1
    rcases r1 with (_ | x) | f
    · exact stop _ h
    · replace h : (match C.drawn s1 d x with
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, s1)
          | core.result.Result.Ok sh => drawAll C { s1 with shell := sh } ds) = Result.ok (r, s') := h
      cases hd : C.drawn s1 d x with
      | Err e => rw [hd] at h; exact stop _ h
      | Ok sh =>
        rw [hd] at h
        obtain ⟨t, l⟩ := drawAll_keeps C ds _ _ _ h
        exact ⟨t.trans a1.1, l.trans a1.2⟩
    · cases f with
      | Unfit => simp at h
      | Refused f => exact stop _ h

/-- **The book's `trade` with an order that trades, when it goes through**: the order is carried out
(`executePhase` returns `Ok`), the withdrawals are made in turn (`drawAll`), and the shell records the
month. -/
theorem trade_ran (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending) (oa : OrderArgs) (ord : books.ledger.Order)
    (horder : C.order s m lv target sp = some oa) (ho : oa.order = some ord)
    (traded : (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    ∃ ex s1 sh s2, executePhase I s oa.taxable oa.month oa.quote ord =
        Result.ok (core.result.Result.Ok ex, s1) ∧
      drawAll C { s1 with shell := sh } oa.draws = Result.ok (core.result.Result.Ok (), s2) ∧
      s3 = { s2 with shell := C.afterOrder s2 } := by
  simp only [modelBook, horder] at traded
  obtain ⟨⟨r, s2⟩, hop, traded⟩ := bind_returned traded
  cases r with
  | Err e => simp at traded
  | Ok u =>
    cases u
    have hs3 : s3 = { s2 with shell := C.afterOrder s2 } :=
      ((Prod.mk.inj (Result.ok_injective traded)).2).symm
    unfold orderPhase at hop
    rw [ho] at hop
    obtain ⟨⟨r1, s1⟩, hx, hop⟩ := bind_returned hop
    rcases r1 with ex | f
    · cases hd : C.executed s s1 ex with
      | Err e => simp [hd] at hop
      | Ok sh =>
        simp only [hd] at hop
        exact ⟨ex, s1, sh, s2, hx, hop, hs3⟩
    · simp at hop

/-- **The book's `trade` returns with an order whose every part fits** (`Execute.OrderReturns`): the
order's phase is carried out (`Execute.executePhase_of_returns`), and when the shell takes what it did
and the withdrawals go through, to `s2`, the trade returns `Ok`, the shell recording the month. -/
theorem trade_of_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : Execute.ListedJournal I U M)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending) (oa : OrderArgs) (ord : books.ledger.Order)
    (horder : C.order s m lv target sp = some oa) (ho : oa.order = some ord)
    (htax : oa.taxable.val = M.taxable.val) (ha : oa.taxable.val < s.g.cash.accounts.val.length)
    (hlN : s.g.cash.accounts.val.length ≤ N)
    (returns : Execute.OrderReturns I (M.lend s.lots s.g.tallies) s.g.cash.accounts oa.taxable oa.quote ord)
    (accepts : ∀ ex s1, executePhase I s oa.taxable oa.month oa.quote ord = Result.ok (.Ok ex, s1) →
      ∃ sh s2, C.executed s s1 ex = .Ok sh ∧
        drawAll C { s1 with shell := sh } oa.draws = Result.ok (core.result.Result.Ok (), s2) ∧
        s3 = { s2 with shell := C.afterOrder s2 }) :
    (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3) := by
  obtain ⟨ex, s1, hx⟩ := Execute.executePhase_of_returns hj s oa.taxable oa.month oa.quote ord htax ha hlN returns
  obtain ⟨sh, s2, hsh, hd, rfl⟩ := accepts ex s1 hx
  simp only [modelBook, horder, orderPhase, ho, hx, bind_ok, hsh, hd]

/-- The household the specification's basket leaves, made or refused. -/
def basketOf [FinEnum J] (h : Household J P (Fin N) Sec W Status Item Carry) {year : TaxYear}
    (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month) (plans : Plans J W)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) :
    Household J P (Fin N) Sec W Status Item Carry :=
  ((h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, [])).1

/-- The household the specification's order leaves: the basket, then all the action's withdrawals, their
records kept. -/
def orderedOf [FinEnum J] [FinEnum P] (h : Household J P (Fin N) Sec W Status Item Carry) {year : TaxYear}
    (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month) (plans : Plans J W)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) :
    Household J P (Fin N) Sec W Status Item Carry :=
  TieDrawMonth.kept (basketOf h law identical month plans a o) (o.quote a.date) a.date a.withdrawals

/-- **The fresh dues of a month whose order is carried out**: what the law demands in the month, with what
the month assesses (`TieMonth.knownIn`), on what the household withheld after the order (the withdrawals' withholding kept) with the month's pays'. -/
def orderedDues [FinEnum J] [FinEnum P] (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (h : Household J P (Fin N) Sec W Status Item Carry) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (identical : J → Sec → Sec → Bool) (plans : Plans J W) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) : List (TaxDue J) :=
  Laws.dues month law before h.assessed (TieMonth.knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
    ((orderedOf h law identical month plans a o).withheld ++ o.pays.flatMap Pay.withholdings)

/-- **What a month whose order is carried out is told after the basket, on the two sides, and that they
correspond**: the ledger's order `oa`, whose withdrawals are made after its basket; the state `s3` the
book's `trade` leaves; the specification's month `month`, its laws, the action `a` and what comes from
outside, `o`.

The specification's month, as for a quiet month (`TieMonth.SettleIn`), the withdrawals' withholding with
the pays':
* `year_two`, `calendar`: the month is of a year after the first two, and is the shell's calendar month
  at the state `s3`'s income records.
* `countries`, `paying`, `replacing`, `read_withheld`, `pays_year`, `payouts_year`: the readings'
  countries are the household's, each paying is the ledger's, each period around a sale in the year before
  is the encoded law's (so the law assesses in February only), what the readings make of the owners'
  withholding is what the household withheld after the order, the month's pays' included, and the month's
  pays and payouts are dated in its tax year.
* `dues_fit`, `bill_fits`, `on_account_fit`: the month's fresh dues (`orderedDues`), with what was
  carried, fit `i64`, and what was demanded on account of each year fits `u64`.
* `indexed`, `left_fits`: in February, as for a quiet month, of the assessment of the household before
  the order.
* `estimate`, `indexed_jan`, `fits_jan`: as for a quiet month, of the household before the order.
* `no_contributions`, `ordered`, `no_events`: no contribution, the spending paid in turn, no life event.
* `pays_early`, `payouts_late`: every pay is dated on or before the action's day, every payout after.

The withdrawals:
* `draws_pre`, `draws_in`: each fits the ledger's accounts and is told as `TieDrawMonth.DrawIn` says, of
  the account `planOf d`, owned by the ledger's owner `ownerOf d`, withheld toward `countryOf d`.
* `meets`: what the ledger withholds from each meets the minimum of its account's wrapper.
* `withdrawals`: the action's withdrawals are the ledger's, one for each, of what the ledger withheld.

The rest of the month, at the state `s3`, from the household the order leaves (`orderedOf`):
* `income`, `growth`: as for a quiet month. -/
structure OrderedIn [FinEnum J] [FinEnum P] (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s3 : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (oa : OrderArgs)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop where
  year_two : 2 ≤ month.year
  calendar : ∀ s1 s2, (modelBook I BI AI C).record_wages s3 m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → (C.calendar s2 m).val = month.index % 12 + 1
  countries : Function.Bijective R.country
  paying : ∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (law (R.country k)).paying ∧
    TieFallDue.PaysAs (DuesFall.payingOf k.val) (before (R.country k)).paying
  replacing : ∀ k : Fin 2, (before (R.country k)).replacing = TieFallDue.replacingOf k
  read_withheld : ∀ k : Fin 2,
    withheldFigure (R.withheld k) year (person 0)
        ((orderedOf h law identical month plans a o).withheld ++ o.pays.flatMap Pay.withholdings) +
      withheldFigure (R.withheld k) year (person 1)
        ((orderedOf h law identical month plans a o).withheld ++ o.pays.flatMap Pay.withholdings) =
    Withheld.toward ((orderedOf h law identical month plans a o).withheld ++ o.pays.flatMap Pay.withholdings)
      (R.country k) month.taxYear
  pays_year : ∀ p ∈ o.pays, p.date.taxYear = month.taxYear
  payouts_year : ∀ x ∈ o.payouts, x.date.taxYear = month.taxYear
  dues_fit : -2 ^ 63 ≤ ((orderedDues assess h month law before identical plans a o).map (·.amount)).sum ∧
    ((orderedDues assess h month law before identical plans a o).map (·.amount)).sum < 2 ^ 63
  bill_fits : -2 ^ 63 ≤ (h.owed : ℤ) + ((orderedDues assess h month law before identical plans a o).map (·.amount)).sum ∧
    (h.owed : ℤ) + ((orderedDues assess h month law before identical plans a o).map (·.amount)).sum < 2 ^ 63
  on_account_fit : ∀ k : Fin 2,
    TaxDue.onAccount (h.demanded ++ orderedDues assess h month law before identical plans a o) (R.country k)
      month.taxYear.before ≤ 2 ^ 64 - 1 ∧
    TaxDue.onAccount (h.demanded ++ orderedDues assess h month law before identical plans a o) (R.country k)
      month.taxYear ≤ 2 ^ 64 - 1
  indexed : month.index % 12 + 1 = 2 → ∀ cl tax level, s3.g.owing.before.closed = some cl →
    IndexedLaw.ClosedFrom cl tax level →
    IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear.before before h a.elections).tax tax level
  left_fits : month.index % 12 + 1 = 2 → ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before < 2 ^ 63
  estimate : ∀ s1 s2, (modelBook I BI AI C).record_wages s3 m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 → ∀ k : Fin 2,
      (law (R.country k)).paying.fallsIn month.taxYear month = true →
      ((C.estimate s2 m).val[k.val]!).val = Household.estimate assess month.taxYear law h a.elections (R.country k)
  indexed_jan : month.index % 12 + 1 = 1 → ∀ cl tax level, s3.g.owing.this.closed = some cl →
    IndexedLaw.ClosedFrom cl tax level →
    IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear.before before h a.elections).tax tax level
  fits_jan : month.index % 12 + 1 = 1 → ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before < 2 ^ 63 ∧
    (((assess month.taxYear.before before h a.elections).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h a.elections).tax (R.country k)).refund < 2 ^ 64
  no_contributions : a.contributions = []
  ordered : a.spending = FundingMethod.ordered
  no_events : o.events = []
  pays_early : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days
  payouts_late : ∀ p ∈ o.payouts, (a.day month).days < p.date.days
  draws_pre : ∀ d ∈ oa.draws, Withdraw.DrawPre N d
  draws_in : ∀ d ∈ oa.draws,
    TieDrawMonth.DrawIn M person year R plans h d (planOf d) (ownerOf d) (countryOf d) a.date
  meets : ∀ d ∈ oa.draws, ∀ x (le : x ≤ d.gross.val),
    Withdraw.heldV d.pretax.val[d.plan.val]! d.gross.val d.withhold.val = some x →
    (TieDrawMonth.drawOf M d (planOf d) (countryOf d) x le).meets
      (plans.minimum (h.books.holdings.wrapper (planOf d))) = true
  withdrawals : ∀ ws : List (Withdrawal J (Fin N)),
    List.Forall₂ (fun d w => ∃ x le, Withdraw.heldV d.pretax.val[d.plan.val]! d.gross.val d.withhold.val =
      some x ∧ w = TieDrawMonth.drawOf M d (planOf d) (countryOf d) x le) oa.draws ws →
    a.withdrawals = ws
  income : IncomeIn I BI AI C s3 m lv sp person year R (orderedOf h law identical month plans a o)
    (orderedDues assess h month law before identical plans a o) o.pays [] plans a.funding a.refundTo
    (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa
  growth : ∀ (s1 s2 : MState M S) (r : core.result.Result Paid E) (s3' : MState M S),
    (modelBook I BI AI C).record_wages s3 m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 →
    (modelBook I BI AI C).pay s2 m sp = Result.ok (r, s3') →
    GrowIn C s3' sp mk person year R
      (afterPayment (orderedOf h law identical month plans a o) o.pays [] (h.funding plans a.funding) a.refundTo o.quote
        (orderedDues assess h month law before identical plans a o) (h.plan.essentials month) a.flexible (a.day month)
        (min a.charity a.flexible))
      [] o.payouts

/-- **A history of sales on a register with no acquisitions leaves none**, and each loss it leaves is one
the register held or of the account and the security of a block the sales sell from, as the books
before read it, dated on the sales' day, matched by the rules of the country's law, and of an account
the country does not shelter. -/
theorem sells_losses [FinEnum J] {year : TaxYear} (law : Laws J P W Status Rates year)
    (told : J → Matching (Books.Holder P (Fin N) Sec) Sec) (date : Date) (ex : J → ℕ → ℕ) :
    ∀ (ps : List (Sell (Fin N) × ℕ)) (b b' : Books J P (Fin N) Sec W)
      (r r' : Books.Register J P (Fin N) Sec W) (ops : List (Books.Op J P (Fin N) Sec)),
      (∀ j, r.acquisitions j = []) →
      Books.runTrades law told (ps.map fun p => (date, Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 ex))
        b r = some (b', r', ops) →
      (∀ j, r'.acquisitions j = []) ∧
        ∀ j, ∀ l ∈ r'.losses j, l ∈ r.losses j ∨
          (∃ p ∈ ps, p.1.account = l.account.2.1 ∧
            Execute.blockSec b p.1.account p.1.slot = some l.security) ∧ l.date = date ∧
            l.replacing = (law j).replacing ∧ (law j).shelters (b.holdings.wrapper l.account.2.1) = false
  | [], b, b', r, r', ops, noAcq, ran => by
    simp only [List.map_nil, Books.runTrades, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl, -⟩ := ran
    exact ⟨noAcq, fun j l mem => Or.inl mem⟩
  | p :: rest, b, b', r, r', ops, noAcq, ran => by
    have clear : TieBasket.Clear (fun j => (told j).identical) r := fun j l _ a amem => by
      rw [noAcq j] at amem; cases amem
    simp only [List.map_cons, Books.runTrades, Books.trade, clear.settleAll, Option.bind_some,
      Books.make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at ran
    obtain ⟨b1, r1, o1, ⟨b2, r2, o2, ⟨held, hheld, b3, k3, hsell, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      b4, r4, o4, later, rfl, rfl, rfl⟩ := ran
    obtain ⟨acq', loss'⟩ := sells_losses law told date ex rest _ _ _ _ _ (by exact noAcq) later
    refine ⟨acq', fun j l mem => ?_⟩
    rcases loss' j l mem with m | ⟨⟨q, hq, hqa, hb⟩, hd, hr, hw⟩
    · rcases List.mem_append.mp m with m | m
      · exact Or.inl m
      · right
        simp only [Books.lossesOf, List.mem_filterMap] at m
        obtain ⟨_, _, e⟩ := m
        split at e
        · rename_i hc
          cases e
          exact ⟨⟨p, List.mem_cons_self, rfl, by simp [Execute.blockSec, hheld]⟩, rfl, rfl, hc.2.2⟩
        · cases e
    · have hw' := Books.wrapper_step b _ (.sell _ _ _ _ _) _ hsell
      rw [hw'] at hw
      exact Or.inr ⟨⟨q, List.mem_cons_of_mem _ hq, hqa, TieExecute.sell_blockSec hsell _ _ _ hb⟩, hd, hr, hw⟩

/-- **What a basket's sales leave to match, on an empty register**: no acquisition, and only losses of
the accounts and securities of the blocks they sell from, as the books before read them, dated on the
basket's day, matched by the rules of the country's law, and of accounts the country does not shelter. -/
theorem trade_sells_losses [FinEnum J] (h : Household J P (Fin N) Sec W Status Item Carry) {year : TaxYear}
    (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (date : Date) (price : Sec → ℕ)
    (exchange : Date → J → ℕ → ℕ) (sells : List (Sell (Fin N))) (charge : Fin N → Sec → ℕ)
    (sold : Household J P (Fin N) Sec W Status Item Carry) (sales : List (Books.Op J P (Fin N) Sec))
    (ok : ({ h with register := Books.Register.empty } : Household J P (Fin N) Sec W Status Item Carry).trade
      law identical date price exchange sells charge [] = some (sold, sales)) :
    (∀ j, sold.register.acquisitions j = []) ∧
      ∀ j, ∀ l ∈ sold.register.losses j,
        (∃ x ∈ sells, x.account = l.account.2.1 ∧ Execute.blockSec h.books x.account x.slot = some l.security) ∧
        l.date = date ∧ l.replacing = (law j).replacing ∧
        (law j).shelters (h.books.holdings.wrapper l.account.2.1) = false := by
  unfold Household.trade at ok
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨⟨b', r', ops⟩, ran, e⟩ := Option.map_eq_some_iff.mp ok
  cases e
  simp only [Household.priced, List.map_nil, List.append_nil, List.map_map, Function.comp_def] at ran
  obtain ⟨acq, loss⟩ := sells_losses law _ date (exchange date) _ _ _ _ _ _ (fun _ => rfl) ran
  refine ⟨acq, fun j l mem => ?_⟩
  rcases loss j l mem with m | ⟨⟨p, hp, hpa, hb⟩, hd, hr, hw⟩
  · cases m
  · exact ⟨⟨p.1, (List.of_mem_zip hp).1, hpa, hb⟩, hd, hr, hw⟩

open Merrillfront.BrokerCash.Native in
/-- **What the rule's wash-sale gate is told, against the household**: the inputs of the proved loss
check (`basket::check_losses`: the sales, the lots near the order, the purchases and the related pairs,
the day and the screening window `screen`) and of the proved purchase check (`basket::check_buys`: the
recent losses and the replacement window `replace`), with each security named by its index `sec`:
* `sold`: every loss the basket's sales leave in the taxable account is of a sale stated at a loss, in
  US or Canadian dollars, of a lot of its security;
* `near`: every acquisition waiting within `screen` days of the order is a lot stated near it, of its
  security;
* `bought`: every purchase of the basket is stated, of its security;
* `waiting`: every loss waiting whose period the order falls in is stated as a recent loss, of its own
  security and of each security the pairs relate to it;
* `related`: the pairs relate every security to the ones the countries take as identical to it. -/
structure GateTold [FinEnum J] (identical : J → Sec → Sec → Bool) (taxable : Fin N)
    (h sold : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (sec : Sec → ℕ) (sales : Slice books.basket.Sale) (lots : Slice books.basket.HeldLot)
    (buys : Slice books.basket.Bought) (related : Slice books.basket.Related)
    (losses : Slice books.basket.Loss) (today screen replace : U64) : Prop where
  sold : ∀ j, ∀ l ∈ sold.register.losses j, l.account.2.1 = taxable → ∃ s ∈ sales.val, (UsLoss s ∨ CaLoss s) ∧
    ∀ lot, lots.val[s.lot.val]? = some lot → lot.security.val = sec l.security
  near : ∀ j, ∀ x ∈ h.register.acquisitions j, x.acquired.within screen.val a.date →
    ∃ hl ∈ lots.val, Near hl.day.val today.val screen.val ∧ hl.security.val = sec x.security
  bought : ∀ bu ∈ a.buys, ∃ b ∈ buys.val, b.security.val = sec bu.security
  waiting : ∀ j, ∀ l ∈ h.register.losses j, l.date.within l.replacing.days a.date →
    ∀ t, (t = sec l.security ∨ ∃ p ∈ related.val, p.a.val = sec l.security ∧ p.b.val = t) →
      ∃ x ∈ losses.val, x.security.val = t ∧ x.day.val ≤ today.val ∧ today.val - x.day.val ≤ replace.val
  related : ∀ j x y, identical j x y = true → ∃ p ∈ related.val, p.a.val = sec x ∧ p.b.val = sec y

/-- What the rule's two checks are given: the loss check the sales, the lots, the purchases and the
related pairs, on the day `today` with the window `screen`; the purchase check the securities bought,
those barred and the recent losses, with the window `replace`. -/
structure GateInputs where
  sales : Slice books.basket.Sale
  lots : Slice books.basket.HeldLot
  buys : Slice books.basket.Bought
  related : Slice books.basket.Related
  losses : Slice books.basket.Loss
  bought : Slice Usize
  barred : Slice Usize
  today : U64
  screen : U64
  replace : U64

/-- **What a month that trades is told of the basket's gate.**
* `sheltered`: every account other than the taxable one is sheltered by every country's law (the
  ledger keeps no basis outside the taxable account, so it records neither gains nor losses there);
* `checked`: the rule's two proved checks accepted (reason 0) the inputs `g`, the purchase check
  reading the securities of the purchases the loss check reads, no country's period longer than the
  screening window, and the inputs told of the basket as `GateTold` says. -/
structure GateIn [FinEnum J] {year : TaxYear} (taxable : Fin N) (law : Laws J P W Status Rates year)
    (identical : J → Sec → Sec → Bool) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) (price : Sec → ℕ) (exchange : Date → J → ℕ → ℕ)
    (charge : Fin N → Sec → ℕ) : Prop where
  sheltered : ∀ j acc, acc ≠ taxable → (law j).shelters (h.books.holdings.wrapper acc) = true
  checked : ∃ (g : GateInputs) (sec : Sec → ℕ) (at1 at2 : Usize),
    g.bought.val = g.buys.val.map (·.security) ∧
    (∀ j, (law j).replacing.days ≤ g.screen.val) ∧
    books.basket.check_losses g.sales g.lots g.buys g.related g.today g.screen = .ok (0#u8, at1) ∧
    books.basket.check_buys g.bought g.barred g.losses g.today g.replace = .ok (0#u8, at2) ∧
    ∀ sold ops, ({ h with register := Books.Register.empty } : Household J P (Fin N) Sec W Status Item
      Carry).trade law identical a.date price exchange a.sells charge [] = some (sold, ops) →
      GateTold identical taxable h sold a sec g.sales g.lots g.buys g.related g.losses g.today g.screen g.replace

/-- A date within `n` days of another is within any more. -/
theorem within_mono {d a : Date} {n m : ℕ} (w : d.within n a) (le : n ≤ m) : d.within m a := by
  rw [Date.within_iff] at w ⊢
  omega

open Merrillfront.BrokerCash.Native in
/-- **The gate from the proved checks.** Told of the gate as `GateIn` says, the basket's sales and
purchases leave nothing to match: the losses the sales leave (on a register with nothing waiting) are
apart from the acquisitions waiting, and no purchase is of the security of a loss, waiting or left by the
sales, whose period it falls in, or of one identical to it (what `TradeIn.gate` gives). A loss the sales
leave is of the taxable account, as no country shelters the account it is of. -/
theorem gate_of_checks [FinEnum J] (h : Household J P (Fin N) Sec W Status Item Carry) {year : TaxYear}
    (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (a : Action J (Fin N) Sec Election)
    (price : Sec → ℕ) (exchange : Date → J → ℕ → ℕ) (charge : Fin N → Sec → ℕ) (taxable : Fin N)
    (gate : GateIn taxable law identical h a price exchange charge) :
    ∀ sold ops, ({ h with register := Books.Register.empty } : Household J P (Fin N) Sec W Status Item
      Carry).trade law identical a.date price exchange a.sells charge [] = some (sold, ops) →
    TieBasket.Apart identical sold.register.losses h.register.acquisitions ∧
    ∀ j, ∀ l ∈ h.register.losses j ++ sold.register.losses j, l.date.within l.replacing.days a.date →
      ∀ bu ∈ a.buys, (decide (bu.security = l.security) || identical j l.security bu.security) = false := by
  intro sold ops ok
  obtain ⟨g, sec, at1, at2, hbought, days, rl, rb, told⟩ := gate.checked
  have T := told sold ops ok
  obtain ⟨-, dated⟩ := trade_sells_losses h law identical a.date price exchange a.sells charge sold ops ok
  obtain ⟨v1, e1, p1⟩ := spec_ok_val (check_losses_spec g.sales g.lots g.buys g.related g.today g.screen)
  obtain rfl := Result.ok_injective (e1.symm.trans rl)
  have C := p1 rfl
  obtain ⟨v2, e2, p2⟩ := spec_ok_val (check_buys_spec g.bought g.barred g.losses g.today g.replace)
  obtain rfl := Result.ok_injective (e2.symm.trans rb)
  obtain ⟨-, B, -⟩ := p2 rfl
  have cleared : ∀ j, ∀ l ∈ sold.register.losses j, ∃ lot : books.basket.HeldLot,
      (∀ b ∈ g.buys.val, b.security.val ≠ lot.security.val) ∧
      (∀ b ∈ g.buys.val, ∀ p ∈ g.related.val, ¬ (p.a.val = lot.security.val ∧ p.b.val = b.security.val)) ∧
      (∀ l' ∈ g.lots.val, Near l'.day.val g.today.val g.screen.val →
        l'.security.val ≠ lot.security.val ∧
        ∀ p ∈ g.related.val, ¬ (p.a.val = lot.security.val ∧ p.b.val = l'.security.val)) ∧
      lot.security.val = sec l.security := by
    intro j l mem
    have tx : l.account.2.1 = taxable := by
      by_contra ne
      have := gate.sheltered j _ ne
      rw [(dated j l mem).2.2.2] at this
      cases this
    obtain ⟨s, hs, loss, hsec⟩ := T.sold j l mem tx
    obtain ⟨lot, hlot, cl⟩ := C s hs
    obtain ⟨c1, c2, -, c4⟩ := cl loss
    exact ⟨lot, c1, c2, fun l' m n => ⟨(c4 l' m n).1, (c4 l' m n).2.1⟩, hsec lot hlot⟩
  refine ⟨fun j l mem x xmem w => ?_, fun j l mem w bu hbu => ?_⟩
  · obtain ⟨-, hd, hr, -⟩ := dated j l mem
    have wx : x.acquired.within g.screen.val a.date := by
      rw [Date.within_comm, ← hd]
      exact within_mono w (by rw [hr]; exact days j)
    obtain ⟨hl, hlm, hn, hhs⟩ := T.near j x xmem wx
    obtain ⟨lot, -, -, c3, hls⟩ := cleared j l mem
    obtain ⟨ne, nrel⟩ := c3 hl hlm hn
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨fun e => ne (by rw [hhs, hls, e]), ?_⟩
    cases hid : identical j l.security x.security
    · rfl
    · obtain ⟨p, hp, pa, pb⟩ := T.related j _ _ hid
      exact absurd ⟨by rw [pa, hls], by rw [pb, hhs]⟩ (nrel p hp)
  · obtain ⟨b, hb, hbs⟩ := T.bought bu hbu
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    rcases List.mem_append.mp mem with mem | mem
    · have bar : ∀ t, (t = sec l.security ∨ ∃ p ∈ g.related.val, p.a.val = sec l.security ∧ p.b.val = t) →
          t ≠ sec bu.security := by
        intro t ht e
        obtain ⟨x, hx, xs, xd, xw⟩ := T.waiting j l mem w t ht
        have hbm : b.security ∈ g.bought.val := by rw [hbought]; exact List.mem_map_of_mem hb
        exact B x hx b.security hbm (by rw [xs, e, hbs]) ⟨xd, xw⟩
      refine ⟨fun e => bar _ (.inl rfl) (by rw [e]), ?_⟩
      cases hid : identical j l.security bu.security
      · rfl
      · obtain ⟨p, hp, pa, pb⟩ := T.related j _ _ hid
        exact absurd rfl (bar _ (.inr ⟨p, hp, pa, pb⟩))
    · obtain ⟨lot, c1, c2, -, hls⟩ := cleared j l mem
      refine ⟨fun e => c1 b hb (by rw [hbs, hls, e]), ?_⟩
      cases hid : identical j l.security bu.security
      · rfl
      · obtain ⟨p, hp, pa, pb⟩ := T.related j _ _ hid
        exact absurd ⟨by rw [pa, hls], by rw [pb, hbs]⟩ (c2 b hb p hp)

/-- **What a month that trades is told on the two sides, and that they correspond**: what a month whose
order is carried out is told after the basket (`OrderedIn`), of the ledger's order `oa` carrying out
`ord` at the state `s`, and the basket:
* `order_in`: the basket is the order's, as `TieExecute.OrderIn` says, its sheltered purchases those the
  order made.
* `allowed`: the policy lets the sheltered accounts trade (`TieOrder.ShelterAllowed`).
* `gate`: what the basket's gate is told (`GateIn`): every account other than the taxable one is
  sheltered by every country's law, and the rule's proved loss and purchase checks accepted the basket,
  told of it as `GateTold` says; so its sales and purchases leave nothing to match (`gate_of_checks`). -/
structure TradeIn [FinEnum J] [FinEnum P] (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s s3 : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (oa : OrderArgs) (ord : books.ledger.Order)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop
    extends OrderedIn I BI AI C s3 m lv sp mk person year R plans identical assess month law before h a o oa
      planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa where
  order_in : ∀ ex s1, executePhase I s oa.taxable oa.month oa.quote ord =
      Result.ok (core.result.Result.Ok ex, s1) →
    TieExecute.OrderIn M (M.lend s.lots s.g.tallies) oa.quote ord h plans o.permissions o.quote o.counted a.date month a law
      (TieOrder.shelterBuys M ord s.g.cash.accounts s1.g.cash.accounts)
  allowed : TieOrder.ShelterAllowed M h o.permissions
  gate : GateIn M.taxable law identical h a (o.quote a.date) o.counted a.charges

/-- The withdrawals leave the wrappers. -/
theorem withdraw_wrapper [FinEnum J] [FinEnum P]
    (g : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (ws : List (Withdrawal J (Fin N))) :
    (g.withdraw price date ws).1.books.holdings.wrapper = g.books.holdings.wrapper := by
  obtain ⟨moved, -⟩ := Household.withdraw_moved price date ws g
  obtain ⟨changes, ran, -⟩ := moved.1
  exact Books.wrapper_run _ _ _ _ ran

/-- **The order keeps which accounts are plans**: neither the basket nor the withdrawals change a
wrapper. -/
theorem orderedOf_isPlan [FinEnum J] [FinEnum P] (h : Household J P (Fin N) Sec W Status Item Carry)
    {year : TaxYear} (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month)
    (plans : Plans J W) (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) :
    (orderedOf h law identical month plans a o).isPlan plans = h.isPlan plans := by
  have hb : (basketOf h law identical month plans a o).books.holdings.wrapper = h.books.holdings.wrapper := by
    unfold basketOf
    cases hx : h.executeBasket law identical month o.quote o.permissions plans a o.counted with
    | none => rfl
    | some x => exact (basket_keeps h law identical month o.quote o.permissions plans a o.counted _ _ hx).1
  funext acc
  simp only [orderedOf, TieDrawMonth.kept, Household.isPlan, withdraw_wrapper, hb]

/-- **The basket changes only the household's books and register**, made or refused. -/
theorem basketOf_shape [FinEnum J] (h : Household J P (Fin N) Sec W Status Item Carry) {year : TaxYear}
    (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month) (plans : Plans J W)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) :
    ∃ b r, basketOf h law identical month plans a o = { h with books := b, register := r } := by
  unfold basketOf
  cases hx : h.executeBasket law identical month o.quote o.permissions plans a o.counted with
  | none => exact ⟨h.books, h.register, rfl⟩
  | some x =>
    obtain ⟨hb, ops⟩ := x
    simp only [Option.getD_some]
    unfold Household.executeBasket Household.rebalance at hx
    split at hx
    · cases hx
    simp only [Bind.bind, Option.bind_eq_some_iff, Prod.exists] at hx
    obtain ⟨sold, sales, sale, books, changes, -, ok⟩ := hx
    split at ok
    · cases ok
    simp only [Option.bind_eq_some_iff, Prod.exists] at ok
    obtain ⟨bought, purchases, purchase, ok⟩ := ok
    cases ok
    unfold Household.trade at sale purchase
    split at sale
    · cases sale
    split at purchase
    · cases purchase
    obtain ⟨⟨b1, r1, o1⟩, -, e1⟩ := Option.map_eq_some_iff.mp sale
    obtain ⟨⟨b2, r2, o2⟩, -, e2⟩ := Option.map_eq_some_iff.mp purchase
    cases e1
    cases e2
    exact ⟨_, _, rfl⟩

/-- **The rest of a month whose order is carried out, of the ledger against the specification's `step`.**
From a household `h` whose basket leaves `hb` (accepted, or refused and leaving `h`), with the books and
the register of the household changed only, and the register clear; a state `sB` that stands for `hb`
(`CorrAll`, with no fresh dues) at which the ledger made the order's withdrawals in turn to `s2`, and recorded the month in `s3`, its tax owing standing
for `h`'s tax (`TieDues.DuesCorr`); the action dated in the month and the rest of the month told as
`OrderedIn` says: the driver's settlement returns; the
month's fresh dues are paid with what was carried; the state after stands for the household `step` gives
(`CorrAll`), and its tax owing for that household's tax at the month's end; its register is clear; the payment's essentials and flexible spending are what `step` reports, `step`
charges the action's fee if the basket is accepted and nothing if not, and nothing extra is paid. -/
theorem ordered_month [FinEnum J] [FinEnum P]
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (sB s2 s3 : MState M S) (m : Usize)
    (lv : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (oa : OrderArgs)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    (hb : Household J P (Fin N) Sec W Status Item Carry) (ops : List (Books.Op J P (Fin N) Sec))
    (hbasket : (h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, []) =
      (hb, ops))
    (heq : hb = { h with books := hb.books, register := hb.register })
    (clearB : TieBasket.Clear identical hb.register) {ow : books.ledger.Owing} (cA : CorrAll M person year R sB hb [] ow)
    (dc : TieDues.DuesCorr R.country month h ow)
    (hdraws : drawAll C sB oa.draws = Result.ok (core.result.Result.Ok (), s2))
    (hs3 : s3 = { s2 with shell := C.afterOrder s2 }) (dated : a.date.toMonth = month)
    (hin : OrderedIn I BI AI C s3 m lv sp mk person year R plans identical assess month law before h a o oa
      planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Spent) (ow' : books.ledger.Owing),
      monthly.scheduled.settlement.settle (modelBook I BI AI C) s3 m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      CorrAll M person year R s' (Merrillfront.step plans identical assess month law before h a o).1 [] ow' ∧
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
      (Merrillfront.step plans identical assess month law before h a o).2.fee =
        (if (h.executeBasket law identical month o.quote o.permissions plans a o.counted).isSome then a.fee
          else 0) ∧
      paid.extra.val = 0 := by
  obtain ⟨hwrap, hhold⟩ : hb.books.holdings.wrapper = h.books.holdings.wrapper ∧
      hb.books.holdings.holding = h.books.holdings.holding := by
    cases hx : h.executeBasket law identical month o.quote o.permissions plans a o.counted with
    | none =>
      rw [hx] at hbasket
      cases hbasket
      exact ⟨rfl, rfl⟩
    | some x =>
      rw [hx] at hbasket
      cases hbasket
      exact basket_keeps h law identical month o.quote o.permissions plans a o.counted _ _ hx
  have hN1 : sB.g.cash.accounts.val.length = N := cA.1.1.accounts
  obtain ⟨ws, f2, c2⟩ := TieDrawMonth.draw_month C person year R plans [] ow a.date (o.quote a.date)
    planOf ownerOf countryOf oa.draws hb sB s2 cA
    (fun d mem => by rw [hN1]; exact hin.draws_pre d mem)
    (fun d mem => (hin.draws_in d mem).same hwrap hhold) hdraws
  have hws := hin.withdrawals ws f2
  have hfilter : a.withdrawals.filter (h.makes plans month a) = ws := by
    rw [hws]
    refine List.filter_eq_self.mpr fun w mem => ?_
    obtain ⟨d, dm, x, le, hheld, rfl⟩ := forall₂_mem_right f2 w mem
    have made := TieDrawMonth.drawOf_made le (hin.draws_in d dm)
    have meets := hin.meets d dm x le hheld
    unfold Household.makes
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true dated, ?_⟩, meets⟩
    rcases made with p | ⟨p, z⟩
    · simp [p]
    · simp [p, z]
  have hb' : basketOf h law identical month plans a o = hb := by simp only [basketOf, hbasket]
  have hk' : orderedOf h law identical month plans a o = TieDrawMonth.kept hb (o.quote a.date) a.date ws := by
    simp only [orderedOf, hb', hws]
  set hk := TieDrawMonth.kept hb (o.quote a.date) a.date ws with hkdef
  set taken := hb.withdraw (o.quote a.date) a.date ws with htaken
  have hkw : hk.withheld = h.withheld ++ taken.2.2.2.1 := by
    have hw : hb.withheld = h.withheld := by rw [heq]
    simp only [hkdef, TieDrawMonth.kept, hw, htaken]
  set dues := orderedDues assess h month law before identical plans a o with hddef
  have hdd : dues = Laws.dues month law before h.assessed (TieMonth.knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
      (hk.withheld ++ o.pays.flatMap Pay.withholdings) := by
    simp only [hddef, orderedDues, hk']
  have hdues : Laws.dues month law before h.assessed (TieMonth.knownIn assess month before h a) (Household.estimates assess month law before h a.elections) h.demanded
      (h.withheld ++ (taken.2.2.2.1 ++ o.pays.flatMap Pay.withholdings)) = dues := by
    rw [hdd, hkw, List.append_assoc]
  have eq := step_trading_household plans identical assess month law before h a o hb ops ws hbasket heq clearB
    dues hdues hin.no_contributions hfilter hin.ordered hin.no_events hin.pays_early
    hin.payouts_late
  obtain ⟨rep_ess, rep_flex, rep_fee⟩ := step_trading_report plans identical assess month law before h a o hb ops
    ws hbasket heq dues hdues hin.no_contributions hfilter hin.ordered hin.pays_early
    hin.payouts_late
  have hinc := hin.income
  rw [hk'] at hinc
  have hfund : hk.funding plans a.funding = h.funding plans a.funding := by
    have w : hk.books.holdings.wrapper = h.books.holdings.wrapper := by
      rw [← hwrap]
      exact withdraw_wrapper hb (o.quote a.date) a.date ws
    simp only [Household.funding]
    congr 1
    funext acc
    show plans.plan (hk.books.holdings.wrapper acc) = plans.plan (h.books.holdings.wrapper acc)
    rw [w]
  have hkowed : hk.owed = h.owed := by
    have ho : hb.owed = h.owed := by rw [heq]
    obtain ⟨e, -, -⟩ := TieDrawMonth.withdraw_books (o.quote a.date) a.date ws hb hb rfl
    show (hb.withdraw (o.quote a.date) a.date ws).1.owed = h.owed
    rw [e]; exact ho
  have hY1 : 1 ≤ month.year := by have := hin.year_two; omega
  have hne := TieFallDue.year_ne hY1
  have hnow : TieDues.calendar month ≠ 2 → TieMonth.knownIn assess month before h a = h.assessed := fun c2 =>
    TieMonth.knownIn_quiet assess month before h a
      (by rw [(TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1)]; simp only [decide_eq_false_iff_not]; exact c2)
  have hY : a.date.taxYear = month.taxYear := by rw [← Date.taxYear_toMonth, dated]
  have tk : ∀ j, Withheld.toward taken.2.2.2.1 j month.taxYear.before = 0 := fun j =>
    TieMonth.toward_none _ _ _ _ (fun x hx => by rw [TieDues.withdraw_dated _ _ ws hb x hx, hY]) hne
  have kept : ∀ k : Fin 2, Withheld.toward (hk.withheld ++ o.pays.flatMap Pay.withholdings) (R.country k)
      month.taxYear.before = Withheld.toward h.withheld (R.country k) month.taxYear.before := fun k => by
    rw [hkw, TieDues.toward_append, TieDues.toward_append, tk, TieMonth.toward_none _ _ _ _ (TieMonth.pays_withheld_year _ _ hin.pays_year) hne,
      Nat.add_zero]
  have rw' := hin.read_withheld
  rw [hk'] at rw'
  have c3 : Tie.Corr M person year R s3 hk [] ow := by rw [hs3]; exact c2.1
  have bf := hin.bill_fits
  rw [← hkowed] at bf
  have capB := TieFallDue.estimate_before assess month law before h a.elections R.country ow hY1 dc
    (fun k => (hin.paying k).2) (fun c1 cl tax level hcl => hin.indexed_jan c1 cl tax level (by rw [c3.2.2.2]; exact hcl))
    hin.fits_jan
  obtain ⟨t1, t2, t3, paid, h1, h2, h3, -, hext, hess, hflex, -, hW0, ⟨v0, hf0⟩, corr3⟩ :=
    income_phases I BI AI C s3 m lv sp person year R hk dues c3 o.pays []
      (fun s1 s2 h1 h2 hw => by
        obtain ⟨v, o', -, -, -, -, hf, hv, -⟩ := TieFallDue.fall_due_posted R.country hin.countries month law
          before h (TieMonth.knownIn assess month before h a) hnow (hk.withheld ++ o.pays.flatMap Pay.withholdings)
          (Household.estimates assess month law before h a.elections) (C.estimate s2 m)
          ow s2.g.annual (C.calendar s2 m) (hin.calendar s1 s2 h1 h2) hY1 dc hin.paying
          (by rw [hw, rw' 0, rw' 1]) kept
          (TieFallDue.estimate_this assess month law before h a.elections R.country _ (hin.estimate s1 s2 h1 h2))
          capB (by rw [← hdd]; exact hin.dues_fit)
        exact ⟨v, o', hf, by rw [hv, ← hdd]⟩)
      bf plans a.funding a.refundTo o.quote
      (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible)
      u0 c0 u1 c1 f0 f1 fx pa hinc
  obtain ⟨v, o', o1, w, d0, d1, hf, -, hwk, st0, st1⟩ := TieFallDue.fall_due_posted R.country hin.countries
    month law before h (TieMonth.knownIn assess month before h a) hnow (hk.withheld ++ o.pays.flatMap Pay.withholdings)
    (Household.estimates assess month law before h a.elections) (C.estimate t2 m)
    ow t2.g.annual (C.calendar t2 m) (hin.calendar t1 t2 h1 h2) hY1 dc hin.paying
    (by rw [hW0, rw' 0, rw' 1]) kept
    (TieFallDue.estimate_this assess month law before h a.elections R.country _ (hin.estimate t1 t2 h1 h2))
    capB (by rw [← hdd]; exact hin.dues_fit)
  rw [hf] at hf0
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hf0
  obtain ⟨-, ho⟩ := hf0
  rw [← ho] at corr3
  simp only [hfund] at hess hflex corr3
  have hgrow := hin.growth t1 t2 _ t3 h1 h2 h3
  rw [hk'] at hgrow
  obtain ⟨t4, h4, corr4, -⟩ := grow_phase I BI AI C t3 sp mk person year R
    (afterPayment hk o.pays [] (h.funding plans a.funding) a.refundTo o.quote dues (h.plan.essentials month)
      a.flexible (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts hgrow
  have hs := settle_runs I BI AI C s3 t1 t2 t3 t4 m lv sp mk (C.report t2 paid) h1 h2 h3 h4
  have hl4 := TieDeathMonth.settle_lots I BI AI C s3 m lv sp mk t1 t2 t3 t4 _ h1 h2 h3 h4
  obtain ⟨cb, creg, -⟩ := TieDeathMonth.quiet_cashOnly hk o.pays o.payouts (h.funding plans a.funding)
    hk.books.holdings.cash a.refundTo (hk.owed + (dues.map (·.amount)).sum)
    (h.plan.essentials month + a.flexible) FundingMethod.ordered
  have books : (Merrillfront.step plans identical assess month law before h a o).1.books =
      ((((hk.receive o.pays []).1.payTax (h.funding plans a.funding) hk.books.holdings.cash
        (Household.sourcesOf (hk.receive o.pays []).2.1) a.refundTo
        (hk.owed + (dues.map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
        hk.books.holdings.cash (Household.sourcesOf (hk.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.books := by
    rw [eq]; rfl
  have register : (Merrillfront.step plans identical assess month law before h a o).1.register =
      ((((hk.receive o.pays []).1.payTax (h.funding plans a.funding) hk.books.holdings.cash
        (Household.sourcesOf (hk.receive o.pays []).2.1) a.refundTo
        (hk.owed + (dues.map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
        hk.books.holdings.cash (Household.sourcesOf (hk.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.register := by
    rw [eq]; rfl
  have hkreg : hk.register = hb.register := withdraw_register hb (o.quote a.date) a.date ws
  rw [hkowed] at hess hflex
  obtain ⟨hwith0, hdem0⟩ := TieMonth.quiet_withheld hk o.pays o.payouts (h.funding plans a.funding) a.refundTo
    o.quote dues (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible) h.carried h.assessed
  have hwith : (Merrillfront.step plans identical assess month law before h a o).1.withheld =
      hk.withheld ++ o.pays.flatMap Pay.withholdings := by rw [eq]; exact hwith0
  have hdem : (Merrillfront.step plans identical assess month law before h a o).1.demanded =
      h.demanded ++ dues := by
    rw [eq, hdem0]
    have ht : hb.demanded = h.demanded := by rw [heq]
    obtain ⟨e, -, -⟩ := TieDrawMonth.withdraw_books (o.quote a.date) a.date ws hb hb rfl
    show (hb.withdraw (o.quote a.date) a.date ws).1.demanded ++ dues = _
    rw [e, ht]
  have hrw : (Merrillfront.step plans identical assess month law before h a o).2.withheld =
      taken.2.2.2.1 ++ o.pays.flatMap Pay.withholdings := by
    have k := (step_taxKept plans identical assess month law before h a o).2
    rw [hwith, hkw, List.append_assoc] at k
    exact (List.append_cancel_left k).symm
  have dc' := TieFallDue.step_posted plans identical assess month law before h a o R.country ow o1 o'
    (C.estimate t2 m) w d0 d1
    hin.year_two (TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1) dc st0 st1 hin.paying
    (fun k => by rw [hwith]; exact hwk k)
    (fun k => by
      rw [hrw, TieDues.toward_append, tk, TieMonth.toward_none _ _ _ _ (TieMonth.pays_withheld_year _ _ hin.pays_year) hne])
    (fun k => by rw [hdem]; exact hin.on_account_fit k) (hin.estimate t1 t2 h1 h2)
    (fun c1 cl tax level hcl => hin.indexed_jan c1 cl tax level (by rw [c3.2.2.2]; exact hcl)) hin.fits_jan
    (fun c2 cl tax level hcl => hin.indexed c2 cl tax level (by rw [c3.2.2.2]; exact hcl)) hin.left_fits
  refine ⟨t2, t4, paid, o', hs, ⟨?_, ?_⟩, dc', fun k => by rw [hwith]; exact rw' k, ?_,
    hess.trans rep_ess.symm, hflex.trans rep_flex.symm, ?_, hext⟩
  · rw [eq]
    exact corr_passengers person year R t4 _ _ _ _ corr4
  · show M.Rep t4.lots (Merrillfront.step plans identical assess month law before h a o).1.books
    rw [books, cb, hl4, hs3]
    exact (M.rep_cash _ hk.books _).mpr c2.2
  · rw [register, creg, hkreg]
    exact clearB
  · exact rep_fee

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- No cents count as no cents, in any country on any day. -/
theorem counted_zero (o : Outside J P (Fin N) Sec W Status Rates Item) (day : Date) (j : J) :
    o.counted day j 0 = 0 := by
  have := nearest_mul 0 _ (o.exchange day j).den_pos
  rw [Nat.zero_mul] at this
  simp only [Outside.counted, Quote.count, Nat.zero_mul]
  exact this

/-- **One month whose order trades, of the ledger against the specification's `step`.** From a state
that stands for a household whose register is clear, cash and taxable lots (`CorrAll`, with no fresh dues),
and tax (`TieDues.DuesCorr`), an order `oa` that trades (`ord`) and withdraws, which the book's `trade` carried out to the state `s3`,
and the lots keeping their contract (`hj`): on the order's day `date`, at the specification's prices and charges
`charges`, the sheltered accounts told as `ShelterGiven` says, there are sales, the order's sheltered
sales (`TieOrder.shelterOf`) then its taxable ones (`TieOrder.TaxableSales`), such that any action of
them on that day, told with the month as `TradeIn` says, has: the driver's settlement and close return
in turn, the close leaving the book; the state after stands for the household `step` gives (`CorrAll`),
and its tax owing for that household's tax in the next month; its register is still clear; the payment's essentials and flexible spending are what `step` reports, `step`
charges the order's fee and nothing extra is paid; and the basket leaves the register clear. -/
theorem trading_month [FinEnum J] [FinEnum P]
    {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : Execute.ListedJournal I U M)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize)
    (lv target : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (o : Outside J P (Fin N) Sec W Status Rates Item)
    (oa : OrderArgs) (ord : books.ledger.Order)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    {ow : books.ledger.Owing} (corr : CorrAll M person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow)
    (clear : TieBasket.Clear identical h.register)
    (horder : C.order s m lv target sp = some oa) (ho : oa.order = some ord)
    (htax : oa.taxable.val = M.taxable.val)
    (traded : (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3))
    (date : Date) (day : date.days = M.day (M.lend s.lots s.g.tallies)) (charges : Fin N → Sec → ℕ)
    (given : ShelterGiven M oa.quote h o.quote date charges) :
    ∃ sells : List (Sell (Fin N)),
      (∃ tx, TieOrder.TaxableSales M I h.books (M.lend s.lots s.g.tallies) oa.quote ord tx ∧
        sells = TieOrder.shelterOf M h.books s.g.cash.accounts oa.quote ord ++ tx) ∧
      ∀ a : Action J (Fin N) Sec Election,
      a.sells = sells → a.charges = charges → a.date = date →
      TradeIn I BI AI C s s3 m lv sp mk person year R plans identical assess month law before h a o oa ord
        planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa →
      ∃ (s2 s' : MState M S) (paid : books.ledger.Spent) (ow' : books.ledger.Owing),
        monthly.scheduled.settlement.settle (modelBook I BI AI C) s3 m lv sp mk =
          Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
        CorrAll M person year R s' (Merrillfront.step plans identical assess month law before h a o).1 [] ow' ∧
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
        (Merrillfront.step plans identical assess month law before h a o).2.fee = a.fee ∧
        paid.extra.val = 0 ∧
        TieBasket.Clear identical
          ((h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, [])).1.register ∧
        ((∀ p ∈ a.sells.zip (h.proceeds (o.quote a.date) a.charges a.sells [] a.sells), p.1.account = M.taxable →
            ∀ j x, x ≤ p.2 → o.counted a.date j x = M.rowsExchange (M.lend s.lots s.g.tallies) j x) →
          ∃ fresh : P → List (Books.Sold J (Fin N)), M.SoldRows (M.lend s.lots s.g.tallies) s3.lots fresh ∧
            (∀ m, ∀ x ∈ fresh m, x.date = a.date ∧ x.account = M.taxable) ∧
            (∀ m, (fresh m).length ≤ a.sells.length) ∧
            ∀ m, (((h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD
                (h, [])).1.register.sold m).filter (fun x => x.account = M.taxable) =
              (h.register.sold m).filter (fun x => x.account = M.taxable) ++ fresh m) ∧
        TieBasket.GrewBySales h.register
          ((h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, [])).1.register := by
  obtain ⟨ex, s1, sh, s2, hx, hdraws, hs3⟩ := trade_ran I BI AI C s s3 m lv target sp oa ord horder ho traded
  have hl3 : s3.lots = s1.lots := by rw [hs3]; exact (drawAll_keeps C _ _ _ _ hdraws).2
  have hN : s.g.cash.accounts.val.length = N := corr.1.1.accounts
  have ha : oa.taxable.val < s.g.cash.accounts.val.length := by rw [hN, htax]; exact M.taxable.isLt
  obtain ⟨sells, -, hnamed, rest⟩ := execute_corr hj s s1 oa.taxable oa.month oa.quote ord htax ha (le_of_eq hN)
    hx person year R h [] corr o.counted date day o.quote charges given
  refine ⟨sells, hnamed, fun a hs hch hdate hin => ?_⟩
  subst hdate
  obtain ⟨hb, ops, hreb, heq, clearB, cA, -, rowsB, grewB⟩ :=
    rest law identical month o.permissions plans a hs hch (hin.order_in ex s1 hx)
      (by simpa [orderedOf_isPlan] using ((FundingOrder.mem_skip _ _ _).mp hin.income.ordered).2) hin.allowed clear
      (gate_of_checks h law identical a (o.quote a.date) o.counted a.charges M.taxable hin.gate)
  have hbasket : (h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, []) =
      (hb, ops) := by rw [hreb]; rfl
  obtain ⟨t2, t4, paid, ow', hs, cs, dc', rw, cl, ess, flex, fee, ext⟩ := ordered_month I BI AI C
    { s1 with shell := sh } s2 s3 m lv sp mk person year R plans identical assess month law before h a o
    oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa hb ops hbasket heq clearB cA dc hdraws hs3
    (hin.order_in ex s1 hx).dated hin.toOrderedIn
  refine ⟨t2, t4, paid, ow', hs, cs, dc', rw, cl, ess, flex, ?_, ext, by rw [hbasket]; exact clearB,
    fun hex => ?_, ?_⟩
  · rw [fee, hreb]
    rfl
  · rw [hbasket, hl3]
    exact rowsB hex
  · rw [hbasket]
    exact grewB fun j => counted_zero o a.date j

/-- **The book's `trade` with an order that only withdraws, when it goes through**: the withdrawals are
made in turn (`drawAll`) from the state the month starts at, and the shell records the month. -/
theorem draw_ran (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending) (oa : OrderArgs) (horder : C.order s m lv target sp = some oa) (ho : oa.order = none)
    (traded : (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    ∃ s2, drawAll C s oa.draws = Result.ok (core.result.Result.Ok (), s2) ∧
      s3 = { s2 with shell := C.afterOrder s2 } := by
  simp only [modelBook, horder] at traded
  obtain ⟨⟨r, s2⟩, hop, traded⟩ := bind_returned traded
  cases r with
  | Err e => simp at traded
  | Ok u =>
    cases u
    have hs3 : s3 = { s2 with shell := C.afterOrder s2 } :=
      ((Prod.mk.inj (Result.ok_injective traded)).2).symm
    unfold orderPhase at hop
    rw [ho] at hop
    exact ⟨s2, hop, hs3⟩

/-- **What a month whose order only withdraws is told on the two sides, and that they correspond**: what
a month whose order is carried out is told after the basket (`OrderedIn`), and the action:
* `dated`: its day is in the month.
* `no_sells`, `no_buys`, `no_transfers`, `no_fee`: its basket is empty. -/
structure DrawingIn [FinEnum J] [FinEnum P] (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s3 : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (oa : OrderArgs)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs) : Prop
    extends OrderedIn I BI AI C s3 m lv sp mk person year R plans identical assess month law before h a o oa
      planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa where
  dated : a.date.toMonth = month
  no_sells : a.sells = []
  no_buys : a.buys = []
  no_transfers : a.transfers = []
  no_fee : a.fee = 0

/-- **One month whose order only withdraws, of the ledger against the specification's `step`.** From a
state that stands for a household whose register is clear, cash and taxable lots (`CorrAll`, with no
fresh dues) and tax (`TieDues.DuesCorr`), an order `oa` that trades nothing and withdraws, which the book's `trade` carried out to
the state `s3`, and an action told with the month as
`DrawingIn` says: the driver's settlement and close return in turn, the close leaving the book; the state
after stands for the household `step` gives (`CorrAll`), and its tax owing for that household's tax in
the next month; its register is clear; the payment's
essentials and flexible spending are what `step` reports, `step` charges no fee and nothing extra is
paid. -/
theorem drawing_month [FinEnum J] [FinEnum P]
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize)
    (lv target : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (oa : OrderArgs)
    (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    {ow : books.ledger.Owing} (corr : CorrAll M person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow)
    (clear : TieBasket.Clear identical h.register)
    (horder : C.order s m lv target sp = some oa) (ho : oa.order = none)
    (traded : (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3))
    (hin : DrawingIn I BI AI C s3 m lv sp mk person year R plans identical assess month law before h a o oa
      planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa) :
    ∃ (s2 s' : MState M S) (paid : books.ledger.Spent) (ow' : books.ledger.Owing),
      monthly.scheduled.settlement.settle (modelBook I BI AI C) s3 m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s' (C.report s2 paid)), s') ∧
      CorrAll M person year R s' (Merrillfront.step plans identical assess month law before h a o).1 [] ow' ∧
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
      (Merrillfront.step plans identical assess month law before h a o).2.fee = a.fee ∧
      paid.extra.val = 0 := by
  obtain ⟨s2, hdraws, hs3⟩ := draw_ran I BI AI C s s3 m lv target sp oa horder ho traded
  have hbasket := TieMonth.basket_nothing h law identical month o.quote o.permissions plans a o.counted
    hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
  obtain ⟨t2, t4, paid, ow', hs, cs, dc', rw, cl, ess, flex, fee, ext⟩ := ordered_month I BI AI C s s2 s3 m lv
    sp mk person year R plans identical assess month law before h a o oa planOf ownerOf countryOf
    u0 c0 u1 c1 f0 f1 fx pa h [] hbasket rfl clear corr dc hdraws hs3 hin.dated hin.toOrderedIn
  refine ⟨t2, t4, paid, ow', hs, cs, dc', rw, cl, ess, flex, ?_, ext⟩
  rw [fee, hin.no_fee]
  split <;> rfl

end Month

end Merrillfront.Simulator.Ledger.TieTradeMonth

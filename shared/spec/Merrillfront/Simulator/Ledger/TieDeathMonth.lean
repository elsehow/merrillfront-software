module

public import Merrillfront.Simulator.Ledger.TieMonth
public import Merrillfront.Simulator.Ledger.TieDeathAll

/-!
# A month with a death, against the specification's `step`

`TieMonth.quiet_month` ties a month with no review, death, draw or close. Here the month has a death:
the ledger's month (`settlement.review`, `settlement.settle`, `settlement.close`) runs its death phase in
the close, after the growth, and the specification's `step` runs the life event after the receipts, before
the settling. Otherwise the month is quiet as `quiet_month`'s is, and the income covers the tax and the
spending (no draw).

* Section 1: the specification's month with life events: the quiet month's household, then the events
  (`step_lived_raw`); the events leave the register's waiting losses and acquisitions (`covered_liveAll`).
* Section 2: the ledger's real lots through a settlement whose income covers it: unchanged
  (`settle_lots_covered`).
* Section 3: the ledger's close with a death and no year's close (`close_death`).
* Section 4: what the month is told on the two sides (`SettleIn`, the clauses shared with a quiet month,
  and `DeathIn`), and the month (`death_month`): the state after stands for the household `step` gives,
  cash and taxable lots (`CorrAll`).
* Section 5: a quiet month whose income covers it keeps the lots' clause of `CorrAll` too
  (`quiet_month_lots`, beside `quiet_month`). Not proved: the lots' clause at the opening (`TieOpen`
  establishes `Corr` only), and across a month with a draw.

The taxable lots are carried as the specification's household with only its cash changed
(`Household.CashOnly`, for the quiet part of `step`), read by lots the settlement leaves; the death's own
clauses are then said of the current household and lots, and `Household.die_alike` carries the
specification's death from the current household to the one the month's receipts leave.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieDeathMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.PayPosts
  Merrillfront.Simulator.Ledger.TieLedger Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.Figures Merrillfront.Simulator.Ledger.TieIncome
  Merrillfront.Simulator.Ledger.TieGrow Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.RustBooks

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S Z : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The specification's month with life events -/

/-- **Life events leave the losses and acquisitions waiting to be matched.** -/
theorem liveAll_register [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {year : TaxYear} (law : Laws J P W Status Rates year) (quote : Date → Sec → ℕ)
    (exchange : Date → J → ℕ → ℕ) :
    ∀ (es : List (LifeEvent P Status)) (g : Household J P (Fin N) Sec W Status Item Carry),
      (g.liveAll law quote exchange es).1.register.losses = g.register.losses ∧
      (g.liveAll law quote exchange es).1.register.acquisitions = g.register.acquisitions
  | [], _ => ⟨rfl, rfl⟩
  | e :: rest, g => by
    obtain ⟨-, -, -, -, -, -, -, hl, ha⟩ := g.live_spec law quote exchange e
    obtain ⟨hl', ha'⟩ := liveAll_register law quote exchange rest (g.live law quote exchange e).1
    exact ⟨hl'.trans hl, ha'.trans ha⟩

/-- A covered household stays covered through life events. -/
theorem covered_liveAll [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {year : TaxYear} (law : Laws J P W Status Rates year) (quote : Date → Sec → ℕ)
    (exchange : Date → J → ℕ → ℕ) (es : List (LifeEvent P Status))
    (g : Household J P (Fin N) Sec W Status Item Carry) (cov : Covered g) :
    Covered (g.liveAll law quote exchange es).1 :=
  ⟨fun j => by rw [(liveAll_register law quote exchange es g).2]; exact cov.no_acquisitions j,
    fun j => by rw [(liveAll_register law quote exchange es g).1]; exact cov.no_losses j⟩

/-- **The quiet part of the month changes only the household's cash**: the receipts, the tax payment, the
spending and the receipt of the payouts. -/
theorem quiet_cashOnly [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N)) (priced : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (dues : List (TaxDue J)) (due : ℕ) (method : FundingMethod) :
    Household.CashOnly h ((((h.receive pays []).1.payTaxesFrom order priced floor
      (Household.sourcesOf (h.receive pays []).2.1) dues).1.spendFrom order floor
        (Household.sourcesOf (h.receive pays []).2.1) due method).1.receive [] payouts).1 :=
  (Household.receive_cashOnly h pays []).trans
    ((Household.payTaxesFrom_cashOnly order priced floor _ (Household.sourcesOf_nodup _) dues _).trans
      ((Household.spendFrom_cashOnly _ order floor _ (Household.sourcesOf_nodup _) due method).trans
        (Household.receive_cashOnly _ [] payouts)))

/-- **The household after the specification's month with life events**, as `step` writes it: the
household after the quiet month's last receipt, then the month's life events, with the month's records.
The hypotheses are `step_quiet_raw`'s but the one on the events. -/
theorem step_lived_raw [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (cov : Covered h)
    (hassess : Laws.assessing month before = false)
    (hdues : Laws.dues month law before h.assessed h.assessed h.taxPaid
      (h.withheld ++ o.pays.flatMap Pay.withholdings) h.owed = [])
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered)
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { (((spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).1.receive []
          o.payouts).1.liveAll law o.quote o.counted o.events).1 with
        paid := h.paid ++ ((h.receive o.pays []).2.2.1 ++ (firstPaid h o.pays (h.funding plans a.funding) o.quote).2.2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) o.quote).1.drawn (o.quote (a.day month)) (a.day month)
            (spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) o.quote).1.cashGifts (a.day month) (h.plan.essentials month)
            (min a.charity a.flexible)
            (spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).2.1 ++
          ((spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).1.receive []
            o.payouts).2.2.1)
        carried := h.carried
        assessed := Assessed.record month (none : Option (Assessed J Carry)) h.assessed
        taxPaid := h.taxPaid ++ (firstPaid h o.pays (h.funding plans a.funding) o.quote).2.2.2
        owed := (firstPaid h o.pays (h.funding plans a.funding) o.quote).2.2.2.filterMap (TaxPaid.left (month + 1).first)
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
      (Assessed.record month (none : Option (Assessed J Carry)) h.assessed) h.taxPaid
      (h.withheld ++ (h.receive o.pays []).2.2.2) h.owed = [] := hdues
  have e7 : o.payouts.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = o.payouts :=
    List.filter_eq_self.mpr fun p mem => by simpa using hpayouts p mem
  have e9 := settle_nothing
    (((((h.receive o.pays []).1.payTaxesFrom (h.funding plans a.funding) o.quote h.books.holdings.cash
      (Household.sourcesOf (h.receive o.pays []).2.1) h.owed).1.spendFrom (h.funding plans a.funding)
      h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
      (h.plan.essentials month + a.flexible)).1.receive [] o.payouts).1.liveAll law o.quote o.counted
        o.events).1 law identical (month + 1).first
    (covered_liveAll law o.quote o.counted o.events _
      (covered_of_register cov (quiet_register h o.pays o.payouts _ _ _ _ _ _)))
  simp only [Merrillfront.step]
  simp only [hassess, Bool.false_eq_true, ↓reduceIte, e1, e2, hwithdraw,
    List.filter_nil, Household.contribute, Household.withdraw, e4, e5, e6, e7, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, Household.payTaxes, hmethod,
    List.take_append_drop, Option.map_none, Option.getD_none, e9, firstPaid, spentAfter]

/-- A death event runs the specification's death: the household after it has the books and the register
the death leaves. -/
theorem live_died [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {year : TaxYear}
    (g : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year)
    (quote : Date → Sec → ℕ) (exchange : Date → J → ℕ → ℕ) (e : LifeEvent P Status) (hk : e.kind = .died)
    {g' : Household J P (Fin N) Sec W Status Item Carry} {ops : List (Books.Op J P (Fin N) Sec)}
    (hd : g.die law (quote e.date) (exchange e.date) e.date e.person = some (g', ops)) :
    (g.liveAll law quote exchange [e]).1.books = g'.books ∧
      (g.liveAll law quote exchange [e]).1.register = g'.register := by
  simp [Household.liveAll, Household.live, hk, hd]

/-! ## 2. The ledger's real lots through a settlement the income covers -/

/-- A phase that keeps the lots returns the lots it was given. -/
theorem keep_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    {s s' : MState M S} {g' : Ghost J P Sec W N} {sh : S} (h : keep s g' sh = Result.ok s') :
    s'.lots = s.lots := by
  unfold keep at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

/-- The pay record leaves the lots, the cash and the owners. -/
theorem record_wages_keeps [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s1 : MState M S) (m : Usize) (lv : Level)
    (sp : Spending) (h : (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1) :
    s1.lots = s.lots ∧ s1.g.cash = s.g.cash ∧ s1.g.who = s.g.who := by
  simp only [modelBook] at h
  obtain ⟨w, -, h⟩ := bind_returned h
  rcases w with _ | ⟨cents, fx⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    unfold Ghost.recordPay at hrun
    obtain ⟨⟨r', pay'⟩, -, hh⟩ := bind_returned hrun
    cases (Prod.mk.inj (Result.ok_injective hh)).2
    cases r with
    | Ok u =>
      obtain ⟨hg, -⟩ := keep_spec h
      exact ⟨keep_lots h, by rw [hg], by rw [hg]⟩
    | Err f => simp at h

/-- The income record leaves the lots, the cash and the owners. -/
theorem record_income_keeps [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s1 : MState M S) (lv : Level)
    (sp : Spending) (h : (modelBook I BI AI C).record_income s lv sp = Result.ok s1) :
    s1.lots = s.lots ∧ s1.g.cash = s.g.cash ∧ s1.g.who = s.g.who := by
  simp only [modelBook] at h
  obtain ⟨w, -, h⟩ := bind_returned h
  rcases w with _ | ⟨facts, fx⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    unfold Ghost.recordIncome at hrun
    obtain ⟨⟨r', annual'⟩, -, hh⟩ := bind_returned hrun
    cases (Prod.mk.inj (Result.ok_injective hh)).2
    cases r with
    | Ok credits =>
      obtain ⟨hg, -⟩ := keep_spec h
      exact ⟨keep_lots h, by rw [hg], by rw [hg]⟩
    | Err f => simp at h

/-- The growth leaves the lots. -/
theorem grow_keeps_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s' : MState M S) (sp : Spending) (mk : Market)
    (h : (modelBook I BI AI C).grow s sp mk = Result.ok s') : s'.lots = s.lots := by
  simp only [modelBook] at h
  obtain ⟨⟨r, g'⟩, -, h⟩ := bind_returned h
  cases r with
  | Ok u => exact keep_lots h
  | Err f => simp at h

/-- **A payment the income covers leaves the real lots**: it sells nothing (`ledger_pay_surplus`). -/
theorem pay_keeps_lots_covered [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : LotsJournal I U M) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s2 s3 : MState M S) (m : Usize) (lv : Level) (sp : Spending) (r : core.result.Result Paid E)
    (a : PayArgs) (ha : C.payArgs s2 m lv sp = a) (pre : PayPre M s2 a)
    (hav : ∀ W : Array U64 2#usize, (∀ k < 2, W.val[k]!.val = lotsWorth (U s2.lots k) (quoteAt a.quote k)) →
      ∃ avail, spendableV s2.g.cash.accounts.val a.taxable.val W a.quote a.pretax.val a.withhold.val =
        some avail)
    (hsur : s2.g.cash.bill.val + ((a.asked.val[0]!.val + a.asked.val[1]!.val + a.asked.val[2]!.val : ℕ) : ℤ) ≤
      a.income.val)
    (hfit : (cashAt s2.g.cash.accounts.val a.taxable.val : ℤ) + a.income.val - s2.g.cash.bill.val ≤ top)
    (h : (modelBook I BI AI C).pay s2 m lv sp = Result.ok (r, s3)) : s3.lots = s2.lots := by
  obtain ⟨-, htl, hord, hpre, hpe, hq, -⟩ := pre
  obtain ⟨⟨r1, cash', who', annual', lots'⟩, hout, hpost⟩ := spec_ok_val (ledger_pay_surplus I U
    hj.toLotsContract s2.g.cash s2.g.who s2.g.annual s2.lots s2.inv a.taxable a.month a.income a.asked
    a.order a.pretax a.withhold a.quote a.level a.people a.fee htl hord hpre hpe hq hav hsur hfit)
  obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := hpost
  simp only at hl
  simp only [modelBook] at h
  obtain ⟨⟨r0, s'⟩, hrun, rest⟩ := bind_returned h
  have hs' : s'.lots = s2.lots := by
    rw [ha] at hrun
    unfold payPhase at hrun
    obtain ⟨out, hout', hrun⟩ := bind_returned hrun
    rw [hout] at hout'
    cases Result.ok_injective hout'
    obtain ⟨s'', hfin, hh⟩ := bind_returned hrun
    cases (Prod.mk.inj (Result.ok_injective hh)).2
    obtain ⟨-, -, -, -, hl', -⟩ := finish_spec hfin
    rw [hl', hl]
  cases r0 with
  | Ok p =>
    cases (Prod.mk.inj (Result.ok_injective rest)).2
    exact hs'
  | Err f =>
    cases f with
    | Refused f =>
      cases (Prod.mk.inj (Result.ok_injective rest)).2
      exact hs'
    | Unfit => simp at rest

/-- **A settlement whose income covers the tax and the spending leaves the real lots.** -/
theorem settle_lots_covered [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : LotsJournal I U M) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S)
    (m : Usize) (lv : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (h : Household J P (Fin N) Sec W Status Item Carry)
    (dues : List (TaxDue J)) (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (spendE spendF : ℕ) (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts)
    (fx : U64) (pa : PayArgs)
    (hin : IncomeIn I U BI AI C s m lv sp person year R h dues pays payouts specOrder spendE spendF
      u0 c0 u1 c1 f0 f1 fx pa)
    (covers : s.g.cash.bill.val + ((spendE + spendF : ℕ) : ℤ) ≤ pa.income.val)
    (s1 s2 s3 s4 : MState M S) (r : core.result.Result Paid E)
    (h1 : (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1)
    (h2 : (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2)
    (h3 : (modelBook I BI AI C).pay s2 m lv sp = Result.ok (r, s3))
    (h4 : (modelBook I BI AI C).grow s3 sp mk = Result.ok s4) : s4.lots = s.lots := by
  obtain ⟨l1, c1', -⟩ := record_wages_keeps I BI AI C s s1 m lv sp h1
  obtain ⟨l2, c2', -⟩ := record_income_keeps I BI AI C s1 s2 lv sp h2
  have pre2 : PayPre M s2 pa := by
    unfold PayPre
    rw [c2', c1']
    exact hin.pre
  obtain ⟨hE, hF, hX⟩ := hin.asked
  have l3 := pay_keeps_lots_covered hj BI AI C s2 s3 m lv sp r pa (hin.args s1 s2 h1 h2) pre2
    (by rw [l2, l1, c2', c1']; exact hin.spendable)
    (by rw [c2', c1', hE, hF, hX]; simpa using covers)
    (by rw [c2', c1']; exact hin.covered_fits covers) h3
  rw [grow_keeps_lots I BI AI C s3 s4 sp mk h4, l3, l2, l1]

/-! ## 3. The ledger's close with a death -/

/-- **With a death passed and no year's close due, the driver's close is the death phase**: the state
after the death, with the shell's record of it, and the receipt as it was. -/
theorem close_death [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s' : MState M S) (m : Usize) (lv : Level)
    (receipt : Receipt) (da : DeathArgs) (dies : C.death s m lv = Result.ok (some da))
    (hs' : deathPhase BI s da = Result.ok s')
    (open_ : C.closes { s' with shell := C.afterDeath s } m = false) :
    monthly.scheduled.settlement.close (modelBook I BI AI C) s m lv false receipt =
      Result.ok (receipt, { s' with shell := C.afterDeath s }) := by
  simp [monthly.scheduled.settlement.close, modelBook, dies, hs', open_]

/-! ## 4. The month -/

/-- **What the month's review and settlement are told on the two sides, and that they correspond**: the
clauses of `MonthIn` but the two on the close and the events (`quiet_close`, `no_events`), with the same
meaning. -/
structure SettleIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L) (U : L → ℕ → ℕ) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayArgs) : Prop where
  no_review : C.reviews s m = false
  not_assessing : Laws.assessing month before = false
  no_fresh_dues : Laws.dues month law before h.assessed h.assessed h.taxPaid
    (h.withheld ++ o.pays.flatMap Pay.withholdings) h.owed = []
  no_sells : a.sells = []
  no_buys : a.buys = []
  no_transfers : a.transfers = []
  no_fee : a.fee = 0
  no_contributions : a.contributions = []
  no_withdrawals : a.withdrawals = []
  ordered : a.spending = FundingMethod.ordered
  pays_early : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days
  payouts_late : ∀ p ∈ o.payouts, (a.day month).days < p.date.days
  income : IncomeIn I U BI AI C s m lv sp person year R h h.owed o.pays [] (h.funding plans a.funding)
    (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa
  growth : ∀ (s1 s2 : MState M S) (r : core.result.Result Paid E) (s3 : MState M S),
    (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1 →
    (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2 →
    (modelBook I BI AI C).pay s2 m lv sp = Result.ok (r, s3) →
    GrowIn C s3 sp mk person year R
      (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed (h.plan.essentials month)
        a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)) [] o.payouts

/-- **What a month with a death is told on the two sides, and that they correspond.** The ledger's lots
are the real sleeves (`inheritingSpec Rl pool`, the bequest `inheritingBI`); `da` is the death's
arguments the shell passes, `ev` the death in them, `e` the specification's life event and `dead` the
ledger's owner who dies. Besides the review and settlement (`SettleIn`):

The ledger's month:
* `covers`: the month's income covers the bill and the spending (no draw), so the payment sells no lot.
* `dies`, `opens`: at the state the settlement returns, the shell passes the death `da`, and after it the
  tax year does not close.
* `told`, `decedent`: the death is `ev`, of the owner `dead`.
* `pre`: the ledger's passing is in range for the current lots (`DeathPre`).

The specification's month and its correspondence to the ledger's:
* `event`, `died`, `who`: the month's one life event is the death of the person the ledger's owner
  `dead` stands for.
* `common`: in a taxable account held in common, the dead owner's successors are the other owner alone (a
  death with a survivor).
* `share`: on every reading of the current lots, the step the ledger is told for each holding is the
  fraction the US law counts.
* `deemed_iff`: the ledger is told to deem the pools sold exactly when Canada's law deems the dead owner's
  share sold.
* `price`: the specification's price of each pool on the day of the death is the ledger's quote.
* `us_cents`, `fx_pos`, `ca_cents`: on the day of the death the US counts cents as they are and Canada at
  the lots' rate, which is not zero. -/
structure DeathIn [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (U : Lots.Inheriting → ℕ → ℕ) (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (m : Usize) (lv closing : Level)
    (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayArgs)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2) : Prop
    extends SettleIn I U Lots.inheritingBI AI C s m lv sp mk person year R plans month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa where
  covers : s.g.cash.bill.val + ((h.plan.essentials month + a.flexible : ℕ) : ℤ) ≤ pa.income.val
  dies : ∀ (r : core.result.Result Receipt E) (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S),
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s m lv sp mk = Result.ok (r, s4) →
    C.death s4 m closing = Result.ok (some da)
  opens : ∀ (r : core.result.Result Receipt E) (s4 s5 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S),
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s m lv sp mk = Result.ok (r, s4) →
    deathPhase Lots.inheritingBI s4 da = Result.ok s5 → C.closes { s5 with shell := C.afterDeath s4 } m = false
  told : da.death = some ev
  decedent : ev.decedent.val = dead.val
  pre : DeathPre Lots.inheritingBI (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) s da
  event : o.events = [e]
  died : e.kind = .died
  who : e.person = Rl.person dead
  common : ∀ c, h.books.holdings.holding Rl.taxable = .inCommon c →
    (h.death (Rl.person dead)).successors.owners = [(Rl.person (1 - dead), 1)]
  share : ∀ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), s.lots.Stand bs →
    Rl.Agree slotOf (fun k => (s.lots.sleeves k).shards.length) bs h.books →
    StepShares Rl slotOf s.lots bs h law dead
  deemed_iff : ev.deemed = true ↔ ((law Rl.canada).shelters (h.books.holdings.wrapper Rl.taxable) = false ∧
    (law Rl.canada).passing (h.factsAt (Rl.person dead) (law Rl.canada).moment) (Rl.person dead)
      (h.successorsAt (h.death (Rl.person dead))) Rl.taxable = .deemSale)
  price : ∀ k p, o.quote e.date (Rl.secOf k p) = quoteAt da.quote k.val
  us_cents : o.counted e.date Rl.us = id
  fx_pos : 0 < s.lots.fx.val
  ca_cents : o.counted e.date Rl.canada =
    Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, s.lots.fx.val, by simp [rate], fx_pos⟩

/-- **A month with a death of the ledger against the specification's `step`.** From a state that stands
for a household the ledger covers, cash and taxable lots, whose bill is what the household carries unpaid
(`CorrAll` with the dues `h.owed`), and month inputs that correspond (`DeathIn`): the driver's review,
settlement and close return in turn, the review leaving the book and the close running the death; the
state after stands for the household `step` gives, cash and taxable lots, whose bill is again what it
carries unpaid; that household is covered; and the payment's essentials, flexible spending and fee are
what `step` reports of each.

Facts about the law (`nodeem`, `nostep`, `counts`): the US deems no sale at a death, Canada steps nothing
up and counts a block as its owners hold it; `TieDeathLaw.death_law_facts` proves them for the 2026
treatments and every year assumed from them. -/
theorem death_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {I : books.postings.Lots Lots.Inheriting} {U : Lots.Inheriting → ℕ → ℕ} (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (hj : LotsJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (m : Usize)
    (lv target closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayArgs)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2)
    (corr : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s h h.owed)
    (cov : Covered h)
    (hin : DeathIn I U Rl pool AI C s m lv closing sp mk person year R plans month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa da ev e dead)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law Rl.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person dead) surv = owners) :
    ∃ (s2 s4 s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (paid : books.ledger.Payment),
      monthly.scheduled.settlement.review (modelBook I Lots.inheritingBI AI C) s m lv target =
        Result.ok (core.result.Result.Ok (), s) ∧
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s4 (C.report s2 paid)), s4) ∧
      monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 m closing false
        (C.receipt s4 (C.report s2 paid)) = Result.ok (C.receipt s4 (C.report s2 paid), s') ∧
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s'
        (Merrillfront.step plans identical assess month law before h a o).1
        (Merrillfront.step plans identical assess month law before h a o).1.owed ∧
      Covered (Merrillfront.step plans identical assess month law before h a o).1 ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      paid.fee.val = (Merrillfront.step plans identical assess month law before h a o).2.fee ∧
      paid.extra.val = 0 := by
  -- the quiet part of the ledger's month, as in `quiet_month`
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, hfee, hext, hess, hflex, -, corr3⟩ :=
    income_phases hj Lots.inheritingBI AI C s m lv sp person year R h h.owed corr.1 o.pays []
      (h.funding plans a.funding) o.quote (h.plan.essentials month) a.flexible (month + 1).first (a.day month)
      (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hin.income
  obtain ⟨s4, h4, corr4, -⟩ := grow_phase I Lots.inheritingBI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed (h.plan.essentials month)
      a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hin.growth s1 s2 _ s3 h1 h2 h3)
  have hs := settle_runs I Lots.inheritingBI AI C s s1 s2 s3 s4 m lv sp mk (C.report s2 paid) h1 h2 h3 h4
  have hl4 : s4.lots = s.lots := settle_lots_covered hj Lots.inheritingBI AI C s m lv sp mk person year R h
    h.owed o.pays [] (h.funding plans a.funding) (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa
    hin.income hin.covers s1 s2 s3 s4 _ h1 h2 h3 h4
  -- the ledger's death, in the close
  have pre4 : DeathPre Lots.inheritingBI (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) s4 da := by
    unfold DeathPre
    rw [hl4]
    exact hin.pre
  obtain ⟨s5, hs5⟩ := deathPhase_returns Lots.inheritingBI (Lots.inheritingBequest (W := W) (Z := Z) Rl pool)
    s4 da pre4
  have hclose := close_death I Lots.inheritingBI AI C s4 s5 m closing (C.receipt s4 (C.report s2 paid)) da
    (hin.dies _ s4 hs) hs5 (hin.opens _ s4 s5 hs hs5)
  -- the specification's death of the current household, read by the lots after the ledger's
  obtain ⟨⟨h'', ops⟩, hd⟩ := Option.isSome_iff_exists.mp
    (h.die_isSome law (o.quote e.date) (o.counted e.date) e.date (Rl.person dead))
  have fx4 : 0 < s4.lots.fx.val := by rw [hl4]; exact hin.fx_pos
  have lots5 : LotsCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) s5 h'' :=
    death_keeps_lotsCorr_month Rl pool hin.told pre4 (by unfold LotsCorr; rw [hl4]; exact corr.2) hs5 dead
      hin.decedent hd hin.common (by rw [hl4]; exact hin.share) hin.deemed_iff hin.price hin.us_cents fx4
      (by rw [hin.ca_cents]; congr 3; rw [hl4]) nodeem nostep counts
  -- carried to the household the month's receipts leave, which differs from it only in its cash
  obtain ⟨cb, cr, cf, ch, cp⟩ := quiet_cashOnly h o.pays o.payouts (h.funding plans a.funding) o.quote
    h.books.holdings.cash h.owed (h.plan.essentials month + a.flexible) FundingMethod.ordered
  rcases Household.die_alike law (o.quote e.date) (o.counted e.date) e.date _ h _ ⟨cb, cr, cf, ch, cp⟩
      (Rl.person dead) with ⟨hn, -⟩ | ⟨x, x', ops', hx, hx', alx⟩
  · rw [hd] at hn
    cases hn
  rw [hd] at hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  -- the specification's month
  have eqX := step_lived_raw plans identical assess month law before h a o cov hin.not_assessing
    hin.no_fresh_dues hin.no_sells hin.no_buys hin.no_transfers hin.no_fee hin.no_contributions
    hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  rw [hin.event] at eqX
  have eqY := after_quiet h o.pays o.payouts (h.funding plans a.funding) o.quote (h.plan.essentials month)
    a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)
  obtain ⟨xb, xr⟩ := live_died
    ((spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).1.receive []
      o.payouts).1 law o.quote o.counted e hin.died (by rw [hin.who]; exact hx')
  have xbooks : (Merrillfront.step plans identical assess month law before h a o).1.books = x'.books := by
    rw [eqX]; exact xb
  have records : (Merrillfront.step plans identical assess month law before h a o).1.owed =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed
          (h.plan.essentials month) a.flexible (month + 1).first (a.day month) (min a.charity a.flexible))
          [] o.payouts).owed ∧
      (Merrillfront.step plans identical assess month law before h a o).1.paid =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed
          (h.plan.essentials month) a.flexible (month + 1).first (a.day month) (min a.charity a.flexible))
          [] o.payouts).paid ∧
      (Merrillfront.step plans identical assess month law before h a o).1.withheld =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed
          (h.plan.essentials month) a.flexible (month + 1).first (a.day month) (min a.charity a.flexible))
          [] o.payouts).withheld := by
    rw [eqX, eqY]
    exact ⟨rfl, rfl, rfl⟩
  have ybooks : (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed
      (h.plan.essentials month) a.flexible (month + 1).first (a.day month) (min a.charity a.flexible))
      [] o.payouts).books =
      ((((h.receive o.pays []).1.payTaxesFrom (h.funding plans a.funding) o.quote h.books.holdings.cash
        (Household.sourcesOf (h.receive o.pays []).2.1) h.owed).1.spendFrom (h.funding plans a.funding)
        h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.books := by
    rw [eqY]; rfl
  -- the report
  obtain ⟨ess, flex⟩ := step_quiet_spending plans identical assess month law before h a o hin.not_assessing
    hin.no_fresh_dues hin.no_sells hin.no_buys hin.no_transfers hin.no_fee hin.no_contributions
    hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  have fee := step_quiet_fee plans identical assess month law before h a o hin.no_fee
  refine ⟨s2, s4, { s5 with shell := C.afterDeath s4 }, paid,
    review_skipped I Lots.inheritingBI AI C s m lv target hin.no_review, hs, hclose, ⟨?_, ?_⟩, ?_,
    hess.trans ess.symm, hflex.trans flex.symm, hfee.trans fee.symm, hext⟩
  · -- the cash side
    have xowed : (Merrillfront.step plans identical assess month law before h a o).1.owed =
        (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed (h.plan.essentials month)
          a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)).owed := by
      rw [eqX]; rfl
    rw [xowed]
    obtain ⟨hg, hpay, hann, hpo⟩ := deathPhase_keeps hs5
    obtain ⟨-, hsh'', -⟩ := die_keeps h law (o.quote e.date) (o.counted e.date) e.date _ hd
    refine corr_of_same corr4 hg hpay hann hpo ?_ ?_ records.1 records.2.1 records.2.2
    · rw [xbooks, alx.1, ybooks]
      rfl
    · intro acct sec
      show hshares (Merrillfront.step plans identical assess month law before h a o).1.books.holdings acct sec =
        hshares (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed
          (h.plan.essentials month) a.flexible (month + 1).first (a.day month) (min a.charity a.flexible))
          [] o.payouts).books.holdings acct sec
      rw [xbooks, alx.1, ybooks, cb]
      exact hsh'' acct sec
  · -- the taxable lots
    show (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s5.lots
      (Merrillfront.step plans identical assess month law before h a o).1.books
    rw [xbooks, alx.1]
    exact ((Lots.inheritingSpec (W := W) (Z := Z) Rl pool).rep_cash s5.lots h''.books _).mpr lots5
  · -- covered
    have cov' := covered_liveAll law o.quote o.counted [e]
      ((spentAfter h o.pays (h.funding plans a.funding) o.quote (h.plan.essentials month + a.flexible)).1.receive []
        o.payouts).1 (covered_of_register cov cr)
    rw [eqX]
    exact ⟨cov'.no_acquisitions, cov'.no_losses⟩

/-! ## 5. The taxable lots through a quiet month -/

/-- **A quiet month whose income covers it keeps the taxable lots' correspondence.** Beside
`quiet_month`, for the clause of `CorrAll` it does not carry: from a state whose lots read the household's
books (`LotsCorr`), and the inputs of a quiet month (`MonthIn`) whose income covers the bill and the
spending, the state the settlement returns (which the review before it and the close after it leave, by
`quiet_month`) has lots that read the books of the household `step` gives. -/
theorem quiet_month_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : LotsJournal I U M)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayArgs)
    (corr : Tie.Corr M person year R s h h.owed) (lots : LotsCorr M s h) (cov : Covered h)
    (hin : MonthIn I U BI AI C s m lv closing sp mk person year R plans month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa)
    (covers : s.g.cash.bill.val + ((h.plan.essentials month + a.flexible : ℕ) : ℤ) ≤ pa.income.val)
    (r : core.result.Result Receipt E) (s' : MState M S)
    (hs : monthly.scheduled.settlement.settle (modelBook I BI AI C) s m lv sp mk = Result.ok (r, s')) :
    LotsCorr M s' (Merrillfront.step plans identical assess month law before h a o).1 := by
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, -, -, -, -, corr3⟩ :=
    income_phases hj BI AI C s m lv sp person year R h h.owed corr o.pays [] (h.funding plans a.funding)
      o.quote (h.plan.essentials month) a.flexible (month + 1).first (a.day month)
      (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hin.income
  obtain ⟨s4, h4, -, -⟩ := grow_phase I BI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) o.quote h.owed (h.plan.essentials month)
      a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hin.growth s1 s2 _ s3 h1 h2 h3)
  have hs4 := settle_runs I BI AI C s s1 s2 s3 s4 m lv sp mk (C.report s2 paid) h1 h2 h3 h4
  rw [hs4] at hs
  cases (Prod.mk.inj (Result.ok_injective hs)).2
  have hl4 := settle_lots_covered hj BI AI C s m lv sp mk person year R h h.owed o.pays []
    (h.funding plans a.funding) (h.plan.essentials month) a.flexible u0 c0 u1 c1 f0 f1 fx pa hin.income
    covers s1 s2 s3 s' _ h1 h2 h3 h4
  obtain ⟨cb, -⟩ := quiet_cashOnly h o.pays o.payouts (h.funding plans a.funding) o.quote
    h.books.holdings.cash h.owed (h.plan.essentials month + a.flexible) FundingMethod.ordered
  have eq := step_quiet_household plans identical assess month law before h a o cov
    hin.not_assessing hin.no_fresh_dues hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.no_events hin.pays_early hin.payouts_late
  have eqY := after_quiet h o.pays o.payouts (h.funding plans a.funding) o.quote (h.plan.essentials month)
    a.flexible (month + 1).first (a.day month) (min a.charity a.flexible)
  have books : (Merrillfront.step plans identical assess month law before h a o).1.books =
      ((((h.receive o.pays []).1.payTaxesFrom (h.funding plans a.funding) o.quote h.books.holdings.cash
        (Household.sourcesOf (h.receive o.pays []).2.1) h.owed).1.spendFrom (h.funding plans a.funding)
        h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.books := by
    rw [eq, eqY]; rfl
  show M.Rep s'.lots (Merrillfront.step plans identical assess month law before h a o).1.books
  rw [books, cb, hl4]
  exact (M.rep_cash s.lots h.books _).mpr lots

end Merrillfront.Simulator.Ledger.TieDeathMonth

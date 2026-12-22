module

public import Merrillfront.Simulator.Ledger.TieMonth
public import Merrillfront.Simulator.Ledger.TieDeathAll

/-!
# A month with a death, against the specification's `step`

`TieMonth.quiet_month` ties a month with an empty order and no death. Here the month has a
death: the ledger's month (the book's `trade`, `settlement.settle`, `settlement.close`) runs its death
phase in the close, after the growth, and the specification's `step` runs the life event after the
receipts, before the settling. Otherwise the month is quiet as `quiet_month`'s is: the payment from cash
may draw on the accounts, whether or not the income covers it.

* Section 1: the specification's month with life events: the quiet month's household, then the events
  (`step_lived_raw`); the events leave the register's waiting losses and acquisitions (`clear_liveAll`).
* Section 2: the ledger's real lots through a settlement: unchanged (`settle_lots`).
* Section 3: the ledger's close with a death and no year's close (`close_death`).
* Section 4: what the month is told on the two sides (`DeathIn`, extending `TieMonth.SettleIn`, the
  clauses shared with a quiet month), and the month (`death_month`): the state after stands for the
  household `step` gives, cash and taxable lots (`CorrAll`).
* Section 5: a quiet month keeps the lots' clause of `CorrAll` too (`quiet_month_lots`, beside
  `quiet_month`). The lots' clause at the opening is `TieOpen.opening_corrAll`; not proved: across a
  month whose order trades.

The taxable lots are carried as the specification's household with only its cash changed
(`Household.CashOnly`, for the quiet part of `step`), read by lots the settlement leaves; the death's own
clauses are then said of the current household and lots, and `Household.die_alike` carries the
specification's death from the current household to the one the month's receipts leave.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieDeathMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.Figures
  Merrillfront.Simulator.Ledger.TieIncome Merrillfront.Simulator.Ledger.TieGrow
  Merrillfront.Simulator.Ledger.TieState Merrillfront.Simulator.Ledger.TieMonth
  Merrillfront.RustBooks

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

/-- A household's register stays clear through life events. -/
theorem clear_liveAll [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {year : TaxYear} (law : Laws J P W Status Rates year) (quote : Date → Sec → ℕ)
    (exchange : Date → J → ℕ → ℕ) (es : List (LifeEvent P Status)) {identical : J → Sec → Sec → Bool}
    (g : Household J P (Fin N) Sec W Status Item Carry) (clear : TieBasket.Clear identical g.register) :
    TieBasket.Clear identical (g.liveAll law quote exchange es).1.register := fun j l mem a amem => by
  rw [(liveAll_register law quote exchange es g).1] at mem
  rw [(liveAll_register law quote exchange es g).2] at amem
  exact clear j l mem a amem

/-- **The quiet part of the month changes only the household's cash**: the receipts, the tax payment, the
spending and the receipt of the payouts. -/
theorem quiet_cashOnly [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N))
    (floor : Fin N → ℕ) (refundTo : Fin N) (net : ℤ) (due : ℕ) (method : FundingMethod) :
    Household.CashOnly h ((((h.receive pays []).1.payTax order floor
      (Household.sourcesOf (h.receive pays []).2.1) refundTo net).1.spendFrom order floor
        (Household.sourcesOf (h.receive pays []).2.1) due method).1.receive [] payouts).1 :=
  (Household.receive_cashOnly h pays []).trans
    ((Household.payTax_cashOnly order floor _ (Household.sourcesOf_nodup _) refundTo net _).trans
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
    (o : Outside J P (Fin N) Sec W Status Rates Item) (clear : TieBasket.Clear identical h.register)
    (hassess : Laws.assessing month before = false)
    (hdues : Laws.dues month law before h.assessed h.assessed h.demanded
      (h.withheld ++ o.pays.flatMap Pay.withholdings) = [])
    (hsells : a.sells = []) (hbuys : a.buys = []) (htransfers : a.transfers = []) (hfee : a.fee = 0)
    (hcontrib : a.contributions = []) (hwithdraw : a.withdrawals = [])
    (hmethod : a.spending = FundingMethod.ordered)
    (hpays : ∀ p ∈ o.pays, p.date.days ≤ (a.day month).days)
    (hpayouts : ∀ p ∈ o.payouts, (a.day month).days < p.date.days) :
    (Merrillfront.step plans identical assess month law before h a o).1 =
      { (((spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).1.receive []
          o.payouts).1.liveAll law o.quote o.counted o.events).1 with
        paid := h.paid ++ ((h.receive o.pays []).2.2.1 ++
          (h.receive o.pays []).1.drawn (o.quote (a.day month)) (a.day month)
            (firstPaid h o.pays (h.funding plans a.funding) a.refundTo []).2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) a.refundTo []).1.drawn (o.quote (a.day month)) (a.day month)
            (spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).2.1 ++
          (firstPaid h o.pays (h.funding plans a.funding) a.refundTo []).1.cashGifts (a.day month) (h.plan.essentials month)
            (min a.charity a.flexible)
            (spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).2.1 ++
          ((spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).1.receive []
            o.payouts).2.2.1)
        carried := h.carried
        assessed := Assessed.record month (none : Option (Assessed J Carry)) h.assessed
        demanded := h.demanded ++ []
        owed := (firstPaid h o.pays (h.funding plans a.funding) a.refundTo []).2.2.1.unpaid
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
      (h.withheld ++ (h.receive o.pays []).2.2.2) = [] := hdues
  have e7 : o.payouts.filter (fun p => !decide (p.date.days ≤ (a.day month).days)) = o.payouts :=
    List.filter_eq_self.mpr fun p mem => by simpa using hpayouts p mem
  have e9 := settle_nothing
    (((((h.receive o.pays []).1.payTax (h.funding plans a.funding) h.books.holdings.cash
      (Household.sourcesOf (h.receive o.pays []).2.1) a.refundTo
      (h.owed + (([] : List (TaxDue J)).map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
      h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
      (h.plan.essentials month + a.flexible)).1.receive [] o.payouts).1.liveAll law o.quote o.counted
        o.events).1 law identical (month + 1).first
    (clear_liveAll law o.quote o.counted o.events _
      (clear_of_register clear (quiet_register h o.pays o.payouts _ _ _ _ _ _)))
  simp only [Merrillfront.step]
  simp only [hassess, Bool.false_eq_true, ↓reduceIte, e1, e2, hwithdraw,
    List.filter_nil, Household.contribute, Household.withdraw, e4, e5, e6, e7, List.flatMap_nil,
    List.append_nil, List.nil_append, e8, hmethod,
    Option.map_none, Option.getD_none, e9, firstPaid, spentAfter]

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

/-! ## 2. The ledger's real lots through a settlement -/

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

/-- **The payment leaves the real lots**: neither the month's dues nor the payment from cash touch
them. -/
theorem pay_keeps_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s2 s3 : MState M S) (m : Usize) (sp : Spending) (r : core.result.Result Paid E)
    (h : (modelBook I BI AI C).pay s2 m sp = Result.ok (r, s3)) : s3.lots = s2.lots := by
  simp only [modelBook] at h
  obtain ⟨⟨rd, g1⟩, -, h⟩ := bind_returned h
  obtain ⟨s1, hk, h⟩ := bind_returned h
  have l1 := keep_lots hk
  cases rd with
  | Err f =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact l1
  | Ok _ =>
    obtain ⟨⟨r0, s'⟩, hrun, rest⟩ := bind_returned h
    have hs' : s'.lots = s1.lots := by
      unfold payCashPhase at hrun
      obtain ⟨⟨r1, cash', who'⟩, -, hrun⟩ := bind_returned hrun
      obtain ⟨s'', hfin, hh⟩ := bind_returned hrun
      cases (Prod.mk.inj (Result.ok_injective hh)).2
      exact (finish_spec hfin).2.choose_spec.2.2.1
    cases r0 with
    | Ok p =>
      cases (Prod.mk.inj (Result.ok_injective rest)).2
      exact hs'.trans l1
    | Err f =>
      cases (Prod.mk.inj (Result.ok_injective rest)).2
      exact hs'.trans l1

/-- **A settlement leaves the real lots.** -/
theorem settle_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S)
    (m : Usize) (lv : Level) (sp : Spending) (mk : Market)
    (s1 s2 s3 s4 : MState M S) (r : core.result.Result Paid E)
    (h1 : (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1)
    (h2 : (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2)
    (h3 : (modelBook I BI AI C).pay s2 m sp = Result.ok (r, s3))
    (h4 : (modelBook I BI AI C).grow s3 sp mk = Result.ok s4) : s4.lots = s.lots := by
  obtain ⟨l1, -, -⟩ := record_wages_keeps I BI AI C s s1 m lv sp h1
  obtain ⟨l2, -, -⟩ := record_income_keeps I BI AI C s1 s2 lv sp h2
  rw [grow_keeps_lots I BI AI C s3 s4 sp mk h4, pay_keeps_lots I BI AI C s2 s3 m sp r h3, l2, l1]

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

/-- **What a month with a death is told on the two sides, and that they correspond.** The ledger's lots
are the real sleeves (`inheritingSpec Rl pool`, the bequest `inheritingBI`); `da` is the death's
arguments the shell passes, `ev` the death in them, `e` the specification's life event and `dead` the
ledger's owner who dies. Besides the settlement (`SettleIn`):

The month's tax:
* `away`: the month is one in which no country's tax has a day (May, July, August, October, November).
* `no_fresh_dues`: the law demands nothing fresh in the month, instalment or balance, whatever was
  demanded and withheld before; what is paid is what the household carries unpaid.

The ledger's month:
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
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (m : Usize) (lv closing : Level)
    (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2) : Prop
    extends SettleIn I Lots.inheritingBI AI C s m lv sp mk person year R plans assess month law before h a o
      u0 c0 u1 c1 f0 f1 fx pa where
  away : month.index % 12 + 1 = 5 ∨ month.index % 12 + 1 = 7 ∨ month.index % 12 + 1 = 8 ∨
    month.index % 12 + 1 = 10 ∨ month.index % 12 + 1 = 11
  no_fresh_dues : ∀ demanded withheld, Laws.dues month law before h.assessed h.assessed demanded withheld = []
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
for a household whose register is clear, cash and taxable lots, whose bill is what the household carries unpaid
(`CorrAll` with no fresh dues) and whose tax owing stands for the household's tax (`TieDues.DuesCorr`), an
empty order (`idle`) and month inputs that correspond at the state the book's `trade` leaves (`DeathIn`):
the book's `trade`, the driver's settlement and close return in turn, the `trade` changing only the
shell's record and the close running the death; the state after stands for the household `step` gives,
cash and taxable lots, whose bill is again what it carries unpaid, and its tax owing for that household's
tax in the next month; that household's register is still clear; the payment's essentials and flexible spending are what `step` reports of
each, `step` charges no fee and nothing extra is paid. Whether or not the income covers the payment.

Facts about the law (`nodeem`, `nostep`, `counts`): the US deems no sale at a death, Canada steps nothing
up and counts a block as its owners hold it; `TieDeathLaw.death_law_facts` proves them for the 2026
treatments and every year assumed from them. -/
theorem death_month [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (AI : books.ledger.Assessor A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (m : Usize)
    (lv target closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2)
    {ow : books.ledger.Owing} (corr : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow)
    (clear : TieBasket.Clear identical h.register) (idle : C.order s m lv target sp = none)
    (hin : DeathIn I Rl pool AI C { s with shell := C.afterOrder s } m lv closing sp mk person year R plans
      assess month law before h a o u0 c0 u1 c1 f0 f1 fx pa da ev e dead)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law Rl.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person dead) surv = owners) :
    ∃ (s2 s4 s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (paid : books.ledger.Spent),
      (modelBook I Lots.inheritingBI AI C).trade s m lv target sp =
        Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s }) ∧
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C)
        { s with shell := C.afterOrder s } m lv sp mk =
        Result.ok (core.result.Result.Ok (C.receipt s4 (C.report s2 paid)), s4) ∧
      monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 m closing false
        (C.receipt s4 (C.report s2 paid)) = Result.ok (C.receipt s4 (C.report s2 paid), s') ∧
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s'
        (Merrillfront.step plans identical assess month law before h a o).1 [] ow ∧
      TieDues.DuesCorr R.country (month + 1) (Merrillfront.step plans identical assess month law before h a o).1 ow ∧
      TieBasket.Clear identical (Merrillfront.step plans identical assess month law before h a o).1.register ∧
      paid.essential.val = (Merrillfront.step plans identical assess month law before h a o).2.essentials.paid ∧
      paid.flexible.val = (Merrillfront.step plans identical assess month law before h a o).2.flexible.paid ∧
      (Merrillfront.step plans identical assess month law before h a o).2.fee = 0 ∧
      paid.extra.val = 0 := by
  have hY1 : 1 ≤ month.year := by have := hin.year_two; omega
  have hna : Laws.assessing month before = false := by
    rw [(TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1)]
    have := hin.away; unfold TieDues.calendar; simp only [decide_eq_false_iff_not]; omega
  have hk := knownIn_quiet assess month before h a hna
  have e0 : freshDues assess month law before h a o = [] := by
    unfold freshDues; rw [hk]; exact hin.no_fresh_dues _ _
  have settled := dc.still hin.away
  have hinc := hin.income
  rw [e0] at hinc
  have hgrow := hin.growth
  simp only [e0] at hgrow
  -- the quiet part of the ledger's month, as in `quiet_month`
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, hext, hess, hflex, -, hW0, ⟨v0, hf0⟩, corr3⟩ :=
    income_phases I Lots.inheritingBI AI C { s with shell := C.afterOrder s } m lv sp person year R h []
      corr.1 o.pays [] (fun s1 s2 h1 h2 hw => ⟨0#i64, ow, Dues.fall_due_still_eq ow _ _
        ⟨by rw [hin.calendar s1 s2 h1 h2]; exact hin.away, settled⟩ (by rw [hw]; rfl), by simp⟩)
      (quiet_fits corr.1) plans
      a.funding a.refundTo o.quote (h.plan.essentials month) a.flexible
      (a.day month) (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hinc
  rw [quiet_owing ⟨by rw [hin.calendar s1 s2 h1 h2]; exact hin.away, settled⟩ (by rw [hW0]; rfl) hf0] at corr3
  obtain ⟨s4, h4, corr4, -⟩ := grow_phase I Lots.inheritingBI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote [] (h.plan.essentials month)
      a.flexible (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hgrow s1 s2 _ s3 h1 h2 h3)
  have hs := settle_runs I Lots.inheritingBI AI C { s with shell := C.afterOrder s } s1 s2 s3 s4 m lv sp mk
    (C.report s2 paid) h1 h2 h3 h4
  have hl4 : s4.lots = s.lots := settle_lots I Lots.inheritingBI AI C { s with shell := C.afterOrder s } m lv
    sp mk s1 s2 s3 s4 _ h1 h2 h3 h4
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
  obtain ⟨cb, cr, cf, ch, cp⟩ := quiet_cashOnly h o.pays o.payouts (h.funding plans a.funding)
    h.books.holdings.cash a.refundTo (h.owed + (([] : List (TaxDue J)).map (·.amount)).sum) (h.plan.essentials month + a.flexible) FundingMethod.ordered
  rcases Household.die_alike law (o.quote e.date) (o.counted e.date) e.date _ h _ ⟨cb, cr, cf, ch, cp⟩
      (Rl.person dead) with ⟨hn, -⟩ | ⟨x, x', ops', hx, hx', alx⟩
  · rw [hd] at hn
    cases hn
  rw [hd] at hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  -- the specification's month
  have eqX := step_lived_raw plans identical assess month law before h a o clear hna
    (hin.no_fresh_dues _ _) hin.no_sells hin.no_buys hin.no_transfers hin.no_fee hin.no_contributions
    hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  rw [hin.event] at eqX
  have eqY := after_quiet h o.pays o.payouts (h.funding plans a.funding) a.refundTo [] o.quote (h.plan.essentials month)
    a.flexible (a.day month) (min a.charity a.flexible)
  obtain ⟨xb, xr⟩ := live_died
    ((spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).1.receive []
      o.payouts).1 law o.quote o.counted e hin.died (by rw [hin.who]; exact hx')
  have xbooks : (Merrillfront.step plans identical assess month law before h a o).1.books = x'.books := by
    rw [eqX]; exact xb
  have records : (Merrillfront.step plans identical assess month law before h a o).1.owed =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote []
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts).owed ∧
      (Merrillfront.step plans identical assess month law before h a o).1.paid =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote []
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts).paid ∧
      (Merrillfront.step plans identical assess month law before h a o).1.withheld =
        (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote []
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts).withheld := by
    rw [eqX, eqY]
    exact ⟨rfl, rfl, rfl⟩
  have ybooks : (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote []
      (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
      [] o.payouts).books =
      ((((h.receive o.pays []).1.payTax (h.funding plans a.funding) h.books.holdings.cash
        (Household.sourcesOf (h.receive o.pays []).2.1) a.refundTo
        (h.owed + (([] : List (TaxDue J)).map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
        h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.books := by
    rw [eqY]; rfl
  -- the report
  obtain ⟨ess, flex⟩ := step_quiet_spending plans identical assess month law before h a o
    [] (by rw [hk]; exact hin.no_fresh_dues _ _) hin.no_sells hin.no_buys hin.no_transfers hin.no_fee hin.no_contributions
    hin.no_withdrawals hin.ordered hin.pays_early hin.payouts_late
  have fee := step_quiet_fee plans identical assess month law before h a o hin.no_fee
  -- the tax owing, for the next month
  have dc' : TieDues.DuesCorr R.country (month + 1) (Merrillfront.step plans identical assess month law before h a o).1
      ow := by
    refine TieDues.step_next plans identical assess month law before h a o dc hin.away hna
      hin.no_fresh_dues fun k => ?_
    have hw : (Merrillfront.step plans identical assess month law before h a o).1.withheld =
        h.withheld ++ o.pays.flatMap Pay.withholdings := by
      rw [records.2.2]
      exact (quiet_withheld h o.pays o.payouts (h.funding plans a.funding) a.refundTo o.quote []
        (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible) h.carried h.assessed).1
    have k := (step_taxKept plans identical assess month law before h a o).2
    rw [hw] at k
    rw [← List.append_cancel_left k]
    exact toward_none _ _ _ _ (pays_withheld_year _ _ hin.pays_year) (TieFallDue.year_ne hY1)
  refine ⟨s2, s4, { s5 with shell := C.afterDeath s4 }, paid,
    trade_skipped I Lots.inheritingBI AI C s m lv target sp idle, hs, hclose, ⟨?_, ?_⟩, dc', ?_,
    hess.trans ess.symm, hflex.trans flex.symm, fee, hext⟩
  · -- the cash side
    obtain ⟨hg, hpay, hann, hpo, how⟩ := deathPhase_keeps hs5
    obtain ⟨-, hsh'', -⟩ := die_keeps h law (o.quote e.date) (o.counted e.date) e.date _ hd
    refine corr_of_same corr4 hg hpay hann hpo how ?_ ?_ records.1 records.2.1 records.2.2
    · rw [xbooks, alx.1, ybooks]
      rfl
    · intro acct sec
      show hshares (Merrillfront.step plans identical assess month law before h a o).1.books.holdings acct sec =
        hshares (afterGrowth (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote []
          (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible))
          [] o.payouts).books.holdings acct sec
      rw [xbooks, alx.1, ybooks, cb]
      exact hsh'' acct sec
  · -- the taxable lots
    show (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s5.lots
      (Merrillfront.step plans identical assess month law before h a o).1.books
    rw [xbooks, alx.1]
    exact ((Lots.inheritingSpec (W := W) (Z := Z) Rl pool).rep_cash s5.lots h''.books _).mpr lots5
  · -- the register
    have clear₂ := clear_liveAll law o.quote o.counted [e]
      ((spentAfter h o.pays (h.funding plans a.funding) a.refundTo [] (h.plan.essentials month + a.flexible)).1.receive []
        o.payouts).1 (clear_of_register clear cr)
    rw [eqX]
    exact clear₂

/-! ## 5. The taxable lots through a quiet month -/

/-- **A quiet month keeps the taxable lots' correspondence.** Beside `quiet_month`, for the clause of
`CorrAll` it does not carry: from a state whose lots read the household's books (`LotsCorr`), an empty
order and the inputs of a quiet month (`MonthIn`) at the state the book's `trade` leaves, the state the
settlement returns (which the close after it leaves, by `quiet_month`) has lots that read the books of
the household `step` gives. -/
theorem quiet_month_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv closing : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow) (lots : LotsCorr M s h)
    (clear : TieBasket.Clear identical h.register)
    (hin : MonthIn I BI AI C { s with shell := C.afterOrder s } m lv closing sp mk person year R plans
      assess month law before h a o u0 c0 u1 c1 f0 f1 fx pa)
    (r : core.result.Result Receipt E) (s' : MState M S)
    (hs : monthly.scheduled.settlement.settle (modelBook I BI AI C) { s with shell := C.afterOrder s } m lv
      sp mk = Result.ok (r, s')) :
    LotsCorr M s' (Merrillfront.step plans identical assess month law before h a o).1 := by
  have hY1 : 1 ≤ month.year := by have := hin.year_two; omega
  have hne := TieFallDue.year_ne hY1
  have hnow : TieDues.calendar month ≠ 2 → knownIn assess month before h a = h.assessed := fun c2 =>
    knownIn_quiet assess month before h a (by rw [(TieFallDue.assessing_february R.country hin.countries month before hin.replacing hY1)]; simp only [decide_eq_false_iff_not]; exact c2)
  have kept : ∀ k : Fin 2, Withheld.toward (h.withheld ++ o.pays.flatMap Pay.withholdings) (R.country k)
      month.taxYear.before = Withheld.toward h.withheld (R.country k) month.taxYear.before := fun k => by
    rw [TieDues.toward_append, toward_none _ _ _ _ (pays_withheld_year _ _ hin.pays_year) hne, Nat.add_zero]
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, -, -, -, -, -, -, corr3⟩ :=
    income_phases I BI AI C { s with shell := C.afterOrder s } m lv sp person year R h (freshDues assess month law before h a o)
      corr o.pays []
      (fun s1 s2 h1 h2 hw => by
        obtain ⟨v, o', -, -, -, -, hf, hv, -⟩ := TieFallDue.fall_due_posted R.country hin.countries month law
          before h (knownIn assess month before h a) hnow (h.withheld ++ o.pays.flatMap Pay.withholdings) ow
          s2.g.annual (C.calendar s2 m) (hin.calendar s1 s2 h1 h2) hY1 dc hin.paying
          (by rw [hw, hin.read_withheld 0, hin.read_withheld 1]) kept hin.dues_fit
        exact ⟨v, o', hf, hv⟩)
      hin.bill_fits plans a.funding a.refundTo o.quote (h.plan.essentials month) a.flexible (a.day month)
      (min a.charity a.flexible) u0 c0 u1 c1 f0 f1 fx pa hin.income
  obtain ⟨s4, h4, -, -⟩ := grow_phase I BI AI C s3 sp mk person year R
    (afterPayment h o.pays [] (h.funding plans a.funding) a.refundTo o.quote (freshDues assess month law before h a o)
      (h.plan.essentials month) a.flexible (a.day month) (min a.charity a.flexible)) corr3 [] o.payouts
    (hin.growth s1 s2 _ s3 h1 h2 h3)
  have hs4 := settle_runs I BI AI C { s with shell := C.afterOrder s } s1 s2 s3 s4 m lv sp mk
    (C.report s2 paid) h1 h2 h3 h4
  rw [hs4] at hs
  cases (Prod.mk.inj (Result.ok_injective hs)).2
  have hl4 := settle_lots I BI AI C { s with shell := C.afterOrder s } m lv sp mk s1 s2 s3 s' _ h1 h2 h3 h4
  obtain ⟨cb, -⟩ := quiet_cashOnly h o.pays o.payouts (h.funding plans a.funding)
    h.books.holdings.cash a.refundTo (h.owed + ((freshDues assess month law before h a o).map (·.amount)).sum)
    (h.plan.essentials month + a.flexible) FundingMethod.ordered
  have eq := step_quiet_household plans identical assess month law before h a o clear
    (freshDues assess month law before h a o) rfl hin.no_sells hin.no_buys hin.no_transfers hin.no_fee
    hin.no_contributions hin.no_withdrawals hin.ordered hin.no_events hin.pays_early hin.payouts_late
  have eqY := after_quiet h o.pays o.payouts (h.funding plans a.funding) a.refundTo (freshDues assess month law before h a o) o.quote (h.plan.essentials month)
    a.flexible (a.day month) (min a.charity a.flexible)
  have books : (Merrillfront.step plans identical assess month law before h a o).1.books =
      ((((h.receive o.pays []).1.payTax (h.funding plans a.funding) h.books.holdings.cash
        (Household.sourcesOf (h.receive o.pays []).2.1) a.refundTo
        (h.owed + ((freshDues assess month law before h a o).map (·.amount)).sum)).1.spendFrom (h.funding plans a.funding)
        h.books.holdings.cash (Household.sourcesOf (h.receive o.pays []).2.1)
        (h.plan.essentials month + a.flexible) FundingMethod.ordered).1.receive [] o.payouts).1.books := by
    rw [eq, eqY]; rfl
  show M.Rep s'.lots (Merrillfront.step plans identical assess month law before h a o).1.books
  rw [books, cb, hl4]
  exact (M.rep_cash s.lots h.books _).mpr lots

end Merrillfront.Simulator.Ledger.TieDeathMonth

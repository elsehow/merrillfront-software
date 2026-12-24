module

public import Merrillfront.Simulator.Ledger.TieMonth
public import Merrillfront.Simulator.Ledger.TieDeathAll

/-!
# Life events and the real lots through a month, against the specification's `step`

What the month with a death (`TieDied.died_after`) and the quiet month (`TieMonth.quiet_month`) share of
the specification's life events and of the ledger's real lots.

* Section 1: the specification's life events: they leave the register's waiting losses and acquisitions
  (`clear_liveAll`), and a death event runs the specification's death (`live_died`); the quiet part of
  `step` changes only cash (`quiet_cashOnly`).
* Section 2: the ledger's real lots through a settlement: unchanged (`settle_lots`).
* Section 3: a quiet month keeps the lots' clause of `CorrAll` too (`quiet_month_lots`, beside
  `quiet_month`). The lots' clause at the opening is `TieOpen.opening_corrAll`.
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

/-- **What a register adds to each record is dated as `ok` allows**, its sales as they were. -/
def DatedGrowth {Account : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Account] [DecidableEq Sec] [Fintype Account]
    (ok : Date → Prop) (r r' : Books.Register J P Account Sec W) : Prop :=
  r'.sold = r.sold ∧ ∀ j p, ∃ added, r'.realized j p = r.realized j p ++ added ∧ ∀ x ∈ added, ok x.date

theorem DatedGrowth.refl {Account : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Account] [DecidableEq Sec] [Fintype Account]
    (ok : Date → Prop) (r : Books.Register J P Account Sec W) : DatedGrowth ok r r :=
  ⟨rfl, fun _ _ => ⟨[], by simp, by simp⟩⟩

theorem DatedGrowth.trans {Account : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Account] [DecidableEq Sec] [Fintype Account]
    {ok : Date → Prop} {r r' r'' : Books.Register J P Account Sec W}
    (g : DatedGrowth ok r r') (g' : DatedGrowth ok r' r'') : DatedGrowth ok r r'' := by
  refine ⟨g'.1.trans g.1, fun j p => ?_⟩
  obtain ⟨a, ha, da⟩ := g.2 j p
  obtain ⟨a', ha', da'⟩ := g'.2 j p
  refine ⟨a ++ a', by rw [ha', ha, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact da x hx
  · exact da' x hx

theorem DatedGrowth.mono {Account : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Account] [DecidableEq Sec] [Fintype Account]
    {ok ok' : Date → Prop} {r r' : Books.Register J P Account Sec W} (g : DatedGrowth ok r r')
    (h : ∀ d, ok d → ok' d) : DatedGrowth ok' r r' :=
  ⟨g.1, fun j p => by obtain ⟨a, ha, da⟩ := g.2 j p; exact ⟨a, ha, fun x hx => h _ (da x hx)⟩⟩

/-- **A register grown by records dated outside the tax year `y` holds in `y` what it held**: the year's
record beyond its sales (`TieBasket.residual`) is as it was. -/
theorem DatedGrowth.residual {Account : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Account] [DecidableEq Sec]
    [Fintype Account] {y : ℕ} {r r' : Books.Register J P Account Sec W}
    (g : DatedGrowth (fun d => d.taxYear.year ≠ y) r r') (j : J) (p : P) (account : Account) :
    TieBasket.residual r' j p account y = TieBasket.residual r j p account y := by
  obtain ⟨a, ha, da⟩ := g.2 j p
  unfold TieBasket.residual
  rw [g.1, ha, TieBasket.gainsIn_append]
  have : TieBasket.gainsIn a account y = 0 := by
    unfold TieBasket.gainsIn
    rw [List.filter_eq_nil_iff.mpr fun x hx => by simpa using fun _ => da x hx]
    rfl
  rw [this, add_zero]

/-- **A booked history's records are dated on its day** (`Books.book`), its sales as they were. -/
theorem book_dated [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {Account : Type}
    [DecidableEq Account] [Fintype Account]
    (date : Date) :
    ∀ (ops : List (Books.Op J P Account Sec × Account)) (b b' : Books J P Account Sec W)
      (r r' : Books.Register J P Account Sec W), Books.book date ops b r = some (b', r') →
      DatedGrowth (fun d => d = date) r r'
  | [], b, b', r, r', booked => by
    simp only [Books.book, Option.some.injEq, Prod.mk.injEq] at booked
    obtain ⟨-, rfl⟩ := booked
    exact DatedGrowth.refl _ r
  | (op, account) :: rest, b, b', r, r', booked => by
    simp only [Books.book, Option.bind_eq_some_iff, Prod.exists] at booked
    obtain ⟨next, c, -, later⟩ := booked
    have one : DatedGrowth (fun d => d = date) r
        { r with realized := fun j member => r.realized j member ++ Books.gained date account c j member } :=
      ⟨rfl, fun j p => ⟨_, rfl, fun x hx => ?_⟩⟩
    · exact one.trans (book_dated date rest next b' _ r' later)
    unfold Books.gained at hx
    split at hx
    · cases hx
    · rw [List.mem_singleton] at hx
      rw [hx]

/-- **A death's records are dated on its day**, its sales as they were (`Household.die`). -/
theorem die_dated [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {year : TaxYear}
    (h : Household J P (Fin N) Sec W Status Item Carry) (law : Laws J P W Status Rates year) (price : Sec → ℕ)
    (exchange : J → ℕ → ℕ) (date : Date) (dead : P)
    {after : Household J P (Fin N) Sec W Status Item Carry} {ops : List (Books.Op J P (Fin N) Sec)}
    (died : h.die law price exchange date dead = some (after, ops)) :
    DatedGrowth (fun d => d = date) h.register after.register := by
  unfold Household.die Household.dieWith at died
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at died
  obtain ⟨a, r₁, b₁, b, r₂, b₂, c, r₃, b₃, e, r₄, b₄, f, -, -, e₅⟩ := died
  obtain ⟨rfl, -⟩ := Prod.mk.inj e₅
  exact (((book_dated date _ _ _ _ _ b₁).trans (book_dated date _ _ _ _ _ b₂)).trans
    (book_dated date _ _ _ _ _ b₃)).trans (book_dated date _ _ _ _ _ b₄)

/-- **Life events add records dated on their days only**, and sell nothing: each record the register
gains is dated on the day of one of the events. -/
theorem liveAll_dated [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {year : TaxYear}
    (law : Laws J P W Status Rates year) (quote : Date → Sec → ℕ) (exchange : Date → J → ℕ → ℕ) :
    ∀ (es : List (LifeEvent P Status)) (g : Household J P (Fin N) Sec W Status Item Carry),
      DatedGrowth (fun d => ∃ e ∈ es, d = e.date) g.register (g.liveAll law quote exchange es).1.register
  | [], g => DatedGrowth.refl _ _
  | e :: rest, g => by
    have one : DatedGrowth (fun d => d = e.date) g.register (g.live law quote exchange e).1.register := by
      unfold Household.live
      by_cases died : e.kind = .died
      · simp only [died, ↓reduceIte]
        cases is : g.die law (quote e.date) (exchange e.date) e.date e.person with
        | none => exact DatedGrowth.refl _ _
        | some x => exact die_dated g law _ _ _ _ is
      · simp only [died, ↓reduceIte]
        exact DatedGrowth.refl _ _
    exact (one.mono fun d hd => ⟨e, List.mem_cons_self .., hd⟩).trans
      ((liveAll_dated law quote exchange rest _).mono fun d ⟨e', he', hd⟩ => ⟨e', List.mem_cons_of_mem _ he', hd⟩)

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
  obtain ⟨now, -, h⟩ := bind_returned h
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

/-! ## 3. The taxable lots through a quiet month -/

/-- **A quiet month keeps the taxable lots' correspondence.** Beside `quiet_month`, for the clause of
`CorrAll` it does not carry: from a state whose lots read the household's books (`LotsCorr`), an empty
order and the inputs of a quiet month (`MonthIn`) at the state the book's `trade` leaves, the state the
settlement returns (which the close after it leaves, by `quiet_month`) has lots that read the books of
the household `step` gives. -/
theorem quiet_month_lots [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    {M : Spec J P Sec W N L} (I : books.postings.Lots L)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (m : Usize)
    (lv : Level) (sp : Spending) (mk : Market) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
    {ow : books.ledger.Owing} (corr : Tie.Corr M person year R s h [] ow)
    (dc : TieDues.DuesCorr R.country month h ow) (aw : TieDues.Awaiting R.country assess month h ow)
    (lots : LotsCorr M s h)
    (clear : TieBasket.Clear identical h.register)
    (hin : MonthIn I BI AI C { s with shell := C.afterOrder s } m lv sp mk person year R plans
      assess month law before h a o u0 c0 u1 c1 f0 f1 fx pa)
    (est : TieMonth.Estimated I BI AI C { s with shell := C.afterOrder s } m lv sp R assess month law h a.elections)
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
  have capB := TieFallDue.estimate_before assess month law before h a.elections R.country ow hY1 dc
    (fun k => (hin.paying k).2) aw hin.fits_jan
  obtain ⟨s1, s2, s3, paid, h1, h2, h3, -, -, -, -, -, -, -, corr3⟩ :=
    income_phases I BI AI C { s with shell := C.afterOrder s } m lv sp person year R h (freshDues assess month law before h a o)
      corr o.pays []
      (fun s1 s2 h1 h2 hw => by
        obtain ⟨v, o', -, -, -, -, hf, hv, -⟩ := TieFallDue.fall_due_posted R.country hin.countries month law
          before h (knownIn assess month before h a) hnow (h.withheld ++ o.pays.flatMap Pay.withholdings)
          (Household.estimates assess month law before h a.elections) (s2.g.estimate) ow
          s2.g.annual (BeginMonth.monthOf C.dates m) (BeginMonth.monthOf_calendar hin.calendar) hY1 dc hin.paying
          (by rw [hw, hin.read_withheld 0, hin.read_withheld 1]) kept
          (TieFallDue.estimate_this assess month law before h a.elections R.country _ (est s1 s2 h1 h2))
          capB hin.dues_fit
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

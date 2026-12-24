module

public import Merrillfront.Simulator.Ledger.TieDied
public import Merrillfront.Simulator.Ledger.LotsBequest

/-!
# The year's sale rows through the month

The ledger writes the year's sale rows (`tallies.rows`) in two places only: the lots record a row of
each taxable sale of an order (`executePhase`, `Execute.Spec.SoldRows`), and the year's close forgets
them (`IndexedLaw.close_records`). Every other phase of the month keeps them: the withdrawals, the
settlement (wages, income, the payment, growth) and the deaths, which change only the gain tallies
(`trade_rows`, `settle_rows`, `pass_at_death_rows`); the settlement keeps the gain tallies too. Neither
writes the carried losses and the Canadian tax owing, which only the opening and the year's close write.

On the specification's side the register's sales grow only by the basket's (`step_sold`): what the
month settles after the basket, its life events and its matching on a clear register, sells nothing.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieRows

open Merrillfront Merrillfront.Monthly Merrillfront.Monthly.Scheduled Merrillfront.Simulator.Ledger
open Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Journal

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The ledger's phases -/

section Ledger

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}

/-- **The book's `trade` with an order that trades**: the tallies after are those the lots after
keep of the tallies before (`Spec.kept`). -/
theorem trade_kept (I : books.postings.Lots L)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending) (oa : OrderArgs) (ord : books.ledger.Order)
    (horder : C.order s m lv target sp = some oa) (ho : oa.order = some ord)
    (traded : tradePhase I C s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    s3.g.tallies = M.kept s3.lots s.g.tallies := by
  obtain ⟨ex, s1, sh, s2, hx, hdraws, hs3⟩ := TieTradeMonth.trade_ran I C s s3 m lv target sp oa ord
    horder ho traded
  obtain ⟨t2, l2, -⟩ := TieTradeMonth.drawAll_keeps C _ _ _ _ hdraws
  have k1 : s1.g.tallies = M.kept s1.lots s.g.tallies := by
    unfold executePhase at hx
    obtain ⟨out, -, h⟩ := bind_returned hx
    obtain ⟨r0, cash', who', lots'⟩ := out
    obtain ⟨s2', hfin, hh⟩ := bind_returned h
    have := (Prod.mk.inj (Result.ok_injective hh)).2
    subst this
    obtain ⟨-, p, -, hg, hl, -⟩ := finish_spec hfin
    rw [hg, hl]
    rfl
  rw [hs3]
  exact t2.trans (by rw [k1]; exact congrArg (M.kept · s.g.tallies) l2.symm)

/-- **The book's `trade` with no order, or an order that only withdraws**, keeps the tallies. -/
theorem trade_rows_none (I : books.postings.Lots L)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending)
    (none : C.order s m lv target sp = none ∨ ∃ oa, C.order s m lv target sp = some oa ∧ oa.order = none)
    (traded : tradePhase I C s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    s3.g.tallies = s.g.tallies := by
  rcases none with idle | ⟨oa, horder, ho⟩
  · simp only [tradePhase, idle] at traded
    rw [← (Prod.mk.inj (Result.ok_injective traded)).2]
  · obtain ⟨s2, hdraws, hs3⟩ := TieTradeMonth.draw_ran I C s s3 m lv target sp oa horder ho traded
    rw [hs3]
    exact (TieTradeMonth.drawAll_keeps C _ _ _ _ hdraws).1

/-- **The month's order keeps the month each owner died and the household's estimate.** -/
theorem trade_keeps (I : books.postings.Lots L)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending)
    (traded : tradePhase I C s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    s3.g.who.died = s.g.who.died ∧ s3.g.estimate = s.g.estimate := by
  cases horder : C.order s m lv target sp with
  | none =>
    simp only [tradePhase, horder] at traded
    rw [← (Prod.mk.inj (Result.ok_injective traded)).2]
    exact ⟨rfl, rfl⟩
  | some oa =>
    cases ho : oa.order with
    | none =>
      obtain ⟨s2, hdraws, hs3⟩ := TieTradeMonth.draw_ran I C s s3 m lv target sp oa horder ho traded
      rw [hs3]
      obtain ⟨-, -, w, e⟩ := TieTradeMonth.drawAll_keeps C _ _ _ _ hdraws
      exact ⟨congrArg (·.died) w, e⟩
    | some ord =>
      obtain ⟨ex, s1, sh, s2, hx, hdraws, hs3⟩ := TieTradeMonth.trade_ran I C s s3 m lv target sp oa ord
        horder ho traded
      unfold executePhase at hx
      obtain ⟨⟨r0, cash', who', lots'⟩, hex, h⟩ := bind_returned hx
      obtain ⟨s2', hfin, hh⟩ := bind_returned h
      have := (Prod.mk.inj (Result.ok_injective hh)).2
      subst this
      obtain ⟨-, p, -, hg, -, -⟩ := finish_spec hfin
      rw [hs3]
      obtain ⟨-, -, w, e⟩ := TieTradeMonth.drawAll_keeps C _ _ _ _ hdraws
      refine ⟨(congrArg (·.died) w).trans ?_, e.trans (congrArg (·.estimate) hg)⟩
      show s2'.g.who.died = _
      rw [hg]
      exact Closes.ledger_execute_died _ _ _ _ _ _ _ _ _ _ _ _ hex

/-- **The wages and the income keep the household's estimate.** -/
theorem records_estimate (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) {s s1 s2 : MState M S} {m : Usize} {lv : Level}
    {sp : Spending} (h1 : (modelBook I BI AI C).record_wages s m lv sp = Result.ok s1)
    (h2 : (modelBook I BI AI C).record_income s1 lv sp = Result.ok s2) : s2.g.estimate = s.g.estimate := by
  simp only [modelBook] at h1 h2
  obtain ⟨w, -, h1⟩ := bind_returned h1
  obtain ⟨i, -, h2⟩ := bind_returned h2
  have e1 : s1.g.estimate = s.g.estimate := by
    rcases w with _ | ⟨cents, fx⟩
    · rw [← Result.ok_injective h1]
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h1
      cases r with
      | Ok u => rw [(keep_spec h).1]; exact (Ghost.recordPay_figures s.g cents fx _ _ hrun).1.2.2.2.2.2
      | Err f => simp at h
  rcases i with _ | ⟨facts, fx⟩
  · rw [← Result.ok_injective h2]; exact e1
  · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h2
    cases r with
    | Ok u => rw [(keep_spec h).1]; exact (Ghost.recordIncome_figures s1.g facts fx _ _ hrun).1.2.2.2.2.2.trans e1
    | Err f => simp at h

/-- What the month's settlement keeps: the sale rows, the gain tallies, the carried losses and the
Canadian tax owing, the price level, and the month each owner died. -/
abbrev settleKept (g : Ghost J P Sec W N) :=
  (g.tallies.rows, g.tallies.gains, (g.tallies.banks, g.tallies.canada_owing), g.tallies.level, g.who.died)

/-- **The month's settlement keeps the sale rows, the gain tallies, the carried losses, the Canadian tax
owing and the month each owner died** (`settleKept`): the wages and income touch only their figures, the
payment the cash and the tax owing, and growth the cash and the payout tallies (`GrowPost`). -/
theorem settle_rows (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s3 s4 : MState M S) (m : Usize) (lv : Level)
    (sp : Spending) (mk : Market) (r : core.result.Result Receipt E)
    (hs : monthly.scheduled.settlement.settle (modelBook I BI AI C) s3 m lv sp mk = Result.ok (r, s4)) :
    settleKept s4.g = settleKept s3.g := by
  have keepRows : ∀ (s s' : MState M S) (g' : Ghost J P Sec W N) (sh : S), keep s g' sh = Result.ok s' →
      settleKept g' = settleKept s.g → settleKept s'.g = settleKept s.g := by
    intro s s' g' sh hk e
    rw [(keep_spec hk).1, e]
  have wages : ∀ b b', (modelBook I BI AI C).record_wages b m lv sp = Result.ok b' →
      settleKept b'.g = settleKept b.g := by
    intro b b' h
    simp only [modelBook] at h
    obtain ⟨w, -, h⟩ := bind_returned h
    rcases w with _ | ⟨cents, fx⟩
    · rw [← Result.ok_injective h]
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
      cases r with
      | Ok u =>
        obtain ⟨⟨-, ht, -, -, hw, -⟩, -⟩ := Ghost.recordPay_figures b.g cents fx _ _ hrun
        exact keepRows _ _ _ _ h (by simp only [settleKept, ht, hw])
      | Err f => simp at h
  have income : ∀ b b', (modelBook I BI AI C).record_income b lv sp = Result.ok b' →
      settleKept b'.g = settleKept b.g := by
    intro b b' h
    simp only [modelBook] at h
    obtain ⟨w, -, h⟩ := bind_returned h
    rcases w with _ | ⟨facts, fx⟩
    · rw [← Result.ok_injective h]
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
      cases r with
      | Ok credits =>
        obtain ⟨⟨-, ht, -, -, hw, -⟩, -⟩ := Ghost.recordIncome_figures b.g facts fx _ _ hrun
        exact keepRows _ _ _ _ h (by simp only [settleKept, ht, hw])
      | Err f => simp at h
  have pay : ∀ b b' (q : core.result.Result Paid E), (modelBook I BI AI C).pay b m sp = Result.ok (q, b') →
      settleKept b'.g = settleKept b.g := by
    intro b b' q h
    simp only [modelBook] at h
    obtain ⟨now, -, h⟩ := bind_returned h
    obtain ⟨⟨rd, g1⟩, hd, h⟩ := bind_returned h
    obtain ⟨s1, hk, h⟩ := bind_returned h
    have e1 : settleKept s1.g = settleKept b.g := by
      refine keepRows _ _ _ _ hk ?_
      unfold Ghost.postDues at hd
      obtain ⟨out, -, hh⟩ := bind_returned hd
      obtain ⟨r0, cash', owing'⟩ := out
      rw [← (Prod.mk.inj (Result.ok_injective hh)).2]
    cases rd with
    | Err f =>
      rw [← (Prod.mk.inj (Result.ok_injective h)).2]
      exact e1
    | Ok _ =>
      obtain ⟨⟨r', s'⟩, hrun, rest⟩ := bind_returned h
      have e2 : settleKept s'.g = settleKept s1.g := by
        unfold payCashPhase at hrun
        obtain ⟨out, hpc, h⟩ := bind_returned hrun
        obtain ⟨r0, cash', who'⟩ := out
        obtain ⟨s2, hfin, hh⟩ := bind_returned h
        have := (Prod.mk.inj (Result.ok_injective hh)).2
        subst this
        obtain ⟨-, p, -, hg, -, -⟩ := finish_spec hfin
        rw [hg]
        simp only [settleKept, Closes.ledger_pay_cash_died _ _ _ _ _ _ _ _ _ _ _ hpc]
      cases r' with
      | Ok p =>
        rw [← (Prod.mk.inj (Result.ok_injective rest)).2]
        exact e2.trans e1
      | Err f =>
        rw [← (Prod.mk.inj (Result.ok_injective rest)).2]
        exact e2.trans e1
  have grow : ∀ b b', (modelBook I BI AI C).grow b sp mk = Result.ok b' →
      settleKept b'.g = settleKept b.g := by
    intro b b' h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok u =>
      refine keepRows _ _ _ _ h ?_
      obtain ⟨v, hv, post⟩ := Journal.ok_of_spec (Ghost.grow_spec b.g (C.growArgs b sp mk).taxable
        (C.growArgs b sp mk).units (C.growArgs b sp mk).quote (C.growArgs b sp mk).rates
        (C.growArgs b sp mk).weights)
      rw [hrun] at hv
      have := Result.ok_injective hv
      subst this
      obtain ⟨-, hg, hr, hb, -⟩ := post.1
      simp only [Prod.mk.injEq] at hb
      obtain ⟨hb1, hb2, hb3⟩ := hb
      have hw : g'.who = b.g.who := by
        unfold Ghost.grow at hrun
        obtain ⟨_, -, hrun⟩ := bind_returned hrun
        rw [← (Prod.mk.inj (Result.ok_injective hrun)).2]
      show (_, _, _, _, _) = _
      rw [hr, hg, hb1, hb2, hb3, hw]
    | Err f => simp at h
  unfold monthly.scheduled.settlement.settle at hs
  obtain ⟨b1, w1, hs⟩ := bind_returned hs
  obtain ⟨b2, w2, hs⟩ := bind_returned hs
  obtain ⟨⟨q, b3⟩, w3, hs⟩ := bind_returned hs
  have e3 := (pay _ _ _ w3).trans ((income _ _ w2).trans (wages _ _ w1))
  cases q with
  | Err reason =>
    have hs : (Result.ok (core.result.Result.Err reason, b3) : Result _) = Result.ok (r, s4) := by
      simpa using hs
    rw [← (Prod.mk.inj (Result.ok_injective hs)).2]
    exact e3
  | Ok receipt =>
    simp at hs
    obtain ⟨b4, w4, hs⟩ := bind_returned hs
    obtain ⟨_, _, ended⟩ := bind_returned hs
    rw [← (Prod.mk.inj (Result.ok_injective ended)).2]
    exact (grow _ _ w4).trans e3

/-- **A call of the death phase writes the month its owner died**, and no other. -/
theorem deathPhase_died {BI : books.ledger.Bequest L} {s s' : MState M S} {a : DeathArgs}
    (h : deathPhase BI s a = Result.ok s') : s'.g.who.died =
      a.death.elim s.g.who.died fun ev => s.g.who.died.set ev.decedent (some a.month) := by
  unfold deathPhase at h
  obtain ⟨⟨who', gains', lots'⟩, hp, hrun⟩ := bind_returned h
  obtain ⟨-, p, -, hg, -, -⟩ := finish_spec hrun
  rw [hg]
  exact Closes.ledger_pass_died _ _ _ _ _ _ _ _ _ _ hp

/-- What a death keeps of the tallies: the sale rows, the carried losses and the Canadian tax owing, and
the price level. -/
abbrev deathKept (t : books.ledger.Tallies) := (t.rows, (t.banks, t.canada_owing), t.level)

/-- A death changes only the gain tallies, and keeps the sale rows, the carried losses and the Canadian
tax owing. -/
theorem deathPhase_rows {BI : books.ledger.Bequest L} {s s' : MState M S} {a : DeathArgs}
    (h : deathPhase BI s a = Result.ok s') : deathKept s'.g.tallies = deathKept s.g.tallies := by
  unfold deathPhase at h
  obtain ⟨out, -, hrun⟩ := bind_returned h
  obtain ⟨who', gains', lots'⟩ := out
  change finish s _ _ = _ at hrun
  obtain ⟨-, p, -, hg, -, -⟩ := finish_spec hrun
  rw [hg]

theorem deathsPhase_rows {BI : books.ledger.Bequest L} :
    ∀ {s s' : MState M S} {ds : List DeathArgs}, deathsPhase BI s ds = Result.ok s' →
      deathKept s'.g.tallies = deathKept s.g.tallies
  | s, s', [], h => by cases Result.ok_injective h; rfl
  | s, s', a :: rest, h => by
    simp only [deathsPhase] at h
    obtain ⟨s1, h1, h⟩ := bind_returned h
    exact (deathsPhase_rows h).trans (deathPhase_rows (s := s.stepped a) h1)

/-- **The month's deaths keep the sale rows, the carried losses and the Canadian tax owing.** -/
theorem pass_at_death_rows (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) {s s' : MState M S} {m : Usize} {lv : Level}
    (h : (modelBook I BI AI C).pass_at_death s m lv = Result.ok s') :
    deathKept s'.g.tallies = deathKept s.g.tallies := by
  simp only [modelBook] at h
  obtain ⟨d, -, h⟩ := bind_returned h
  rcases d with _ | ⟨a, rest⟩
  · rw [← Result.ok_injective h]
  · obtain ⟨s1, hrun, h⟩ := bind_returned h
    rw [← Result.ok_injective h]
    exact (deathsPhase_rows hrun :)

end Ledger

/-! ## 2. The specification's month -/

section Spec

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]

/-- **The month's sales are the basket's**: with the register the month settles clear, the household
`step` gives has the sales of the household the month settles (`TieDied.received`): the life events
sell nothing (`Household.liveAll_sold`) and the matching has nothing to do. -/
theorem step_sold (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (clear : TieBasket.Clear identical (TieDied.received plans identical assess month law before h a o).register) :
    (Merrillfront.step plans identical assess month law before h a o).1.register.sold =
      (TieDied.received plans identical assess month law before h a o).register.sold := by
  set g := TieDied.received plans identical assess month law before h a o
  have s0 := TieMonth.settle_nothing (g.liveAll law o.quote o.counted o.events).1 law identical (month + 1).first
    (TieDeathMonth.clear_liveAll law o.quote o.counted o.events g clear)
  have e2 : (Merrillfront.step plans identical assess month law before h a o).1.register =
      ((g.liveAll law o.quote o.counted o.events).1.settle law identical (month + 1).first).1.register := rfl
  rw [e2, s0]
  exact Household.liveAll_sold law o.quote o.counted o.events g

end Spec

/-! ## 3. The correspondence

The year's rows of each owner and term are, up to order, the rows of the household's taxable sales in
the year (`Lots.soldRows`, the year's parts of each sale the books paired): kept by every phase but an
order and the year's close, grown by an order's, emptied by the close. -/

section Corr

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-- **The year's sale rows stand for the household's taxable sales of the year `Y`**: every taxable
sale is of `Y` or before, and the rows of owner `k` of term `t` are, up to order, those of `Rl.who k`'s
parts of taxable sales of `Y`. -/
def RowsCorr (Rl : Lots.Reading J P Sec N) (Y : TaxYear)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (sold : P → List (Books.Sold J (Fin N))) : Prop :=
  (∀ m, ∀ y ∈ sold m, y.account = Rl.taxable → y.date.taxYear.year ≤ Y.year) ∧
  ∀ k t, k < 2 → t < 2 → (Year.rowsOf rows k t).Perm
    (Lots.soldRows Rl.us Rl.canada t
      ((sold (Rl.who k)).filter fun y => y.account = Rl.taxable ∧ y.date.taxYear.year = Y.year))

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
private theorem filter_and {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    l.filter (fun y => p y ∧ q y) = (l.filter fun y => p y).filter fun y => q y := by
  rw [List.filter_filter]
  congr 1
  funext y
  simp [Bool.and_comm]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **An order's sales grow the rows**: rows grown, up to order, by the rows of fresh taxable parts of
the year, and taxable sales grown by the same parts. -/
theorem RowsCorr.grow {Rl : Lots.Reading J P Sec N} {Y : TaxYear}
    {rows rows' : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {sold sold' fresh : P → List (Books.Sold J (Fin N))} (c : RowsCorr Rl Y rows sold)
    (perm : ∀ k t, k < 2 → t < 2 → (Year.rowsOf rows' k t).Perm
      (Year.rowsOf rows k t ++ Lots.soldRows Rl.us Rl.canada t (fresh (Rl.who k))))
    (dated : ∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = Y.year ∧ y.account = Rl.taxable)
    (grew : ∀ m, (sold' m).filter (fun y => y.account = Rl.taxable) =
      (sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m) :
    RowsCorr Rl Y rows' sold' := by
  refine ⟨fun m y hy ht => ?_, fun k t hk ht => ?_⟩
  · have hm : y ∈ (sold' m).filter (fun y => y.account = Rl.taxable) := List.mem_filter.mpr ⟨hy, by simpa using ht⟩
    rw [grew m] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact c.1 m y (List.mem_filter.mp hm).1 ht
    · exact le_of_eq (dated m y hm).1
  · have hf : ((fresh (Rl.who k)).filter fun y => y.date.taxYear.year = Y.year) = fresh (Rl.who k) :=
      List.filter_eq_self.mpr fun y hy => by simpa using (dated _ y hy).1
    rw [filter_and, grew, List.filter_append, hf, Lots.soldRows_append, ← filter_and]
    exact (perm k t hk ht).trans (List.Perm.append_right _ (c.2 k t hk ht))

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The year's close empties the rows** and starts the next year, of which nothing is yet sold. -/
theorem RowsCorr.turn {Rl : Lots.Reading J P Sec N} {Y : TaxYear}
    {rows rows' : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {sold : P → List (Books.Sold J (Fin N))} (c : RowsCorr Rl Y rows sold)
    (cleared : ∀ k t, Year.rowsOf rows' k t = []) : RowsCorr Rl ⟨Y.year + 1⟩ rows' sold := by
  refine ⟨fun m y hy ht => Nat.le_succ_of_le (c.1 m y hy ht), fun k t _ _ => ?_⟩
  have none : ((sold (Rl.who k)).filter fun y => y.account = Rl.taxable ∧ y.date.taxYear.year = Y.year + 1) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy h => by
      have := c.1 _ y hy (by simp at h; exact h.1)
      simp at h
      omega
  rw [cleared, none]
  rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **Nothing yet sold, no row**: with no sale and no row, the rows stand for the sales. -/
theorem RowsCorr.empty (Rl : Lots.Reading J P Sec N) (Y : TaxYear)
    {rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {sold : P → List (Books.Sold J (Fin N))} (hs : ∀ m, sold m = [])
    (hr : ∀ k t, k < 2 → t < 2 → Year.rowsOf rows k t = []) : RowsCorr Rl Y rows sold := by
  refine ⟨fun m y hy => ?_, fun k t hk ht => ?_⟩
  · rw [hs m] at hy
    exact absurd hy List.not_mem_nil
  · rw [hr k t hk ht, hs]
    rfl

/-- A tally of rows all empty has no row. -/
theorem rowsOf_new (k t : ℕ) :
    Year.rowsOf (Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new (Array I64 2#usize)))) k t = [] := by
  unfold Year.rowsOf
  rcases k with _ | _ | k <;> rcases t with _ | _ | t <;> simp [Array.repeat, alloc.vec.Vec.new, List.replicate]

end Corr

end Merrillfront.Simulator.Ledger.TieRows

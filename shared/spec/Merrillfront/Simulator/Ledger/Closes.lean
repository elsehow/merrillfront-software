module

public import Merrillfront.Simulator.Ledger.Journal
public import Merrillfront.Simulator.Ledger.Year
public import Merrillfront.Simulator.Ledger.Figures

/-!
# The year close and the death

What `ledger.close` computes for any tax engine, and what `ledger.pass` computes for any bequest.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Closes

open Merrillfront.Simulator.Ledger Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal

variable {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The Canadian gains of the two owners with the estate's marks added, each held to the range:
owner 0's mark first, then owner 1's. -/
def markedCell (g : Array (Array I64 3#usize) 2#usize) (marks : Array I64 2#usize) (i j : ℕ) : ℤ :=
  let m0 := ((marks.val[0]?).map (·.val)).getD 0
  let m1 := ((marks.val[1]?).map (·.val)).getD 0
  let c0 := fun i j => if i = 0 ∧ j = 2 then clampV (Year.cell g 0 2 + m0) else Year.cell g i j
  if i = 1 ∧ j = 2 then clampV (c0 1 2 + m1) else c0 i j

theorem us_eq : books.taxes.paying.US = 0#usize := by unfold books.taxes.paying.US; rfl
theorem canada_eq : books.taxes.paying.CANADA = 1#usize := by unfold books.taxes.paying.CANADA; rfl

/-- Each country's withholding of the year, the two owners' added, US first, then Canada: none
when either does not fit `u64`. -/
def withheldV (w : List (List ℕ)) : Option (ℕ × ℕ) :=
  let us := (w[0]!)[0]! + (w[1]!)[0]!
  let ca := (w[0]!)[1]! + (w[1]!)[1]!
  if us ≤ top ∧ ca ≤ top then some (us, ca) else none

theorem withheld_toward_spec (annual : books.ledger.Annual) :
    books.ledger.withheld_toward annual ⦃ r =>
      Year.Got (fun w : Array U64 2#usize => (w.val[0]!.val, w.val[1]!.val)) r
        (withheldV (Figures.rowsOf annual.withheld)) ⦄ := by
  obtain ⟨r0, r1, hw⟩ := Figures.arr2v annual.withheld
  obtain ⟨a, b, h0⟩ := Figures.arr2v r0
  obtain ⟨c, d, h1⟩ := Figures.arr2v r1
  unfold books.ledger.withheld_toward
  simp only [us_eq, canada_eq, Figures.ix0 _ hw, Figures.ix1 _ hw, Figures.ix0 _ h0, Figures.ix1 _ h0,
    Figures.ix0 _ h1, Figures.ix1 _ h1, lift, bind_ok]
  have ha := Year.up128 a
  have hb := Year.up128 b
  have hc := Year.up128 c
  have hd := Year.up128 d
  have hm : U64.rMax = 18446744073709551615 := by simp [U64.rMax]
  step*
  all_goals simp_all [withheldV, Figures.rowsOf, Year.Got, top]
  all_goals (first | (rw [ite_eq_right_of_eq_false _ _ (by simp; omega)]; trivial) | omega)

/-- Real cents as nominal cents at the price `level`, as the close takes them. -/
def nominalV (real : ℤ) (level : ℕ) : Option ℤ := Year.postBill 0 real level

theorem nominal_spec (real : I64) (level : U64) :
    books.ledger.nominal real level ⦃ r => Year.Got (·.val) r (nominalV real.val level.val) ⦄ := by
  unfold books.ledger.nominal
  simpa [nominalV] using Year.post_bill_spec 0#i64 real level

/-- Each country's tax, nominal at `level`, less what was withheld toward it. -/
def leftV (us ca : ℤ) (wu wc level : ℕ) : Option (ℤ × ℤ) :=
  match nominalV us level, nominalV ca level with
  | some u, some c => some (Year.dueP u wu, Year.dueP c wc)
  | _, _ => none

theorem left_of_spec (tax : books.ledger.Tax) (withheld : Array U64 2#usize) (level : U64)
    (du dc : I64) (hd : tax.due.val = [du, dc]) (wu wc : U64) (hw : withheld.val = [wu, wc]) :
    books.ledger.left_of tax withheld level ⦃ r =>
      Year.Got (fun l : Array I64 2#usize => (l.val[0]!.val, l.val[1]!.val)) r
        (leftV du.val dc.val wu.val wc.val level.val) ⦄ := by
  unfold books.ledger.left_of
  simp only [us_eq, canada_eq, Figures.ix0 _ hd, Figures.ix1 _ hd, Figures.ix0 _ hw, Figures.ix1 _ hw,
    bind_ok]
  apply WP.spec_bind (nominal_spec du level)
  rintro (u | e) hu
  · have hu' := Year.got_ok hu
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (Year.due_spec u wu)
    intro i2 hi2
    apply WP.spec_bind (nominal_spec dc level)
    rintro (c | e) hc
    · have hc' := Year.got_ok hc
      simp only [bind_ok]
      apply WP.spec_bind (Year.due_spec c wc)
      intro i5 hi5
      simp [WP.spec_ok, Year.Got, leftV, hu', hc', hi2, hi5]
    · obtain ⟨rfl, hc'⟩ := Year.got_err hc
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok, Year.Got, leftV, hu', hc']
  · obtain ⟨rfl, hu'⟩ := Year.got_err hu
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, Year.Got, leftV, hu']

attribute [local step] Year.add_canadian_spec Year.due_spec Year.clear_spec

/-- The two sleeves of a death, stock (0) then bond (1), each at its quote, for an arbitrary
bequest: the decedent's Canadian gain takes the two returned gains in that order, each sum held to
the range, and the lots are those the second `pass` returns. -/
theorem pass_loop_spec {B : Type} (BI : books.ledger.Bequest B)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (quote : Array U64 2#usize)
    (event : books.ledger.Death) (hd : event.decedent.val < 2) (q0 q1 : U64)
    (hq : quote.val = [q0, q1]) (g0 g1 : I64) (l1 l2 : B)
    (h0 : BI.pass lots 0#usize event.decedent event.deemed q0 = Result.ok (g0, l1))
    (h1 : BI.pass l1 1#usize event.decedent event.deemed q1 = Result.ok (g1, l2)) :
    books.ledger.pass_loop BI gains lots quote event.decedent event.deemed 0#usize ⦃ r =>
      r.2 = l2 ∧ ∀ i j, Year.cell r.1 i j =
        if i = event.decedent.val ∧ j = 2 then
          clampV (clampV (Year.cell gains event.decedent.val 2 + g0.val) + g1.val)
        else Year.cell gains i j ⦄ := by
  unfold books.ledger.pass_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 2 - i.val)
    (inv := fun (g, l, i) =>
      (i.val = 0 ∧ g = gains ∧ l = lots) ∨
      (i.val = 1 ∧ l = l1 ∧ ∀ a b, Year.cell g a b =
        if a = event.decedent.val ∧ b = 2 then clampV (Year.cell gains event.decedent.val 2 + g0.val)
        else Year.cell gains a b) ∨
      (i.val = 2 ∧ l = l2 ∧ ∀ a b, Year.cell g a b =
        if a = event.decedent.val ∧ b = 2 then
          clampV (clampV (Year.cell gains event.decedent.val 2 + g0.val) + g1.val)
        else Year.cell gains a b))
  · rintro ⟨g, l, i⟩ h
    simp only at h ⊢
    simp only [books.ledger.pass_loop.body]
    by_cases hi : i < 2#usize
    · have hi' : i.val < 2 := by scalar_tac
      simp only [hi, ↓reduceIte]
      rcases (by omega : i.val = 0 ∨ i.val = 1) with e | e
      · have ei : i = 0#usize := by scalar_tac
        subst ei
        rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · step as ⟨qq, hqq⟩
          have : qq = q0 := by simp [hqq, hq]
          subst this
          simp only [h0, bind_ok]
          step as ⟨gg, hgg⟩
          step as ⟨i2, hi2⟩
          refine ⟨Or.inr (Or.inl ⟨by simp [hi2], ?_⟩), by simp [hi2]⟩
          intro a b
          rw [hgg a b]
        · simp at h
        · simp at h
      · have ei : i = 1#usize := by scalar_tac
        subst ei
        rcases h with ⟨h, -⟩ | ⟨-, rfl, hg⟩ | ⟨h, -⟩
        · simp at h
        · step as ⟨qq, hqq⟩
          have : qq = q1 := by simp [hqq, hq]
          subst this
          simp only [h1, bind_ok]
          step as ⟨gg, hgg⟩
          step as ⟨i2, hi2⟩
          refine ⟨Or.inr (Or.inr ⟨by simp [hi2], ?_⟩), by simp [hi2]⟩
          intro a b
          rw [hgg a b, hg, hg]
          by_cases hab : a = event.decedent.val ∧ b = 2
          · simp [hab]
          · simp [hab]
        · simp at h
    · have hi' : ¬ i.val < 2 := by scalar_tac
      simp only [hi, ↓reduceIte, WP.spec_ok]
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, hg⟩
      · omega
      · omega
      · exact ⟨rfl, hg⟩
  · left; exact ⟨rfl, rfl, rfl⟩

/-- Without a death a close of the books only records the month: nothing else changes. -/
theorem ledger_pass_spec {B : Type} (BI : books.ledger.Bequest B) (who : books.ledger.Who)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (month : Usize)
    (quote : Array U64 2#usize) :
    books.ledger.pass BI who gains lots month none quote ⦃ r =>
      r = ({ who with last_closed := some month }, gains, lots) ⦄ := by
  unfold books.ledger.pass
  simp

/-- With a death (`decedent < 2`; each sleeve's `pass` returns, stock at index 0 then bond at 1,
each at its quote): the lots are the second `pass`'s, the decedent's Canadian gain takes the two
gains in that order (each sum held to the I64 range), every other gain cell is unchanged, the survivor
holds the whole of the cash and the decedent none, the decedent died in the month, `last_closed` is the
month and `tax_month` is unchanged. Without `decedent < 2` the function fails (`add_canadian` indexes out of bounds, and
`1 - decedent` underflows). -/
theorem ledger_pass_death_spec {B : Type} (BI : books.ledger.Bequest B) (who : books.ledger.Who)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (month : Usize)
    (event : books.ledger.Death) (quote : Array U64 2#usize) (hd : event.decedent.val < 2)
    (q0 q1 : U64) (hq : quote.val = [q0, q1]) (g0 g1 : I64) (l1 l2 : B)
    (h0 : BI.pass lots 0#usize event.decedent event.deemed q0 = Result.ok (g0, l1))
    (h1 : BI.pass l1 1#usize event.decedent event.deemed q1 = Result.ok (g1, l2)) :
    books.ledger.pass BI who gains lots month (some event) quote ⦃ r =>
      r.1.last_closed = some month ∧ r.1.tax_month = who.tax_month ∧
      r.1.died = who.died.set event.decedent (some month) ∧
      r.1.cash_weights.val = (if event.decedent.val = 0 then [0#u64, books.ledger.WHOLE]
        else [books.ledger.WHOLE, 0#u64]) ∧
      r.2.2 = l2 ∧ ∀ i j, Year.cell r.2.1 i j =
        if i = event.decedent.val ∧ j = 2 then
          clampV (clampV (Year.cell gains event.decedent.val 2 + g0.val) + g1.val)
        else Year.cell gains i j ⦄ := by
  unfold books.ledger.pass
  simp only
  step as ⟨d, hdied⟩
  apply WP.spec_bind (pass_loop_spec BI gains lots quote event hd q0 q1 hq g0 g1 l1 l2 h0 h1)
  rintro ⟨g, l⟩ ⟨hl, hg⟩
  simp only at hl hg
  subst hl
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  refine ⟨hdied, ?_, hg⟩
  rcases (by omega : event.decedent.val = 0 ∨ event.decedent.val = 1) with e | e
  · have : i.val = 1 := by omega
    simp [hw, e, Array.repeat, this]
  · have : i.val = 0 := by omega
    simp [hw, e, Array.repeat, this]

/-- Without `decedent < 2` the decedent has no place for the month of the death: the function fails. -/
theorem ledger_pass_death_fails {B : Type} (BI : books.ledger.Bequest B) (who : books.ledger.Who)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (month : Usize)
    (event : books.ledger.Death) (quote : Array U64 2#usize) (hd : ¬ event.decedent.val < 2) :
    ∃ e, books.ledger.pass BI who gains lots month (some event) quote = Result.fail e := by
  unfold books.ledger.pass
  have hn : who.died[event.decedent]? = none := by
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_none]
    have := who.died.property
    simp at this ⊢
    omega
  exact ⟨Error.arrayOutOfBounds, by simp [Array.update, hn]⟩

/-- Whatever the engine answers, a close that returns leaves the cash as it was: every account
(cash and units) and the bill. Only the tallies, the month, the figures and the tax owing move. -/
theorem ledger_close_cash {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State)
    (a : A) (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize)) (r : core.result.Result books.ledger.Closed books.postings.Fault)
    (st' : books.ledger.State)
    (h : books.ledger.close AI st a c month level fx estate_marks = Result.ok (r, st')) :
    st'.cash = st.cash := by
  unfold books.ledger.close at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_returned h)
    | (split at h)
    | (have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2]))

/-- A close keeps the month each owner died. -/
theorem ledger_close_died {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State)
    (a : A) (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize)) (r : core.result.Result books.ledger.Closed books.postings.Fault)
    (st' : books.ledger.State)
    (h : books.ledger.close AI st a c month level fx estate_marks = Result.ok (r, st')) :
    st'.who.died = st.who.died := by
  unfold books.ledger.close at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_returned h)
    | (split at h)
    | (have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2]))

/-- Whether an order is carried out or refused, the month each owner died is kept. -/
theorem ledger_execute_died {L : Type} (I : books.postings.Lots L) (cash : books.ledger.Cash)
    (who who' : books.ledger.Who) (lots lots' : L) (taxable month : Usize) (quote : Array U64 2#usize)
    (order : books.ledger.Order) (r : core.result.Result books.ledger.Executed books.postings.Fault)
    (cash' : books.ledger.Cash)
    (h : books.ledger.execute I cash who lots taxable month quote order = Result.ok (r, cash', who', lots')) :
    who'.died = who.died := by
  unfold books.ledger.execute at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_returned h)
    | (split at h)
    | (dsimp only at h)
    | (have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]))

/-- Whether the month's payment goes through or not, the month each owner died is kept. -/
theorem ledger_pay_cash_died (cash cash' : books.ledger.Cash) (who who' : books.ledger.Who) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (r : core.result.Result books.ledger.Spent books.postings.Fault)
    (h : books.ledger.pay_cash cash who taxable month income asked order pretax = Result.ok (r, cash', who')) :
    who'.died = who.died := by
  unfold books.ledger.pay_cash at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_returned h)
    | (split at h)
    | (have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2]))

/-- A call of `pass` writes the month of its death, if it has one, and no other. -/
theorem ledger_pass_died {B : Type} (BI : books.ledger.Bequest B) (who who' : books.ledger.Who)
    (gains gains' : Array (Array I64 3#usize) 2#usize) (lots lots' : B) (month : Usize)
    (death : Option books.ledger.Death) (quote : Array U64 2#usize)
    (h : books.ledger.pass BI who gains lots month death quote = Result.ok (who', gains', lots')) :
    who'.died = death.elim who.died fun event => who.died.set event.decedent (some month) := by
  unfold books.ledger.pass at h
  cases death with
  | none => simp only [Result.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | some event =>
    simp only [Option.elim_some] at h ⊢
    obtain ⟨d, hd, h⟩ := bind_returned h
    obtain ⟨_, _, h⟩ := bind_returned h
    obtain ⟨_, _, h⟩ := bind_returned h
    obtain ⟨_, _, h⟩ := bind_returned h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    unfold Array.update at hd
    cases hx : who.died[event.decedent]? with
    | none => simp [hx] at hd
    | some _ => simp only [hx, Result.ok.injEq] at hd; exact hd.symm

theorem ledger_close_accounts {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State)
    (a : A) (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize)) (r : core.result.Result books.ledger.Closed books.postings.Fault)
    (st' : books.ledger.State)
    (h : books.ledger.close AI st a c month level fx estate_marks = Result.ok (r, st')) :
    st'.cash.accounts = st.cash.accounts := by
  rw [ledger_close_cash AI st a c month level fx estate_marks r st' h]

/-- A year's assessment on the state the journal reads: `ledger.close` on the whole ledger state
(cash, tallies, who, pay, annual, the tax owing). It posts nothing: no cash and no lot moves, the bill (outside
the books) and the figures change. -/
def _root_.Merrillfront.Simulator.Ledger.Journal.Ghost.close {A : Type} (AI : books.ledger.Engine A) (s : Ghost J P Sec W N) (a : A)
    (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize)) :
    Result (core.result.Result books.ledger.Closed books.postings.Fault × Ghost J P Sec W N) := do
  let (r, st') ← books.ledger.close AI ⟨s.cash, s.tallies, s.who, s.pay, s.annual, s.owing, s.estimate⟩ a c month
    level fx estate_marks
  let s' : Ghost J P Sec W N :=
    { s with cash := st'.cash, tallies := st'.tallies, who := st'.who, pay := st'.pay,
             annual := st'.annual, owing := st'.owing, estimate := st'.estimate }
  Result.ok (r, s')

/-- A year's assessment appends nothing, whatever the engine answers and whether the bill was
posted or refused: the accounts, the lots and the entries are as they were, so the denoted books
are unchanged. -/
theorem _root_.Merrillfront.Simulator.Ledger.Journal.Ghost.close_preserves [DecidableEq J] {A : Type} (AI : books.ledger.Engine A)
    (s : Ghost J P Sec W N) (a : A) (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize)) :
    Preserves journal.appends s (s.close AI a c month level fx estate_marks) := by
  intro value closing h
  unfold Journal.Ghost.close at h
  obtain ⟨⟨r, st'⟩, hc, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  have hacc := ledger_close_accounts AI _ a c month level fx estate_marks r st' hc
  apply journal.appends_of_unchanged
  exact ⟨by simp [journal, hacc], by simp [journal]⟩

end Merrillfront.Simulator.Ledger.Closes

module

public import Merrillfront.Simulator.Ledger.Journal
public import Merrillfront.Simulator.Ledger.Year

/-!
# The year close and the death

What `ledger.close` computes for any assessor, and what `ledger.pass` computes for any bequest.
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

/-- The state a close leaves, after the bill `v`, for the opening state `st` closed in `month`
with the assessor's carried losses `banks`. -/
def Closed' (st : books.ledger.State) (month : Usize) (v : I64) (banks : Array (Array U64 3#usize) 2#usize)
    (st' : books.ledger.State) : Prop :=
  st'.cash.bill.val = v.val ∧ st'.cash.accounts = st.cash.accounts ∧
  st'.cash.overdue = st.cash.overdue ∧ st'.tallies.banks = banks ∧
  (∀ i j, Year.cell st'.tallies.gains i j = 0) ∧ (∀ k, Year.rowsOf st'.tallies.rows k = []) ∧
  st'.tallies.payouts = Array.repeat 2#usize (Array.repeat 2#usize 0#u64) ∧
  st'.who.last_closed = st.who.last_closed ∧ st'.who.cash_weights = st.who.cash_weights ∧
  st'.who.tax_month.val = month.val + 1 ∧
  st'.pay.on = st.pay.on ∧
  st'.pay.total = (if st.pay.on then Array.repeat 2#usize (Array.repeat 2#usize 0#u64)
    else st.pay.total) ∧
  st'.annual = (if st.annual.on then
    { on := true, benefits := Array.repeat 2#usize (Array.repeat 4#usize 0#u64),
      leave := Array.repeat 2#usize (Array.repeat 2#usize 0#u64), withheld := 0#u64 }
    else st.annual)

theorem post_bill_step (bill due : I64) (level : U64) :
    books.year.post_bill bill due level ⦃ r =>
      (∃ v, r = .Ok v ∧ Year.postBill bill.val due.val level.val = some v.val) ∨
        (r = .Err .Range ∧ Year.postBill bill.val due.val level.val = none) ⦄ := by
  apply WP.spec_mono (Year.post_bill_spec bill due level)
  intro r hr
  cases r with
  | Ok v => exact Or.inl ⟨v, rfl, Year.got_ok hr⟩
  | Err e => obtain ⟨rfl, h⟩ := Year.got_err hr; exact Or.inr ⟨rfl, h⟩

attribute [local step] Year.add_canadian_spec Year.liability_spec Year.due_spec post_bill_step Year.clear_spec

theorem ledger_close_spec {A : Type} (AI : books.ledger.Assessor A) (st : books.ledger.State)
    (a : A) (month : Usize) (level fx : U64) (include_sales : Bool)
    (estate_marks : Option (Array I64 2#usize)) (t : books.ledger.Tax)
    (ht : AI.assess a false st st.tallies.gains level fx = Result.ok t)
    (hdeath : ∀ marks, estate_marks = some marks → ∀ g1 : Array (Array I64 3#usize) 2#usize,
      (∀ i j, Year.cell g1 i j = markedCell st.tallies.gains marks i j) →
        ∃ t' : books.ledger.Tax, AI.assess a true st g1 level fx = Result.ok t')
    (hmonth : month.val + 1 ≤ Usize.max) :
    books.ledger.close AI st a month level fx include_sales estate_marks ⦃ p =>
      let prepaid : ℕ := if st.annual.on then st.annual.withheld.val else 0
      let owed := Year.liab t.total.val t.gains.val st.annual.on include_sales
      let remaining := Year.dueP owed prepaid
      match Year.postBill st.cash.bill.val remaining level.val with
      | none => p.1 = .Err .Range ∧ p.2 = st
      | some v => ∃ c : books.ledger.Closed, p.1 = .Ok c ∧ c.liability.val = owed ∧ c.due.val = remaining ∧
          c.gains = t.gains ∧
          (estate_marks = none → c.death = none) ∧
          (∀ marks, estate_marks = some marks →
            ∃ (g1 : Array (Array I64 3#usize) 2#usize) (t' : books.ledger.Tax),
              (∀ i j, Year.cell g1 i j = markedCell st.tallies.gains marks i j) ∧
                AI.assess a true st g1 level fx = Result.ok t' ∧
                c.death.map (fun x : I64 => x.val) = some (Year.dueP
                  (Year.liab t'.total.val t'.gains.val st.annual.on include_sales) prepaid)) ∧
          ∃ b : I64, b.val = v ∧ Closed' st month b t.banks p.2 ⦄ := by
  unfold books.ledger.close
  simp only [ht, bind_ok]
  cases estate_marks with
  | none =>
    cases hon : st.annual.on <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    all_goals step*
    all_goals subst_vars
    all_goals (rw [← owed_post, ← remaining_post])
    all_goals (rcases r_post with ⟨v1, rfl, hpb⟩ | ⟨rfl, hpb⟩)
    all_goals (simp only at cf_post)
    all_goals (try simp only [reduceCtorEq] at cf_post)
    · simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
      subst cf_post
      cases hp : st.pay.on
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        simp only [hpb]
        refine ⟨_, rfl, rfl, rfl, rfl, rfl, (fun m h => by cases h), ⟨val, rfl, ?_⟩⟩
        simp [Closed', hon, hp, gains_post, gains_post1, hi1]
        rw [← hon]
    · simp_all
    · simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
      subst cf_post
      cases hp : st.pay.on
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        simp only [hpb]
        refine ⟨_, rfl, rfl, rfl, rfl, rfl, (fun m h => by cases h), ⟨val, rfl, ?_⟩⟩
        simp [Closed', hon, hp, gains_post, gains_post1, hi1]
    · simp_all
  | some marks =>
    cases hon : st.annual.on <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    all_goals step*
    all_goals rename_i a0 b0 e0 g0 bg0 f0 a1 b1 e1
    all_goals
      have hlen : marks.val.length = 2 := by simp
      have hx : ∀ i j, Year.cell x i j = markedCell st.tallies.gains marks i j := by
        intro i j
        rw [x_post, e1, f0 1 2, f0 i j, e0]
        simp [markedCell, hlen]
      obtain ⟨t', ht'⟩ := hdeath marks rfl x hx
      rw [ht']
      simp only [bind_ok]
      step*
    all_goals subst_vars
    all_goals (rw [← owed_post, ← remaining_post])
    all_goals (rcases r_post with ⟨v1, rfl, hpb⟩ | ⟨rfl, hpb⟩)
    all_goals (simp only at cf_post)
    all_goals (try simp only [reduceCtorEq] at cf_post)
    · simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
      subst cf_post
      cases hp : st.pay.on
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        simp only [hpb]
        refine ⟨_, rfl, rfl, rfl, rfl, (fun h => by cases h), ?_, ⟨val, rfl, ?_⟩⟩
        · intro m' h
          cases h
          refine ⟨_, t', hx, ht', ?_⟩
          simp [*]
        · simp [Closed', hon, hp, gains_post, gains_post1, hi1]
          rw [← hon]
    · simp_all
    · simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
      subst cf_post
      cases hp : st.pay.on
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        simp only [hpb]
        refine ⟨_, rfl, rfl, rfl, rfl, (fun h => by cases h), ?_, ⟨val, rfl, ?_⟩⟩
        · intro m' h
          cases h
          refine ⟨_, t', hx, ht', ?_⟩
          simp [*]
        · simp [Closed', hon, hp, gains_post, gains_post1, hi1]
    · simp_all


/-- The two sleeves of a death, stock (0) then bond (1), each at its quote, for an arbitrary
bequest: the decedent's Canadian gain takes the two returned gains in that order, each sum held to
the range, and the lots are those the second `pass` returns. -/
theorem pass_loop_spec {B : Type} (BI : books.ledger.Bequest B)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (quote : Array U64 2#usize)
    (event : books.ledger.Death) (hd : event.decedent.val < 2) (q0 q1 : U64)
    (hq : quote.val = [q0, q1]) (g0 g1 : I64) (l1 l2 : B)
    (h0 : BI.pass lots 0#usize event.decedent event.deemed q0 = Result.ok (g0, l1))
    (h1 : BI.pass l1 1#usize event.decedent event.deemed q1 = Result.ok (g1, l2)) :
    books.ledger.pass_loop BI gains lots quote event 0#usize ⦃ r =>
      r.2.1 = l2 ∧ r.2.2 = event ∧ ∀ i j, Year.cell r.1 i j =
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
      · exact ⟨rfl, trivial, hg⟩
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
holds the whole of the cash and the decedent none, `last_closed` is the month and `tax_month` is
unchanged. Without `decedent < 2` the function fails (`add_canadian` indexes out of bounds, and
`1 - decedent` underflows). -/
theorem ledger_pass_death_spec {B : Type} (BI : books.ledger.Bequest B) (who : books.ledger.Who)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (month : Usize)
    (event : books.ledger.Death) (quote : Array U64 2#usize) (hd : event.decedent.val < 2)
    (q0 q1 : U64) (hq : quote.val = [q0, q1]) (g0 g1 : I64) (l1 l2 : B)
    (h0 : BI.pass lots 0#usize event.decedent event.deemed q0 = Result.ok (g0, l1))
    (h1 : BI.pass l1 1#usize event.decedent event.deemed q1 = Result.ok (g1, l2)) :
    books.ledger.pass BI who gains lots month (some event) quote ⦃ r =>
      r.1.last_closed = some month ∧ r.1.tax_month = who.tax_month ∧
      r.1.cash_weights.val = (if event.decedent.val = 0 then [0#u64, books.ledger.WHOLE]
        else [books.ledger.WHOLE, 0#u64]) ∧
      r.2.2 = l2 ∧ ∀ i j, Year.cell r.2.1 i j =
        if i = event.decedent.val ∧ j = 2 then
          clampV (clampV (Year.cell gains event.decedent.val 2 + g0.val) + g1.val)
        else Year.cell gains i j ⦄ := by
  unfold books.ledger.pass
  simp only
  apply WP.spec_bind (pass_loop_spec BI gains lots quote event hd q0 q1 hq g0 g1 l1 l2 h0 h1)
  rintro ⟨g, l, ev⟩ ⟨hl, hev, hg⟩
  simp only at hl hev hg
  subst hl hev
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  refine ⟨?_, hg⟩
  rcases (by omega : ev.decedent.val = 0 ∨ ev.decedent.val = 1) with e | e
  · have : i.val = 1 := by omega
    simp [hw, e, Array.repeat, this]
  · have : i.val = 0 := by omega
    simp [hw, e, Array.repeat, this]

/-- Without `decedent < 2` the first sleeve's gain cannot be booked: the function fails. -/
theorem ledger_pass_death_fails {B : Type} (BI : books.ledger.Bequest B) (who : books.ledger.Who)
    (gains : Array (Array I64 3#usize) 2#usize) (lots : B) (month : Usize)
    (event : books.ledger.Death) (quote : Array U64 2#usize) (hd : ¬ event.decedent.val < 2)
    (q0 q1 : U64) (hq : quote.val = [q0, q1]) (g0 : I64) (l1 : B)
    (h0 : BI.pass lots 0#usize event.decedent event.deemed q0 = Result.ok (g0, l1)) :
    ∃ e, books.ledger.pass BI who gains lots month (some event) quote = Result.fail e := by
  unfold books.ledger.pass books.ledger.pass_loop
  unfold loop
  simp only [books.ledger.pass_loop.body]
  have h2 : (0#usize < 2#usize) = True := by simp
  simp only [h2, ↓reduceIte]
  have hq0 : Array.index_usize quote 0#usize = Result.ok q0 := by
    simp [Array.index_usize, hq]
  simp only [hq0, h0, bind_ok]
  have hb : Array.index_usize gains event.decedent = Result.fail Error.arrayOutOfBounds := by
    have h2' : 2 ≤ event.decedent.val := by omega
    have hn : gains[event.decedent]? = none := by
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_none]
      have := gains.property
      simp at this ⊢
      omega
    simp [Array.index_usize, hn]
  simp only [books.year.add_canadian, hb, bind_fail]
  exact ⟨Error.arrayOutOfBounds, by simp⟩

/-- Whatever the assessor answers, a close that returns leaves every account (cash and units)
as it was: only the bill, the tallies, the month and the figures move. -/
theorem ledger_close_accounts {A : Type} (AI : books.ledger.Assessor A) (st : books.ledger.State)
    (a : A) (month : Usize) (level fx : U64) (include_sales : Bool)
    (estate_marks : Option (Array I64 2#usize)) (r : core.result.Result books.ledger.Closed books.postings.Fault)
    (st' : books.ledger.State)
    (h : books.ledger.close AI st a month level fx include_sales estate_marks = Result.ok (r, st')) :
    st'.cash.accounts = st.cash.accounts := by
  unfold books.ledger.close at h
  obtain ⟨t, -, h⟩ := bind_returned h
  obtain ⟨pp, -, h⟩ := bind_returned h
  obtain ⟨owed, -, h⟩ := bind_returned h
  obtain ⟨rem, -, h⟩ := bind_returned h
  obtain ⟨death, -, h⟩ := bind_returned h
  obtain ⟨rr, -, h⟩ := bind_returned h
  obtain ⟨cf, -, h⟩ := bind_returned h
  cases cf with
  | Continue val =>
    obtain ⟨⟨b, a1, a2, i⟩, -, h⟩ := bind_returned h
    obtain ⟨⟨g, a3⟩, -, h⟩ := bind_returned h
    obtain ⟨a6, -, h⟩ := bind_returned h
    obtain ⟨i1, -, h⟩ := bind_returned h
    have := (Prod.mk.inj (Result.ok_injective h)).2
    subst this
    rfl
  | Break res =>
    obtain ⟨r1, -, h⟩ := bind_returned h
    have := (Prod.mk.inj (Result.ok_injective h)).2
    subst this
    rfl

/-- A year's assessment on the state the journal reads: `ledger.close` on the whole ledger state
(cash, tallies, who, pay, annual). It posts nothing: no cash and no lot moves, the bill (outside
the books) and the figures change. -/
def _root_.Merrillfront.Simulator.Ledger.Journal.Ghost.close {A : Type} (AI : books.ledger.Assessor A) (s : Ghost J P Sec W N) (a : A)
    (month : Usize) (level fx : U64) (include_sales : Bool)
    (estate_marks : Option (Array I64 2#usize)) :
    Result (core.result.Result books.ledger.Closed books.postings.Fault × Ghost J P Sec W N) := do
  let (r, st') ← books.ledger.close AI ⟨s.cash, s.tallies, s.who, s.pay, s.annual⟩ a month level fx
    include_sales estate_marks
  let s' : Ghost J P Sec W N :=
    { s with cash := st'.cash, tallies := st'.tallies, who := st'.who, pay := st'.pay,
             annual := st'.annual }
  Result.ok (r, s')

/-- A year's assessment appends nothing, whatever the assessor answers and whether the bill was
posted or refused: the accounts, the lots and the entries are as they were, so the denoted books
are unchanged. -/
theorem _root_.Merrillfront.Simulator.Ledger.Journal.Ghost.close_preserves [DecidableEq J] {A : Type} (AI : books.ledger.Assessor A)
    (s : Ghost J P Sec W N) (a : A) (month : Usize) (level fx : U64) (include_sales : Bool)
    (estate_marks : Option (Array I64 2#usize)) :
    Preserves journal.appends s (s.close AI a month level fx include_sales estate_marks) := by
  intro value closing h
  unfold Journal.Ghost.close at h
  obtain ⟨⟨r, st'⟩, hc, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  have hacc := ledger_close_accounts AI _ a month level fx include_sales estate_marks r st' hc
  apply journal.appends_of_unchanged
  exact ⟨by simp [journal, hacc], by simp [journal]⟩

end Merrillfront.Simulator.Ledger.Closes

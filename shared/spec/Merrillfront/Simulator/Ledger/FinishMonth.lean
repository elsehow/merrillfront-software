module

public import Merrillfront.Simulator.Ledger.LotsHeld
public import Merrillfront.Simulator.Ledger.LedgerOpen
public import Merrillfront.Simulator.Ledger.SettleUp
public import Merrillfront.Simulator.Ledger.TieAny

/-!
# A month is two calls of the ledger

The simulator calls `ledger::begin_month`, asks the rule for the month's order, then calls
`ledger::finish_month` with it. `TieAny` ties a month to the specification phase by phase (`Ran`). Here the two
calls are those phases: a month that ran from `s` to `s'` is what the calls did to the ledger that held `s`
(`Holds`), which then holds `s'` (`begins`, `finishes`, `month_called`). The ledger knows which month it is at, and
that month's quotes, exchange rate and deaths (`At`), from the last it closed and its schedule (`Closed.at_next`);
so a run of months is `ledger::open` and the two calls of each month (`months_called`). `FinishExamples` has the
examples.

`Asks` lists what `finish_month` looks at that the phases do not say: the month's year is after the first and
fits `u32`, no one is paid after their death (`ledger::paid_living`), each withdrawal's account has a rate, a month told of both deaths finds both owners alive, the titles its
deaths read divide a whole, and an estate's gain fits.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace Merrillfront.Simulator.Ledger.FinishMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.RealEngine Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.CloseOk Merrillfront.Simulator.Ledger.Lots

variable {J P Sec W Z A : Type} {N : ℕ}

/-! ## 1. The cash a month needs -/

/-- **The cash a month needs**: the bill, the tax `due` falling due (`ledger::fall_due`) and the spending asked, less
the income expected, or nothing if that is below nothing. -/
theorem cash_needed_spec (st : books.ledger.State) (now : U32) (asked : Array U64 3#usize) (expected : I64) :
    books.ledger.cash_needed st now asked expected ⦃ r => ∀ n, r = .Ok n → ∃ due owing,
      books.ledger.fall_due st.owing st.annual now st.estimate = .ok (.Ok due, owing) ∧
      (n.val : ℤ) = max (0 : ℤ) (st.cash.bill.val + due.val + (asked.val[0]!).val + (asked.val[1]!).val +
        (asked.val[2]!).val - expected.val) ⦄ := by
  obtain ⟨⟨f, owing⟩, falls, -⟩ := spec_ok_val (Dues.fall_due_spec st.owing st.annual now st.estimate)
  cases f with
  | Err f =>
    simp [books.ledger.cash_needed, falls, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok due =>
  suffices h : books.ledger.cash_needed st now asked expected ⦃ r => ∀ n, r = .Ok n → (n.val : ℤ) =
      max (0 : ℤ) (st.cash.bill.val + due.val + (asked.val[0]!).val + (asked.val[1]!).val + (asked.val[2]!).val - expected.val) ⦄ from
    WP.spec_mono h fun r all n e => ⟨due, owing, falls, all n e⟩
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp asked.property
  have e0 : Array.index_usize asked 0#usize = .ok a := by simp [Array.index_usize, e]
  have e1 : Array.index_usize asked 1#usize = .ok b := by simp [Array.index_usize, e]
  have e2 : Array.index_usize asked 2#usize = .ok c := by simp [Array.index_usize, e]
  unfold books.ledger.cash_needed
  simp only [falls, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, e0, e1, e2]
  have cast : ∀ x : U64, (UScalar.hcast .I128 x).val = (x.val : ℤ) := fun x => by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
  have ca := cast a
  have cb := cast b
  have cc := cast c
  have ct := cast core.num.U64.MAX
  have wide : ∀ x : I64, (IScalar.cast .I128 x).val = x.val := Year.i128_of_i64
  have wb := wide st.cash.bill
  have wd := wide due
  have we := wide expected
  step as ⟨i2, h2⟩
  step as ⟨i5, h5⟩
  step as ⟨i8, h8⟩
  step as ⟨i11, h11⟩
  step as ⟨need, hn⟩
  have total : need.val = st.cash.bill.val + due.val + a.val + b.val + c.val - expected.val := by
    rw [hn, h11, h8, h5, h2, ca, cb, cc, wb, wd, we]
  rw [e]
  split_ifs with low big
  · simp only [spec_ok]
    rintro n h
    obtain rfl := core.result.Result.Ok.inj h
    have : need.val ≤ 0 := low
    simp; omega
  · simp
  · simp only [spec_ok]
    rintro n h
    obtain rfl := core.result.Result.Ok.inj h
    have pos : 0 < need.val := by scalar_tac
    have top : need.val ≤ U64.max := by
      have : need.val ≤ (UScalar.hcast .I128 core.num.U64.MAX : I128).val := by scalar_tac
      rw [ct] at this; simpa [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits] using this
    have : ((IScalar.hcast .U64 need : U64).val : ℤ) = need.val := by
      rw [IScalar.hcast_val_eq]
      have : need.val % 2 ^ UScalarTy.U64.numBits = need.val := Int.emod_eq_of_lt pos.le (by simp [U64.max, U64.numBits] at top ⊢; omega)
      rw [this]; exact Int.toNat_of_nonneg pos.le
    rw [this, total]
    simp; omega

/-! ## 2. The withdrawals -/

section Phases

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

theorem finish_state {L : Type} {M : Spec J P Sec W N L} {s s' : MState M} {g : Ghost J P Sec W N} {lots : L}
    (h : finish s g lots = Result.ok s') : stateOf s'.g = stateOf g ∧ s'.lots = lots := by
  obtain ⟨-, p, -, hg, hl⟩ := finish_spec h
  exact ⟨by rw [hg]; rfl, hl⟩

theorem keep_state {L : Type} {M : Spec J P Sec W N L} {s s' : MState M} {g : Ghost J P Sec W N}
    (h : keep s g = Result.ok s') : s'.g = g ∧ s'.lots = s.lots :=
  ⟨(keep_spec h).1, TieDeathMonth.keep_lots h⟩

variable {Rl : Lots.Reading J P Sec N} {pool : Fin 2 → ℕ}

/-- The state of the ledger over the real lots. -/
local notation "St" => MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool)

theorem withdraw_loop (C : Run A) (asked : alloc.vec.Vec (Usize × U64))
    (rated : ∀ w ∈ asked.val, w.1.val < C.terms.withheld.val.length) :
    ∀ (n : ℕ) (i : Usize) (held : alloc.vec.Vec U64) (s s' : St), asked.val.length - i.val = n → held.val.length ≤ i.val →
      drawAll s ((asked.val.drop i.val).map C.draw) = Result.ok s' →
      ∃ out, books.ledger.withdraw_each_loop (stateOf s.g) C.terms asked held i = Result.ok (stateOf s'.g, out, none) ∧
        s'.lots = s.lots := by
  intro n
  induction n with
  | zero =>
    intro i held s s' hn _ h
    rw [List.drop_eq_nil_of_le (by omega)] at h
    obtain rfl := Result.ok_injective h
    refine ⟨held, ?_, rfl⟩
    unfold books.ledger.withdraw_each_loop
    rw [loop]
    simp only [books.ledger.withdraw_each_loop.body]
    rw [ite_eq_right (by scalar_tac)]
    exact bind_ok _ _
  | succ n ih =>
    intro i held s s' hn len h
    have lt : i.val < asked.val.length := by omega
    rw [List.drop_eq_getElem_cons lt, List.map_cons, drawAll] at h
    have ok := rated _ (List.getElem_mem lt)
    have item : alloc.vec.Vec.index_usize asked i = Result.ok asked.val[i.val] := by
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem lt]
    obtain ⟨plan, gross, e⟩ : ∃ p g, asked.val[i.val] = (p, g) := ⟨_, _, rfl⟩
    rw [e] at item ok h
    clear e
    obtain ⟨⟨r, s1⟩, hw, h⟩ := bind_returned h
    cases r with
    | none => simp at h
    | some cents =>
    obtain ⟨⟨r, c, a⟩, hx, hf⟩ := bind_returned (accept_ok.mp hw)
    obtain ⟨s2, fin, e⟩ := bind_returned hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
    obtain ⟨st1, l1⟩ := finish_state fin
    obtain ⟨held1, push, hl1⟩ := spec_ok_val (alloc.vec.Vec.push_spec held cents (by scalar_tac))
    obtain ⟨j, next, hj⟩ := spec_ok_val (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hj : j.val = i.val + 1 := by simpa using hj
    rw [← hj] at h
    obtain ⟨out, ran, l2⟩ := ih j held1 _ s' (by omega) (by rw [hl1]; simp; omega) h
    refine ⟨out, ?_, l2.trans l1⟩
    have rate : alloc.vec.Vec.index_usize C.terms.withheld plan = Result.ok C.terms.withheld.val[plan.val]! := by
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem ok, getElem!_pos C.terms.withheld.val plan.val ok]
    have hx' : books.ledger.withdraw (stateOf s.g).cash (stateOf s.g).annual C.terms.taxable plan gross C.terms.pretax
        C.terms.withheld.val[plan.val]!.1 C.terms.plans (stateOf s.g).who.died C.terms.withheld.val[plan.val]!.2 =
      Result.ok (.Ok (some cents), c, a) := hx
    obtain ⟨p, toward, e⟩ : ∃ p t, C.terms.withheld.val[plan.val]! = (p, t) := ⟨_, _, rfl⟩
    rw [e] at rate hx'
    have one : books.ledger.withdraw_each_loop.body C.terms asked (stateOf s.g) held i =
        Result.ok (.cont (stateOf s2.g, held1, j)) := by
      rw [st1]
      simp only [books.ledger.withdraw_each_loop.body]
      rw [ite_eq_left (by scalar_tac)]
      simp [item, rate, hx', push, next]
      rfl
    unfold books.ledger.withdraw_each_loop at ran ⊢
    rw [loop]
    show Std.bind (books.ledger.withdraw_each_loop.body C.terms asked (stateOf s.g) held i) _ = _
    rw [one, bind_ok]
    exact ran

theorem withdraws (C : Run A) (s s' : St)
    (rated : ∀ w ∈ C.told.withdrawals.val, w.1.val < C.terms.withheld.val.length)
    (h : drawAll s C.order.draws = Result.ok s') :
    ∃ out, books.ledger.withdraw_each (stateOf s.g) C.terms C.told.withdrawals = Result.ok (.Ok out, stateOf s'.g) ∧
      s'.lots = s.lots := by
  obtain ⟨out, ran, same⟩ := withdraw_loop C C.told.withdrawals rated _ 0#usize (alloc.vec.Vec.with_capacity U64
    (alloc.vec.Vec.len C.told.withdrawals)) s s' rfl (Nat.le_of_eq rfl) h
  exact ⟨out, by simp [books.ledger.withdraw_each, ran], same⟩

/-! ## 3. The pay, the income, the payment and the growth -/

theorem receives (C : Run A) (s s4 : St) {spent : books.ledger.Spent} (h : settlePhase C s = Result.ok (spent, s4))
    (living : books.ledger.paid_living s.g.who.died C.told = Result.ok (.Ok ())) :
    ∃ (s3 : St) (credits : _), books.ledger.receive_and_pay (stateOf s.g) C.terms C.month C.fx C.told =
        Result.ok (.Ok (credits, spent), stateOf s3.g) ∧ s3.lots = s.lots ∧ growPhase C s3 = Result.ok s4 := by
  obtain ⟨s1, h1, h⟩ := bind_returned h
  obtain ⟨s2, h2, h⟩ := bind_returned h
  obtain ⟨⟨spent', s3⟩, h3, h⟩ := bind_returned h
  obtain ⟨s4', h4, h⟩ := bind_returned h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨⟨_, g1⟩, a1, k1⟩ := bind_returned h1
  obtain ⟨⟨r1, p⟩, b1, e1⟩ := bind_returned (accept_ok.mp a1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e1)
  obtain ⟨g1, l1⟩ := keep_state k1
  obtain ⟨⟨credits, g2⟩, a2, k2⟩ := bind_returned h2
  obtain ⟨⟨r2, a⟩, b2, e2⟩ := bind_returned (accept_ok.mp a2)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e2)
  obtain ⟨g2, l2⟩ := keep_state k2
  obtain ⟨now, hn, h3⟩ := bind_returned h3
  obtain ⟨⟨v, g3⟩, a3, h3⟩ := bind_returned h3
  obtain ⟨⟨r3, c, o⟩, b3, e3⟩ := bind_returned (accept_ok.mp a3)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e3)
  obtain ⟨s2', k3, h3⟩ := bind_returned h3
  obtain ⟨g3, l3⟩ := keep_state k3
  obtain ⟨⟨r4, c1, w⟩, b4, h3⟩ := bind_returned (accept_ok.mp h3)
  obtain ⟨s3', f, e4⟩ := bind_returned h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e4)
  obtain ⟨g4, l4⟩ := finish_state f
  refine ⟨_, credits, ?_, l4.trans (l3.trans (l2.trans l1)), h4⟩
  rw [g1] at b2 g2
  rw [g2] at b3 g3
  rw [g3] at b4 g4
  have b1 : books.ledger.record_pay (stateOf s.g).pay C.told.wages C.fx = _ := b1
  have b2 : books.ledger.record_income (stateOf s.g).annual C.told.facts C.fx = _ := b2
  have b3 : books.ledger.post_dues (stateOf s.g).cash (stateOf s.g).owing a now (stateOf s.g).estimate = _ := b3
  have b4 : books.ledger.pay_cash c (stateOf s.g).who C.terms.taxable C.month C.told.income C.told.asked
    C.terms.cash_order C.terms.pretax = _ := b4
  have living : books.ledger.paid_living (stateOf s.g).who.died C.told = _ := living
  rw [g4]
  simp [books.ledger.receive_and_pay, living, b1, b2, b3, b4, hn, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem grows (C : Run A) (s s' : St) (h : growPhase C s = Result.ok s') {held : Inheriting} (same : Same held s.lots)
    (last q lv sc) : books.ledger.grow_held ⟨stateOf s.g, held, last, q, lv, sc⟩ C.terms C.quote =
        Result.ok (.Ok (), ⟨stateOf s'.g, held, last, q, lv, sc⟩) ∧ s'.lots = s.lots := by
  obtain ⟨⟨_, g'⟩, a1, k⟩ := bind_returned h
  obtain ⟨⟨r, c, t⟩, b, e⟩ := bind_returned (accept_ok.mp a1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
  obtain ⟨g1, l1⟩ := keep_state k
  refine ⟨?_, l1⟩
  obtain ⟨day, gains, rows, rfl⟩ := same
  obtain ⟨bs, st, -⟩ := s.inv
  have sum : ∀ k : Fin 2, ∃ t : U64, ((s.lots.sleeves k).index.totals.val[0]!).1 + ((s.lots.sleeves k).index.totals.val[1]!).1 =
      Result.ok t := fun k => by
    obtain ⟨t, ht, -⟩ := spec_ok_val (U64.add_spec (st k).fits.1)
    exact ⟨t, ht⟩
  obtain ⟨t0, h0⟩ := sum 0
  obtain ⟨t1, h1⟩ := sum 1
  have owned : ∀ index : books.lots.Index, books.lots.owned index =
      Result.ok (Array.make 2#usize [(index.totals.val[0]!).1, (index.totals.val[1]!).1]) := fun index => by
    obtain ⟨⟨x, x'⟩, ⟨y, y'⟩, e⟩ := List.length_eq_two.mp index.totals.property
    simp [books.lots.owned, Array.index_usize, e]
  have b : books.ledger.grow (stateOf s.g).cash (stateOf s.g).tallies C.terms.taxable
      (Array.make 2#usize [got (((s.lots.sleeves 0).index.totals.val[0]!).1 + ((s.lots.sleeves 0).index.totals.val[1]!).1) 0#u64,
        got (((s.lots.sleeves 1).index.totals.val[0]!).1 + ((s.lots.sleeves 1).index.totals.val[1]!).1) 0#u64]) C.quote C.terms.rates
      ⟨Array.make 2#usize [((s.lots.sleeves 0).index.totals.val[0]!).1, ((s.lots.sleeves 0).index.totals.val[1]!).1],
        Array.make 2#usize [((s.lots.sleeves 1).index.totals.val[0]!).1, ((s.lots.sleeves 1).index.totals.val[1]!).1],
        (stateOf s.g).who.cash_weights⟩ = Result.ok (.Ok (), c, t) := b
  simp only [h0, h1, got_ok] at b
  have p0 : Array.index_usize s.lots.pair books.postings.STOCK = Result.ok (s.lots.pair.val[0]'(by simp)) := by
    simp [Array.index_usize, books.postings.STOCK]
  have p1 : Array.index_usize s.lots.pair books.postings.BOND = Result.ok (s.lots.pair.val[1]'(by simp)) := by
    simp [Array.index_usize, books.postings.BOND]
  have h0 : ((s.lots.pair.val[0]'(by simp)).index.totals.val[0]!).1 + ((s.lots.pair.val[0]'(by simp)).index.totals.val[1]!).1 =
      Result.ok t0 := h0
  have h1 : ((s.lots.pair.val[1]'(by simp)).index.totals.val[0]!).1 + ((s.lots.pair.val[1]'(by simp)).index.totals.val[1]!).1 =
      Result.ok t1 := h1
  have two : ∀ x y : U64, Array.index_usize (Array.make 2#usize [x, y]) 0#usize = Result.ok x ∧
      Array.index_usize (Array.make 2#usize [x, y]) 1#usize = Result.ok y := fun x y => ⟨rfl, rfl⟩
  simp only [books.ledger.grow_held, p0, p1, owned, bind_ok, two, h0, h1]
  erw [b]
  rw [g1, bind_ok]
  rfl

/-! ## 4. The deaths -/

/-- What an order sets on the lots is no part of a sleeve's passing. -/
theorem sleeve_same {held lots l : Inheriting} (same : Same held lots) {sleeve dead : Usize} {deemed : Bool}
    {quote : U64} {x : I64} (h : inheritingBI.pass lots sleeve dead deemed quote = Result.ok (x, l)) :
    ∃ l', inheritingBI.pass held sleeve dead deemed quote = Result.ok (x, l') ∧ Same l' l ∧ l.titles = lots.titles ∧
      l.fx = lots.fx := by
  obtain ⟨day, gains, rows, rfl⟩ := same
  obtain ⟨⟨sl, back⟩, h1, h⟩ := bind_returned h
  obtain ⟨⟨sh, back'⟩, h2, h⟩ := bind_returned h
  obtain ⟨⟨g, i1, s1⟩, h3, h⟩ := bind_returned h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨_, ?_, ⟨day, gains, rows, rfl⟩, rfl, rfl⟩
  show books.lots.Held.Insts.BooksLedgerBequest.pass _ _ _ _ _ _ _ = _
  cases Result.ok_injective h2
  simp [books.lots.Held.Insts.BooksLedgerBequest.pass, h1, h3, lift, alloc.vec.Vec.deref_mut]

theorem pass_loop_same (quote : Array U64 2#usize) (dead : Usize) (deemed : Bool) : ∀ (n : ℕ) (sleeve : Usize) (gains out)
    (held lots l : Inheriting), 2 - sleeve.val = n → Same held lots →
    books.ledger.pass_loop inheritingBI gains lots quote dead deemed sleeve = Result.ok (out, l) →
    ∃ l', books.ledger.pass_loop inheritingBI gains held quote dead deemed sleeve = Result.ok (out, l') ∧ Same l' l ∧
      l.titles = lots.titles ∧ l.fx = lots.fx := by
  intro n
  induction n with
  | zero =>
    intro sleeve gains out held lots l hn same h
    unfold books.ledger.pass_loop at h ⊢
    rw [loop] at h ⊢
    simp only [books.ledger.pass_loop.body] at h ⊢
    rw [ite_eq_right (by scalar_tac), bind_ok] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨held, rfl, same, rfl, rfl⟩
  | succ n ih =>
    intro sleeve gains out held lots l hn same h
    unfold books.ledger.pass_loop at h
    rw [loop] at h
    obtain ⟨c, hb, h⟩ := bind_returned h
    simp only [books.ledger.pass_loop.body] at hb
    rw [ite_eq_left (by scalar_tac)] at hb
    obtain ⟨q, h1, hb⟩ := bind_returned hb
    obtain ⟨⟨gain, lots1⟩, h2, hb⟩ := bind_returned hb
    obtain ⟨gains1, h3, hb⟩ := bind_returned hb
    obtain ⟨j, h4, hb⟩ := bind_returned hb
    obtain rfl := Result.ok_injective hb
    obtain ⟨held1, h2', same1, t1, f1⟩ := sleeve_same same h2
    obtain ⟨j', e, hj⟩ := spec_ok_val (Usize.add_spec (x := sleeve) (y := 1#usize) (by scalar_tac))
    obtain rfl := Result.ok_injective (h4.symm.trans e)
    obtain ⟨l', ran, same', t2, f2⟩ := ih j gains1 out held1 lots1 l (by simp at hj; omega) same1 h
    refine ⟨l', ?_, same', t2.trans t1, f2.trans f1⟩
    have one : books.ledger.pass_loop.body inheritingBI quote dead deemed gains held sleeve =
        Result.ok (.cont (gains1, held1, j)) := by
      simp only [books.ledger.pass_loop.body]
      rw [ite_eq_left (by scalar_tac)]
      have h2' : books.lots.Held.Insts.BooksLedgerBequest.pass inheritBook poolBook held sleeve dead deemed q =
        Result.ok (gain, held1) := h2'
      simp [h1, h2', h3, h4]
    unfold books.ledger.pass_loop at ran ⊢
    rw [loop]
    show Std.bind (books.ledger.pass_loop.body inheritingBI quote dead deemed gains held sleeve) _ = _
    rw [one, bind_ok]
    exact ran

theorem pass_same {held lots l : Inheriting} (same : Same held lots) {who who'} {gains gains'} {month : Usize} {death}
    {quote : Array U64 2#usize} (h : books.ledger.pass inheritingBI who gains lots month death quote = Result.ok (who', gains', l)) :
    ∃ l', books.ledger.pass inheritingBI who gains held month death quote = Result.ok (who', gains', l') ∧ Same l' l ∧
      l.titles = lots.titles ∧ l.fx = lots.fx ∧ who'.last_closed = some month := by
  unfold books.ledger.pass at h ⊢
  cases death with
  | none =>
    cases Result.ok_injective h
    exact ⟨held, rfl, same, rfl, rfl, rfl⟩
  | some e =>
    obtain ⟨a, h1, h⟩ := bind_returned h
    obtain ⟨⟨g, l1⟩, h2, h⟩ := bind_returned h
    obtain ⟨i, h3, h⟩ := bind_returned h
    obtain ⟨w, h4, h⟩ := bind_returned h
    cases Result.ok_injective h
    obtain ⟨l', ran, same', t, f⟩ := pass_loop_same quote _ _ _ 0#usize _ _ held lots _ rfl same h2
    exact ⟨l', by simp [h1, ran, h3, h4], same', t, f, rfl⟩

/-- What `finish_month` looks at that no phase says (see the head of the file), of the state `s` the month's order
leaves and the state `s4` its deaths begin at. -/
structure Asks (C : Run A) (s s4 : St) : Prop where
  small : (dayOf C.terms.calendar C.month).year ≤ U32.max
  living : books.ledger.paid_living s.g.who.died C.told = Result.ok (.Ok ())
  rated : ∀ w ∈ C.told.withdrawals.val, w.1.val < C.terms.withheld.val.length
  titles : C.events.first_death.isSome ∨ C.events.last_death = true → 2 ≤ (dayOf C.terms.calendar C.month).year ∧
    ∀ t ∈ s.lots.titles.val, ∀ i < 2, (t.units.val[i]!).val ≤ books.ledger.WHOLE.val
  first : ∀ dead elects, C.events.first_death = some (dead, elects) → dead.val < 2 ∧
    (C.events.last_death = true → s4.g.who.died.val[0]! = none ∧ s4.g.who.died.val[1]! = none)
  estate : ∀ s5, deathsPhase inheritingBI s4 (C.deaths s4) = Result.ok s5 → C.events.last = true →
    (s5.g.who.died.val[0]! = none ∨ s5.g.who.died.val[1]! = none) → (C.marks s5).isSome

/-- What the month `C` leaves of its close in the state `s`: its month and its exchange rate. -/
def Ended (C : Run A) (s : St) : Prop := s.lots.fx = C.told.closing_fx ∧ s.g.who.last_closed = some C.month

/-- A month's end with no death. -/
theorem ends (C : Run A) (s s' : St) {held : Inheriting} (same : Same held s.lots) (last q lv sc)
    (h : deathPhase inheritingBI (s.stepped (C.quiet s.lots.steps)) (C.quiet s.lots.steps) = Result.ok s') :
    ∃ held', books.ledger.end_month inheritBook poolBook ⟨stateOf s.g, held, last, q, lv, sc⟩ C.terms.calendar C.month none
        C.told.closing_quote C.told.closing_fx = Result.ok (.Ok (), ⟨stateOf s'.g, held', last, q, lv, sc⟩) ∧ Same held' s'.lots ∧
      Ended C s' := by
  obtain ⟨⟨who, gains, lots⟩, hp, hf⟩ := bind_returned h
  obtain ⟨g1, l1⟩ := finish_state hf
  obtain ⟨day, gs, rows, rfl⟩ := same
  obtain ⟨l', ran, same', -, f, m⟩ := pass_same (held := { s.lots with day := day, gains := gs, rows := rows, fx := C.told.closing_fx })
    ⟨day, gs, rows, rfl⟩ hp
  refine ⟨l', ?_, by rw [l1]; exact same', by rw [l1]; exact f, by rw [show s'.g.who = who from congrArg (·.who) g1]; exact m⟩
  rw [Lots.Held.end_month_none]
  have ran : books.ledger.pass inheritingBI (stateOf s.g).who (stateOf s.g).tallies.gains
    { s.lots with day := day, gains := gs, rows := rows, fx := C.told.closing_fx } C.month none C.told.closing_quote = _ := ran
  simp only [ran, bind_ok, g1]
  rfl

/-- A month's end with the death of `dead`. -/
theorem passes (C : Run A) (s s' : St) {held : Inheriting} (same : Same held s.lots) (last q lv sc) (dead : Usize) (two : dead.val < 2)
    (elects : Bool) (after : 2 ≤ (dayOf C.terms.calendar C.month).year) (small : (dayOf C.terms.calendar C.month).year ≤ U32.max)
    (titles : ∀ t ∈ s.lots.titles.val, ∀ i < 2, (t.units.val[i]!).val ≤ books.ledger.WHOLE.val)
    (h : deathPhase inheritingBI (s.stepped (C.death s.lots.titles dead (s.g.who.died.val[1 - dead.val]!).isSome elects))
      (C.death s.lots.titles dead (s.g.who.died.val[1 - dead.val]!).isSome elects) = Result.ok s') :
    ∃ held', books.ledger.end_month inheritBook poolBook ⟨stateOf s.g, held, last, q, lv, sc⟩ C.terms.calendar C.month
        (some (dead, elects)) C.told.closing_quote C.told.closing_fx = Result.ok (.Ok (), ⟨stateOf s'.g, held', last, q, lv, sc⟩) ∧
      Same held' s'.lots ∧ s'.lots.titles = s.lots.titles ∧ Ended C s' := by
  obtain ⟨⟨who, gains, lots⟩, hp, hf⟩ := bind_returned h
  obtain ⟨g1, l1⟩ := finish_state hf
  obtain ⟨day, gs, rows, rfl⟩ := same
  obtain ⟨d, hd, hy, hm, -⟩ := spec_ok_val (day_of_spec C.terms.calendar C.month)
  obtain ⟨r, hs, steps, -, rfl, -⟩ := spec_ok_val (Lots.Held.steps_at_spec s.lots.titles dead two
    (s.g.who.died.val[1 - dead.val]!).isSome (fun t mem => titles t mem _ two) d.year d.month (dayOf C.terms.calendar C.month)
    hy.symm hm.symm rfl after small)
  obtain ⟨l', ran, same', t, f, m⟩ := pass_same (held := { s.lots with
    day := day, gains := gs, rows := rows, fx := C.told.closing_fx, steps := steps }) ⟨day, gs, rows, by
      simp only [MState.stepped, Lots.inheritingSpec, Run.death, Run.date, hd, got_ok, hs, given?_ok, Option.getD_some]⟩ hp
  obtain ⟨out, e, he⟩ := spec_ok_val (Lots.Held.end_month_spec (stateOf s.g) { s.lots with day := day, gains := gs, rows := rows }
    last C.terms.calendar C.month dead two elects C.told.closing_quote C.told.closing_fx hd hs ran)
  refine ⟨l', by rw [e, he, g1]; rfl, by rw [l1]; exact same', by rw [l1, t]; rfl, by rw [l1]; exact f,
    by rw [show s'.g.who = who from congrArg (·.who) g1]; exact m⟩

theorem dies (C : Run A) (s0 s s5 : St) (asks : Asks C s0 s) (kept : s.lots = s0.lots) {held : Inheriting}
    (same : Same held s.lots) (last q lv sc) (h : deathsPhase inheritingBI s (C.deaths s) = Result.ok s5) :
    ∃ held', books.ledger.pass_deaths inheritBook poolBook ⟨stateOf s.g, held, last, q, lv, sc⟩ C.terms.calendar C.month C.events
        C.told.closing_quote C.told.closing_fx = Result.ok (.Ok (), ⟨stateOf s5.g, held', last, q, lv, sc⟩) ∧ Same held' s5.lots ∧ Ended C s5 := by
  have titles := asks.titles
  rw [← kept] at titles
  unfold Run.deaths at h
  simp only at h
  cases hf : C.events.first_death with
  | none =>
    rw [hf] at h
    simp only at h
    cases hl : C.events.last_death with
    | false =>
      rw [hl] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, h1, h⟩ := bind_returned h
      obtain rfl := Result.ok_injective h
      obtain ⟨held', ran, same', e⟩ := ends C s s1 same last q lv sc h1
      refine ⟨held', ?_, same', e⟩
      simp [books.ledger.pass_deaths, hf, hl, ran, core.result.Result.Insts.CoreOpsTry.branch]
    | true =>
      rw [hl] at h
      simp only [↓reduceIte] at h
      obtain ⟨s1, h1, h⟩ := bind_returned h
      obtain rfl := Result.ok_injective h
      obtain ⟨after, titles⟩ := titles (Or.inr hl)
      obtain ⟨held', ran, same', -, e⟩ := passes C s s1 same last q lv sc (Run.living s.g.who.died) (by unfold Run.living; split <;> decide)
        false after asks.small titles h1
      refine ⟨held', ?_, same', e⟩
      obtain ⟨x, y, e⟩ := List.length_eq_two.mp s.g.who.died.property
      have two : Array.index_usize (stateOf s.g).who.died 0#usize = Result.ok x := by simp [stateOf, Array.index_usize, e]
      rcases x with _ | m <;> simp [Run.living, e] at ran <;> simp [books.ledger.pass_deaths, hf, hl, two, ran, core.result.Result.Insts.CoreOpsTry.branch]
  | some p =>
    obtain ⟨dead, elects⟩ := p
    obtain ⟨dlt, alive⟩ := asks.first dead elects hf
    rw [hf] at h
    simp only at h
    obtain ⟨s1, h1, h⟩ := bind_returned h
    obtain ⟨after, titles⟩ := titles (Or.inl (by rw [hf]; rfl))
    obtain ⟨held1, ran1, same1, t1, e1⟩ := passes C s s1 same last q lv sc dead dlt elects after asks.small titles h1
    cases hl : C.events.last_death with
    | false =>
      rw [hl] at h
      obtain rfl := Result.ok_injective h
      refine ⟨held1, ?_, same1, e1⟩
      simp [books.ledger.pass_deaths, hf, hl, ran1, core.result.Result.Insts.CoreOpsTry.branch]
    | true =>
      rw [hl] at h
      simp only [↓reduceIte] at h
      obtain ⟨s2, h2, h⟩ := bind_returned h
      obtain rfl := Result.ok_injective h
      obtain ⟨a0, a1⟩ := alive hl
      have died := TieRows.deathPhase_died h1
      simp only [Run.death, Option.elim] at died
      have died : s1.g.who.died = s.g.who.died.set dead (some C.month) := died
      obtain ⟨x, y, e⟩ := List.length_eq_two.mp s.g.who.died.property
      rw [e] at a0 a1
      have other : (if dead.val = 0 then 1#usize else 0#usize) = Run.living s1.g.who.died ∧
          (s1.g.who.died.val[1 - (Run.living s1.g.who.died).val]!).isSome = true := by
        rw [died]
        simp only [Run.living, Array.set_val_eq, e]
        obtain z | z : dead.val = 0 ∨ dead.val = 1 := by omega
        all_goals simp_all
      have t2 : (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).titles s1.lots =
        (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).titles s.lots := t1
      rw [other.1, ← t2] at h2
      have h2' := h2
      rw [← other.2] at h2'
      obtain ⟨held2, ran2, same2, -, e2⟩ := passes C s1 s2 same1 last q lv sc (Run.living s1.g.who.died) (by unfold Run.living; split <;> decide)
        false after asks.small (by rw [t1]; exact titles) h2'
      refine ⟨held2, ?_, same2, e2⟩
      obtain ⟨x, y, e⟩ := List.length_eq_two.mp s1.g.who.died.property
      have two : Array.index_usize (stateOf s1.g).who.died 0#usize = Result.ok x := by simp [stateOf, Array.index_usize, e]
      rcases x with _ | m <;> simp [Run.living, e] at ran2 <;> simp [books.ledger.pass_deaths, hf, hl, two, ran1, ran2, core.result.Result.Insts.CoreOpsTry.branch]

/-! ## 5. The year's close -/

theorem closes (AI : books.ledger.Engine A) (C : Run A) (s s' : St)
    (estate : C.events.last = true → (s.g.who.died.val[0]! = none ∨ s.g.who.died.val[1]! = none) → (C.marks s).isSome)
    {held : Inheriting} (same : Same held s.lots) (last q lv sc) (h : yearPhase AI C s = Result.ok s') :
    ∃ closed, books.ledger.close_year AI ⟨stateOf s.g, held, last, q, lv, sc⟩ C.terms C.engine C.month C.events.last C.told =
        Result.ok (.Ok closed, ⟨stateOf s'.g, held, last, q, lv, sc⟩) ∧ s'.lots = s.lots ∧
      s'.g.who.last_closed = s.g.who.last_closed := by
  obtain ⟨day, gs, rows, rfl⟩ := same
  obtain ⟨now, hc, h⟩ := bind_returned h
  obtain ⟨x, y, e⟩ := List.length_eq_two.mp s.g.who.died.property
  have i0 : Array.index_usize (stateOf s.g).who.died 0#usize = Result.ok x := by simp [stateOf, Array.index_usize, e]
  have i1 : Array.index_usize (stateOf s.g).who.died 1#usize = Result.ok y := by simp [stateOf, Array.index_usize, e]
  rw [e] at estate
  unfold books.ledger.close_year
  split_ifs at h with due
  · obtain ⟨⟨closed, g1⟩, a1, h⟩ := bind_returned h
    obtain ⟨g2, hs, k⟩ := bind_returned h
    obtain ⟨g3, l3⟩ := keep_state k
    obtain ⟨⟨r, st⟩, b, e1⟩ := bind_returned (accept_ok.mp a1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e1)
    have b : books.ledger.close AI (stateOf s.g) C.engine C.terms.calendar C.month C.told.level C.told.closing_fx (C.marks s) =
      Result.ok (.Ok closed, st) := b
    obtain ⟨-, -, -, -, -, -, -, -, kept, -⟩ := IndexedLaw.close_records AI _ _ _ C.month _ _ _ closed st b
    refine ⟨some closed, ?_, l3, ?_⟩
    rotate_left
    · rw [g3]
      cases hl : C.events.last with
      | false => rw [hl] at hs; obtain rfl := Result.ok_injective hs; exact kept
      | true =>
        rw [hl] at hs
        obtain ⟨⟨_, g4⟩, a2, hs⟩ := bind_returned hs
        obtain rfl := Result.ok_injective hs
        obtain ⟨⟨_, _, _⟩, -, e3⟩ := bind_returned (accept_ok.mp a2)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective e3)
        exact kept
    cases hl : C.events.last with
    | false =>
      have mk : C.marks s = none := by simp [Run.marks, hl]
      rw [hl] at hs due
      obtain rfl := Result.ok_injective hs
      rw [mk] at b
      obtain rfl : now = true := by simpa using due
      rw [g3]
      simp [hc, b, core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    | true =>
      rw [hl] at hs
      obtain ⟨⟨_, g4⟩, a2, hs⟩ := bind_returned hs
      obtain rfl := Result.ok_injective hs
      obtain ⟨⟨r, c, o⟩, b2, e2⟩ := bind_returned (accept_ok.mp a2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e2)
      have b2 : books.ledger.settle_up st.cash st.owing = _ := b2
      rw [g3]
      by_cases alive : x = none ∨ y = none
      · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (estate hl (by simpa using alive))
        rw [hm] at b
        have mk : books.ledger.unrealized s.lots.pair C.told.closing_quote C.told.closing_fx = Result.ok (.Ok m) := by
          have : C.marks s = given? (books.ledger.unrealized s.lots.pair C.told.closing_quote C.told.closing_fx) := by
            unfold Run.marks
            rw [ite_eq_left (by rw [hl, e]; rcases alive with rfl | rfl <;> simp)]
            rfl
          exact given?_some (this.symm.trans hm)
        cases x with
        | none => simp [i0, mk, b, b2, core.result.Result.Insts.CoreOpsTry.branch]; rfl
        | some x =>
          obtain rfl : y = none := by simpa using alive
          simp [i0, i1, mk, b, b2, core.result.Result.Insts.CoreOpsTry.branch]; rfl
      · obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp (fun e => alive (Or.inl e))
        obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.mp (fun e => alive (Or.inr e))
        have mk : C.marks s = none := by simp [Run.marks, e]
        rw [mk] at b
        simp [i0, i1, b, b2, core.result.Result.Insts.CoreOpsTry.branch]; rfl
  · obtain rfl := Result.ok_injective h
    refine ⟨none, ?_, rfl, rfl⟩
    obtain ⟨hl, rfl⟩ : C.events.last = false ∧ now = false := by simpa using due
    simp [hc, hl]

/-! ## 6. The two calls -/

/-- **The ledger `run` holds the state `s`**: its figures are the state's, and its lots are but for what an order
sets before it reads them (`Lots.Same`). -/
def Holds (run : books.ledger.Ledger books.Books) (s : St) : Prop :=
  run.state = stateOf s.g ∧ Same run.held s.lots

/-- **The ledger `run` is at the month `C`**: the one after the last it closed (`ledger::month_at`), at that close's
quotes and exchange rate, with what its schedule says falls in it (`ledger::events_of`). -/
structure At (run : books.ledger.Ledger books.Books) (C : Run A) : Prop where
  month : books.ledger.month_at run.state.who = Result.ok C.month
  quote : run.quote = C.quote
  fx : run.held.fx = C.fx
  events : books.ledger.events_of run.schedule C.month = Result.ok C.events

/-- **`run'` is `run` once the month `C` is closed**: at its closing quotes and exchange rate, on the same
schedule. -/
structure Closed (run run' : books.ledger.Ledger books.Books) (C : Run A) : Prop where
  month : run'.state.who.last_closed = some C.month
  quote : run'.quote = C.told.closing_quote
  fx : run'.held.fx = C.told.closing_fx
  level : run'.level = C.told.level
  schedule : run'.schedule = run.schedule

/-- **`C'` is the month after `C`** on the schedule `sc`: it opens at the quotes and the rate `C` closed at. -/
structure Next (sc : books.ledger.Schedule) (C C' : Run A) : Prop where
  month : C'.month.val = C.month.val + 1
  quote : C'.quote = C.told.closing_quote
  fx : C'.fx = C.told.closing_fx
  events : books.ledger.events_of sc C'.month = Result.ok C'.events

/-- The ledger that closed a month is at the next. -/
theorem Closed.at_next {run run' : books.ledger.Ledger books.Books} {C C' : Run A} (closed : Closed run run' C)
    (next : Next run.schedule C C') : At run' C' where
  month := by
    obtain ⟨m, e, hm⟩ := spec_ok_val (Usize.add_spec (x := C.month) (y := 1#usize) (by have := next.month; scalar_tac))
    obtain rfl : m = C'.month := UScalar.eq_of_val_eq (by rw [hm, next.month]; rfl)
    simp [books.ledger.month_at, closed.month, e]
  quote := closed.quote.trans next.quote.symm
  fx := closed.fx.trans next.fx.symm
  events := by rw [closed.schedule]; exact next.events

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The deaths a run states fall in months still to come, in turn** (`ledger::state_deaths`): accepted, the first is
an owner's while both live, no earlier than the month the run is at, and the last no earlier than it nor than the
first, while an owner lives; what else is scheduled stays. Refused, the schedule stays. -/
theorem state_deaths_spec (who : books.ledger.Who) (sc : books.ledger.Schedule) (first : Option books.ledger.FirstDeath)
    (last : Option Usize) {next : Usize} (at_ : books.ledger.month_at who = Result.ok next) :
    books.ledger.state_deaths who sc first last ⦃ out => (out.1 ≠ .Ok () → out.2 = sc) ∧ (out.1 = .Ok () →
      out.2 = { sc with first, last } ∧ (who.died.val[0]! = none ∨ who.died.val[1]! = none) ∧
      (∀ e, first = some e → e.dead.val < 2 ∧ who.died.val[0]! = none ∧ who.died.val[1]! = none ∧ next.val ≤ e.month.val) ∧
      ∀ m, last = some m → next.val ≤ m.val ∧ ∀ e, first = some e → e.month.val ≤ m.val) ⦄ := by
  obtain ⟨x, y, e⟩ := List.length_eq_two.mp who.died.property
  have i0 : Array.index_usize who.died 0#usize = Result.ok x := by simp [Array.index_usize, e]
  have i1 : Array.index_usize who.died 1#usize = Result.ok y := by simp [Array.index_usize, e]
  unfold books.ledger.state_deaths
  rw [at_, e]
  rcases x with _ | x <;> rcases y with _ | y <;> rcases first with _ | f <;> rcases last with _ | l <;>
    simp [i0, i1] <;> split_ifs <;> simp <;> scalar_tac

/-- **`ledger::begin_month` is the month's start** (`beginPhase`), and says what cash the month needs of the state
it leaves (`cash_needed_spec`). -/
theorem begins (AI : books.ledger.Engine A) (C : Run A) (s s0 : St) (h : beginPhase AI C s s.lots.fx = Result.ok s0)
    {run : books.ledger.Ledger books.Books} (holds : Holds run s) (at_ : At run C) :
    ∃ run0, Holds run0 s0 ∧ At run0 C ∧ run0.schedule = run.schedule ∧ ∀ (asked : Array U64 3#usize) (expected : I64),
      books.ledger.begin_month AI run C.terms C.engine asked expected = (do
        let needed ← books.ledger.cash_needed (stateOf s0.g) (BeginMonth.monthOf C.terms.calendar C.month) asked expected
        Result.ok (needed, run0)) := by
  obtain ⟨state, held, last, q, lv, sc⟩ := run
  obtain ⟨month, quote, rate, events⟩ := at_
  obtain ⟨rfl, same⟩ : state = stateOf s.g ∧ Same held s.lots := holds
  obtain ⟨⟨_, g1⟩, a1, k⟩ := bind_returned h
  obtain ⟨g2, l2⟩ := keep_state k
  obtain ⟨⟨r, st⟩, b, e1⟩ := bind_returned (accept_ok.mp a1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e1)
  have b : books.ledger.estimate_ahead AI (stateOf s.g) C.engine C.terms.calendar C.month s.lots.fx = Result.ok (.Ok _, st) := b
  have who : st.who = s.g.who := (congrArg (·.who) (BeginMonth.begin_only (accept_ok.mp a1)))
  refine ⟨⟨st, held, last, q, lv, sc⟩, ⟨by rw [g2]; rfl, by rw [l2]; exact same⟩, ⟨by rw [← month]; exact congrArg _ who, quote, rate, events⟩,
    rfl, fun asked expected => ?_⟩
  obtain ⟨day, gs, rows, rfl⟩ := same
  rw [g2]
  have month : books.ledger.month_at (stateOf s.g).who = _ := month
  simp [books.ledger.begin_month, month, b, core.result.Result.Insts.CoreOpsTry.branch, BeginMonth.month_of_eq]
  rfl

theorem cash_read (accounts : alloc.vec.Vec books.postings.Account) :
    books.ledger.cash_of accounts ⦃ out => out.val = accounts.val.map (·.cash) ⦄ := by
  unfold books.ledger.cash_of books.ledger.cash_of_loop
  apply loop.spec_decr_nat (measure := fun (_, a) => accounts.length - a.val)
    (inv := fun (out, a) => a.val ≤ accounts.length ∧ out.val = (accounts.val.take a.val).map (·.cash))
  · rintro ⟨out, a⟩ ⟨le, so⟩
    unfold books.ledger.cash_of_loop.body
    simp only
    split_ifs with lt
    · have lt' : a.val < accounts.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step with alloc.vec.Vec.push_spec _ _ (by rw [so]; simp; scalar_tac) as ⟨out', hu⟩
      step as ⟨a', ha⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hu, ha, so, List.take_add_one, List.getElem?_eq_getElem lt', List.map_append, hx]
      rfl
    · have e : a.val = accounts.val.length := by scalar_tac
      simpa [e] using so
  · exact ⟨Nat.zero_le _, rfl⟩

/-- The month from the owners' pay to the year's close. -/
theorem closes_month (AI : books.ledger.Engine A) (C : Run A) (s s4 s' : St) {spent : books.ledger.Spent}
    (settled : settlePhase C s = Result.ok (spent, s4)) (closed : closePhase inheritingBI AI C s4 = Result.ok s')
    (asks : Asks C s s4) {held : Inheriting} (same : Same held s.lots) (last lv sc) :
    books.ledger.events_of sc C.month = Result.ok C.events →
    ∃ rest held', books.ledger.close_month inheritBook poolBook AI ⟨stateOf s.g, held, last, C.quote, lv, sc⟩ C.terms C.engine C.month
        C.fx C.told = Result.ok (.Ok rest, ⟨stateOf s'.g, held', last, C.told.closing_quote, C.told.level, sc⟩) ∧ rest.spent = spent ∧
      Same held' s'.lots ∧ Ended C s' := by
  intro events
  obtain ⟨s3, credits, paid, l3, grew⟩ := receives C s s4 settled asks.living
  obtain ⟨grown, l4⟩ := grows C s3 s4 grew (held := held) (by rw [l3]; exact same) last C.quote lv sc
  obtain ⟨s5, passed, year⟩ := bind_returned closed
  obtain ⟨held', dead, same', fx, month⟩ := dies C s s4 s5 asks (l4.trans l3) (held := held) (by rw [l4, l3]; exact same) last C.quote lv sc passed
  obtain ⟨done, ended, l6, kept⟩ := closes AI C s5 s' (asks.estate s5 passed) same' last C.quote lv sc year
  obtain ⟨b, hb, eb⟩ := spec_ok_val (SettleUp.left_over_val (stateOf s5.g).owing.before)
  obtain ⟨t, ht, et⟩ := spec_ok_val (SettleUp.left_over_val (stateOf s5.g).owing.this)
  have b0 := SettleUp.leftOverV_bounds (stateOf s5.g).owing.before
  have b1 := SettleUp.leftOverV_bounds (stateOf s5.g).owing.this
  obtain ⟨u, hu, eu⟩ := spec_ok_val (I128.add_spec (x := b) (y := t) (by scalar_tac) (by scalar_tac))
  have wide := Year.i128_of_i64 (stateOf s5.g).cash.bill
  obtain ⟨p, hp, -⟩ := spec_ok_val (I128.add_spec (x := IScalar.cast .I128 (stateOf s5.g).cash.bill) (y := u)
    (by scalar_tac) (by scalar_tac))
  refine ⟨⟨credits, spent, p, done⟩, held', ?_, rfl, by rw [l6]; exact same', by rw [l6]; exact fx, kept.trans month⟩
  simp [books.ledger.close_month, events, paid, grown, dead, hb, ht, hu, hp, ended, lift,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- **`ledger::finish_month` is the month's order, its settlement and its close** (`Ran`): where those ran from `s0`
to `s'`, on a ledger that holds `s0` it accepts, says what was paid (`spent`), and leaves a ledger that holds
`s'`. -/
theorem finishes (AI : books.ledger.Engine A) (C : Run A) (s0 s3 s4 s' : St) {spent : books.ledger.Spent}
    (traded : tradePhase inheritingLots C s0 = Result.ok s3) (settled : settlePhase C s3 = Result.ok (spent, s4))
    (closed : closePhase inheritingBI AI C s4 = Result.ok s') (asks : Asks C s3 s4)
    {run : books.ledger.Ledger books.Books} (holds : Holds run s0) (at_ : At run C) :
    ∃ done run', books.ledger.finish_month saleBook poolBook intake inheritBook AI run C.terms C.engine C.told =
        Result.ok (.Ok done, run') ∧ done.rest.spent = spent ∧ Holds run' s' ∧ Closed run run' C := by
  obtain ⟨state, held, last, q, lv, sc⟩ := run
  obtain ⟨month, quote, rate, events⟩ := at_
  obtain rfl : q = C.quote := quote
  have rate : held.fx = C.fx := rate
  obtain ⟨rfl, same⟩ : state = stateOf s0.g ∧ Same held s0.lots := holds
  unfold books.ledger.finish_month
  unfold tradePhase at traded
  cases ho : C.told.order with
  | none =>
    rw [ho] at traded
    obtain ⟨cash, hcash, -⟩ := spec_ok_val (cash_read (stateOf s0.g).cash.accounts)
    obtain ⟨out, drew, l3⟩ := withdraws C s0 s3 asks.rated traded
    obtain ⟨rest, held', ran, paid, same', fx, closed⟩ := closes_month AI C s3 s4 s' settled closed asks (held := held)
      (by rw [l3]; exact same) last lv sc events
    refine ⟨⟨none, cash, out, rest⟩, ⟨stateOf s'.g, held', last, C.told.closing_quote, C.told.level, sc⟩, ?_, paid, ⟨rfl, same'⟩,
      closed, rfl, same'.fx.trans fx, rfl, rfl⟩
    rw [← rate] at ran
    simp [month, hcash, drew, ran, core.result.Result.Insts.CoreOpsTry.branch]
  | some order =>
    rw [ho] at traded
    obtain ⟨⟨ex, s1⟩, a1, traded⟩ := bind_returned traded
    obtain ⟨⟨r, cash1, who1, lots1⟩, hx, hf⟩ := bind_returned (accept_ok.mp a1)
    obtain ⟨s2, fin, e⟩ := bind_returned hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
    obtain ⟨g1, l1⟩ := finish_state fin
    obtain ⟨day, gs, rows, rfl⟩ := same
    obtain ⟨⟨r', run1⟩, hc, rows', bought, e, -⟩ := spec_ok_val (Lots.Held.carry_out_spec (stateOf s0.g)
      { s0.lots with day := day, gains := gs, rows := rows } last C.terms.calendar C.terms.taxable C.month C.quote
      C.fx order asks.small (r := .Ok ex) (cash := cash1) (who := who1) (lots := lots1) fun d hd => by
        obtain rfl : d = C.day := UScalar.eq_of_val_eq (hd.trans (Lots.Held.run_day C asks.small).symm)
        exact hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hc : books.ledger.carry_out saleBook poolBook intake
      ⟨stateOf s0.g, { s0.lots with day := day, gains := gs, rows := rows }, last, C.quote, lv, sc⟩ C.terms.calendar C.terms.taxable C.month C.quote
      C.fx order = Result.ok (.Ok ex, ⟨stateOf s2.g, { lots1 with rows := rows' }, bought, C.quote, lv, sc⟩) := hc.trans (by rw [g1]; rfl)
    obtain ⟨cash, hcash, -⟩ := spec_ok_val (cash_read (stateOf s2.g).cash.accounts)
    obtain ⟨out, drew, l3⟩ := withdraws C s2 s3 asks.rated traded
    obtain ⟨rest, held', ran, paid, same', fx, closed⟩ := closes_month AI C s3 s4 s' settled closed asks
      (held := { lots1 with rows := rows' }) (by rw [l3, l1]; exact ⟨_, _, _, rfl⟩) bought lv sc events
    refine ⟨⟨some ex, cash, out, rest⟩, ⟨stateOf s'.g, held', bought, C.told.closing_quote, C.told.level, sc⟩, ?_, paid, ⟨rfl, same'⟩,
      closed, rfl, same'.fx.trans fx, rfl, rfl⟩
    rw [← rate] at ran hc
    simp [month, hc, hcash, drew, ran, core.result.Result.Insts.CoreOpsTry.branch]

variable [FinEnum J] [FinEnum P]

/-- **The simulator's month**: `ledger::begin_month`, whatever spending is asked and income expected, then
`ledger::finish_month` with what the month is told, take the ledger `run` to `run'`. -/
def Called (AI : books.ledger.Engine A) (C : Run A) (run run' : books.ledger.Ledger books.Books) : Prop :=
  ∃ run0 done, (∀ asked expected, ∃ needed,
      books.ledger.begin_month AI run C.terms C.engine asked expected = Result.ok (needed, run0)) ∧
    books.ledger.finish_month saleBook poolBook intake inheritBook AI run0 C.terms C.engine C.told =
      Result.ok (.Ok done, run')

omit [FinEnum J] [FinEnum P] in
/-- **A month that ran is the simulator's two calls**, on any ledger that holds the state it ran from. -/
theorem month_called {AI : books.ledger.Engine A} {C : Run A} {s s' : St} (ran : TieAny.Ran inheritingLots Rl pool AI C s s')
    (asks : ∀ s0 s3 s4 spent, beginPhase AI C s s.lots.fx = Result.ok s0 → tradePhase inheritingLots C s0 = Result.ok s3 →
      settlePhase C s3 = Result.ok (spent, s4) → Asks C s3 s4)
    {run : books.ledger.Ledger books.Books} (holds : Holds run s) (at_ : At run C) :
    ∃ run', Called AI C run run' ∧ Holds run' s' ∧ Closed run run' C := by
  obtain ⟨s0, s3, s4, spent, began, traded, settled, closed⟩ := ran
  obtain ⟨run0, holds0, at0, same, begun⟩ := begins AI C s s0 began holds at_
  obtain ⟨done, run', finished, -, holds', closed⟩ := finishes AI C s0 s3 s4 s' traded settled closed
    (asks s0 s3 s4 spent began traded settled) holds0 at0
  refine ⟨run', ⟨run0, done, fun asked expected => ?_, finished⟩, holds', { closed with schedule := closed.schedule.trans same }⟩
  obtain ⟨needed, e, -⟩ := spec_ok_val (cash_needed_spec (stateOf s0.g) (BeginMonth.monthOf C.terms.calendar C.month) asked expected)
  exact ⟨needed, by rw [begun, e, bind_ok]⟩

omit [FinEnum J] [FinEnum P] in
/-- **A run of months is the simulator's calls**: from the ledger `ledger::open` gives, with the deaths and the end
the schedule `sc` states, the two calls of each month in turn, to a ledger that holds the state the months ran to.
The first month is the opening's, at a dollar a share and the opening's rate; each other opens where the one before
it closed (`Next`). -/
theorem months_called {AI : books.ledger.Engine A} {Cs : ℕ → Run A} {o : books.ledger.Opening}
    {S : ℕ → MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool)} (opened : TieOpen.Opened o (S 0)) (n : ℕ)
    (sc : books.ledger.Schedule) (month : (Cs 0).month = 0#usize) (died : (S 0).g.who.last_closed = none)
    (quote : (Cs 0).quote = Lots.Held.par) (fx : (Cs 0).fx = (S 0).lots.fx)
    (events : books.ledger.events_of sc 0#usize = Result.ok (Cs 0).events) (next : ∀ i, i + 1 < n → Next sc (Cs i) (Cs (i + 1)))
    (ran : ∀ i < n, TieAny.Ran inheritingLots Rl pool AI (Cs i) (S i) (S (i + 1)))
    (asks : ∀ i < n, ∀ s0 s3 s4 spent, beginPhase AI (Cs i) (S i) (S i).lots.fx = Result.ok s0 →
      tradePhase inheritingLots (Cs i) s0 = Result.ok s3 → settlePhase (Cs i) s3 = Result.ok (spent, s4) → Asks (Cs i) s3 s4) :
    ∃ (run : books.ledger.Ledger books.Books) (runs : ℕ → books.ledger.Ledger books.Books),
      books.ledger.open ofBooks poolBook intake o = Result.ok (.Ok run) ∧ runs 0 = { run with schedule := sc } ∧
      (∀ i < n, Called AI (Cs i) (runs i) (runs (i + 1))) ∧ Holds (runs n) (S n) := by
  obtain ⟨held, bought, e, same⟩ := opened
  suffices all : ∀ m ≤ n, ∃ runs : ℕ → books.ledger.Ledger books.Books,
      runs 0 = ⟨stateOf (S 0).g, held, bought, Lots.Held.par, Lots.Held.opens, sc⟩ ∧ (∀ i < m, Called AI (Cs i) (runs i) (runs (i + 1))) ∧
        Holds (runs m) (S m) ∧ (runs m).schedule = sc ∧ (m < n → At (runs m) (Cs m)) by
    obtain ⟨runs, first, called, holds, -⟩ := all n le_rfl
    exact ⟨_, runs, e, first, called, holds⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), ⟨rfl, same⟩, rfl, fun _ =>
      ⟨by rw [month]; simp [books.ledger.month_at, stateOf, died], quote.symm, same.fx.trans fx.symm, by rw [month]; exact events⟩⟩
  | succ m ih =>
    intro le
    obtain ⟨runs, first, all, holds, sched, at_⟩ := ih (by omega)
    obtain ⟨run', called, holds', closed⟩ := month_called (ran m le) (asks m le) holds (at_ le)
    refine ⟨fun i => if i ≤ m then runs i else run', by simpa using first, fun i hi => ?_, by simpa using holds',
      by simpa using closed.schedule.trans sched, fun lt => by simpa using closed.at_next (by rw [sched]; exact next m lt)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · simpa only [show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceIte] using all i h
    · simpa using called

end Phases

end Merrillfront.Simulator.Ledger.FinishMonth

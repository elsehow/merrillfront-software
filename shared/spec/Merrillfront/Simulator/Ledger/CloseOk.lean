module

public import Merrillfront.Simulator.Ledger.IndexedLaw

/-!
# The year's close returns

`ledger::close` assesses the year (`ledger::assess_year`, the household's return, and of an estate
the estate's) and records the close. It returns a close, not a refusal, when the year's withholding
toward each country fits `u64` (`Closes.withheldV`) and each amount it makes nominal at the year's price
level fits `i64`: the tax due of each country and both together, the gains and each country's base of
the next year's instalments, and of an estate the estate's tax due of each country (`close_ok`). It
reads nothing else of the ledger's tax. It asks an estate's tax only when it is given the estate's
marks, and only of the gains it then passes, the year's with the marks added (`Deemed`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.CloseOk

open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Closes

/-- An amount, in real cents, is nominal at the price level `level` within `i64`. -/
def Nominal (level : ℕ) (x : ℤ) : Prop := (nominalV x level).isSome

/-- Each country's tax due is nominal at `level` within `i64`. -/
def DueFits (t : books.ledger.Tax) (level : ℕ) : Prop :=
  ∀ du dc : I64, t.due.val = [du, dc] → Nominal level du.val ∧ Nominal level dc.val

/-- **What the close makes nominal of the household's tax fits `i64`**: each country's tax due and both
together, the gains, and each country's base of the next year's instalments. -/
def Fits (t : books.ledger.Tax) (level : ℕ) : Prop :=
  DueFits t level ∧
    (∀ du dc : I64, t.due.val = [du, dc] → Nominal level (clampV (du.val + dc.val))) ∧
    Nominal level t.gains.val ∧
    ∀ bu bc : U64, t.base.val = [bu, bc] →
      Nominal level (UScalar.hcast .I64 bu).val ∧ Nominal level (UScalar.hcast .I64 bc).val

theorem make_ix0 {α : Type} (a b : α) (h : [a, b].length = (2#usize).val) :
    (Array.make 2#usize [a, b] h).index_usize 0#usize = Result.ok a := Figures.ix0 _ rfl

theorem make_ix1 {α : Type} (a b : α) (h : [a, b].length = (2#usize).val) :
    (Array.make 2#usize [a, b] h).index_usize 1#usize = Result.ok b := Figures.ix1 _ rfl

theorem left_ok {t : books.ledger.Tax} {level : U64} {withheld : Array U64 2#usize}
    (f : DueFits t level.val) : ∃ v, books.ledger.left_of t withheld level = Result.ok (.Ok v) := by
  obtain ⟨du, dc, hd⟩ := Figures.arr2v t.due
  obtain ⟨wu, wc, hw⟩ := Figures.arr2v withheld
  obtain ⟨fu, fc⟩ := f du dc hd
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp fu
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp fc
  obtain ⟨r, hr, g⟩ := Journal.ok_of_spec (left_of_spec t withheld level du dc hd wu wc hw)
  have e : leftV du.val dc.val wu.val wc.val level.val = some (Year.dueP u wu.val, Year.dueP c wc.val) := by
    simp [leftV, hu, hc]
  rw [e] at g
  cases r with
  | Ok v => exact ⟨v, hr⟩
  | Err e => cases e <;> simp [Year.Got] at g

theorem nominal_ok {x : I64} {level : U64} (h : Nominal level.val x.val) :
    ∃ v : I64, books.ledger.nominal x level = Result.ok (.Ok v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨r, hr, g⟩ := Journal.ok_of_spec (nominal_spec x level)
  rw [hn] at g
  cases r with
  | Ok v => exact ⟨v, hr⟩
  | Err e => cases e <;> simp [Year.Got] at g

/-- **The gains an estate is assessed on**: the year's, `gains`, with each owner's Canadian gain on a
deemed disposition, `marks`, added to their Canadian net and held to `i64`. It determines `deemed`. -/
def Deemed (gains : Array (Array I64 3#usize) 2#usize) (marks : Array I64 2#usize)
    (deemed : Array (Array I64 3#usize) 2#usize) : Prop :=
  ∀ i j, Year.cell deemed i j =
    if i < 2 ∧ j = 2 then clampV (Year.cell gains i 2 + (marks.val[i]!).val) else Year.cell gains i j

/-- **The year's close returns a close.** With the ledger's tax of the household fitting as `Fits`
says and, if the close is given an estate's marks, of the estate on the gains they make (`Deemed`) as
`DueFits` says, at the year's price level, the year's withholding toward each
country fitting `u64` and the month before the last: `ledger::close` returns a close. -/
theorem close_ok {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State) (a : A)
    (c : books.ledger.Calendar) (month : Usize) (level fx : U64) (marks : Option (Array I64 2#usize))
    (live : books.ledger.assess_year AI a c st month false st.tallies.gains fx
      ⦃ r => ∃ t, r = .Ok t ∧ Fits t st.tallies.level.val ⦄)
    (dying : ∀ mk, marks = some mk → ∀ g, Deemed st.tallies.gains mk g →
      books.ledger.assess_year AI a c st month true g fx ⦃ r => ∃ t, r = .Ok t ∧ DueFits t st.tallies.level.val ⦄)
    (hw : (withheldV (Figures.rowsOf st.annual.withheld)).isSome)
    (hm : month.val < Usize.max) :
    books.ledger.close AI st a c month level fx marks ⦃ r => ∃ c, r.1 = .Ok c ⦄ := by
  unfold books.ledger.close
  apply WP.spec_bind live
  rintro _ ⟨t, rfl, ft⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨du, dc, hd⟩ := Figures.arr2v t.due
  obtain ⟨bu, bc, hb⟩ := Figures.arr2v t.base
  obtain ⟨⟨w0, w1⟩, hwv⟩ := Option.isSome_iff_exists.mp hw
  apply WP.spec_bind (withheld_toward_spec st.annual)
  intro r hr
  rw [hwv] at hr
  rcases r with wv | e
  swap
  · cases e <;> simp [Year.Got] at hr
  have b0 := du.hBounds
  have b1 := dc.hBounds
  simp only [bind_ok, us_eq, canada_eq, Figures.ix0 _ hd,
    Figures.ix1 _ hd, Figures.ix0 _ hb, Figures.ix1 _ hb, lift]
  have c0 := Year.i128_of_i64 du
  have c1 := Year.i128_of_i64 dc
  step as ⟨i4, hi4⟩
  step with Year.clamp_spec as ⟨i5, hi5⟩
  have n1 : Nominal st.tallies.level.val i5.val := by
    rw [hi5, hi4, c0, c1]; exact ft.2.1 du dc hd
  obtain ⟨v1, hv1⟩ := nominal_ok n1
  obtain ⟨v2, hv2⟩ := left_ok (withheld := wv) ft.1
  simp only [hv1, hv2, bind_ok]
  obtain ⟨l0, l1, hl⟩ := Figures.arr2v v2
  have b2 := l0.hBounds
  have b3 := l1.hBounds
  have c2 := Year.i128_of_i64 l0
  have c3 := Year.i128_of_i64 l1
  simp only [Figures.ix0 _ hl, Figures.ix1 _ hl, bind_ok]
  step as ⟨i10, hi10⟩
  step with Year.clamp_spec as ⟨rem, hrem⟩
  obtain ⟨v3, hv3⟩ := nominal_ok ft.2.2.1
  obtain ⟨fb0, fb1⟩ := ft.2.2.2 bu bc hb
  obtain ⟨v4, hv4⟩ := nominal_ok fb0
  obtain ⟨v5, hv5⟩ := nominal_ok fb1
  simp only [hv3, hv4, hv5, bind_ok]
  rcases marks with _ | mk
  · dsimp only
    simp only [make_ix0, make_ix1, bind_ok]
    by_cases e1 : v4 < 0#i64 <;> simp only [e1, ↓reduceIte, bind_ok] <;>
      by_cases e2 : v5 < 0#i64 <;> simp only [e2, ↓reduceIte, bind_ok] <;>
      apply WP.spec_bind (Year.clear_spec _ _) <;> rintro ⟨d, a7⟩ _ <;> step as ⟨i19, _⟩ <;> exact ⟨_, rfl⟩
  · dsimp only
    obtain ⟨m0, m1, hmk⟩ := Figures.arr2v mk
    simp only [Figures.ix0 _ hmk, Figures.ix1 _ hmk, bind_ok]
    apply WP.spec_bind (Year.add_canadian_spec _ 0#usize m0 (by decide))
    intro g1 hg1
    apply WP.spec_bind (Year.add_canadian_spec _ 1#usize m1 (by decide))
    intro g2 hg2
    have deemed : Deemed st.tallies.gains mk g2 := by
      intro i j
      rw [hg2 i j, hg1 i j, hg1 _ 2]
      simp only [hmk, show ((0#usize : Usize).val) = 0 from rfl, show ((1#usize : Usize).val) = 1 from rfl]
      by_cases hj : j = 2
      · subst hj
        rcases i with _ | _ | i <;> simp
      · simp [hj]
    apply WP.spec_bind (dying mk rfl g2 deemed)
    rintro _ ⟨td, rfl, fd⟩
    obtain ⟨v6, hv6⟩ := left_ok (withheld := wv) fd
    simp only [hv6, bind_ok]
    obtain ⟨p0, p1, hp⟩ := Figures.arr2v st.owing.this.demanded
    obtain ⟨e0, e1, he⟩ := Figures.arr2v v6
    have bp0 := p0.hBounds
    have bp1 := p1.hBounds
    have be0 := e0.hBounds
    have be1 := e1.hBounds
    have cp0 := Year.i128_of_u64 p0
    have cp1 := Year.i128_of_u64 p1
    have ce0 := Year.i128_of_i64 e0
    have ce1 := Year.i128_of_i64 e1
    simp only [Figures.ix0 _ hp, Figures.ix1 _ hp, Figures.ix0 _ he, Figures.ix1 _ he, bind_ok]
    step as ⟨paid, hpaid⟩
    step as ⟨i25, hi25⟩
    step as ⟨i26, hi26⟩
    step with Year.clamp_spec as ⟨i27, _⟩
    simp only [make_ix0, make_ix1, bind_ok]
    by_cases e1 : v4 < 0#i64 <;> simp only [e1, ↓reduceIte, bind_ok] <;>
      by_cases e2 : v5 < 0#i64 <;> simp only [e2, ↓reduceIte, bind_ok] <;>
      apply WP.spec_bind (Year.clear_spec _ _) <;> rintro ⟨d, a7⟩ _ <;> step as ⟨i32, _⟩ <;> exact ⟨_, rfl⟩

variable {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The ledger state of the ghost, as the year's close reads it. -/
def stateOf (g : Journal.Ghost J P Sec W N) : books.ledger.State :=
  ⟨g.cash, g.tallies, g.who, g.pay, g.annual, g.owing, g.estimate⟩

/-- **The taxes the ledger assesses fit the close**, at the ghost `g`, in the month `m` of the calendar `c`, the exchange rate `fx` and the estate's
marks the close is given, if any: the tax of the household returns and fits as `Fits` says, and, if there
are marks, that of the estate on the gains they make of the year's (`Deemed`) returns and fits as
`DueFits` says, at the year's price level. A close given no marks asks nothing of an estate. -/
def Assesses {A : Type} (AI : books.ledger.Engine A) (g : Journal.Ghost J P Sec W N) (a : A)
    (c : books.ledger.Calendar) (m : Usize) (fx : U64)
    (marks : Option (Array I64 2#usize)) : Prop :=
  books.ledger.assess_year AI a c (stateOf g) m false g.tallies.gains fx
      ⦃ r => ∃ t, r = .Ok t ∧ Fits t g.tallies.level.val ⦄ ∧
    ∀ mk, marks = some mk → ∀ gains, Deemed g.tallies.gains mk gains →
      books.ledger.assess_year AI a c (stateOf g) m true gains fx ⦃ r => ∃ t, r = .Ok t ∧ DueFits t g.tallies.level.val ⦄

/-- **The year's close on the ghost returns a close** when the ledger's taxes fit it (`Assesses`),
the year's withholding toward each country fits `u64` and the month is before the last. -/
theorem ghost_close_ok {A : Type} (AI : books.ledger.Engine A) (g : Journal.Ghost J P Sec W N) (a : A)
    (c : books.ledger.Calendar) (month : Usize) (level fx : U64) (marks : Option (Array I64 2#usize)) (hA : Assesses AI g a c month fx marks)
    (hw : (withheldV (Figures.rowsOf g.annual.withheld)).isSome) (hm : month.val < Usize.max) :
    ∃ closed g', Journal.Ghost.close AI g a c month level fx marks =
      Result.ok (core.result.Result.Ok closed, g') := by
  obtain ⟨⟨r, st'⟩, hc, cl, hr⟩ := Journal.ok_of_spec (close_ok AI (stateOf g) a c month level fx marks hA.1 hA.2 hw hm)
  simp only at hr
  subst hr
  refine ⟨cl, ?_⟩
  unfold Journal.Ghost.close
  rw [show (⟨g.cash, g.tallies, g.who, g.pay, g.annual, g.owing, g.estimate⟩ : books.ledger.State) = stateOf g from rfl, hc]
  simp only [bind_ok]
  exact ⟨_, rfl⟩

end Merrillfront.Simulator.Ledger.CloseOk

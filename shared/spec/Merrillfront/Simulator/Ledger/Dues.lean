module

public import Merrillfront.Simulator.Ledger.Closes

/-!
# The tax that falls due returns

`ledger.post_dues` and `ledger.settle_up` never fail: every sum they form fits `i128`. Each
instalment is a share of a `u64` base, at most four of them to a country, so a country's fresh dues
are at most a few times `2^64`; each balance is an `i64` less a `u64`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Dues

open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal

/-- **Nothing of the ledger's tax owing can fall due**: neither tax year it keeps is closed, and neither
has a base for instalments, so no instalment and no balance falls due in any month. The ledger's tax
owing is so from an opening until it closes a year. The months with a close, and the months after one,
are where the tax owing must stand for the household's assessed tax instead. -/
structure OwingQuiet (o : books.ledger.Owing) : Prop where
  before_open : o.before.closed = none
  this_open : o.this.closed = none
  before_base : ∀ x ∈ o.before.base.val, x.val = 0
  this_base : ∀ x ∈ o.this.base.val, x.val = 0

theorem share_of_spec (share base : U64) :
    books.paying.share_of share base ⦃ _ => True ⦄ := by
  unfold books.paying.share_of
  simp only [lift, bind_ok]
  have h1 := Year.up128 share
  have h2 := Year.up128 base
  have hs : share.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb : base.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have : share.val * base.val ≤ U128.max := by
    have := Nat.mul_le_mul hs hb
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    omega
  step*

attribute [local step] share_of_spec

theorem instalments_loop_spec (a : Array U64 2#usize) (a1 : Array books.paying.Instalment 4#usize)
    (country : Usize) (hc : country.val < 2) (next : Bool) (month : U32) (credited : I128)
    (hcr : 0 ≤ credited.val) (shares total : I128) (i : Usize) (hi : i.val ≤ 4)
    (hs : 0 ≤ shares.val ∧ shares.val ≤ i.val * 2 ^ 64)
    (ht : 0 ≤ total.val ∧ total.val ≤ i.val * 2 ^ 67) :
    books.ledger.instalments_loop a a1 country next month credited shares total i ⦃ r =>
      0 ≤ r.val ∧ r.val ≤ 2 ^ 69 ⦄ := by
  unfold books.ledger.instalments_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 4 - i.val)
    (inv := fun (s, t, i) => i.val ≤ 4 ∧ 0 ≤ s.val ∧ s.val ≤ i.val * 2 ^ 64 ∧
      0 ≤ t.val ∧ t.val ≤ i.val * 2 ^ 67)
  · rintro ⟨s, t, j⟩ ⟨hj, hs0, hs1, ht0, ht1⟩
    simp only [books.ledger.instalments_loop.body]
    split
    · have hj' : j.val < 4 := by scalar_tac
      step as ⟨instalment, _⟩
      step as ⟨i1, _⟩
      step as ⟨i2⟩
      have hi2 : i2.val ≤ 2 ^ 64 - 1 := by scalar_tac
      simp only [lift, bind_ok]
      have hi3 := Year.i128_of_u64 i2
      step as ⟨shares1, hsh⟩
      rw [hi3] at hsh
      have hj1 : (j.val + 1) * 2 ^ 64 = j.val * 2 ^ 64 + 2 ^ 64 := by ring
      have hj2 : (j.val + 1) * 2 ^ 67 = j.val * 2 ^ 67 + 2 ^ 67 := by ring
      by_cases hn : instalment.day.next = next <;> by_cases hm : instalment.day.month = month <;>
        by_cases hg : shares1 > credited <;> simp only [hn, hm, hg, ite_true, ite_false, bind_ok]
      · have hg' : credited.val < shares1.val := hg
        step as ⟨i4, hi4⟩
        step as ⟨t2, ht2⟩
        step as ⟨k, hk⟩
        have hk' : k.val = j.val + 1 := by rw [hk]
        refine ⟨by omega, by omega, ?_, by omega, ?_, by omega⟩
        · rw [hk']; omega
        · rw [hk']; omega
      all_goals
        step as ⟨k, hk⟩
        have hk' : k.val = j.val + 1 := by rw [hk]
        refine ⟨by omega, by omega, ?_, by omega, ?_, by omega⟩
        · rw [hk']; omega
        · rw [hk']; omega
    · have : j.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨ht0, by rw [this] at ht1; omega⟩
  · simp only
    exact ⟨hi, hs.1, hs.2, ht.1, ht.2⟩

theorem instalments_spec (dues : books.ledger.Dues) (law : books.paying.Paying) (country : Usize)
    (hc : country.val < 2) (next : Bool) (month : U32) (withheld : U64) :
    books.ledger.instalments dues law country next month withheld ⦃ r =>
      0 ≤ r.1.val ∧ r.1.val ≤ 2 ^ 69 ⦄ := by
  unfold books.ledger.instalments
  simp only [lift, bind_ok]
  step as ⟨d0, hd0⟩
  have e1 := Year.i128_of_u64 d0
  have e2 := Year.i128_of_u64 withheld
  have hb0 : d0.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb1 : withheld.val ≤ 2 ^ 64 - 1 := by scalar_tac
  split
  · step as ⟨credited, hcr⟩
    rw [e1, e2] at hcr
    apply WP.spec_bind (instalments_loop_spec dues.base law.instalments country hc next month credited
      (by omega) 0#i128 0#i128 0#usize (by simp) (by simp) (by simp))
    intro t ⟨ht0, ht1⟩
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    split <;> step*
  · step as ⟨credited, hcr⟩
    rw [e1] at hcr
    apply WP.spec_bind (instalments_loop_spec dues.base law.instalments country hc next month credited
      (by simp at hcr; omega) 0#i128 0#i128 0#usize (by simp) (by simp) (by simp))
    intro t ⟨ht0, ht1⟩
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    split <;> step*

attribute [local step] instalments_spec

theorem of_spec (country : Usize) : books.paying.of country ⦃ _ => True ⦄ := by
  unfold books.paying.of books.paying.us books.paying.canada books.paying.quarter
  split <;> simp

attribute [local step] of_spec

/-- A bound on the fresh dues of the countries before `country`. -/
def Within (t : ℤ) (country : ℕ) : Prop := -(country * 2 ^ 71 : ℤ) ≤ t ∧ t ≤ country * 2 ^ 71

theorem fall_due_loop_spec (owing : books.ledger.Owing) (month : U32) (withheld : Array U64 2#usize)
    (total : I128) (country : Usize) (hc : country.val ≤ 2) (ht : Within total.val country.val) :
    books.ledger.fall_due_loop owing month withheld total country ⦃ r => Within r.2.val 2 ⦄ := by
  unfold books.ledger.fall_due_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => 2 - c.val)
    (inv := fun (_, t, c) => c.val ≤ 2 ∧ Within t.val c.val)
  · rintro ⟨o, t, c⟩ ⟨hc, ht0, ht1⟩
    simp only [books.ledger.fall_due_loop.body]
    split
    · have hc' : c.val < 2 := by scalar_tac
      simp only [Within] at *
      step as ⟨law⟩
      rcases hcl : o.before.closed with _ | closing
      · simp only [bind_ok]
        step*
        all_goals subst_vars
        all_goals (try simp only [Year.i128_of_i64, Year.i128_of_u64] at *)
        all_goals scalar_tac
      · simp only
        step as ⟨e1⟩
        step*
        all_goals subst_vars
        all_goals (try simp only [Year.i128_of_i64, Year.i128_of_u64] at *)
        all_goals scalar_tac
    · have : c.val = 2 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [this] at ht0 ht1
      exact ⟨ht0, ht1⟩
  · exact ⟨hc, ht⟩

/-- `fits` never fails: it answers whether the total is in the range of `i64`. -/
theorem ledger_fits_spec (t : I128) : books.ledger.fits t ⦃ _ => True ⦄ := by
  unfold books.ledger.fits
  simp only [lift, bind_ok]
  split
  · simp
  · split
    · simp
    · have : IScalar.cast .I64 t = IScalar.cast .I64 t := rfl
      simp

attribute [local step] ledger_fits_spec fall_due_loop_spec

/-- `fall_due` never fails. -/
theorem fall_due_spec (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32) :
    books.ledger.fall_due owing annual month ⦃ _ => True ⦄ := by
  unfold books.ledger.fall_due
  generalize hw : (if month = 1#u32 then _ else _ : Result books.ledger.Owing) = first
  obtain ⟨owing1, rfl⟩ : ∃ o, first = Result.ok o := by
    rw [← hw]; split <;> exact ⟨_, rfl⟩
  simp only [bind_ok]
  generalize hw2 : (if month = books.paying.ASSESSED_IN then _ else _ : Result books.ledger.Owing) = second
  obtain ⟨owing2, rfl⟩ : ∃ o, second = Result.ok o := by
    rw [← hw2]; split
    · split
      · simp
      · split <;> simp
    · exact ⟨_, rfl⟩
  simp only [bind_ok]
  apply WP.spec_bind (Closes.withheld_toward_spec annual)
  rintro (w | e) _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (fall_due_loop_spec owing2 month w 0#i128 0#usize (by simp)
      (by simp [Within]))
    rintro ⟨o3, t⟩ _
    step*
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

attribute [local step] fall_due_spec owe_spec

/-- `post_dues` never fails. -/
theorem post_dues_spec (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (annual : books.ledger.Annual) (month : U32) :
    books.ledger.post_dues cash owing annual month ⦃ _ => True ⦄ := by
  unfold books.ledger.post_dues
  apply WP.spec_bind (fall_due_spec owing annual month)
  rintro ⟨r, o⟩ _
  cases r with
  | Ok v =>
    have e := Year.i128_of_i64 v
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
    step*
    rw [e]; scalar_tac
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-! ## When nothing can fall due -/

theorem share_of_zero (share base : U64) (hb : base.val = 0) :
    books.paying.share_of share base ⦃ r => r.val = 0 ⦄ := by
  unfold books.paying.share_of
  simp only [lift, bind_ok]
  have h1 := Year.up128 share
  have h2 := Year.up128 base
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [hi2, h1, h2, hb] at hi3
  simp only [mul_zero, Nat.zero_div] at hi3
  simp [UScalar.cast_val_eq, hi3]

theorem instalments_loop_zero (a : Array U64 2#usize) (a1 : Array books.paying.Instalment 4#usize)
    (country : Usize) (hc : country.val < 2) (ha : ∀ x ∈ a.val, x.val = 0) (next : Bool) (month : U32)
    (credited : I128) (hcr : 0 ≤ credited.val) (i : Usize) (hi : i.val ≤ 4) :
    books.ledger.instalments_loop a a1 country next month credited 0#i128 0#i128 i ⦃ r => r.val = 0 ⦄ := by
  have hz : (a.val[country.val]!).val = 0 := by
    apply ha
    have : country.val < a.val.length := by simp; omega
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this]
  unfold books.ledger.instalments_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 4 - i.val)
    (inv := fun (s, t, i) => i.val ≤ 4 ∧ s.val = 0 ∧ t.val = 0)
  · rintro ⟨s, t, j⟩ ⟨hj, hs0, ht0⟩
    simp only [books.ledger.instalments_loop.body]
    split
    · step as ⟨instalment, _⟩
      step as ⟨i1, hi1⟩
      have hi1z : i1.val = 0 := by
        have hlt : country.val < a.val.length := by simp; omega
        rw [hi1]; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hz
      apply WP.spec_bind (share_of_zero instalment.share i1 hi1z)
      intro i2 hi2
      simp only [lift, bind_ok]
      have hi3 := Year.i128_of_u64 i2
      step as ⟨shares1, hsh⟩
      rw [hi3, hi2, hs0] at hsh
      have hng : ¬ shares1 > credited := by
        intro hgt; have : credited.val < shares1.val := hgt; omega
      simp only [hng, ite_false]
      split_ifs <;> (step as ⟨k, hk⟩; refine ⟨by scalar_tac, by simpa using hsh, ht0, by scalar_tac⟩)
    · apply (WP.spec_ok _).mpr
      exact ht0
  · exact ⟨hi, rfl, rfl⟩

theorem instalments_zero (dues : books.ledger.Dues) (law : books.paying.Paying) (country : Usize)
    (hc : country.val < 2) (hb : ∀ x ∈ dues.base.val, x.val = 0) (next : Bool) (month : U32)
    (withheld : U64) :
    books.ledger.instalments dues law country next month withheld ⦃ r =>
      r.1.val = 0 ∧ r.2.base = dues.base ∧ r.2.closed = dues.closed ∧ r.2.assessed = dues.assessed ∧
        r.2.settled = dues.settled ⦄ := by
  unfold books.ledger.instalments
  simp only [lift, bind_ok]
  step as ⟨d0, hd0⟩
  have e1 := Year.i128_of_u64 d0
  have e2 := Year.i128_of_u64 withheld
  have hb0 : d0.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb1 : withheld.val ≤ 2 ^ 64 - 1 := by scalar_tac
  split
  · step as ⟨credited, hcr⟩
    rw [e1, e2] at hcr
    apply WP.spec_bind (instalments_loop_zero dues.base law.instalments country hc hb next month credited
      (by omega) 0#usize (by simp))
    intro t ht
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    step as ⟨demanded, hdm⟩
    split <;> step*
  · step as ⟨credited, hcr⟩
    rw [e1] at hcr
    apply WP.spec_bind (instalments_loop_zero dues.base law.instalments country hc hb next month credited
      (by simp at hcr; omega) 0#usize (by simp))
    intro t ht
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    step as ⟨demanded, hdm⟩
    split <;> step*

theorem fall_due_loop_quiet (owing : books.ledger.Owing) (month : U32) (withheld : Array U64 2#usize)
    (country : Usize) (hc : country.val ≤ 2) (hq : OwingQuiet owing) :
    books.ledger.fall_due_loop owing month withheld 0#i128 country ⦃ r =>
      r.2.val = 0 ∧ OwingQuiet r.1 ⦄ := by
  unfold books.ledger.fall_due_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => 2 - c.val)
    (inv := fun (o, t, c) => c.val ≤ 2 ∧ t.val = 0 ∧ OwingQuiet o)
  · rintro ⟨o, t, c⟩ ⟨hc, ht0, hq⟩
    simp only [books.ledger.fall_due_loop.body]
    split
    · have hc' : c.val < 2 := by scalar_tac
      step as ⟨law⟩
      simp only [hq.before_open, bind_ok]
      apply WP.spec_bind (instalments_zero ⟨o.before.base, o.before.demanded, none, o.before.assessed,
        o.before.settled⟩ law c hc' hq.before_base true month 0#u64)
      rintro ⟨i, d⟩ ⟨hi, hdb, hdc, -, -⟩
      simp only at hi hdb hdc
      step as ⟨t2, ht2⟩
      step as ⟨w⟩
      apply WP.spec_bind (instalments_zero _ law c hc' hq.this_base false month w)
      rintro ⟨i2, d1⟩ ⟨hi2, hdb1, hdc1, -, -⟩
      simp only at hi2 hdb1 hdc1
      step as ⟨t3, ht3⟩
      have hq' : OwingQuiet { before := d, this := d1 } :=
        ⟨by rw [hdc], by rw [hdc1]; exact hq.this_open, by rw [hdb]; exact hq.before_base,
          by rw [hdb1]; exact hq.this_base⟩
      have ht3' : t3.val = 0 := by rw [ht3, ht2, ht0, hi, hi2]; rfl
      simp only [hdc]
      step*
    · apply (WP.spec_ok _).mpr
      exact ⟨ht0, hq⟩
  · exact ⟨hc, rfl, hq⟩

/-- **Nothing falls due when nothing can.** On a quiet tax owing, with each country's withholding of
the year fitting `u64`, `fall_due` demands nothing and leaves the tax owing quiet. -/
theorem fall_due_quiet (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (hq : OwingQuiet owing) (hw : (Closes.withheldV (Figures.rowsOf annual.withheld)).isSome) :
    books.ledger.fall_due owing annual month ⦃ r => r.1 = .Ok 0#i64 ∧ OwingQuiet r.2 ⦄ := by
  unfold books.ledger.fall_due
  have hE : OwingQuiet { before := owing.this, this := books.ledger.EMPTY_DUES } := by
    refine ⟨hq.this_open, ?_, hq.this_base, ?_⟩
    · unfold books.ledger.EMPTY_DUES; rfl
    · unfold books.ledger.EMPTY_DUES; simp
  apply WP.spec_bind (Pₘ := fun o => OwingQuiet o)
  · split
    · exact (WP.spec_ok _).mpr hE
    · exact (WP.spec_ok _).mpr hq
  intro owing1 hq1
  apply WP.spec_bind (Pₘ := fun o => OwingQuiet o)
  · split
    · split
      · simp only [bind_ok]
        exact (WP.spec_ok _).mpr ⟨hq1.before_open, hq1.this_open, hq1.before_base, hq1.this_base⟩
      · simp only [hq1.before_open, bind_ok]
        exact (WP.spec_ok _).mpr ⟨rfl, hq1.this_open, hq1.before_base, hq1.this_base⟩
    · exact (WP.spec_ok _).mpr hq1
  intro owing2 hq2
  apply WP.spec_bind (Closes.withheld_toward_spec annual)
  rintro (w | e) hg
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (fall_due_loop_quiet owing2 month w 0#usize (by simp) hq2)
    rintro ⟨o3, t⟩ ⟨ht, hq3⟩
    simp only at ht hq3
    unfold books.ledger.fits
    simp only [lift, bind_ok]
    have : t = 0#i128 := by scalar_tac
    subst this
    have h0 : IScalar.cast .I64 (0#i128) = 0#i64 := by rfl
    simp [I64.rMax, I64.rMin, h0, hq3]
  · obtain ⟨-, hn⟩ := Year.got_err hg
    rw [hn] at hw
    simp at hw

/-- **The month's dues on a quiet tax owing**: nothing is posted, the cash is as it was, and the tax
owing stays quiet. -/
theorem post_dues_quiet (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (annual : books.ledger.Annual) (month : U32) (hq : OwingQuiet owing)
    (hw : (Closes.withheldV (Figures.rowsOf annual.withheld)).isSome) :
    books.ledger.post_dues cash owing annual month ⦃ r =>
      r.1 = .Ok 0#i64 ∧ r.2.1 = cash ∧ OwingQuiet r.2.2 ⦄ := by
  unfold books.ledger.post_dues
  apply WP.spec_bind (fall_due_quiet owing annual month hq hw)
  rintro ⟨r, o⟩ ⟨hr, ho⟩
  simp only at hr ho
  subst hr
  have e := Year.i128_of_i64 0#i64
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  step*
  · have : clampV (cash.bill.val + (0 : ℤ)) = cash.bill.val := by
      unfold clampV lo hi
      have := cash.bill.hBounds
      scalar_tac
    refine ⟨?_, ho⟩
    cases cash
    simp only [books.ledger.Cash.mk.injEq, and_true, true_and]
    scalar_tac

/-- The month's dues on the ghost always return. -/
theorem Ghost.postDues_returns {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (s : Ghost J P Sec W N) (month : U32) :
    ∃ r g', s.postDues month = Result.ok (r, g') := by
  have hs := post_dues_spec s.cash s.owing s.annual month
  obtain ⟨⟨r, c, o⟩, h⟩ : ∃ v, books.ledger.post_dues s.cash s.owing s.annual month = .ok v := by
    cases hm : books.ledger.post_dues s.cash s.owing s.annual month with
    | ret v => exact ⟨v, rfl⟩
    | vis e k => rw [hm] at hs; simp [WP.spec_vis] at hs
    | div => rw [hm] at hs; simp at hs
  exact ⟨r, { s with cash := c, owing := o }, by simp [Ghost.postDues, h]⟩

/-- The month's dues on a ghost whose tax owing is quiet: nothing posted, only the tax owing changes,
and it stays quiet. -/
theorem Ghost.postDues_quiet {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (s : Ghost J P Sec W N) (month : U32) (hq : OwingQuiet s.owing)
    (hw : (Closes.withheldV (Figures.rowsOf s.annual.withheld)).isSome) :
    ∃ o, s.postDues month = Result.ok (.Ok 0#i64, { s with owing := o }) ∧ OwingQuiet o := by
  have hs := post_dues_quiet s.cash s.owing s.annual month hq hw
  cases hm : books.ledger.post_dues s.cash s.owing s.annual month with
  | ret v =>
    rw [hm] at hs
    obtain ⟨r, c, o⟩ := v
    obtain ⟨hr, hc, ho⟩ := (WP.spec_ok _).mp hs
    simp only at hr hc ho
    subst hr hc
    exact ⟨o, by simp [Ghost.postDues, hm], ho⟩
  | vis e k => rw [hm] at hs; simp [WP.spec_vis] at hs
  | div => rw [hm] at hs; simp at hs

end Merrillfront.Simulator.Ledger.Dues

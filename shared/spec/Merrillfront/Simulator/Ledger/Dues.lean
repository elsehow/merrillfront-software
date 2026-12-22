module

public import Merrillfront.Simulator.Ledger.Closes

/-!
# The tax that falls due returns

`ledger.post_dues` and `ledger.settle_up` never fail: every sum they form fits `i128`. Each
instalment is a share of a `u64` base, at most four of them to a country, so a country's fresh dues
are at most a few times `2^64`; each balance is an `i64` less a `u64`. When `fall_due` gives the
month's total, `post_dues` adds it to the bill, held to `i64` (`post_dues_ok`, `Ghost.postDues_ok`); in a
month in which nothing falls due it gives nothing and changes nothing (`fall_due_still_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Dues

open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal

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

/-! ## A month in which nothing falls due -/

/-- **A month in which nothing of the tax owing `o` falls due**: `month` is no country's instalment
month (`paying::us`, `paying::canada`) and neither January, when the year turns, nor February
(`ASSESSED_IN`), when the year before is assessed; and each balance of the year before falls due once it
is assessed, so once it is, it has fallen due already (every month a `Still` month can be is after April,
each balance's month). -/
structure Still (month : U32) (o : books.ledger.Owing) : Prop where
  away : month.val = 5 ∨ month.val = 7 ∨ month.val = 8 ∨ month.val = 10 ∨ month.val = 11
  settled : o.before.assessed = true → ∀ k : Fin 2, o.before.settled.val[k.val]! = true

theorem instalments_loop_away (a : Array U64 2#usize) (a1 : Array books.paying.Instalment 4#usize)
    (country : Usize) (hc : country.val < 2) (next : Bool) (month : U32) (credited : I128)
    (away : ∀ x ∈ a1.val, x.day.month ≠ month) (shares : I128) (i : Usize) (hi : i.val ≤ 4)
    (hs : 0 ≤ shares.val ∧ shares.val ≤ i.val * 2 ^ 64) :
    books.ledger.instalments_loop a a1 country next month credited shares 0#i128 i ⦃ r => r.val = 0 ⦄ := by
  unfold books.ledger.instalments_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 4 - i.val)
    (inv := fun (s, t, i) => i.val ≤ 4 ∧ 0 ≤ s.val ∧ s.val ≤ i.val * 2 ^ 64 ∧ t.val = 0)
  · rintro ⟨s, t, j⟩ ⟨hj, hs0, hs1, ht0⟩
    simp only [books.ledger.instalments_loop.body]
    split
    · have hj' : j.val < 4 := by scalar_tac
      step as ⟨instalment, hinst⟩
      have hm : instalment.day.month ≠ month := by rw [hinst]; exact away _ (List.getElem_mem _)
      step as ⟨i1, _⟩
      step as ⟨i2⟩
      have hi2 : i2.val ≤ 2 ^ 64 - 1 := by scalar_tac
      simp only [lift, bind_ok]
      have hi3 := Year.i128_of_u64 i2
      step as ⟨shares1, hsh⟩
      rw [hi3] at hsh
      have hj1 : (j.val + 1) * 2 ^ 64 = j.val * 2 ^ 64 + 2 ^ 64 := by ring
      simp only [hm, ite_false, ite_self, bind_ok]
      step as ⟨k, hk⟩
      have hk' : k.val = j.val + 1 := by rw [hk]
      refine ⟨by omega, by omega, ?_, ht0, by omega⟩
      rw [hk']; omega
    · apply (WP.spec_ok _).mpr
      exact ht0
  · exact ⟨hi, hs.1, hs.2, rfl⟩

theorem instalments_away (dues : books.ledger.Dues) (law : books.paying.Paying) (country : Usize)
    (hc : country.val < 2) (next : Bool) (month : U32) (withheld : U64)
    (away : ∀ x ∈ law.instalments.val, x.day.month ≠ month) :
    books.ledger.instalments dues law country next month withheld ⦃ r => r.1.val = 0 ∧ r.2 = dues ⦄ := by
  unfold books.ledger.instalments
  simp only [lift, bind_ok]
  step as ⟨d0, hd0⟩
  have e1 := Year.i128_of_u64 d0
  have e2 := Year.i128_of_u64 withheld
  have hb0 : d0.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb1 : withheld.val ≤ 2 ^ 64 - 1 := by scalar_tac
  split
  all_goals
    step as ⟨credited, hcr⟩
    apply WP.spec_bind (instalments_loop_away dues.base law.instalments country hc next month credited
      away 0#i128 0#usize (by simp) (by simp))
    intro t ht
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    have hdv : demanded.val = i3.val := by rw [hdm, e3, ht]; ring
    have hle : ¬ demanded > UScalar.hcast .I128 core.num.U64.MAX := by
      intro hgt
      have : (UScalar.hcast .I128 core.num.U64.MAX : I128).val < demanded.val := hgt
      simp [core.num.U64.MAX, U64.rMax] at this
      omega
    simp only [hle, ite_false, bind_ok]
    have hcast : IScalar.hcast .U64 demanded = i3 := by
      apply UScalar.eq_of_val_eq
      simp only [IScalar.hcast_val_eq, hdv]
      scalar_tac
    rw [hcast]
    step as ⟨arr, harr⟩
    have : arr = dues.demanded := by
      rw [harr, hi3]; simp only [Array.eq_iff, Array.set_val_eq]; exact List.set_getElem_self _
    subst this
    simp [ht]

/-- In a `Still` month, the paying of either country has no instalment in it. -/
theorem of_away (country : Usize) (month : U32)
    (away : month.val = 5 ∨ month.val = 7 ∨ month.val = 8 ∨ month.val = 10 ∨ month.val = 11) :
    books.paying.of country ⦃ law => ∀ x ∈ law.instalments.val, x.day.month ≠ month ⦄ := by
  unfold books.paying.of books.paying.us books.paying.canada books.paying.quarter
  split
  all_goals
    simp [Array.make]
    omega

theorem fall_due_loop_still (owing : books.ledger.Owing) (month : U32) (withheld : Array U64 2#usize)
    (country : Usize) (hc : country.val ≤ 2) (hq : Still month owing) :
    books.ledger.fall_due_loop owing month withheld 0#i128 country ⦃ r => r.1 = owing ∧ r.2.val = 0 ⦄ := by
  unfold books.ledger.fall_due_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => 2 - c.val)
    (inv := fun (o, t, c) => c.val ≤ 2 ∧ o = owing ∧ t.val = 0)
  · rintro ⟨o, t, c⟩ ⟨hc, rfl, ht0⟩
    simp only [books.ledger.fall_due_loop.body]
    split
    · have hc' : c.val < 2 := by scalar_tac
      apply WP.spec_bind (of_away c month hq.away)
      intro law hlaw
      have hd : ∀ cl : Option books.ledger.Closing, cl = o.before.closed →
          ({ o.before with closed := cl } : books.ledger.Dues) = o.before := by
        rintro cl rfl; rfl
      rcases hcl : o.before.closed with _ | closing
      · simp only [bind_ok]
        step with instalments_away _ law c hc' true month _ hlaw as ⟨i, d, hi, hdd⟩
        rw [hd none hcl.symm] at hdd
        subst hdd
        step as ⟨t2, ht2⟩
        step as ⟨w⟩
        apply WP.spec_bind (instalments_away o.this law c hc' false month w hlaw)
        rintro ⟨i2, d1⟩ ⟨hi2, hdd1⟩
        simp only at hi2 hdd1
        subst hdd1
        step as ⟨t3, ht3⟩
        have ht3' : t3.val = 0 := by rw [ht3, ht2, ht0, hi, hi2]; rfl
        by_cases ha : o.before.assessed = true
        · have hs := hq.settled ha ⟨c.val, hc'⟩
          have hl : c.val < o.before.settled.val.length := by simp; omega
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hs
          simp only [ha, ite_true]
          step as ⟨b, hb2⟩
          have hbt : b = true := by rw [hb2]; exact hs
          simp only [hbt, ite_true]
          step as ⟨c1, hc1⟩
          repeat (apply And.intro)
          all_goals scalar_tac
        · simp only [ha, Bool.false_eq_true, ite_false]
          step as ⟨c1, hc1⟩
          repeat (apply And.intro)
          all_goals scalar_tac
      · step as ⟨earlier⟩
        step with instalments_away _ law c hc' true month _ hlaw as ⟨i, d, hi, hdd⟩
        rw [hd (some closing) hcl.symm] at hdd
        subst hdd
        step as ⟨t2, ht2⟩
        step as ⟨w⟩
        apply WP.spec_bind (instalments_away o.this law c hc' false month w hlaw)
        rintro ⟨i2, d1⟩ ⟨hi2, hdd1⟩
        simp only at hi2 hdd1
        subst hdd1
        step as ⟨t3, ht3⟩
        have ht3' : t3.val = 0 := by rw [ht3, ht2, ht0, hi, hi2]; rfl
        by_cases ha : o.before.assessed = true
        · have hs := hq.settled ha ⟨c.val, hc'⟩
          have hl : c.val < o.before.settled.val.length := by simp; omega
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hs
          simp only [ha, ite_true]
          step as ⟨b, hb2⟩
          have hbt : b = true := by rw [hb2]; exact hs
          simp only [hbt, ite_true]
          step as ⟨c1, hc1⟩
          repeat (apply And.intro)
          all_goals scalar_tac
        · simp only [ha, Bool.false_eq_true, ite_false]
          step as ⟨c1, hc1⟩
          repeat (apply And.intro)
          all_goals scalar_tac
    · apply (WP.spec_ok _).mpr
      exact ⟨rfl, ht0⟩
  · exact ⟨hc, rfl, rfl⟩

/-- **Nothing falls due in a `Still` month.** With each country's withholding of the year fitting `u64`,
`fall_due` demands nothing and leaves the tax owing as it was. -/
theorem fall_due_still (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (hq : Still month owing) (hw : (Closes.withheldV (Figures.rowsOf annual.withheld)).isSome) :
    books.ledger.fall_due owing annual month ⦃ r => r.1 = .Ok 0#i64 ∧ r.2 = owing ⦄ := by
  unfold books.ledger.fall_due
  have h1 : month ≠ 1#u32 := by
    intro he; have := congrArg UScalar.val he; rcases hq.away with h | h | h | h | h <;> simp_all
  have h2 : month ≠ books.paying.ASSESSED_IN := by
    unfold books.paying.ASSESSED_IN
    intro he; have := congrArg UScalar.val he; rcases hq.away with h | h | h | h | h <;> simp_all
  simp only [h1, h2, ite_false, bind_ok]
  apply WP.spec_bind (Closes.withheld_toward_spec annual)
  rintro (w | e) hg
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (fall_due_loop_still owing month w 0#usize (by simp) hq)
    rintro ⟨o3, t⟩ ⟨ho3, ht⟩
    simp only at ht ho3
    unfold books.ledger.fits
    simp only [lift, bind_ok]
    have : t = 0#i128 := by scalar_tac
    subst this
    have h0 : IScalar.cast .I64 (0#i128) = 0#i64 := by rfl
    simp [I64.rMax, I64.rMin, h0, ho3]
  · obtain ⟨-, hn⟩ := Year.got_err hg
    rw [hn] at hw
    simp at hw

/-- **The month's dues posted**: when `fall_due` gives `v`, the bill grows by it, held to `i64`, the tax
owing is what `fall_due` leaves, and nothing else of the cash changes. -/
theorem post_dues_ok (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (annual : books.ledger.Annual) (month : U32) (v : I64) (o1 : books.ledger.Owing)
    (hf : books.ledger.fall_due owing annual month = Result.ok (.Ok v, o1)) :
    books.ledger.post_dues cash owing annual month ⦃ r =>
      r.1 = .Ok v ∧ r.2.2 = o1 ∧ r.2.1 = { cash with bill := r.2.1.bill } ∧
        r.2.1.bill.val = clampV (cash.bill.val + v.val) ⦄ := by
  unfold books.ledger.post_dues
  rw [hf]
  have e := Year.i128_of_i64 v
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  step*
  rw [e]; scalar_tac

/-- `fall_due` in a `Still` month, as an equation: nothing falls due and the tax owing is as it was. -/
theorem fall_due_still_eq (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (hq : Still month owing) (hw : (Closes.withheldV (Figures.rowsOf annual.withheld)).isSome) :
    books.ledger.fall_due owing annual month = Result.ok (.Ok 0#i64, owing) := by
  have hs := fall_due_still owing annual month hq hw
  cases hm : books.ledger.fall_due owing annual month with
  | ret v =>
    rw [hm] at hs
    obtain ⟨r, o⟩ := v
    obtain ⟨hr, ho⟩ := (WP.spec_ok _).mp hs
    simp only at hr ho
    rw [hr, ho]
  | vis e k => rw [hm] at hs; simp [WP.spec_vis] at hs
  | div => rw [hm] at hs; simp at hs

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

/-- **The month's dues on the ghost**, when `fall_due` gives `v`: the bill grows by it, held to `i64`,
and the tax owing is what `fall_due` leaves. -/
theorem Ghost.postDues_ok {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (s : Ghost J P Sec W N) (month : U32) (v : I64) (o1 : books.ledger.Owing)
    (hf : books.ledger.fall_due s.owing s.annual month = Result.ok (.Ok v, o1)) :
    ∃ bill : I64, s.postDues month =
        Result.ok (.Ok v, { s with cash := { s.cash with bill := bill }, owing := o1 }) ∧
      bill.val = clampV (s.cash.bill.val + v.val) := by
  have hs := post_dues_ok s.cash s.owing s.annual month v o1 hf
  cases hm : books.ledger.post_dues s.cash s.owing s.annual month with
  | ret x =>
    rw [hm] at hs
    obtain ⟨r, c, o⟩ := x
    obtain ⟨hr, ho, hc, hb⟩ := (WP.spec_ok _).mp hs
    simp only at hr ho hc hb
    subst hr ho
    refine ⟨c.bill, ?_, hb⟩
    rw [← hc]
    simp [Ghost.postDues, hm]
  | vis e k => rw [hm] at hs; simp [WP.spec_vis] at hs
  | div => rw [hm] at hs; simp at hs

end Merrillfront.Simulator.Ledger.Dues


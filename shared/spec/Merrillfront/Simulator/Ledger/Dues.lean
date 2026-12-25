module

public import Merrillfront.Simulator.Ledger.Closes

/-!
# The tax that falls due returns

`ledger.post_dues` and `ledger.settle_up` never fail: every sum they form fits `i128`. Each
instalment is a share of a `u64` base, at most four of them to a country, so a country's fresh dues
are at most a few times `2^64`; each balance is an `i64` less a `u64`. When `fall_due` gives the
month's total, `post_dues` adds it to the bill, held to `i64` (`post_dues_ok`, `Ghost.postDues_ok`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Dues

open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal

theorem share_of_spec (share base : U64) :
    books.taxes.paying.share_of share base ⦃ _ => True ⦄ := by
  unfold books.taxes.paying.share_of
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

/-- The capped shares: the shares so far, or the cap if that is less. -/
theorem capped (shares : I128) (cap : U64) :
    ∃ paid : I128, (if shares < UScalar.hcast .I128 cap then Result.ok shares
      else Result.ok (UScalar.hcast .I128 cap) : Result I128) = Result.ok paid ∧ paid.val = min shares.val cap.val := by
  have hc := Year.i128_of_u64 cap
  by_cases hlt : shares < UScalar.hcast .I128 cap
  · have : shares.val < cap.val := by rw [← hc]; exact hlt
    exact ⟨shares, by simp [hlt], by omega⟩
  · have : ¬ shares.val < cap.val := by rw [← hc]; exact hlt
    exact ⟨UScalar.hcast .I128 cap, by simp [hlt], by rw [hc]; omega⟩

theorem instalments_loop_spec (a : Array U64 2#usize) (a1 : Array books.taxes.paying.Instalment 4#usize)
    (country : Usize) (hc : country.val < 2) (next : Bool) (month : U32) (cap : U64) (credited : I128)
    (hcr : 0 ≤ credited.val) (shares total : I128) (i : Usize) (hi : i.val ≤ 4)
    (hs : 0 ≤ shares.val ∧ shares.val ≤ i.val * 2 ^ 64)
    (ht : 0 ≤ total.val ∧ total.val ≤ i.val * 2 ^ 67) :
    books.ledger.instalments_loop a a1 country next month cap credited shares total i ⦃ r =>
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
      obtain ⟨paid, hpaid, hpv⟩ := capped shares1 cap
      rw [hpaid, bind_ok]
      have hcap0 : 0 ≤ cap.val := by scalar_tac
      have hj1 : (j.val + 1) * 2 ^ 64 = j.val * 2 ^ 64 + 2 ^ 64 := by ring
      have hj2 : (j.val + 1) * 2 ^ 67 = j.val * 2 ^ 67 + 2 ^ 67 := by ring
      by_cases hn : instalment.day.next = next <;> by_cases hm : instalment.day.month = month <;>
        by_cases hg : paid > credited <;> simp only [hn, hm, hg, ite_true, ite_false, bind_ok]
      · have hg' : credited.val < paid.val := hg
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

theorem instalments_spec (dues : books.ledger.Dues) (law : books.taxes.paying.Paying) (country : Usize)
    (hc : country.val < 2) (next : Bool) (month : U32) (withheld cap : U64) :
    books.ledger.instalments dues law country next month withheld cap ⦃ r =>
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
    apply WP.spec_bind (instalments_loop_spec dues.base law.instalments country hc next month cap credited
      (by omega) 0#i128 0#i128 0#usize (by simp) (by simp) (by simp))
    intro t ⟨ht0, ht1⟩
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    split <;> step*
  · step as ⟨credited, hcr⟩
    rw [e1] at hcr
    apply WP.spec_bind (instalments_loop_spec dues.base law.instalments country hc next month cap credited
      (by simp at hcr; omega) 0#i128 0#i128 0#usize (by simp) (by simp) (by simp))
    intro t ⟨ht0, ht1⟩
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    split <;> step*

attribute [local step] instalments_spec

theorem of_spec (country : Usize) : books.taxes.paying.of country ⦃ _ => True ⦄ := by
  unfold books.taxes.paying.of books.taxes.paying.us books.taxes.paying.canada books.taxes.paying.quarter
  split <;> simp

attribute [local step] of_spec

/-- **A closed year's estimate, exactly** (`ledger::estimate_of`): what its close left, with what was
withheld if the law counts it, never below nothing and at most the largest `u64`. -/
theorem estimate_of_val (law : books.taxes.paying.Paying) (left : I64) (withheld : U64) :
    books.ledger.estimate_of law left withheld ⦃ r =>
      r.val = min (2 ^ 64 - 1) (left.val + if law.counts_withheld then (withheld.val : ℤ) else 0).toNat ⦄ := by
  unfold books.ledger.estimate_of
  have e1 := Year.i128_of_i64 left
  have e2 := Year.i128_of_u64 withheld
  have hl := left.hBounds
  have hw : withheld.val ≤ 2 ^ 64 - 1 := by scalar_tac
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hv⟩ : ∃ i1 : I128, (if law.counts_withheld then Result.ok (UScalar.hcast .I128 withheld)
      else Result.ok 0#i128 : Result I128) = Result.ok i1 ∧ i1.val = if law.counts_withheld then (withheld.val : ℤ) else 0 := by
    split
    · exact ⟨_, rfl, by simp [*]⟩
    · exact ⟨_, rfl, by simp [*]⟩
  rw [hi1, bind_ok]
  have hm : (UScalar.hcast .I128 core.num.U64.MAX : I128).val = 2 ^ 64 - 1 := by
    rw [Year.i128_of_u64]; simp [core.num.U64.MAX, U64.rMax]
  have hb1 : 0 ≤ i1.val ∧ i1.val ≤ 2 ^ 64 - 1 := by rw [hv]; split <;> omega
  have hl' : -2 ^ 63 ≤ (IScalar.cast .I128 left).val ∧ (IScalar.cast .I128 left).val < 2 ^ 63 := by
    rw [e1]; simpa using hl
  step as ⟨tax, htax⟩
  rw [e1, hv] at htax
  rw [← htax]
  by_cases h0 : tax < 0#i128
  · have h0' : tax.val < 0 := h0
    simp only [h0, ite_true, WP.spec_ok]
    have : tax.val.toNat = 0 := by omega
    rw [this]
    rfl
  · have h0' : 0 ≤ tax.val := by have : ¬ tax.val < 0 := h0; omega
    simp only [h0, ite_false]
    by_cases h1 : tax > UScalar.hcast .I128 core.num.U64.MAX
    · have h1' : 2 ^ 64 - 1 < tax.val := by rw [← hm]; exact h1
      simp only [h1, ite_true, WP.spec_ok]
      have : min (2 ^ 64 - 1) tax.val.toNat = 2 ^ 64 - 1 := by omega
      rw [this]
      simp [core.num.U64.MAX, U64.rMax]
    · have h1' : tax.val ≤ 2 ^ 64 - 1 := by
        have : ¬ (UScalar.hcast .I128 core.num.U64.MAX : I128).val < tax.val := h1
        omega
      simp only [h1, ite_false, WP.spec_ok]
      have : min (2 ^ 64 - 1) tax.val.toNat = tax.val.toNat := by omega
      rw [this, IScalar.hcast_val_eq]
      have e : tax.val % 2 ^ UScalarTy.U64.numBits = tax.val :=
        Int.emod_eq_of_lt h0' (by simp only [UScalarTy.numBits]; omega)
      rw [e]

theorem estimate_of_spec (law : books.taxes.paying.Paying) (left : I64) (withheld : U64) :
    books.ledger.estimate_of law left withheld ⦃ _ => True ⦄ :=
  WP.spec_mono (estimate_of_val law left withheld) (fun _ _ => trivial)

attribute [local step] estimate_of_spec

/-- A bound on the fresh dues of the countries before `country`. -/
def Within (t : ℤ) (country : ℕ) : Prop := -(country * 2 ^ 71 : ℤ) ≤ t ∧ t ≤ country * 2 ^ 71

theorem fall_due_loop_spec (owing : books.ledger.Owing) (month : U32) (estimate withheld : Array U64 2#usize)
    (total : I128) (country : Usize) (hc : country.val ≤ 2) (ht : Within total.val country.val) :
    books.ledger.fall_due_loop owing month estimate withheld total country ⦃ r => Within r.2.val 2 ⦄ := by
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
theorem fall_due_spec (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (estimate : Array U64 2#usize) :
    books.ledger.fall_due owing annual month estimate ⦃ _ => True ⦄ := by
  unfold books.ledger.fall_due
  generalize hw : (if month = 1#u32 then _ else _ : Result books.ledger.Owing) = first
  obtain ⟨owing1, rfl⟩ : ∃ o, first = Result.ok o := by
    rw [← hw]; split <;> exact ⟨_, rfl⟩
  simp only [bind_ok]
  generalize hw2 : (if month = books.taxes.paying.ASSESSED_IN then _ else _ : Result books.ledger.Owing) = second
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
    apply WP.spec_bind (fall_due_loop_spec owing2 month estimate w 0#i128 0#usize (by simp)
      (by simp [Within]))
    rintro ⟨o3, t⟩ _
    step*
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

attribute [local step] fall_due_spec owe_spec

/-- `post_dues` never fails. -/
theorem post_dues_spec (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (annual : books.ledger.Annual) (month : U32) (estimate : Array U64 2#usize) :
    books.ledger.post_dues cash owing annual month estimate ⦃ _ => True ⦄ := by
  unfold books.ledger.post_dues
  apply WP.spec_bind (fall_due_spec owing annual month estimate)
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

/-- **The month's dues posted**: when `fall_due` gives `v`, the bill grows by it, held to `i64`, the tax
owing is what `fall_due` leaves, and nothing else of the cash changes. -/
theorem post_dues_ok (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (annual : books.ledger.Annual) (month : U32) (estimate : Array U64 2#usize) (v : I64)
    (o1 : books.ledger.Owing)
    (hf : books.ledger.fall_due owing annual month estimate = Result.ok (.Ok v, o1)) :
    books.ledger.post_dues cash owing annual month estimate ⦃ r =>
      r.1 = .Ok v ∧ r.2.2 = o1 ∧ r.2.1 = { cash with bill := r.2.1.bill } ∧
        r.2.1.bill.val = clampV (cash.bill.val + v.val) ⦄ := by
  unfold books.ledger.post_dues
  rw [hf]
  have e := Year.i128_of_i64 v
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  step*
  rw [e]; scalar_tac

/-- The month's dues on the ghost always return. -/
theorem Ghost.postDues_returns {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (s : Ghost J P Sec W N) (month : U32) (estimate : Array U64 2#usize) :
    ∃ r g', s.postDues month estimate = Result.ok (r, g') := by
  have hs := post_dues_spec s.cash s.owing s.annual month estimate
  obtain ⟨⟨r, c, o⟩, h⟩ : ∃ v, books.ledger.post_dues s.cash s.owing s.annual month estimate = .ok v := by
    cases hm : books.ledger.post_dues s.cash s.owing s.annual month estimate with
    | ret v => exact ⟨v, rfl⟩
    | vis e k => rw [hm] at hs; simp [WP.spec_vis] at hs
    | div => rw [hm] at hs; simp at hs
  exact ⟨r, { s with cash := c, owing := o }, by simp [Ghost.postDues, h]⟩

/-- **The month's dues on the ghost**, when `fall_due` gives `v`: the bill grows by it, held to `i64`,
and the tax owing is what `fall_due` leaves. -/
theorem Ghost.postDues_ok {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (s : Ghost J P Sec W N) (month : U32) (estimate : Array U64 2#usize) (v : I64) (o1 : books.ledger.Owing)
    (hf : books.ledger.fall_due s.owing s.annual month estimate = Result.ok (.Ok v, o1)) :
    ∃ bill : I64, s.postDues month estimate =
        Result.ok (.Ok v, { s with cash := { s.cash with bill := bill }, owing := o1 }) ∧
      bill.val = clampV (s.cash.bill.val + v.val) := by
  have hs := post_dues_ok s.cash s.owing s.annual month estimate v o1 hf
  cases hm : books.ledger.post_dues s.cash s.owing s.annual month estimate with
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


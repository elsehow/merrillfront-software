module

public import Merrillfront.Law.Extracted.Taxes
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying

/-!
# When a year's tax is paid, in Rust, is the law's

`taxes::paying` gives each country's instalments, their shares of the base and
the balance's day. They are the specification's (`us_pays`, `canada_pays`), and a
share of a base is its millionths, rounded down (`share_of_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Paying

/-- A share of a base, exactly: its millionths, rounded down. -/
theorem share_of_spec (share base : U64) (whole : share.val ≤ 1000000) :
    taxes.paying.share_of share base ⦃ r => r.val = share.val * base.val / 1000000 ⦄ := by
  unfold taxes.paying.share_of
  simp only [lift, bind_ok]
  have h1 := U64.cast_U128_val_eq share
  have h2 := U64.cast_U128_val_eq base
  have hs : share.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb : base.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have : share.val * base.val ≤ U128.max := by
    have := Nat.mul_le_mul hs hb
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  rw [hi3, hi2, h1, h2]
  have : share.val * base.val / 1000000 < 2 ^ 64 := by
    have : share.val * base.val ≤ 1000000 * base.val := Nat.mul_le_mul_right _ whole
    have : share.val * base.val / 1000000 ≤ base.val := by omega
    omega
  exact Nat.mod_eq_of_lt this

/-- The paying of the country `c` (`paying::of`): the US's for 0, Canada's otherwise. -/
def payingOf (c : ℕ) : taxes.paying.Paying :=
  if c = 0 then
    { instalments := Array.make 4#usize [⟨⟨false, 4#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 6#u32, 15#u32⟩, 250000#u64⟩,
        ⟨⟨false, 9#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨true, 1#u32, 15#u32⟩, 250000#u64⟩],
      due := ⟨true, 4#u32, 15#u32⟩, counts_withheld := true }
  else
    { instalments := Array.make 4#usize [⟨⟨false, 3#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 6#u32, 15#u32⟩, 250000#u64⟩,
        ⟨⟨false, 9#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 12#u32, 15#u32⟩, 250000#u64⟩],
      due := ⟨true, 4#u32, 30#u32⟩, counts_withheld := false }

/-- The US's paying, evaluated. -/
theorem us_eq : taxes.paying.us = Result.ok (payingOf 0) := by
  unfold taxes.paying.us taxes.paying.quarter payingOf
  simp

/-- Canada's paying, evaluated. -/
theorem canada_eq : taxes.paying.canada = Result.ok (payingOf 1) := by
  unfold taxes.paying.canada taxes.paying.quarter payingOf
  simp

theorem of_eq (c : Usize) : taxes.paying.of c = Result.ok (payingOf c.val) := by
  unfold taxes.paying.of taxes.paying.us taxes.paying.canada taxes.paying.quarter payingOf
  have hus : taxes.paying.US = 0#usize := by simp only [taxes.paying.US]
  by_cases h : c = taxes.paying.US
  · rw [h, hus]
    simp
  · have : c.val ≠ 0 := fun e => h (by rw [hus]; apply UScalar.eq_of_val_eq; rw [e]; rfl)
    simp [h, this]

/-- **An instalment is the law's**: the same share of the base, on the same day of the
year or the next. -/
def Corresp (x : taxes.paying.Instalment) (d : Payday × Rate) : Prop :=
  x.share.val = d.2.millionths ∧ x.day.next = d.1.next ∧ x.day.month.val = d.1.month ∧ x.day.day.val = d.1.day

/-- **A country's paying is the law's**: its instalments in turn, whether tax withheld counts, and the
balance's day. -/
structure PaysAs (lp : taxes.paying.Paying) (p : Paying) : Prop where
  instalments : List.Forall₂ Corresp lp.instalments.val p.instalments
  counts : lp.counts_withheld = p.countsWithheld
  due_month : lp.due.month.val = p.due.month
  due_day : lp.due.day.val = p.due.day
  due_next : lp.due.next = p.due.next

theorem us_pays : PaysAs (payingOf 0) Law.US.paying := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [payingOf, Law.US.paying, Array.make, Corresp, Law.US.pct]

theorem canada_pays : PaysAs (payingOf 1) Law.Canada.paying := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [payingOf, Law.Canada.paying, Array.make, Corresp, Law.Canada.pct]

end Merrillfront.Law.RustTaxes.Paying

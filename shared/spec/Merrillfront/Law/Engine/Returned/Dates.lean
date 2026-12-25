module

public import Merrillfront.Law.Engine.Returned
public import Merrillfront.Law.Dates

/-!
# Whatever the Rust says of the calendar is the law's

`dates.rs` (`Law/Dates.lean`), and when a Rust date is a day.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Dates

variable {y m n : U128} {o : Bool}

/-- A Rust date has the year, month and day of `d`. -/
def Reads (r : taxes.Date) (d : Date) : Prop := r.year.val = d.year ∧ r.month.val = d.month ∧ r.day.val = d.day

/-- A Rust date that reads as a date is a day, and is read as it. -/
theorem reads_date {r : taxes.Date} {d : Date} (h : Reads r d) : dateValid r ∧ date r = d := by
  obtain ⟨year, month, day⟩ := h
  have valid : dateValid r := by
    unfold dateValid; rw [year, month, day]; exact ⟨d.month_valid.1, d.month_valid.2, d.day_valid.1, d.day_valid.2⟩
  refine ⟨valid, ?_⟩
  unfold date; rw [dite_eq_left_of_eq_true (eq_true valid)]; cases d; simp only [Date.mk.injEq]; exact ⟨year, month, day⟩

theorem is_leap : taxes.dates.is_leap y = .ok o → o = leap y.val := by
  unfold taxes.dates.is_leap leap; back; simp only [rem_inv]; grind

theorem days_in : taxes.dates.days_in y m = .ok n → n.val = daysIn y.val m.val := by
  unfold taxes.dates.days_in daysIn; back; simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]; grind [is_leap]

end Merrillfront.Law.RustTaxes.Returned.Dates

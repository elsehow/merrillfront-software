module

public import Merrillfront.Law.Engine.Returned
public import Merrillfront.Law.US.HoldingPeriod

/-!
# Whatever the Rust says of a holding period is the law's

`holding.rs`, on dates that are days (`Law/US/HoldingPeriod.lean`). The anniversary of a date in the last year `u128` holds is not the
law's, which needs a year after it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Holding

variable {a b : taxes.Date} {y m n : U128} {o : Bool}

/-- A Rust date has the year, month and day of `d`. -/
def Reads (r : taxes.Date) (d : Date) : Prop := r.year.val = d.year ∧ r.month.val = d.month ∧ r.day.val = d.day

/-- A Rust date that reads as a date is a day, and is read as it. -/
theorem reads_date {r : taxes.Date} {d : Date} (h : Reads r d) : dateValid r ∧ date r = d := by
  obtain ⟨year, month, day⟩ := h
  have valid : dateValid r := by
    unfold dateValid; rw [year, month, day]; exact ⟨d.month_valid.1, d.month_valid.2, d.day_valid.1, d.day_valid.2⟩
  refine ⟨valid, ?_⟩
  unfold date; rw [dite_eq_left_of_eq_true (eq_true valid)]; cases d; simp only [Date.mk.injEq]; exact ⟨year, month, day⟩

theorem is_leap : taxes.holding.is_leap y = .ok o → o = leap y.val := by
  unfold taxes.holding.is_leap leap; back; simp only [rem_inv]; grind

theorem days_in : taxes.holding.days_in y m = .ok n → n.val = daysIn y.val m.val := by
  unfold taxes.holding.days_in daysIn; back; simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]; grind [is_leap]

theorem holding_anniversary (ha : dateValid a) (room : a.year.val < U128.max) :
    taxes.holding.holding_anniversary a = .ok b → Reads b (US.holdingAnniversary (date a)) := by
  unfold taxes.holding.holding_anniversary; back
  simp only [Reads, US.holdingAnniversary, Date.withYear, date, ha, _root_.dite_true]
  rintro (⟨h, -⟩ | ⟨-, y, hy, d, hd, m, hm, rfl⟩)
  · rw [h] at room; simp [core.num.U128.MAX, U128.rMax] at room; scalar_tac
  · simp [hy, hm, days_in hd]

end Merrillfront.Law.RustTaxes.Returned.Holding

module

public import Merrillfront.Law.Engine.Returned.Carry
public import Merrillfront.Law.Canada.AtRate

/-!
# Whatever the Rust converts, it converts as the law does

`currency.rs`, and `canada/at_rate.rs`: `canada_at` reads Canada's figures, in Canadian cents, at a rate (`Canada.Rates.at`): each amount to the nearest cent, a
half to the even one, and each width the difference of its two ends converted.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Currency

variable {n d y a w num den : U128}

/-- A fraction rounds alike in its lowest terms or not. -/
theorem rounded_div (n : ℕ) {d : ℕ} (pos : 0 < d) : rounded (n / d) = nearest n d := by
  obtain ⟨k, hn, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n (d := d) (by omega)
  push_cast at hn hd
  unfold rounded
  have ha : 0 ≤ (n / d : ℚ).num := Rat.num_nonneg.mpr (div_nonneg n.cast_nonneg d.cast_nonneg)
  have hb := (n / d : ℚ).den_pos
  generalize (n / d : ℚ).num = a at *; generalize (n / d : ℚ).den = b at *
  have hk : 0 < k := by by_contra h; nlinarith [Int.natCast_pos.mpr pos, Int.natCast_pos.mpr hb]
  lift k to ℕ using hk.le; lift a to ℕ using ha
  obtain rfl : n = k * a := by exact_mod_cast hn
  obtain rfl : d = k * b := by exact_mod_cast hd
  have hk : 0 < k := by omega
  simp only [nearest, Int.toNat_natCast, Nat.mul_div_mul_left _ _ hk, Nat.mul_mod_mul_left, Nat.mul_left_comm 2 k, gt_iff_lt, Nat.mul_lt_mul_left hk,
    Nat.mul_left_cancel_iff hk]

theorem nearest_ : taxes.currency.nearest n d = .ok y → y.val = rounded (n.val / d.val) := by
  unfold taxes.currency.nearest; back; simp only [rem_inv]
  rintro ⟨q, ⟨h, hq⟩, r, ⟨-, hr⟩, g, hg, run⟩
  have := Nat.mod_lt n.val (Nat.pos_of_ne_zero h)
  rw [rounded_div _ (Nat.pos_of_ne_zero h)]; unfold nearest; grind

@[grind →] theorem at_rate : taxes.canada.at_rate.at_rate a num den = .ok y → y.val = Canada.atRate (num.val / den.val) a.val := by
  unfold taxes.canada.at_rate.at_rate Canada.atRate; back; rintro ⟨i, hi, run⟩
  rw [nearest_ run, hi]; push_cast; rw [mul_div_assoc]

@[grind →] theorem width_at : taxes.canada.at_rate.width_at a w num den = .ok y → y.val = Canada.widthAt (num.val / den.val) a.val w.val := by
  runs taxes.canada.at_rate.width_at Canada.widthAt

@[grind →] theorem schedule_at {s t : taxes.schedule.Schedule} (run : taxes.canada.at_rate.schedule_at s num den = .ok t) :
    schedule t = Canada.scheduleAt (num.val / den.val) (schedule s) := by
  revert run; unfold taxes.canada.at_rate.schedule_at; back; rintro ⟨top, bands, run, rfl⟩
  have := list_loop s.bands.val (·.2.2.val) (fun x l y => y.1 = s.top ∧ y.2.val.map band = x.1.val.map band ++ Canada.bandsAt (num.val / den.val) x.2.1.val (l.map band)) (by
    rintro ⟨out, start, i⟩ o; unfold taxes.canada.at_rate.schedule_at_loop.body; back
    rintro (⟨h, b, hb, w, hw, out', ho, k, hk, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨b, hb, hi, fun l y hy => ⟨hy.1, ?_⟩⟩
      rw [hy.2, ho, hk]; simp [Canada.bandsAt, band, width_at hw]
    · exact ⟨by simpa using h, rfl, by simp [Canada.bandsAt]⟩) run
  simpa [schedule, Canada.scheduleAt] using ⟨this.2, congrArg _ this.1⟩

@[grind →] theorem tapered_at {s t : taxes.canada.income_tax.Tapered} : taxes.canada.at_rate.tapered_at s num den = .ok t → tapered t = (tapered s).at (num.val / den.val) := by
  runs taxes.canada.at_rate.tapered_at Canada.Tapered.at, tapered

@[grind →] theorem part_at {s t : taxes.canada.income_tax.Part} : taxes.canada.at_rate.part_at s num den = .ok t → part t = (part s).at (num.val / den.val) := by
  runs taxes.canada.at_rate.part_at Canada.Part.at, part

@[grind →] theorem payroll_at {s t : taxes.canada.payroll.Payroll} : taxes.canada.at_rate.payroll_at s num den = .ok t → payroll t = (payroll s).at (num.val / den.val) := by
  runs taxes.canada.at_rate.payroll_at Canada.Payroll.at, payroll

/-- **Canada's figures in another currency are the law's.** -/
theorem canada_at {r t : taxes.canada.income_tax.Rates} : taxes.canada.at_rate.canada_at r num den = .ok t → canadaRates t = (canadaRates r).at (num.val / den.val) := by
  runs taxes.canada.at_rate.canada_at Canada.Rates.at, canadaRates

/-- To the nearest cent, a half up. -/
theorem half_up : taxes.currency.half_up a num den = .ok y → y.val = (2 * a.val * num.val + den.val) / (2 * den.val) := by
  runs taxes.currency.half_up

end Merrillfront.Law.RustTaxes.Returned.Currency

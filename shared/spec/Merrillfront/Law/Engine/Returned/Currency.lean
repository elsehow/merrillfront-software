module

public import Merrillfront.Law.Engine.Returned.Carry
public import Merrillfront.Law.Canada.AtRate

/-!
# Whatever the Rust converts, it converts as the law does

`taxes::currency::canada_at` reads Canada's figures, in Canadian cents, at a rate (`Canada.Rates.at`): each amount to the nearest cent, a
half to the even one, and each width the difference of its two ends converted.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Currency

variable {n d y a w num den : U128}

@[grind →] theorem nearest_ : taxes.currency.nearest n d = .ok y → y.val = nearest n.val d.val := by
  unfold taxes.currency.nearest nearest; back; simp only [rem_inv]
  rintro ⟨q, ⟨h, hq⟩, r, ⟨-, hr⟩, g, hg, run⟩
  have := Nat.mod_lt n.val (Nat.pos_of_ne_zero h)
  grind

@[grind →] theorem at_rate : taxes.currency.at_rate a num den = .ok y → y.val = Canada.atRate num.val den.val a.val := by
  runs taxes.currency.at_rate Canada.atRate

@[grind →] theorem width_at : taxes.currency.width_at a w num den = .ok y → y.val = Canada.widthAt num.val den.val a.val w.val := by
  runs taxes.currency.width_at Canada.widthAt

@[grind →] theorem schedule_at {s t : taxes.schedule.Schedule} (run : taxes.currency.schedule_at s num den = .ok t) :
    schedule t = Canada.scheduleAt num.val den.val (schedule s) := by
  revert run; unfold taxes.currency.schedule_at; back; rintro ⟨top, bands, run, rfl⟩
  have := list_loop s.bands.val (·.2.2.val) (fun x l y => y.1 = s.top ∧ y.2.val.map band = x.1.val.map band ++ Canada.bandsAt num.val den.val x.2.1.val (l.map band)) (by
    rintro ⟨out, start, i⟩ o; unfold taxes.currency.schedule_at_loop.body; back
    rintro (⟨h, b, hb, w, hw, out', ho, k, hk, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨b, hb, hi, fun l y hy => ⟨hy.1, ?_⟩⟩
      rw [hy.2, ho, hk]; simp [Canada.bandsAt, band, width_at hw]
    · exact ⟨by simpa using h, rfl, by simp [Canada.bandsAt]⟩) run
  simpa [schedule, Canada.scheduleAt] using ⟨this.2, congrArg _ this.1⟩

@[grind →] theorem tapered_at {s t : taxes.canada.Tapered} : taxes.currency.tapered_at s num den = .ok t → tapered t = (tapered s).at num.val den.val := by
  runs taxes.currency.tapered_at Canada.Tapered.at, tapered

@[grind →] theorem part_at {s t : taxes.canada.Part} : taxes.currency.part_at s num den = .ok t → part t = (part s).at num.val den.val := by
  runs taxes.currency.part_at Canada.Part.at, part

@[grind →] theorem payroll_at {s t : taxes.canada.Payroll} : taxes.currency.payroll_at s num den = .ok t → payroll t = (payroll s).at num.val den.val := by
  runs taxes.currency.payroll_at Canada.Payroll.at, payroll

/-- **Canada's figures in another currency are the law's.** -/
theorem canada_at {r t : taxes.canada.Rates} : taxes.currency.canada_at r num den = .ok t → canadaRates t = (canadaRates r).at num.val den.val := by
  runs taxes.currency.canada_at Canada.Rates.at, canadaRates

/-- To the nearest cent, a half up. -/
theorem half_up : taxes.currency.half_up a num den = .ok y → y.val = (2 * a.val * num.val + den.val) / (2 * den.val) := by
  runs taxes.currency.half_up

end Merrillfront.Law.RustTaxes.Returned.Currency

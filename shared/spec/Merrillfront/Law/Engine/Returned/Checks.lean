module

public import Merrillfront.Law.Engine.Returned

/-!
# What a run says of its figures

`taxes::returns::assemble` starts by refusing figures with a rate over 100%
or a fraction over nothing, so a run that returned had none.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned

theorem check_schedule {s : taxes.schedule.Schedule} (run : taxes.schedule.check s = .ok ()) : scheduleOk s := by
  revert run; unfold taxes.schedule.check; back; rintro ⟨t, run, ht⟩
  have := list_loop s.bands.val (·.val) (fun _ l t => (∀ b ∈ l, b.rate.val ≤ 1000000) ∧ t = s.top)
    (by rintro i o; runs taxes.schedule.check_loop.body) run
  simp_all [scheduleOk]

theorem check_figures {y : taxes.us.Figures} (run : taxes.us.check_figures y = .ok ()) : figuresOk y := by
  revert run; unfold taxes.us.check_figures taxes.us.check_filings; back
  rintro ⟨_, ⟨_, a, _, b, c⟩, _, ⟨_, d, _, e, f⟩, _, ⟨_, g, _, h, i⟩, p⟩
  refine ⟨fun f' => ?_, p⟩
  cases f' <;> simp only [perFiling, id, check_schedule, *, and_self]

theorem check_rates {r : taxes.canada.Rates} (run : taxes.canada.check_rates r = .ok ()) : canadaRatesOk r := by
  revert run; unfold taxes.canada.check_rates taxes.canada.check_part; back
  rintro ⟨_, ⟨_, a, h⟩, _, ⟨_, b, k⟩, p⟩
  have := check_schedule a; have := check_schedule b
  simp_all [canadaRatesOk, partOk]

end Merrillfront.Law.RustTaxes.Returned

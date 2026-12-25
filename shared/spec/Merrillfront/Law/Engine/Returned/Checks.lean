module

public import Merrillfront.Law.Engine.Returned.US.Carryover

/-!
# What a run says of its figures

`taxes::returns::assemble` starts by refusing figures with a rate over 100%
or a fraction over nothing, a person whose spouse names nobody,
and carryovers of the wrong length, so a run that returned had none.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned

theorem check_schedule {s : taxes.schedule.Schedule} (run : taxes.schedule.check s = .ok ()) : scheduleOk s := by
  revert run; unfold taxes.schedule.check; back; rintro ⟨t, run, ht⟩
  have := list_loop s.bands.val (·.val) (fun _ l t => (∀ b ∈ l, b.rate.val ≤ 1000000) ∧ t = s.top)
    (by rintro i o; runs taxes.schedule.check_loop.body) run
  simp_all [scheduleOk]

theorem check_figures {y : taxes.us.rates.Figures} (run : taxes.us.rates.check_figures y = .ok ()) : figuresOk y := by
  revert run; unfold taxes.us.rates.check_figures taxes.us.rates.check_filings; back
  rintro ⟨_, ⟨_, a, _, b, c⟩, _, ⟨_, d, _, e, f⟩, _, ⟨_, g, _, h, i⟩, p⟩
  refine ⟨fun f' => ?_, p⟩
  cases f' <;> simp only [perFiling, id, check_schedule, *, and_self]

theorem check_rates {r : taxes.canada.income_tax.Rates} (run : taxes.canada.income_tax.check_rates r = .ok ()) : canadaRatesOk r := by
  revert run; unfold taxes.canada.income_tax.check_rates taxes.canada.income_tax.check_part; back
  rintro ⟨_, ⟨_, a, h⟩, _, ⟨_, b, k⟩, p⟩
  have := check_schedule a; have := check_schedule b
  simp_all [canadaRatesOk, partOk]

/-- `w` names only people among `n`, and carries lists of the law's lengths. -/
structure PersonOk (n : ℕ) (w : taxes.returns.Person) : Prop where
  us : ∀ q, w.us_view.spouse = some q → q.val < n
  canada : ∀ q, w.canada_view.spouse = some q → q.val < n
  foreign : ∀ c s, Carry.ten (perSource id (perCategory id w.carried.us.foreign c) s)
  minimum : w.carried.canada.minimum.val.length = 7
  gifts : w.carried.canada.gifts.val.length = 5

theorem check_name {o : Option Usize} {n : Usize} {u : Unit} (run : taxes.returns.check_name o n = .ok u) : ∀ q, o = some q → q.val < n.val := by
  cases o <;> revert run <;> unfold taxes.returns.check_name <;> back <;> grind

theorem check_years {c : taxes.PerSource taxes.us.carryover.Carried} {u : Unit} (run : taxes.returns.check_years c = .ok u) :
    ∀ s, Carry.ten (perSource id c s) := by
  revert run; unfold taxes.returns.check_years; back; simp only [UScalar.eq_equiv]
  rintro h s; cases s <;> simp_all [Carry.ten, perSource]

theorem check_person {w : taxes.returns.Person} {n : Usize} {u : Unit} (run : taxes.returns.check_person w n = .ok u) : PersonOk n.val w := by
  revert run; unfold taxes.returns.check_person; back; simp only [UScalar.eq_equiv]
  rintro ⟨_, a, _, b, _, d, _, e, _, f, h⟩
  exact ⟨check_name a, check_name b, fun k => by cases k; exacts [check_years d, check_years e], by simpa using f, by simpa using h⟩

/-- **What a run that returned says of its input.** -/
theorem check {x : taxes.returns.Input} {u : Unit} (run : taxes.returns.check x = .ok u) :
    figuresOk x.us_figures ∧ canadaRatesOk x.canada_rates ∧ ∀ w ∈ x.people.val, PersonOk x.people.length w := by
  revert run; unfold taxes.returns.check; back
  rintro ⟨_, a, _, b, run⟩
  have := list_loop x.people.val (·.val) (fun _ l _ => ∀ w ∈ l, PersonOk x.people.length w) ?_ run
  · exact ⟨check_figures a, check_rates b, by simpa using this⟩
  · rintro p o; unfold taxes.returns.check_loop.body; back
    rintro (⟨h, w, hw, _, hc, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨w, hw, hp, fun l _ ih => by simpa using ⟨check_person hc, ih⟩⟩
    · simpa using h

end Merrillfront.Law.RustTaxes.Returned

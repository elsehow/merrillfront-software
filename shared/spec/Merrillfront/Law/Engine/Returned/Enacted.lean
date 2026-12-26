module

public import Merrillfront.Law.Engine.Returned.Currency
public import Merrillfront.Law.US.Rates
public import Merrillfront.Law.Canada.Rates

/-!
# The Rust's figures are the law's

`enacted.rs`: what each country has enacted for a year. Both state every figure, the Rust in dollars and the law in cents. A year of the Rust's reads
as the law's (`usOf`, `canadaOf`), and Lean computes that each is the page's.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Enacted

open taxes

variable {n : Usize}

/-- An entry of a table, in cents. -/
def cents (a : Array U128 n) (i : ℕ) : ℕ := (a.val[i]?.elim 0 (·.val)) * 100

/-- Hundredths of a percent. -/
def percent (n : ℕ) : Rate := ⟨min (n * 100) 1000000, Nat.min_le_right _ _⟩

@[grind =] theorem dollars_ {a y : U128} : enacted.dollars a = .ok y ↔ y.val = a.val * 100 := by unfold enacted.dollars; back

@[grind →] theorem rate_ {a y : U128} : enacted.rate a = .ok y → rate y = percent a.val := by
  unfold enacted.rate; back; intro h; simp [rate, percent, h]

@[grind →] theorem band_ {a b p : U128} {y : schedule.Band} : enacted.band a b p = .ok y → band y = ⟨b.val * 100 - a.val * 100, percent p.val⟩ := by
  unfold enacted.band; back; rintro ⟨i, hi, w, hw, r, hr, rfl⟩
  simp only [band, dollars_.1 hw, rate_ hr]; congr 1; omega

@[grind →] theorem seven_ {e : Array U128 6#usize} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : U128} {le} {s : schedule.Schedule} :
    enacted.seven e (Array.make 7#usize [p₁, p₂, p₃, p₄, p₅, p₆, p₇] le) = .ok s →
    schedule s = ⟨[⟨cents e 0, percent p₁.val⟩, ⟨cents e 1 - cents e 0, percent p₂.val⟩, ⟨cents e 2 - cents e 1, percent p₃.val⟩,
      ⟨cents e 3 - cents e 2, percent p₄.val⟩, ⟨cents e 4 - cents e 3, percent p₅.val⟩, ⟨cents e 5 - cents e 4, percent p₆.val⟩], percent p₇.val⟩ := by
  unfold enacted.seven; back; grind [schedule, cents, Array.make]

@[grind →] theorem five_ {e : Array U128 4#usize} {l : U128} {s : schedule.Schedule} : enacted.five e l = .ok s →
    schedule s = ⟨[⟨cents e 0, percent l.val⟩, ⟨cents e 1 - cents e 0, percent 2050⟩, ⟨cents e 2 - cents e 1, percent 2600⟩,
      ⟨cents e 3 - cents e 2, percent 2900⟩], percent 3300⟩ := by
  unfold enacted.five; back; grind [schedule, cents]

@[grind →] theorem ordinary_ {e : Array U128 6#usize} {s : schedule.Schedule} : enacted.ordinary e = .ok s →
    schedule s = US.ordinaryRates (cents e 0) (cents e 1) (cents e 2) (cents e 3) (cents e 4) (cents e 5) := by
  unfold enacted.ordinary; intro run; rw [seven_ run]; rfl

@[grind →] theorem gains_ {e : Array U128 2#usize} {s : schedule.Schedule} : enacted.capital_gains e = .ok s →
    schedule s = US.capitalGainRates (cents e 0) (cents e 1 - cents e 0) := by
  unfold enacted.capital_gains US.capitalGainRates; back
  grind [schedule, cents, show percent 0 = pct 0 from rfl, show percent 1500 = pct 15 from rfl, show percent 2000 = pct 20 from rfl]

@[grind →] theorem minimum_ {e : U128} {s : schedule.Schedule} : enacted.minimum e = .ok s → schedule s = US.minimumRates (e.val * 100) := by
  unfold enacted.minimum US.minimumRates; back; grind [schedule, show percent 2600 = pct 26 from rfl, show percent 2800 = pct 28 from rfl]

@[grind →] theorem amounts_ {a : Array U128 3#usize} {y : us.rates.PerFiling U128} : enacted.amounts a = .ok y →
    y.joint.val = cents a 0 ∧ y.separate.val = cents a 1 ∧ y.other.val = cents a 2 := by
  unfold enacted.amounts; back; grind [cents]

@[grind →] theorem exemption_ {y : enacted.Us} {i : Usize} {e : us.rates.Exemption} : enacted.exemption y i = .ok e →
    exemption e = ⟨cents y.exemption i.val, cents y.phase_out_from i.val⟩ := by
  unfold enacted.exemption; back; grind [exemption, cents]

theorem rates_ext {r s : US.Rates} (h₁ : ∀ f, r.ordinary f = s.ordinary f) (h₂ : ∀ f, r.capitalGains f = s.capitalGains f)
    (h₃ : ∀ f, r.basicDeduction f = s.basicDeduction f) (h₄ : ∀ f, r.agedDeduction f = s.agedDeduction f) (h₅ : r.senior = s.senior)
    (h₆ : ∀ f, r.exemption f = s.exemption f) (h₇ : r.phaseOut = s.phaseOut) (h₈ : ∀ f, r.minimum f = s.minimum f) : r = s :=
  (US.Rates.mk.injEq ..).mpr ⟨funext h₁, funext h₂, funext h₃, funext h₄, h₅, funext h₆, h₇, funext h₈⟩

/-- A filing's place in a table. -/
def place : US.Filing → ℕ | .joint => 0 | .separate => 1 | .other => 2

/-- A cell of a table with a row for each filing, in cents. -/
def cell {m : Usize} (a : Array (Array U128 m) 3#usize) (f : US.Filing) (i : ℕ) : ℕ := a.val[place f]?.elim 0 (cents · i)

/-- A year of the US's, as the law's. -/
def usOf (y : enacted.Us) : US.Rates where
  ordinary f := let a := cell y.ordinary f; US.ordinaryRates (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  capitalGains f := let a := cell y.gains f; US.capitalGainRates (a 0) (a 1 - a 0)
  basicDeduction f := cents y.basic (place f)
  agedDeduction f := cents y.aged (place f)
  senior := 600000
  exemption f := ⟨cents y.exemption (place f), cents y.phase_out_from (place f)⟩
  phaseOut := percent y.phase_out.val
  minimum f := US.minimumRates (cents y.minimum (place f))

theorem us_figures_ {y : enacted.Us} {o : us.rates.Figures} : enacted.us_figures y = .ok o → figures o = usOf y := by
  unfold enacted.us_figures; back; intro run
  refine rates_ext (fun f => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_) ?_ (fun f => ?_) ?_ (fun f => ?_) <;>
    (try cases f) <;> dsimp only [figures, usOf] <;> grind [perFiling, place, cell, cents]

/-- **The US's figures are the law's.** -/
theorem us_ {year : U32} {o : us.rates.Figures} (run : enacted.us year = .ok o) : figures o = US.enacted year.val := by
  revert run; unfold enacted.us US.enacted; back
  rintro ⟨_, -, ⟨h, run⟩ | ⟨h, ⟨h', run⟩ | ⟨h', run⟩⟩⟩ <;> simp only [*, ite_true, ite_false] <;> rw [us_figures_ run] <;>
    refine rates_ext (fun f => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_) rfl (fun f => ?_) rfl (fun f => ?_) <;> cases f <;> rfl

@[grind →] theorem tapered_ {a : Array U128 2#usize} {p : U128} {y : canada.income_tax.Tapered} : enacted.tapered a p = .ok y →
    tapered y = ⟨cents a 0, cents a 1, percent p.val⟩ := by
  unfold enacted.tapered; back; grind [tapered, cents]

/-- A year of Canada's, as the law's. -/
def canadaOf (y : enacted.Canada) : Canada.Rates where
  rrspLimit := y.rrsp_limit.val * 100
  federal := Canada.federalPart (percent y.federal_lowest.val) (cents y.federal 0) (cents y.federal 1) (cents y.federal 2) (cents y.federal 3)
    (cents y.basic 0) (cents y.basic 1) (cents y.age 0) (cents y.age 1) (y.employment.val * 100)
  province := Canada.bcPart (percent y.bc_lowest.val) (cents y.bc 0) (cents y.bc 1) (cents y.bc 2) (cents y.bc 3) (cents y.bc 4) (cents y.bc 5)
    (y.bc_basic.val * 100) (cents y.bc_age 0) (cents y.bc_age 1) (cents y.bc_reduction 0) (cents y.bc_reduction 1)
  payroll := Canada.payrollOf (cents y.pensionable 0) (cents y.pensionable 1) (percent y.base.val) (y.insurable.val * 100) (percent y.ei.val)
  oasThreshold := y.oas_threshold.val * 100
  minimumExemption := cents y.federal 2
  instalmentThreshold := 300000

theorem canada_rates_ {y : enacted.Canada} {o : canada.income_tax.Rates} : enacted.canada_rates y = .ok o → canadaRates o = canadaOf y := by
  unfold enacted.canada_rates; back; simp only [dollars_]; intro run
  repeat obtain ⟨_, _, run⟩ := run
  simp only [canadaRates, part, payroll, fraction, canadaOf, Canada.federalPart, Canada.bcPart, Canada.payrollOf, Canada.Rates.mk.injEq, Canada.Part.mk.injEq,
    Canada.Payroll.mk.injEq, UScalar.ofNatCore_val_eq, true_and]
  repeat' apply And.intro
  all_goals first
    | refine Eq.trans (by first | exact rate_ (by with_reducible assumption) | exact tapered_ (by with_reducible assumption) |
        exact five_ (by with_reducible assumption) | exact seven_ (by with_reducible assumption)) ?_; rfl
    | simp only [cents, *, Option.elim_some, UScalar.ofNatCore_val_eq, Nat.add_mul, Nat.add_sub_cancel_right]

/-- **Canada's figures are the law's.** -/
theorem canada_ {year : U32} {o : canada.income_tax.Rates} (run : enacted.canada year = .ok o) :
    canadaRates o = Canada.enacted year.val := by
  revert run; unfold enacted.canada Canada.enacted; back
  rintro ⟨_, -, ⟨h, run⟩ | ⟨h, ⟨h', run⟩ | ⟨h', run⟩⟩⟩ <;> simp only [*, ite_true, ite_false] <;> rw [canada_rates_ run] <;> rfl

end Merrillfront.Law.RustTaxes.Returned.Enacted

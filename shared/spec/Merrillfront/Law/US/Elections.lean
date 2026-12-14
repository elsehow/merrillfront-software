module

public import Merrillfront.Law.US.Return

/-!
# Two elections on a US return

§63 lets a filer itemize. §911 lets a qualified individual exclude
foreign earnings. The first changes the deductions against income. The
second also changes the rates on what remains. This module calculates the
two taxes before foreign credits, plus the NIIT and early distribution tax.

The scope is wages for one qualifying worker in a calendar year. Eligibility,
the effective election and qualifying days are facts supplied by the filer.
The wages are included in the original totals. No housing exclusion,
expenses allocable to excluded wages or change in the §219 deduction is
assumed. This keeps §86, the senior phase-out and §1411(d) on the original
income. The case requires AGI at least as large as the exclusion. A separate
allocation under §911(d)(6) is required before claiming any foreign credit.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- §63(a), (b), (d), (e). The itemized amounts already reflect the
applicable limits and the adjustments for minimum tax. Gifts are included
in those amounts. Only a nonitemizer gets the separate §170(p) deduction. -/
inductive Deductions where
  | standard
  | itemized (regular minimum : ℕ)

/-- Rev. Proc. 2025-32 §3.39 and §911(b)(2)(A). Prorate in cents once
over the qualifying days in 2026. -/
def excluded2026 (earnings : ℕ) (days : Fin 366) : ℕ :=
  min earnings (132_900_00 * days.val / 365)

theorem exclusion_le (earnings : ℕ) (days : Fin 366) :
    excluded2026 earnings days ≤ earnings ∧ excluded2026 earnings days ≤ 132_900_00 := by
  have := days.isLt
  unfold excluded2026
  omega

namespace Election

variable (y : Rates) (f : Filing) (t : Totals) (d : Deductions) (excluded : ℕ)

/-- §151(d)(5)(C) uses modified AGI. §170(p) uses AGI after exclusion. -/
def taxable : ℕ :=
  let income := agi f t - excluded
  match d with
  | .standard =>
    income - standard y f t - senior y f t -
      min (giftCap f) (min t.cash ((pct 60).of income))
  | .itemized allowed _ => income - allowed - senior y f t

def excess : ℕ :=
  let income := agi f t - excluded
  let allowed := match d with
    | .standard => min (giftCap f) (min t.cash ((pct 60).of income))
    | .itemized _ allowed => allowed
  let base := income - allowed
  let amount := base + increase y f base
  amount - (y.exemption f).allowed y.phaseOut amount

/-- §911(f)(1)(A), (2)(A). Only the preference left in taxable income
can receive §1(h) rates. The excluded wages occupy the lower bands. -/
def regular : ℕ :=
  let base := taxable y f t d excluded
  let tax := gainsTax (y.ordinary f) (y.capitalGains f)
  tax (base + excluded) (min t.preferred base) - tax excluded 0

/-- §911(f)(1)(B), (2)(B). Minimum tax has its own taxable excess.
The capital-gain bands start above the adjusted regular ordinary base. -/
def minimum : ℕ :=
  let base := excess y f t d excluded
  let ordinary := taxable y f t d excluded - t.preferred
  let tax := tentative (y.minimum f) (y.capitalGains f)
  tax (base + excluded) (min t.preferred base) (ordinary + excluded) - tax excluded 0 0

def beforeCredits : ℕ :=
  max (regular y f t d excluded) (minimum y f t d excluded) + niitOn f t + additional t

/-- Without either election this is the existing return. -/
theorem unchanged :
    beforeCredits y f t .standard 0 = US.beforeCredits y f t := by
  simp [beforeCredits, US.beforeCredits, regular, minimum, taxable, excess, regularTax,
    tentativeTax, taxableExcess, amti, regularBase, taxableIncome, charitable, tentative,
    gainsTax, stacked, show ∀ x z : ℕ, x - min z x = x - z by intros; omega, Schedule.owed_zero]

/-- At the same exclusion a larger allowed deduction cannot increase the
taxable amount. This says nothing about which election is better after AMT. -/
theorem itemized_le (r m : ℕ)
    (enough : standard y f t + min (giftCap f) (min t.cash ((pct 60).of (agi f t - excluded))) ≤ r) :
    taxable y f t (.itemized r m) excluded ≤ taxable y f t .standard excluded := by
  simp only [taxable]
  omega

/-- The nonitemizer deducts $16,100 plus $1,000 in 2026. The itemizer
claims $20,000 including the gift, and has $15,000 allowed for AMT. -/
example :
    let t := { Totals.zero with wages := 120_000_00, cash := 1_000_00 }
    taxable rates2026 .other t .standard 0 = 102_900_00 ∧
    taxable rates2026 .other t (.itemized 20_000_00 15_000_00) 0 = 100_000_00 ∧
    excess rates2026 .other t (.itemized 20_000_00 15_000_00) 0 = 14_900_00 := by decide

/-- $10,000 above the exclusion and standard deduction falls in the 24% band. -/
example :
    let t := { Totals.zero with wages := 159_000_00 }
    let x := excluded2026 150_000_00 365
    x = 132_900_00 ∧ regular rates2026 .other t .standard x = 2_400_00 := by decide

end Election
end Merrillfront.Law.US

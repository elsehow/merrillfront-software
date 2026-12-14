module

public import Merrillfront.Law.Canada

/-!
# CPP on self-employment alone

For a full-year Canadian resident with only contributory self-employed
earnings, Canada Pension Plan s. 10(1), (1.1) and (1.2) applies the three
bands in `Payroll` without any exemption or contribution used by wages.
Schedules 1 and 2 give twice the employee rate in each band. Double the
unrounded amounts. The model rounds the original and additional portions
down to cents and assigns any odd cent of the original base to the credit.

ITA s. 60(e)(i) deducts half of the original base. Section 60(e)(ii)
deducts all additional contributions. Section 118.7(c) uses the balance
as the base for a non-refundable credit. This is the base of the credit,
before multiplication by the applicable rate.

The caller supplies net contributory earnings and establishes coverage.
Mixed employment, QPP, voluntary EI and social security agreements are
outside this calculation. Sources are the [CPP](https://laws-lois.justice.gc.ca/eng/acts/C-8/FullText.html)
and the [Income Tax Act](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

namespace SelfEmployed

variable (p : Payroll) (earnings : ℕ)

def bothShares (schedule : Schedule) (amount : ℕ) : ℕ :=
  2 * Schedule.owed schedule.bands schedule.top amount / 1_000_000

def original : ℕ := bothShares p.baseCpp earnings

def additional : ℕ := bothShares p.enhanced earnings

def contribution : ℕ := original p earnings + additional p earnings

def deduction : ℕ := original p earnings / 2 + additional p earnings

def creditBase : ℕ := contribution p earnings - deduction p earnings

/-- Only the undeducted half of the original contribution reaches the credit. -/
theorem split :
    creditBase p earnings + deduction p earnings = contribution p earnings ∧
    creditBase p earnings = original p earnings - original p earnings / 2 := by
  unfold creditBase contribution deduction
  omega

/-- At the 2026 ceiling, of $9,292.90 paid, $5,773.45 is deductible and
$3,519.45 enters the credit calculation. -/
example :
    contribution payroll2026 135_000_00 = 9_292_90 ∧
    deduction payroll2026 135_000_00 = 5_773_45 ∧
    creditBase payroll2026 135_000_00 = 3_519_45 := by decide

/-- Hold dollar thresholds fixed to isolate Schedule 1's change. -/
example :
    let next := (Rates.inForce 2027 rates2026).payroll
    contribution payroll2026 50_000_00 = 5_533_50 ∧
    deduction payroll2026 50_000_00 = 3_231_75 ∧
    creditBase payroll2026 50_000_00 = 2_301_75 ∧
    contribution next 50_000_00 = 5_347_50 ∧
    creditBase next 50_000_00 = 2_208_75 := by decide

end SelfEmployed
end Merrillfront.Law.Canada

module

public import Merrillfront.Law.Schedule

/-!
# CPP, CPP2 and EI contributions on wages

What an employee pays on wages each year, from the CRA's pages of rates and
maximums (CPP, modified 2026-11-09; CPP2, modified 2026-11-09; EI, modified
2025-09-16): the Canada Pension Plan on the earnings between the basic
exemption and the year's maximum pensionable earnings; its second additional
contribution (CPP2) on the earnings between those and the year's additional
maximum pensionable earnings; and Employment Insurance on the earnings up to
the maximum insurable earnings. The Canada Pension Plan's s. 8(1) to (1.2)
say what each CPP contribution is on: the base (8(1)) and the first
additional contribution (8(1.1)) each a rate on "the lesser of" the salary
and wages "minus ... the basic exemption" and "the employee's maximum
contributory earnings"; the second additional contribution (8(1.2)) a rate
on the amount by which the salary and wages, "not exceeding the employee's
additional maximum pensionable earnings", exceed "the employee's maximum
pensionable earnings". The CPP rates appear in Schedules 1 and 2
(ss. 11.1, 11.2). Schedule 1 lowers the employee base rate from 4.95%
to 4.75% in 2027. The EI rate and maximums are the CRA's.

Each is a schedule whose top rate is nil (`contribution`), so
it stops at its maximum.

The income tax reads them two ways. s. 118.7 credits the EI premium and "an
employee's contribution under subsection 8(1) of the Canada Pension Plan",
the "employee's base contribution" (CPP s. 8(1)); the BC government's page of
2026 credits says the same, "Only base CPP contributions are eligible for a
tax credit", at 4.95% of the contributory earnings, up to $3,519.45. s.
60(e.1) deducts in computing income the lesser of "an employee's contribution
under subsection 8(1.1) or (1.2) of the Canada Pension Plan" and "the maximum
amount of such contributions payable": the "employee's first additional
contribution" (1%) and "second additional contribution" (CPP2) (CPP s.
8(1.1), (1.2)). So a year's figures split the CPP rate into its base and the
enhancement (`credited`, `enhanced`).

One employer and a whole year are assumed: the basic exemption is prorated
for a part year, and with two employers each deducts until the employee
asks for the excess back. The annual figure on all the wages is what the
year owes either way, except for the proration, which is not stated.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- A contribution: `rate` on the earnings above `floor`, up to `width` more. -/
def contribution (floor width : ℕ) (rate : Rate) : Schedule := ⟨[⟨floor, pct 0⟩, ⟨width, rate⟩], pct 0⟩

/-- **A year's contributions on wages.** The CPP's basic exemption, its
contributory earnings (the year's maximum pensionable earnings less the
exemption), CPP2's additional earnings (the year's additional maximum less
the maximum), and EI's maximum insurable earnings; the CPP rate split into
its `base` and its `first` additional rate, CPP2's `second` rate, and EI's.
Given as widths, so no maximum can be below the one under it. -/
structure Payroll where
  exemption : ℕ
  contributory : ℕ
  additional : ℕ
  insurable : ℕ
  base : Rate
  first : Rate
  second : Rate
  ei : Rate

namespace Payroll

/-- The base CPP contribution (CPP s. 8(1)), which s. 118.7(b) credits. -/
def baseCpp (p : Payroll) : Schedule := contribution p.exemption p.contributory p.base

/-- The EI premium, which s. 118.7(a) credits. -/
def premium (p : Payroll) : Schedule := contribution 0 p.insurable p.ei

/-- The enhancement: the first additional CPP contribution (CPP s. 8(1.1)),
on the base's band, and the second (s. 8(1.2)), on the band above it, which
s. 60(e.1) deducts. One
schedule, as their bands do not overlap. -/
def enhanced (p : Payroll) : Schedule :=
  ⟨[⟨p.exemption, pct 0⟩, ⟨p.contributory, p.first⟩, ⟨p.additional, p.second⟩], pct 0⟩

/-- **s. 118.7**: what is credited of a year's wages: the base CPP
contribution and the EI premium, each up to its maximum. -/
def credited (p : Payroll) (wages : ℕ) (topUp : ℕ := 0) : ℕ :=
  p.baseCpp.tax wages + p.premium.tax (wages - topUp)

end Payroll

/-! ## Each year's figures

Like the income tax's, each is stated again in `enacted.rs`. -/

/-- **A year's contributions**: the CPP's two ceilings (ss. 18, 18.1) over the
basic exemption of $3,500 (s. 20), its base rate and the additional ones of 1%
and 4% (Schedules 1 and 2), and EI's maximum insurable earnings and rate (EIA
ss. 4, 67). -/
def payrollOf (ceiling second : ℕ) (base : Rate) (insurable : ℕ) (ei : Rate) : Payroll where
  exemption := 350000
  contributory := ceiling - 350000
  additional := second - ceiling
  insurable := insurable
  base := base
  first := pct 1
  second := pct 4
  ei := ei

/-- **2025**: the CRA's pages, but for the second ceiling and the split of the
CPP's 5.95%, from the 2025 return's Schedule 8 (5000-S8: Part 2, line D; Part 3,
lines 11, 12 and 22). -/
def payroll2025 : Payroll := payrollOf 7130000 8120000 (pct 4.95) 6570000 (pct 1.64)

/-- **2026**: the CRA's pages
(https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/canada-pension-plan-cpp/cpp-contribution-rates-maximums-exemptions.html and
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/employment-insurance-ei/ei-premium-rates-maximums.html). -/
def payroll2026 : Payroll := payrollOf 7460000 8500000 (pct 4.95) 6890000 (pct 1.63)

/-- **2027**: the CPP's base rate falls (Schedule 1, as amended by 2026, c. 22,
ss. 42 and 43); the ceilings are those of the CRA's page of limits
(`Canada/Rates.lean`), and EI's the Canada Employment Insurance Commission's
(https://www.canada.ca/en/employment-social-development/news/2026/09/canada-employment-insurance-commission-confirms-2027-employment-insurance-premium-rate.html). -/
def payroll2027 : Payroll := payrollOf 7670000 8740000 (pct 4.75) 7080000 (pct 1.64)

/-- The 2025 maxima of Schedule 8, Part 3: EI, $1,077.48 (the T1's line 31200
maximum); the base contribution on the first ceiling, 4.95% of $67,800,
$3,356.10 (line 11); the first additional, 1%, $678.00 (line 12), and the
second additional, 4% of $9,900, $396.00 (line 22). The enhanced deduction
(line 22215) is their sum, $1,074.00, and the base and first additional
together are the CRA page's maximum, $4,034.10. -/
example :
    payroll2025.premium.tax 6570000 = 107748 ∧ payroll2025.baseCpp.tax 7130000 = 335610 ∧
      payroll2025.enhanced.tax 8120000 = 67800 + 39600 ∧
      payroll2025.baseCpp.tax 7130000 + payroll2025.enhanced.tax 7130000 = 403410 := by
  decide

/-- The CRA's maxima for 2026: the CPP contribution, $4,230.45, base and first
additional together, of which the base is $3,519.45 (the BC government's page
of credits); CPP2, $416; EI, $1,123.07. -/
example :
    payroll2026.baseCpp.tax 7460000 = 351945 ∧ payroll2026.enhanced.tax 7460000 = 71100 ∧
      351945 + 71100 = 423045 ∧ payroll2026.enhanced.tax 8500000 = 71100 + 41600 ∧
      payroll2026.premium.tax 6890000 = 112307 := by
  decide

/-- Above every ceiling nothing more is paid, and below the basic exemption no
CPP is: $3,000 of wages pay only EI, $48.90. -/
example : payroll2026.credited 20000000 = 351945 + 112307 ∧ payroll2026.enhanced.tax 20000000 = 112700 ∧
    payroll2026.baseCpp.tax 300000 = 0 ∧ payroll2026.premium.tax 300000 = 4890 := by
  decide

/-- The maxima T4127 states for 2027: the CPP contribution, $4,209.00, base and
first additional together; CPP2, $428.00; EI, $1,161.12. -/
example :
    payroll2027.baseCpp.tax 7670000 + payroll2027.enhanced.tax 7670000 = 420900 ∧
      payroll2027.enhanced.tax 8740000 = payroll2027.enhanced.tax 7670000 + 42800 ∧ payroll2027.premium.tax 7080000 = 116112 := by
  decide

end Merrillfront.Law.Canada

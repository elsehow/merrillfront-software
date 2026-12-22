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
to 4.75% in 2027 (`Canada.Rates.inForce`). The EI rate and maximums
are the CRA's.

Each is a schedule whose top rate is nil (`contribution`), so it keeps every
claim proved of a schedule, and it stops at its maximum (`contribution_le`).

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

What is proved, for every year's figures and every wage:

1. **No contribution exceeds its maximum** (`contribution_le`): each is at
   most what it is on earnings at its ceiling.
2. **Wages less the enhancement never fall as wages rise**
   (`sub_enhanced_mono`): the enhancement, deducted from income, is a
   schedule, so a raise adds at most itself to it.

One employer and a whole year are assumed: the basic exemption is prorated
for a part year, and with two employers each deducts until the employee
asks for the excess back. The annual figure on all the wages is what the
year owes either way, except for the proration, which is not stated. What an
employer deducts from each payment, and the weekly EI benefit, are stated in
`Deductions.lean`.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- No rate. -/
def nil : Rate := ⟨0, by decide⟩

/-- **A schedule whose top rate is nil stops at the end of its bands**: the tax
on an income is the tax on as much of it as the bands hold. -/
theorem owed_capped : ∀ (bands : List Band) (income : ℕ),
    Schedule.owed bands nil income = Schedule.owed bands nil (min income (bands.map (·.width)).sum)
  | [], income => by simp [Schedule.owed, nil]
  | band :: above, income => by
    simp only [Schedule.owed, List.map_cons, List.sum_cons]
    rw [owed_capped above (income - band.width),
      owed_capped above (min income (band.width + (above.map (·.width)).sum) - band.width)]
    have first : min (min income (band.width + (above.map (·.width)).sum)) band.width = min income band.width := by
      omega
    have rest : min (income - band.width) (above.map (·.width)).sum =
        min (min income (band.width + (above.map (·.width)).sum) - band.width) (above.map (·.width)).sum := by
      omega
    rw [first, rest]

/-- A contribution: `rate` on the earnings above `floor`, up to `width` more. -/
def contribution (floor width : ℕ) (rate : Rate) : Schedule := ⟨[⟨floor, nil⟩, ⟨width, rate⟩], nil⟩

/-- **No contribution exceeds its maximum**: what it is on earnings at its
ceiling, `floor + width`. -/
theorem contribution_le (floor width : ℕ) (rate : Rate) (earnings : ℕ) :
    (contribution floor width rate).tax earnings ≤ (contribution floor width rate).tax (floor + width) := by
  unfold Schedule.tax contribution
  rw [owed_capped _ earnings]
  exact Nat.div_le_div_right (Schedule.owed_mono _ _ (by simp; omega))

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
s. 60(e.1) deducts, never more than their maximum (`enhanced_le`). One
schedule, as their bands do not overlap. -/
def enhanced (p : Payroll) : Schedule :=
  ⟨[⟨p.exemption, nil⟩, ⟨p.contributory, p.first⟩, ⟨p.additional, p.second⟩], nil⟩

/-- **s. 118.7**: what is credited of a year's wages: the base CPP
contribution and the EI premium, each up to its maximum. -/
def credited (p : Payroll) (wages : ℕ) (topUp : ℕ := 0) : ℕ :=
  p.baseCpp.tax wages + p.premium.tax (wages - topUp)

/-- A qualifying supplement increases pensionable pay and leaves the
EI premium on the original wages unchanged. -/
theorem qualified_supplement (p : Payroll) (wages supplement : ℕ) :
    p.credited (wages + supplement) supplement =
      p.baseCpp.tax (wages + supplement) + p.premium.tax wages := by
  simp [credited]

/-- What is credited is at most what it is at both ceilings. -/
theorem credited_le (p : Payroll) (wages topUp : ℕ) :
    p.credited wages topUp ≤ p.baseCpp.tax (p.exemption + p.contributory) + p.premium.tax (0 + p.insurable) :=
  Nat.add_le_add (contribution_le _ _ _ _) (contribution_le _ _ _ _)

/-- The enhancement is at most what it is at the CPP2 ceiling. -/
theorem enhanced_le (p : Payroll) (wages : ℕ) :
    p.enhanced.tax wages ≤ p.enhanced.tax (p.exemption + p.contributory + p.additional) := by
  unfold Schedule.tax enhanced
  rw [owed_capped _ wages]
  exact Nat.div_le_div_right (Schedule.owed_mono _ _ (by simp; omega))

/-- **Wages less the enhancement never fall as wages rise.** -/
theorem sub_enhanced_mono (p : Payroll) {wages more : ℕ} (rises : wages ≤ more) :
    wages - p.enhanced.tax wages ≤ more - p.enhanced.tax more := by
  have := Schedule.tax_raise p.enhanced wages (more - wages)
  rw [Nat.add_sub_cancel' rises] at this
  omega

end Payroll

/-! ## Employee schedules

The public payroll table supplies the figures below. Compare them with
the independently worked examples whenever the law changes. -/

-- Begin payroll figures from data/tax/ca/cpp_ei_2026.yaml
def payroll2026 : Payroll where
  exemption := 350000
  contributory := 7460000 - 350000
  additional := 8500000 - 7460000
  insurable := 6890000
  base := ⟨49500, by decide⟩
  first := ⟨10000, by decide⟩
  second := ⟨40000, by decide⟩
  ei := ⟨16300, by decide⟩

def Payroll.inForce (year : ℕ) (p : Payroll) : Payroll :=
  let p := if 2027 ≤ year then
    { p with contributory := 7670000 - 350000, additional := 8740000 - 7670000, insurable := 7080000, base := ⟨47500, by decide⟩, ei := ⟨16400, by decide⟩ }
  else p
  p
-- End payroll figures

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

/-- The contributions on wages for 2027: 2026's, with the changes in force
from 2027 (`Payroll.inForce`), the payroll of `Canada.rates2027`. -/
def payroll2027 : Payroll := Payroll.inForce 2027 payroll2026

/-- CRA 2027 ceilings of $76,700 and $87,400, at the rates in CPP Schedules 1 and 2.
The first ceiling gives $3,477 base and $732 enhanced. CPP2 adds at most $428. -/
example :
    let p := payroll2027
    p.baseCpp.tax 7670000 = 347700 ∧ p.enhanced.tax 7670000 = 73200 ∧
    p.enhanced.tax 8740000 = 73200 + 42800 := by
  decide

/-! ## 2025

The CRA's pages for 2025 state the basic exemption, $3,500, the first
ceiling, $71,300, the base and first additional rates together, 5.95%, EI's
maximum insurable earnings, $65,700, and its rate, 1.64%. Schedule 8 of the
2025 return (5000-S8) states the rest: the additional maximum pensionable
earnings, $81,200 (Part 2, line D), the base rate, 4.95% (Part 3, line 11),
the first additional rate, 1% (line 12) and the second additional rate, 4%
(line 22). -/

-- Begin payroll figures from data/tax/ca/cpp_ei_2025.yaml
def payroll2025 : Payroll where
  exemption := 350000
  contributory := 7130000 - 350000
  additional := 8120000 - 7130000
  insurable := 6570000
  base := ⟨49500, by decide⟩
  first := ⟨10000, by decide⟩
  second := ⟨40000, by decide⟩
  ei := ⟨16400, by decide⟩
-- End payroll figures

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

end Merrillfront.Law.Canada

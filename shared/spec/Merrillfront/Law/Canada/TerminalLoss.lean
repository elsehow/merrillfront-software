module

public import Merrillfront.Law.Canada.Rates

/-!
# Canadian net capital losses on the final and preceding returns

Income Tax Act s. 111(2), official consolidation of November 13, 2026.
Paragraph (2)(a) allows unclaimed net capital losses on the return for the
year of death or the immediately preceding year. Paragraph (1.1)(a) limits
the capital part of each claim to the return's net taxable capital gains.
For ordinary income, paragraph (2)(b) subtracts the claims required for
that capital part and the total amounts deducted under ss. 110.6, 110.61
and 110.62. The final return reduces the latter amount by the preceding
return's excess claim over its capital part, before the preceding return
subtracts any of that amount itself.

The inputs give the two elected claims and the net capital loss available
after claims outside these returns, in allowable Canadian cents. Both
target years and the claimed loss years use the one-half inclusion rate,
so the ratio in s. 111(1.1)(a)(ii) is one. The amounts deducted under
ss. 110.6, 110.61 and 110.62 are supplied as a total. This computation
covers the two ordinary returns for the deceased person. Loss-year
ordering under s. 111(3)(b)(iii), special amounts under s. 111(1.1)(c),
other-year carrybacks and estate elections are outside the calculation.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- Elected claims from the same unclaimed pool of allowable net capital
losses. The pool excludes claims made on other returns. -/
structure DeathLossClaims where
  available : ℕ
  preceding : ℕ
  final : ℕ
  within : preceding + final ≤ available

/-- The two components of a return's deduction under s. 111(1)(b) as
modified by s. 111(2). -/
structure DeathLossDeduction where
  capital : ℕ
  other : ℕ
deriving DecidableEq, Repr

/-- Claims applied to the preceding and final returns, in that order.
`gainsDeductions` totals the prior and current deductions under
ss. 110.6, 110.61 and 110.62. -/
def DeathLossClaims.deductions (claims : DeathLossClaims) (preceding final : Return)
    (gainsDeductions : ℕ) : DeathLossDeduction × DeathLossDeduction :=
  let precedingCapital := min claims.preceding preceding.income.capital
  let finalCapital := min claims.final final.income.capital
  let precedingExcess := claims.preceding - precedingCapital
  let finalExcess := claims.final - finalCapital
  (⟨precedingCapital, precedingExcess - gainsDeductions⟩,
    ⟨finalCapital, finalExcess - (gainsDeductions - precedingExcess)⟩)

/-- Taxable income after the loss claim, given the income remaining after
the return's other deductions. -/
def DeathLossDeduction.taxable (deduction : DeathLossDeduction) (beforeLoss : ℕ) : ℕ :=
  beforeLoss - deduction.capital - deduction.other

/-- Each capital deduction is bounded by that year's net taxable capital
gain. The remainder reaches ordinary income only after the capital gain
is sheltered. Each year's deductions fit its elected claim. -/
theorem DeathLossClaims.deductions_limits (claims : DeathLossClaims) (preceding final : Return)
    (gainsDeductions : ℕ) :
    let d := claims.deductions preceding final gainsDeductions
    d.1.capital ≤ preceding.income.capital ∧ d.2.capital ≤ final.income.capital ∧
      (0 < d.1.other → d.1.capital = preceding.income.capital) ∧
      (0 < d.2.other → d.2.capital = final.income.capital) ∧
      d.1.capital + d.1.other ≤ claims.preceding ∧ d.2.capital + d.2.other ≤ claims.final := by
  dsimp only [deductions]
  omega

/-- Across the two returns, the deductions, the excess blocked by
ss. 110.6, 110.61 and 110.62, and the loss left unclaimed add up to the
available pool. The capital gains deductions reduce the combined excess
once, even when the preceding return's excess is less than those deductions. -/
theorem DeathLossClaims.deductions_conserve (claims : DeathLossClaims) (preceding final : Return)
    (gainsDeductions : ℕ) :
    let d := claims.deductions preceding final gainsDeductions
    let excess := (claims.preceding - d.1.capital) + (claims.final - d.2.capital)
    d.1.other + d.2.other = excess - gainsDeductions ∧
      d.1.capital + d.2.capital + d.1.other + d.2.other + min excess gainsDeductions +
        (claims.available - (claims.preceding + claims.final)) = claims.available := by
  have within := claims.within
  dsimp only [deductions]
  omega

/-- Once capital has been deducted, the effect of the remaining deduction is
limited to the return's remaining taxable income. -/
theorem DeathLossDeduction.taxable_add_used (deduction : DeathLossDeduction) (beforeLoss : ℕ) :
    let beforeOther := beforeLoss - deduction.capital
    deduction.taxable beforeLoss + min deduction.other beforeOther = beforeOther := by
  dsimp only [taxable]
  omega

/-! ## Invented returns with one-half inclusion rates -/

/-- Of the preceding return's $30,000 claim, $15,000 goes to the taxable
capital gain. Its $15,000 excess absorbs that amount of the lifetime
$20,000 capital gains deductions. The final return's $40,000 claim then
deducts $35,000 of its $50,000 of interest. -/
example :
    let preceding : Return := { income := { interest := 70_000_00, gains := 30_000_00 } }
    let final : Return := { income := { interest := 50_000_00, losses := 100_000_00 } }
    let claims : DeathLossClaims := ⟨70_000_00, 30_000_00, 40_000_00, by decide⟩
    let d := claims.deductions preceding final 20_000_00
    d = (⟨15_000_00, 0⟩, ⟨0, 35_000_00⟩) ∧
      d.1.taxable (preceding.net rates2026 - preceding.exempt) = 70_000_00 ∧
      d.2.taxable (final.net rates2026 - final.exempt) = 15_000_00 := by decide

/-- The final return's loss claim offsets its remaining capital gain first.
The preceding return used up the capital-gains deduction hurdle and its
remaining excess reduces other income. -/
example :
    let preceding : Return := { income := { interest := 30_000_00, gains := 20_000_00 } }
    let final : Return := { income := { interest := 15_000_00, gains := 30_000_00 } }
    let claims : DeathLossClaims := ⟨70_000_00, 36_000_00, 30_000_00, by decide⟩
    let d := claims.deductions preceding final 20_000_00
    d = (⟨10_000_00, 6_000_00⟩, ⟨15_000_00, 15_000_00⟩) ∧
      d.1.taxable (preceding.net rates2026 - preceding.exempt) = 24_000_00 ∧
      d.2.taxable (final.net rates2026 - final.exempt) = 0 := by decide

end Merrillfront.Law.Canada

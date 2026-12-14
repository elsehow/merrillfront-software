module

public import Merrillfront.Law.ForeignTax

/-!
# RRSP deductions

ITA s. 146(5), encoded from the statute text, with the CRA's guide T4040
(Rev. 26, modified 2026-11-17).

What a withdrawal adds to income needs no definition of its own: s. 146(8)
includes "all amounts received by the taxpayer in the year as benefits out of
or under registered retirement savings plans", and s. 146.3(5) "all amounts
received by the taxpayer in the year out of or under a registered retirement
income fund", so a return's RRSP and RRIF income is what was withdrawn
(`Canada.Income`, `IncomeTax.lean`). A spousal plan's withdrawal can be the
contributor's income instead (s. 146(8.3); T4040, "Amounts paid from or into
a spousal or common-law partner RRSP"); that is not stated.

* `newRoom`: what a year adds to the deduction limit: 18% of the previous
  year's earned income, up to the year's RRSP dollar limit, less the pension
  adjustment, not below nil (T4040, Chart 3, lines 30 to 34). The definitions
  of "RRSP deduction limit" and "earned income" in s. 146(1) are not encoded:
  the household gives its limit, as its notice of assessment states it.
* `deduction`: s. 146(5): what the taxpayer claims, up to the premiums not
  yet deducted ((a)) and the year's deduction limit ((b)).

A RRIF's minimum amount (s. 146.3(1)) is not stated: the spec's household
keeps no RRIF, so none forces a withdrawal.

What is proved:

1. **A deduction never exceeds the claim, the premiums or the limit**
   (`deduction_le`), and what is left of the limit carries to a later year.
2. **A year never adds more room than the dollar limit** (`newRoom_le`).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- 18%: T4040, Chart 3, line 30. -/
def eighteen : Rate := ⟨180000, by decide⟩

/-- **T4040, Chart 3, lines 30 to 34**: the room a year adds: 18% of the
previous year's earned income, up to the year's RRSP dollar limit, less the
previous year's pension adjustment, not below nil. -/
def newRoom (dollarLimit earned adjustment : ℕ) : ℕ := min (eighteen.of earned) dollarLimit - adjustment

/-- **A year never adds more room than the dollar limit.** -/
theorem newRoom_le (dollarLimit earned adjustment : ℕ) : newRoom dollarLimit earned adjustment ≤ dollarLimit := by
  unfold newRoom; omega

/-- **s. 146(5)**: the RRSP deduction: "such amount as the taxpayer claims not
exceeding the lesser of" the premiums paid and not yet deducted ((a)) and the
taxpayer's RRSP deduction limit for the year ((b)). -/
def deduction (claim premiums limit : ℕ) : ℕ := min claim (min premiums limit)

/-- **A deduction never exceeds the claim, the premiums or the limit**, and
the room left is the limit less it. -/
theorem deduction_le (claim premiums limit : ℕ) :
    deduction claim premiums limit ≤ claim ∧ deduction claim premiums limit ≤ premiums ∧
      deduction claim premiums limit + (limit - deduction claim premiums limit) = limit := by
  unfold deduction; omega

/-! ## Examples, from T4040 (Rev. 26) -/

/-- Chapter 2, "Contributing to your spouse's or common-law partner's RRSP",
Example: Michel's 2026 limit is $10,000; he pays $4,000 into his RRSP and
$6,000 into his partner's, and deducts $9,500 of the $10,000. "He may be able
to deduct the remaining $500 ($10,000 − $9,500)" later. -/
example : deduction 950000 1000000 1000000 = 950000 ∧ 1000000 - deduction 950000 1000000 1000000 = 50000 := by
  decide

/-- Chapter 8, Example: Benoît's limit is $10,000, and only his own $5,000 of
contributions is deductible, his employer's $5,000 not: claiming $10,000
deducts $5,000. -/
example : deduction 1000000 500000 1000000 = 500000 := by decide

/-- Chart 3, line 31: the RRSP dollar limit for 2026 is $33,810. On invented
figures: $150,000 of earned income in 2025 gives $27,000 at 18%, under the
limit, and with a pension adjustment of $4,000 the year adds $23,000; $200,000
would give $36,000, and the limit caps it at $33,810. -/
example : newRoom 3381000 15000000 400000 = 2300000 ∧ newRoom 3381000 20000000 0 = 3381000 := by decide

end Merrillfront.Law.Canada

module

public import Merrillfront.Law.ForeignTax

/-!
# Canada's foreign tax credit and deductions

ITA s. 126(1), 126(7), 20(11), 20(12), 9(3) and 38(a), for an individual
resident in Canada throughout the year, encoded from the statute text.

s. 126(1): a resident may deduct from tax otherwise payable "such part of any
non-business-income tax paid by the taxpayer for the year to the government of
a country other than Canada ... as the taxpayer may claim", not exceeding "that
proportion of the tax for the year otherwise payable" that their qualifying
incomes from sources in that country, less losses, are of their income for the
year. That is `Merrillfront.credit`, figured for each foreign country (Folio
S5-F2-C1 ¶1.74): FTP(NBIT) up to CTOP(a) × FNBI / WI(1).

s. 126(7), "non-business-income tax", excludes, among others, the part of a
foreign tax that (b) "was not deductible by virtue of subsection 20(11)" read
as was deductible, and (c) was deducted under 20(12); and (d) a tax that would
not have been payable had the taxpayer not been a citizen of that country and
that cannot reasonably be regarded as attributable to income from a source
outside Canada. So the US tax a US citizen pays on income arising in Canada is
not credited here; the treaty has the US credit Canada's instead
(`Treaty/CanadaUS.lean`).

* `fromProperty`: income from a property other than real or immovable
  property, for s. 20(11).
* `overFifteen`: s. 20(11): an individual may deduct, in computing that
  income, the foreign tax on it in excess of 15% of it. The excess is never
  non-business-income tax, "regardless of whether or not the amount ... is
  actually deducted" (Folio ¶1.22), so it is taken as deducted.
* `deducts`: s. 20(12): what the taxpayer claims as a deduction instead of a
  credit, up to the non-business-income tax. The claim is the household's.
* `nonBusinessIncomeTax`: what is left of the tax paid for a credit.
* `taxableCapitalGain`: s. 38(a): Canada's income includes half of a capital
  gain.

The amounts deducted under 20(11) and 20(12) come off the foreign income and
the income for the year in the credit's proportion too (Folio ¶1.81).
Income in an RRSP or a TFSA, and its foreign tax, is not counted (Folio
¶1.69): a return's income is what the country taxes as it arises. Any part of
the non-business-income tax not credited for the year cannot be carried over
(Folio ¶1.24).

What is proved, for every kind, income, tax paid and claim:

1. **The tax paid is creditable, deducted under 20(11), or deducted under
   20(12), and exactly one of these** (`split`): the three add up to the tax
   paid, so none of it is both credited and deducted, and none is lost.
2. **On income from property, at most 15% of the income is creditable**
   (`nonBusinessIncomeTax_le`).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- Income "from a property other than real or immovable property" (s. 20(11)):
interest and dividends. Wages are income from an employment, and "income from
a property" does not include any capital gain from disposing of it (s. 9(3)),
so the foreign tax on a gain is all non-business-income tax. -/
def fromProperty : Kind → Bool
  | .interest | .dividends => true
  | .wages | .gains | .pensions | .benefits => false

/-- **s. 38(a)**: a taxpayer's taxable capital gain from disposing of a
property, which is what Canada's income includes of the gain: ½ of the capital
gain, rounded down to a cent. The exceptions of (a.1) to (a.3), gifts to a
qualified donee and exchanges for securities so given, are of gifts the spec
does not make. -/
def taxableCapitalGain (gain : ℕ) : ℕ := gain / 2

/-- 15%, for s. 20(11). -/
def fifteen : Rate := ⟨150000, by decide⟩

/-- **s. 20(11)**: of `paid` foreign tax on `income` of kind `k`, what an
individual deducts in computing that income: the amount by which the tax
exceeds 15% of the income, if it is income from property; else nothing. -/
def overFifteen (k : Kind) (income paid : ℕ) : ℕ :=
  if fromProperty k then paid - fifteen.of income else 0

/-- **s. 20(12)**: what the taxpayer deducts in computing income of the
foreign tax on it, of the `claim` they make: at most the non-business-income
tax, read without paragraphs (c) and (e) of its definition, so at most the tax
paid less the part deductible under 20(11). -/
def deducts (k : Kind) (income paid claim : ℕ) : ℕ := min claim (paid - overFifteen k income paid)

/-- **s. 126(7), "non-business-income tax", (b) and (c)**: the tax paid less
the part deductible under 20(11) and the part deducted under 20(12). The rest
of the definition's exclusions are of taxes the household does not pay: on
business income, refunded to another person, on income exempted by the
lifetime capital gains exemption, or under an overseas employment credit. -/
def nonBusinessIncomeTax (k : Kind) (income paid claim : ℕ) : ℕ :=
  paid - overFifteen k income paid - deducts k income paid claim

/-- **The tax paid is creditable or deducted, and exactly one.** -/
theorem split (k : Kind) (income paid claim : ℕ) :
    nonBusinessIncomeTax k income paid claim + overFifteen k income paid + deducts k income paid claim = paid := by
  have : overFifteen k income paid ≤ paid := by unfold overFifteen; split <;> omega
  have := Nat.min_le_right claim (paid - overFifteen k income paid)
  simp only [nonBusinessIncomeTax, deducts] at *
  omega

/-- **On income from property, at most 15% of it is creditable.** -/
theorem nonBusinessIncomeTax_le (k : Kind) (income paid claim : ℕ) (property : fromProperty k) :
    nonBusinessIncomeTax k income paid claim ≤ fifteen.of income := by
  simp only [nonBusinessIncomeTax, overFifteen, property, ↓reduceIte]
  omega

/-! ## Examples, from official guidance -/

/-- Folio S5-F2-C1 (effective March 31, 2026), ¶1.74, Example: world income
WI(1) $50,000, foreign non-business income FNBI $30,000, foreign tax paid
$6,500, Canadian tax otherwise payable $10,000. The credit is the lesser of
$6,500 and $30,000 ÷ $50,000 × $10,000, so $6,000, and the tax is reduced to
$4,000. -/
example : credit 1000000 5000000 3000000 650000 = 600000 ∧
    1000000 - credit 1000000 5000000 3000000 650000 = 400000 := by decide

/-- Claiming the whole $6,500 is credited fails. -/
example : credit 1000000 5000000 3000000 650000 ≠ 650000 := by decide

/-- Folio ¶1.22, in words: an individual's non-business-income tax on
foreign-source income from property is at most 15% of the gross income; the
rest is deductible under 20(11). On invented numbers, $300 of US tax on $1,000
of dividends: $150 creditable, $150 deducted. Foreign tax on a capital gain is
all creditable (s. 9(3)). -/
example : nonBusinessIncomeTax .dividends 100000 30000 0 = 15000 ∧ overFifteen .dividends 100000 30000 = 15000 ∧
    nonBusinessIncomeTax .gains 100000 30000 0 = 30000 := by decide

/-- s. 38(a): of a $1,000.01 gain, Canada's income includes $500.00, half
rounded down to a cent. -/
example : taxableCapitalGain 100001 = 50000 := by decide

/-- Folio ¶1.23 and ¶1.24, in words: a tax deducted under 20(12) is not
non-business-income tax. Of that $150, deducting $50 leaves $100 creditable;
claiming more than the $150 deducts only $150. -/
example : nonBusinessIncomeTax .dividends 100000 30000 5000 = 10000 ∧ deducts .dividends 100000 30000 90000 = 15000 := by
  decide

end Merrillfront.Law.Canada

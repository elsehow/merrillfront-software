module

public import Merrillfront.Law.US.Rates

/-!
# Social security benefits in a US return

IRC §86, encoded from the statute text, with the worked examples of IRS Pub.
915 (2026). §86(a)(1): a taxpayer described in (b) includes in gross income
the lesser of one-half of the benefits received in the year and one-half of
the excess of (b)(1): their modified adjusted gross income plus one-half of
the benefits, over the base amount. §86(a)(2): where that sum exceeds the
adjusted base amount, the lesser of 85 percent of the excess over the adjusted
base amount plus the lesser of the (a)(1) amount and half the difference
between the two bases, and 85 percent of the benefits. §86(c): the base amount
is $25,000, $32,000 on a joint return, and zero for a married person filing a
separate return who lived with their spouse at any time in the year; the
adjusted base amount $34,000, $44,000 and zero. The amounts are not indexed.

Modified adjusted gross income (§86(b)(2)) is adjusted gross income without
§86 itself (and without §§85(c), 135, 137, 221, 911, 931 and 933), plus
tax-exempt interest, none of which the spec states. The return figures it
(`Return.lean`).

Who includes what is the treaty's: a US citizen resident in Canada includes
no US benefit, and a US resident includes a Canadian one as if it were a US
benefit (`CanadaUS.benefit`, Art. XVIII(5)). A nonresident alien is taxed
under §871(a)(3), not §86.

What is proved:

1. **No more than 85% of the benefits is included** (`included_le`).

**Open:** a married person filing separately who lived apart from their spouse
all year has the $25,000 and $34,000 bases ((c)(1)(C)(ii)); the return does
not say so, and takes the spouses to have lived together. Repayments (d)(2)
are taken as netted, as box 5 of Form SSA-1099 nets them; the lump-sum
election of (e) is not stated.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The base amount, from §86(c)(1)**, in cents: zero for a married person
filing separately, taken to have lived with their spouse ((C)). -/
def baseAmount : Filing → ℕ
  | .joint => 3200000
  | .separate => 0
  | .other => 2500000

/-- **The adjusted base amount, from §86(c)(2).** -/
def adjustedBase : Filing → ℕ
  | .joint => 4400000
  | .separate => 0
  | .other => 3400000

/-- §86(a) for a base amount `base` and an adjusted base amount `adjusted`. -/
def inclusion (base adjusted magi benefits : ℕ) : ℕ :=
  if magi + benefits / 2 ≤ adjusted then min (benefits / 2) ((magi + benefits / 2 - base) / 2)
  else min (85 * (magi + benefits / 2 - adjusted) / 100 +
      min (min (benefits / 2) ((magi + benefits / 2 - base) / 2)) ((adjusted - base) / 2))
    (85 * benefits / 100)

/-- **The benefits a return includes in gross income, from §86(a) and (b)**:
`magi` is its modified adjusted gross income ((b)(2)) and `benefits` the
social security benefits received ((d)), in cents. One-half and 85 percent
are rounded down to a cent. -/
def included (filing : Filing) (magi benefits : ℕ) : ℕ := inclusion (baseAmount filing) (adjustedBase filing) magi benefits

/-- **No more than 85% of the benefits is included.** -/
theorem included_le (filing : Filing) (magi benefits : ℕ) : included filing magi benefits ≤ 85 * benefits / 100 := by
  unfold included inclusion
  split_ifs <;> omega

/-! ## Examples, from Pub. 915 (2026) -/

/-- Example 2: Casey and Pat file jointly, with a $15,500 pension, $14,000 of
wages, $250 of interest and a $1,000 deductible IRA payment: modified adjusted
gross income $28,750, and $5,600 of benefits. "They find none of Casey's
social security benefits are taxable." -/
example : included .joint (1550000 + 1400000 + 25000 - 100000) 560000 = 0 := by decide

end Merrillfront.Law.US

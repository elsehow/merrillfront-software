module

public import Merrillfront.Law.Canada.Rates
public import Merrillfront.Law.Treatment

/-!
# When Canada's tax is paid

Canada's schedule of payments for a tax year (`Paying`): quarterly
instalments during the year, and the balance on the balance-due day. From ITA
ss. 156 and 156.1 (Justice Canada's consolidation, current to 2026-11-13),
with the CRA's instalment pages and its calculation chart for 2026, and, for
the balance's day, the CRA's 5000-G (2025):

* Every individual "shall pay ... on or before March 15, June 15,
  September 15 and December 15 in the year, an amount equal to 1/4 of ...
  the individual's instalment base for the preceding taxation year"
  (s. 156(1)(a)(ii)), the prior-year option, or 1/4 of "the amount
  estimated by the individual to be the tax payable under this Part by the
  individual for the year" ((a)(i)). The second preceding year's base ((b))
  is not stated.
* **The household's reduced instalments, its behaviour.** The household
  pays no more by an instalment day than its estimate of the year's tax so
  far: the tax on the year's records through the end of the month before,
  less what was withheld toward it (`Paying.owing`'s `cap`,
  `Laws.instalments`). Two readings are ours, not the supplied text's: the
  estimate made again at each instalment, and of the tax built up by then,
  where (a)(i) names one estimate "for the year", a quarter of it paid each
  time; and the estimate net of withholding, which is the CRA's (its chart
  figures net tax owing, s. 156.1(1)), where (a)(i) reads the tax payable.
  And the tax so far falls short of the year's tax in proportion: under
  progressive rates the tax on part of a year is less than that part's
  share of the year's tax, so the household pays later than (a)(i) asks of
  a fair estimate, and owes the interest of s. 161, which is not stated.
* The instalment base is "determined in prescribed manner" (s. 156(3)); the
  regulation was not supplied. **Our reading**, from the CRA's chart: the
  year's net tax owing (s. 156.1(1)), "Net federal tax", the social benefits
  repayment and "Provincial or territorial tax" less "Total income tax
  deducted" (chart lines 1 to 21); CPP contributions and EI premiums on
  wages "are not used to calculate the amount of net tax owing" (the chart),
  and are added only on self-employment, which the spec does not have.
* Net tax owing is `A + B - C - E - F` (s. 156.1(1)(b), outside Quebec): A,
  the tax under Part I and Part I.2 (the OAS recovery tax); B, the
  provincial tax; C and E, what was deducted or withheld under s. 153 and the
  provincial law; F, s. 120(2.2)'s amount, which is not stated (nil).
* No instalment is required for a year if the net tax owing "for the
  particular year, or for each of the 2 preceding taxation years, does not
  exceed the individual's instalment threshold", $3,000 outside Quebec
  (s. 156.1(1), (2)(b)), a figure the year's amounts hold
  (`Rates.instalmentThreshold`, `Canada/Rates.lean`). The particular year's
  is known only once it is over, so the household reads the two preceding
  years' (`exempt`); the CRA's
  pages say the same: instalments are due for 2026 if net tax owing is more
  than $3,000 for 2026 "and in either 2025 or 2024".
* Tax withheld counts toward the balance: what is paid on the balance-due day
  is the tax "exceeds the total of (a) all amounts deducted or withheld under
  section 153 ... and (b) all other amounts paid ... on account of" it
  (s. 156.1(4)). Nothing in the text counts the year's own withholding
  toward its instalments, which are a share of the year before's base, net
  of that year's withholding (`countsWithheld` is false).
* The balance is due April 30 of the next year (5000-G: "payment is due April
  30, 2026" for 2025; s. 248(1)'s "balance-due day" was not supplied).

**Not stated.** Farmers and fishers (s. 155, 156.1(2)(a)); Quebec's threshold
and formula; a deceased individual's instalments, not required on or after
the day of death (s. 156.1(3)); a graduated rate estate (s. 156.1(2)(c));
interest and the penalty on deficient instalments (ss. 161, 163.1, not
supplied), so an instalment left unpaid, or reduced to the household's
estimate, is made up at the next without them.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **Canada's payments for a tax year**: a quarter of the base on March 15,
June 15, September 15 and December 15 (s. 156(1)(a)(ii)), and the balance on
April 30 of the next year (5000-G). Tax withheld counts toward the balance
(s. 156.1(4)), not the instalments. -/
def paying : Paying where
  instalments := [(.mk false 3 15, pct 2500), (.mk false 6 15, pct 2500), (.mk false 9 15, pct 2500),
    (.mk false 12 15, pct 2500)]
  due := .mk true 4 30
  countsWithheld := false

/-- **Net tax owing** (s. 156.1(1)(b)): the tax `payable`, federal under Parts
I and I.2 and provincial, less what was `withheld`, never below nothing. -/
def netTaxOwing (payable withheld : ℕ) : ℕ := payable - withheld

/-- **No instalments, from the two years before** (s. 156.1(2)(b)): the net
tax owing for each of them, `prior` and `second`, was at most the instalment
threshold of an individual resident outside Quebec, $3,000 (s. 156.1(1),
(b)), which the year's amounts `r` hold in their unit of account
(`Rates.instalmentThreshold`). -/
def exempt (r : Rates) (prior second : ℕ) : Bool :=
  prior ≤ r.instalmentThreshold && second ≤ r.instalmentThreshold

/-- **Whether instalments are required for a year** (s. 156.1(2)(b)): its own
net tax owing is over the threshold, and so is one of the two years
before's. -/
def required (r : Rates) (owing prior second : ℕ) : Bool :=
  r.instalmentThreshold < owing && !exempt r prior second

/-! ## Examples -/

/-- 5000-G (2025): the 2025 tax is paid by April 30, 2026; so 2026's by April
30, 2027. Every instalment of 2026 falls in 2026, before the balance, and four
quarters make the whole of the base, as the CRA's chart divides its line 24
by 4. -/
example : paying.due.on 2025 = Date.mk 2026 4 30 ∧ paying.due.on 2026 = Date.mk 2027 4 30 ∧
    paying.instalments.all (fun i => (i.1.on 2026).year = 2026 ∧ (i.1.on 2026).days < (paying.due.on 2026).days) ∧
    (paying.instalments.map (·.2.millionths)).sum = 1000000 := by
  decide

/-- The CRA, "Options to calculate" (2026-01-20), "Example – How to eliminate
the amount of your instalment payments": Hugh's net tax owing "has been
$3,500 for several years", so he pays instalments. He has $250 more withheld
from his pension each month of 2026, and estimates his 2026 net tax owing at
$500: "he does not have to make instalment payments in 2026 because his net
tax owing will not be over $3,000 for 2026". -/
example : required rates2026 3_500_00 3_500_00 3_500_00 = true ∧ netTaxOwing 3_500_00 (12 * 250_00) = 500_00 ∧
    required rates2026 500_00 3_500_00 3_500_00 = false := by
  decide

/-- The CRA, "Who has to pay": instalments are due for 2026 only if net tax
owing is over $3,000 for 2026 and for 2025 or 2024. A year at exactly $3,000
is not over; one over it after two at or under it requires none. -/
example : required rates2026 3_000_01 3_000_01 0 = true ∧ required rates2026 3_000_01 0 3_000_01 = true ∧
    required rates2026 3_000_01 3_000_00 3_000_00 = false ∧
    required rates2026 3_000_00 9_000_00 9_000_00 = false := by
  decide

end Merrillfront.Law.Canada

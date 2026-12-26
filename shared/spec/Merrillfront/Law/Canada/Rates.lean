module

public import Merrillfront.Law.Canada.IncomeTax

/-!
# Canada's and British Columbia's amounts for a tax year

What a `Canada.Rates` holds for each year enacted (`enacted`): the federal
schedule (ITA s. 117(2)) and credit amounts (s. 118), indexed by s. 117.1; the
OAS recovery threshold; BC's schedule (BC ITA s. 4.1(1)) and credit amounts,
indexed by s. 4.52; the RRSP dollar limit (ITA s. 146(1)); and the contributions
on wages (`Canada/Payroll.lean`).

The rates fixed in the text are the text's, the same in every year
(`federalPart`, `bcPart`): the 15% taper of the age amount (s. 118(2); BC ITA
s. 4.31), the $2,000 and $1,000 pension amounts (s. 118(3); BC ITA s. 4.32), not
indexed; the dividend credit, 9/13 of the gross-up federally (s. 121(a)(ii)) and
15% in BC (BC ITA s. 4.69); and the $3,000 instalment threshold (s. 156.1(1)),
which s. 117.1(2) does not index.

Pinned on official figures: the CRA's forms for 2025, worked for two returns,
which is all `rates2025` is for; the indexation table's basic personal amounts at
both ends of the taper; the BC page's description of its brackets; the CRA's
payroll maxima (`Canada/Payroll.lean`). Invented returns also show where the text
makes the tax fall as income rises.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **A year's federal part**: its lowest rate and where its first four bands
end (s. 117(2)); the basic personal amount at its most and its least, falling
from one to the other across the fourth band (s. 118(1.1)); the age amount and
the income it falls from (s. 118(2)); and the employment amount (s. 118(10)). -/
def federalPart (lowest : Rate) (a b c d most least age ageFrom employment : ℕ) : Part where
  schedule := ⟨[⟨a, lowest⟩, ⟨b - a, pct 20.5⟩, ⟨c - b, pct 26⟩, ⟨d - c, pct 29⟩], pct 33⟩
  basic := most
  basicCut := most - least
  basicFrom := c
  basicWidth := d - c
  age := ⟨age, ageFrom, pct 15⟩
  pension := 200000
  employment := employment
  reduction := ⟨0, 0, pct 0⟩
  dividendCredit := ⟨9, 13⟩

/-- **A year's BC part**: its lowest rate and where its first six bands end (BC
ITA s. 4.1(1)); the basic amount (s. 4.3); the age amount and the income it falls
from (s. 4.31); and the tax reduction, which falls by 3.56% of the income over
its own (s. 4.301). -/
def bcPart (lowest : Rate) (a b c d e f basic age ageFrom reduction reductionFrom : ℕ) : Part where
  schedule := ⟨[⟨a, lowest⟩, ⟨b - a, pct 7.7⟩, ⟨c - b, pct 10.5⟩, ⟨d - c, pct 12.29⟩, ⟨e - d, pct 14.7⟩, ⟨f - e, pct 16.8⟩], pct 20.5⟩
  basic := basic
  basicCut := 0
  basicFrom := 0
  basicWidth := 0
  age := ⟨age, ageFrom, pct 15⟩
  pension := 100000
  employment := 0
  reduction := ⟨reduction, reductionFrom, pct 3.56⟩
  dividendCredit := ⟨15, 100⟩

/-! ## Each year's figures

The RRSP dollar limits are those of the CRA's page of limits (modified
2026-12-01,
https://www.canada.ca/en/revenue-agency/services/tax/registered-plans-administrators/pspa/mp-rrsp-dpsp-tfsa-limits-ympe.html).
The minimum tax's exemption is the 29% band's threshold (s. 127.53(1)(a)). For
another year, state it here and in `enacted.rs`: `Engine/Returned/Enacted.lean`
fails if they differ. -/

/-- The CRA's 2025 return for British Columbia (5010-R: lines 70 to 76, 30000,
31260, 31400) and its federal worksheet (5000-D1: lines 30100, 23500). -/
def federal2025 : Part :=
  federalPart (pct 14.5) 5737500 11475000 17788200 25341400 (most := 1612900) (least := 1453800) (age := 902800) (ageFrom := 4552200)
    (employment := 147100)

/-- Form BC428 for 2025 (5010-C: lines 1 to 15, 58040, 58080, 58360, 73 to 79)
and its worksheet (5010-D). -/
def bc2025 : Part :=
  bcPart (pct 5.06) 4927900 9856000 11315800 13740700 18630600 25982900 (basic := 1293200) (age := 579900) (ageFrom := 4316900)
    (reduction := 56200) (reductionFrom := 2502000)

/-- **2025.** The OAS threshold is line 23500's of the federal worksheet, and the
minimum tax's exemption Form T691's, line 94. The top-up tax credit (the
worksheet's line 34990) is nil on every return the spec assesses, whose credits
come to less than the $8,319.38 it starts from, and is not stated. -/
def rates2025 : Rates where
  rrspLimit := 3249000
  federal := federal2025
  province := bc2025
  payroll := payroll2025
  oasThreshold := 9345400
  minimumExemption := 17788200
  instalmentThreshold := 300000

/-- The CRA's indexation table for 2024 to 2027 (modified 2026-11-26,
https://www.canada.ca/en/revenue-agency/services/tax/individuals/frequently-asked-questions-individuals/adjustment-personal-income-tax-benefit-amounts.html). -/
def federal2026 : Part :=
  federalPart (pct 14) 5852300 11704500 18144000 25848200 (most := 1645200) (least := 1482900) (age := 920800) (ageFrom := 4643200)
    (employment := 150100)

/-- The BC government's pages for 2026
(https://www2.gov.bc.ca/gov/content/taxes/income-taxes/personal/tax-rates and
https://www2.gov.bc.ca/gov/content/taxes/income-taxes/personal/credits/basic):
indexed by 2.2%, the reduction's $690 not (BC ITA s. 4.52(4.24)). The page gives
the $690 for 2026 to 2030; s. 4.301 gives it no end, and is followed. -/
def bc2026 : Part :=
  bcPart (pct 5.6) 5036300 10072800 11564800 14043000 19040500 26554500 (basic := 1321600) (age := 592700) (ageFrom := 4411900)
    (reduction := 69000) (reductionFrom := 2557000)

/-- **2026.** The OAS threshold is the indexation table's. -/
def rates2026 : Rates where
  rrspLimit := 3381000
  federal := federal2026
  province := bc2026
  payroll := payroll2026
  oasThreshold := 9532300
  minimumExemption := 18144000
  instalmentThreshold := 300000

/-- The same table, indexed by 2.6%; Tables 8.1 and 8.2 of the CRA's T4127 (124th
edition, effective January 1, 2027) agree. -/
def federal2027 : Part :=
  federalPart (pct 14) 6004400 12008800 18615700 26520300 (most := 1687900) (least := 1521400) (age := 944800) (ageFrom := 4763900)
    (employment := 154000)

/-- **2027.** BC's amounts are 2026's until 2030 (BC ITA s. 4.52(4.25)), as T4127's
BC tables and factor S have them. The OAS threshold is the indexation table's. -/
def rates2027 : Rates where
  rrspLimit := 3539000
  federal := federal2027
  province := bc2026
  payroll := payroll2027
  oasThreshold := 9780100
  minimumExemption := 18615700
  instalmentThreshold := 300000

/-- **What is enacted for a year.** After the last, the last. -/
def enacted (year : ℕ) : Rates :=
  if year ≤ 2026 then rates2026 else rates2027

/-! ## Examples, from official figures -/

/-- The 2025 return: the lowest rates are 14.5% (5010-R line 114) and 5.06%
(BC428 line 55), and BC's minimum tax is 34.9% of the federal (BC428 lines 66
and 69: "× 34.9%"). The basic personal amount is $16,129 up to $177,882 of net
income and $14,538 from $253,414 (line 30000). The tax on the first bracket,
14.5% of $57,375, is $8,319.375, the figure the federal worksheet's line 34990
subtracts. -/
example :
    let r := rates2025
    r.federal.lowest.millionths = 145000 ∧ r.province.lowest.millionths = 50600 ∧
      Return.provincialShare r = 349 ∧
      r.federal.basicAmount 17788200 = 1612900 ∧ r.federal.basicAmount 25341400 = 1453800 ∧
      r.federal.owed 5737500 = 831937500000 := by
  decide

/-- The indexation table, 2026: the basic personal amount is $16,452 for net
income up to $181,440 and $14,829 from $258,482; halfway, $15,640.50. The
lowest rates are 14% and 5.6%, and BC's minimum tax is 40% of the federal
(BC ITA s. 4.8(2); the BC page: "40% of your federal alternative minimum
tax for 2026"). -/
example :
    federal2026.basicAmount 18144000 = 1645200 ∧ federal2026.basicAmount 25848200 = 1482900 ∧
      federal2026.basicAmount 30000000 = 1482900 ∧ federal2026.basicAmount 21996100 = 1564050 ∧
      federal2026.lowest.millionths = 140000 ∧ bc2026.lowest.millionths = 56000 ∧
      Return.provincialShare rates2026 = 400 := by
  decide

/-- The BC page, 2026: "if your taxable income is more than $50,363, the first
$50,363 of taxable income is taxed at the lowest tax rate, the next $50,365 of
taxable income is taxed at 7.70%": $2,820.328 and $3,878.105, $6,698.43
rounded down. -/
example : bc2026.owed 10072800 = 282032800000 + 387810500000 ∧ bc2026.owed 10072800 / 1000000 = 669843 := by
  decide

/-- The BC page: the tax reduction is $690 up to $25,570 of net income and
"will be zero once the maximum net income is reached", $44,952. 3.56% of the
$19,382 over the threshold is $689.9992; rounded down to a cent it leaves a
cent at $44,952, and nothing from $44,953. -/
example : bc2026.reduction.amountAt 2557000 = 69000 ∧ bc2026.reduction.amountAt 4495200 = 1 ∧
    bc2026.reduction.amountAt 4495300 = 0 := by
  decide

/-- The indexation table, 2027: the basic personal amount is $16,879 for net
income up to $186,157 and $15,214 from $265,203. The first bracket's tax is
14% of $60,044, $8,406.16. The lowest rate is 14%, and BC's minimum tax
is 40% of the federal, as in 2026. -/
example :
    federal2027.basicAmount 18615700 = 1687900 ∧ federal2027.basicAmount 26520300 = 1521400 ∧
      federal2027.basicAmount 30000000 = 1521400 ∧ federal2027.owed 6004400 = 840616000000 ∧
      federal2027.lowest.millionths = 140000 ∧
      Return.provincialShare rates2027 = 400 := by
  decide

/-- The CRA's 2025 return for British Columbia, of someone born in 1955: $3,000
of wages, $20,000 of interest, $2,000 of dividends that are not eligible ones and
a $10,240 RRSP withdrawal.

T1: line 12000, 115% of the dividends, $2,300; lines 15000 and 26000, $35,540, at
14.5%, $5,153.30. Lines 30000, $16,129; 30100, $9,028; 31200, 1.64% of the wages,
$49.20; 31260, $1,471; so line 33800, 14.5% of $26,677.20, $3,868.19. Line 40425,
9.0301% of $2,300, $207.69. Line 42900, $1,077.42, whose lines are rounded each;
rounded once it is a cent less.

BC428: 5.06% of $35,540, $1,798.32. Lines 58040, $12,932; 58080, $5,799; 58300,
$49.20; so line 58840, 5.06% of $18,780.20, $950.28. Line 61520, the Act's 15% of
the $300 added to the dividends, $45, for which the form has 1.96% of $2,300. The
reduction, $562 less 3.56% of the $10,520 over $25,020, $187.49. Line 80, $615.55. -/
example :
    let x : Return := { aged := true, income := { employment := 300000, interest := 2000000, dividends := 200000, rrsp := 1024000 } }
    x.federal rates2025 = 107741 ∧ x.provincial rates2025 = 61555 := by
  decide

/-- The same return, on $95,000 of wages, above both CPP ceilings. Schedule 8:
line 30800, $3,356.10; line 22215, $678 + $396, $1,074. T1: line 26000, $93,926;
its tax, $15,812.33; lines 30000, $16,129, 30800, 31200, $1,077.48, and 31260,
$1,471, at 14.5%, $3,194.87; line 42900, $12,617.46. BC428: $5,931.3364 less 5.06%
of $17,365.58, $5,052.638, rounded down. -/
example :
    let x : Return := { income := { employment := 9500000 } }
    x.taxable rates2025 = 9392600 ∧ x.federal rates2025 = 1261746 ∧ x.provincial rates2025 = 505263 := by
  decide

/-! ## Examples, on invented returns -/

/-- **A large gain can make the minimum tax bind.** On a gain of $600,000 and no
other income, the regular federal tax is $70,899.99 and the
minimum $84,766.77, so it binds, and BC adds 40% of the $13,866.78 between
them, $5,546.71. On $300,000 of gain it does not bind; nor on $120,000 of
wages with the $600,000. -/
example :
    let gain : Return := { income := { gains := 60000000 } }
    gain.federalRegular rates2026 = 7089999 ∧ gain.minimumTax rates2026 = 8476677 ∧
      gain.federal rates2026 = 8476677 ∧ gain.provincialMinimum rates2026 = 554671 ∧
      ({ income := { gains := 30000000 } } : Return).minimumTax rates2026 ≤
        ({ income := { gains := 30000000 } } : Return).federalRegular rates2026 ∧
      ({ income := { employment := 12000000, gains := 60000000 } } : Return).minimumTax rates2026 ≤
        ({ income := { employment := 12000000, gains := 60000000 } } : Return).federalRegular rates2026 := by
  decide

/-- **Wages can lower the tax.** On $24,000 of pension under 65 the federal tax
is $776.72 and BC's nil, after its reduction; $1,000 of wages adds $140 of
tax and $140 of employment amount, and the EI premium's credit, so the tax
falls to $774.43. -/
example :
    ({ income := { pension := 2400000 } } : Return).tax rates2026 = 77672 ∧
      ({ income := { pension := 2400000, employment := 100000 } } : Return).tax rates2026 = 77443 := by
  decide

/-- **The OAS recovery tax.** At 65, on $90,000 of pension and $9,000 of OAS,
adjusted income is $99,000, $3,677 over the threshold: 15% of it, $551.55, is
repaid. $1,000 more of interest repays $150 more and adds $850 to net income. -/
example :
    let base : Return := { aged := true, income := { pension := 9000000, oas := 900000 } }
    let more : Return := { aged := true, income := { pension := 9000000, oas := 900000, interest := 100000 } }
    base.recovery rates2026 = 55155 ∧ more.recovery rates2026 = 70155 ∧
      more.net rates2026 = base.net rates2026 + 85000 := by
  decide

end Merrillfront.Law.Canada

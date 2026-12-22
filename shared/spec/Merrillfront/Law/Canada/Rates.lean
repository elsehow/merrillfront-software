module

public import Merrillfront.Law.Canada.IncomeTax

/-!
# Canada's and British Columbia's amounts for a tax year

The figures a `Canada.Rates` holds for 2026, enacted: the federal schedule
(ITA s. 117(2)) and credit amounts (s. 118), indexed by s. 117.1 as the CRA's
indexation table for 2024 to 2027 (modified 2026-11-26) states them; the OAS
recovery threshold from the same table; BC's schedule (BC ITA s. 4.1(1), "5.6%"
in the lowest band) and credit amounts as the BC government's pages for 2026
state them (indexed by 2.2%, BC ITA s. 4.52(4.24)); and the contributions on
wages (`payroll2026`). Canada's treatment for 2026 carries them
(`Canada.y2026`); 2027's carries its own, enacted (`rates2027`); a later
year's treatment carries its own, assumed until enacted (`Standing`).

The rates fixed in the text are the text's: the 15% taper of the age amount
(s. 118(2); BC ITA s. 4.31), the $2,000 and $1,000 pension amounts (s. 118(3);
BC ITA s. 4.32), not indexed; the dividend credits, 9/13 and 6/11 of the
gross-up federally (s. 121(a)(ii), (b)(iv)), 15% and 43 11/19% in BC (BC ITA
s. 4.69); and BC's tax reduction, $690 less 3.56% of income over $25,570 in
2026 (BC ITA s. 4.301, its $690 not indexed for 2026, s. 4.52(4.24)); and
the amounts the Act fixes in dollars and s. 117.1(2) does not index: the
first $200 of gifts a part credits at its lowest rate (s. 118.1(3), B; BC ITA
s. 4.4(2), B) and the $3,000 instalment threshold (s. 156.1(1)).

Pinned on official figures: the indexation table's basic personal amounts at
both ends of the taper; the BC page's description of its brackets; the
CRA's and BC's payroll maxima (`Canada/Payroll.lean`). The rest is checked on
invented returns, which also show where the text makes the tax fall as income
rises.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- A rate of `n` ten-thousandths: 20.5% is `pct 2050`. -/
def pct (n : ℕ) (atMost : n ≤ 10000 := by decide) : Rate := ⟨n * 100, by omega⟩

/-! The federal basic personal amount phases out from the 29% threshold to
 the 33% threshold (ITA s. 118(1.1)). The minimum tax exemption starts at the
 29% threshold (s. 127.51). The RRSP dollar limit is from T4040, Chart 3, line
 32. The instalment threshold is fixed by s. 156.1(1)(b). -/

-- Begin figures from data/tax/{ca,bc}/brackets_2026.yaml
def federal29From : ℕ := 18144000
def federal33From : ℕ := 25848200

def federal2026Schedule : Schedule :=
  ⟨[⟨5852300, pct 1400⟩,
    ⟨11704500 - 5852300, pct 2050⟩,
    ⟨federal29From - 11704500, pct 2600⟩,
    ⟨federal33From - federal29From, pct 2900⟩], pct 3300⟩

def federal2026 : Part where
  schedule := federal2026Schedule
  basic := 1645200
  basicCut := 162300
  basicFrom := federal29From
  basicWidth := federal33From - federal29From
  age := ⟨920800, 4643200, pct 1500⟩
  pension := 200000
  employment := 150100
  reduction := ⟨0, 0, pct 0⟩
  otherCredit := ⟨9, 13, by decide⟩
  eligibleCredit := ⟨6, 11, by decide⟩
  giftRate := pct 2900
  giftFirst := 20000

def bc2026Schedule : Schedule :=
  ⟨[⟨5036300, pct 560⟩,
    ⟨10072800 - 5036300, pct 770⟩,
    ⟨11564800 - 10072800, pct 1050⟩,
    ⟨14043000 - 11564800, pct 1229⟩,
    ⟨19040500 - 14043000, pct 1470⟩,
    ⟨26554500 - 19040500, pct 1680⟩], pct 2050⟩

def bc2026 : Part where
  schedule := bc2026Schedule
  basic := 1321600
  basicCut := 0
  basicFrom := 0
  basicWidth := 0
  age := ⟨592700, 4411900, pct 1500⟩
  pension := 100000
  employment := 0
  reduction := ⟨69000, 2557000, pct 356⟩
  otherCredit := ⟨15, 100, by decide⟩
  eligibleCredit := ⟨828, 1900, by decide⟩
  giftRate := pct 1680
  giftFirst := 20000

def rates2026 : Rates where
  rrspLimit := 3381000
  federal := federal2026
  province := bc2026
  payroll := payroll2026
  oasThreshold := 9532300
  minimumExemption := federal29From
  instalmentThreshold := 300000
-- End Canadian figures

/-! ## Examples, from official figures -/

/-- The indexation table, 2026: the basic personal amount is $16,452 for net
income up to $181,440 and $14,829 from $258,482; halfway, $15,640.50. The
lowest rates are 14% and 5.6%, and BC's minimum tax is 40% of the federal
(BC ITA s. 4.8(2); the BC page: "40% of your federal alternative minimum
tax for 2026"). -/
example :
    federal2026.basicAmount federal29From = 1645200 ∧ federal2026.basicAmount federal33From = 1482900 ∧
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

/-! ## The minimum tax in 2026 -/

/-- The federal schedule for 2026 takes at least 20.5% of taxable income over
$181,440, plus half of any credits up to $33,803.52, with $563.50 to spare. -/
theorem federal2026_minimum (taxable adjustedTaxable credits : ℕ) (close : adjustedTaxable ≤ taxable + 56350)
    (bound : credits ≤ 3380352) :
    205000 * (adjustedTaxable - federal29From) - 140000 * credits / 2 ≤ federal2026.owed taxable - 140000 * credits := by
  have : federal2026.owed taxable = 140000 * min taxable 5852300 + (205000 * min (taxable - 5852300) 5852200 +
      (260000 * min (taxable - 5852300 - 5852200) 6439500 + (290000 * min (taxable - 5852300 - 5852200 - 6439500) 7704200 +
        330000 * (taxable - 5852300 - 5852200 - 6439500 - 7704200)))) := rfl
  rw [this]
  unfold federal29From
  omega

/-- **In 2026 the minimum tax binds only on capital gains or dividends.** On a
return with neither, adjusted taxable income exceeds taxable income by at
most half the CPP enhancement, $563.50, and 20.5% of it over $181,440, less
half the credits, never exceeds the regular tax: up to $181,440 the schedule
has already taken $36,932.93, and above it every band's rate is over 20.5%.
The special foreign tax credit is never less than the regular one. So the
minimum tax can bind only where capital gains count in full or dividends
lose their credit: a year of large gains, such as a departure's. -/
theorem minimum_without_gains (x : Return) (noGains : x.income.gains = 0) (noEligible : x.income.eligible = 0)
    (noOther : x.income.other = 0) (noGifts : x.gifts = 0) (noDonated : x.donated = 0) :
    x.minimumTax rates2026 ≤ x.federalRegular rates2026 := by
  have enhanced : x.enhanced rates2026 ≤ 112700 :=
    Nat.le_trans (payroll2026.enhanced_le x.income.employment) (by decide)
  have amounts : x.amounts rates2026 federal2026 ≤ 3380352 := Nat.le_trans (x.amounts_le rates2026 federal2026) (by decide)
  have close : x.adjustedTaxable rates2026 ≤ x.taxable rates2026 + 56350 := by
    simp only [Return.adjustedTaxable, Return.taxable, Return.net, Return.adjusted, Income.capital, Income.otherUp,
      Income.eligibleUp, noGains, noEligible, noOther, noDonated, taxableCapitalGain, Rate.of, Schedule.tax_zero]
    omega
  have special : x.federalCredit rates2026 ≤ x.specialCredit rates2026 := by
    unfold Return.specialCredit; exact Nat.le_max_left _ _
  have key : x.minimumAmount rates2026 ≤
      (federal2026.owed (x.taxable rates2026) - 140000 * x.amounts rates2026 federal2026 -
        federal2026.dividendCredit x.income.otherUp x.income.eligibleUp) / 1000000 := by
    have zero : federal2026.dividendCredit x.income.otherUp x.income.eligibleUp = 0 := by
      simp [Part.dividendCredit, Fraction.millionths, Income.otherUp, Income.eligibleUp, noEligible, noOther, Rate.of,
        Schedule.tax_zero]
    rw [zero, Nat.sub_zero]
    unfold Return.minimumAmount
    generalize x.giftCredit rates2026 rates2026.federal = G
    refine le_trans (Nat.div_le_div_right (Nat.sub_le _ (4 * G / 5))) ?_
    refine Nat.div_le_div_right ?_
    have rate : minimumRate.millionths = 205000 := rfl
    have lowest : rates2026.federal.lowest.millionths = 140000 := rfl
    have exemption : rates2026.minimumExemption = federal29From := rfl
    have part : rates2026.federal = federal2026 := rfl
    rw [rate, lowest, exemption, part]
    exact federal2026_minimum _ _ _ close amounts
  by_cases death : x.deathYear = true
  · simp [Return.minimumTax, death]
  simp only [Return.minimumTax, ite_eq_right death, Return.federalRegular, Return.regular, Return.beforeForeign_giftless _ _ _ noGifts,
    Return.federalCredit] at *
  have : federal2026.lowest.millionths = 140000 := rfl
  have part : rates2026.federal = federal2026 := rfl
  simp only [part, this] at *
  omega

/-! ## Examples, on invented returns -/

/-- **A departure's gain can make the minimum tax bind.** On a deemed gain of
$600,000 and no other income, the regular federal tax is $70,899.99 and the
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

/-- **Dividends can lower the tax.** On a $20,000 salary, $1,000 of eligible
dividends lowers the tax from $103.49 to $89.42: the credit exceeds the tax
the grossed-up $1,380 adds at 14%. -/
example :
    ({ income := { employment := 2000000 } } : Return).tax rates2026 = 10349 ∧
      ({ income := { employment := 2000000, eligible := 100000 } } : Return).tax rates2026 = 8942 := by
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

/-- **Where a dividend is taxed no more than the same interest.** Every federal
rate is at most 6/11 and 9/13, the federal credits' fractions of the gross-up,
and every BC rate at most 43 11/19%, BC's on eligible dividends
(`dividend_le_interest`). BC's 15% on other dividends covers its rates up to
14.7%, not its 16.8% and 20.5%, above $190,405: there BC taxes $10,000 of
other dividends $82.50 more than the same interest. Federal and BC together
still tax them less: on a $300,000 salary, $10,000 of other dividends cost
$111,669.76 in all, eligible ones $110,434.99, and interest $112,130.72. -/
example :
    topRate federal2026.schedule.bands federal2026.schedule.top * federal2026.eligibleCredit.den ≤
        1000000 * federal2026.eligibleCredit.num ∧
      topRate federal2026.schedule.bands federal2026.schedule.top * federal2026.otherCredit.den ≤
        1000000 * federal2026.otherCredit.num ∧
      topRate bc2026.schedule.bands bc2026.schedule.top * bc2026.eligibleCredit.den ≤
        1000000 * bc2026.eligibleCredit.num ∧
      ¬ topRate bc2026.schedule.bands bc2026.schedule.top * bc2026.otherCredit.den ≤ 1000000 * bc2026.otherCredit.num ∧
      147000 * bc2026.otherCredit.den ≤ 1000000 * bc2026.otherCredit.num ∧
      bc2026.owed (30000000 + 1000000 + 150000) - bc2026.otherCredit.millionths 150000 =
        bc2026.owed (30000000 + 1000000) + 8250000000 ∧
      ({ income := { employment := 30000000, other := 1000000 } } : Return).tax rates2026 = 11166976 ∧
      ({ income := { employment := 30000000, eligible := 1000000 } } : Return).tax rates2026 = 11043499 ∧
      ({ income := { employment := 30000000, interest := 1000000 } } : Return).tax rates2026 = 11213072 := by
  decide

/-- A $10,000 wage, a $10,000 qualifying supplement and $30,000 in
maternity and parental EI. CPP applies to both employer payments. -/
example :
    let x : Return := { income := { employment := 2000000, topUp := 1000000, parentalEi := 3000000 } }
    x.income.received = 5000000 ∧ payroll2026.credited 2000000 1000000 = 81675 + 16300 ∧
      x.taxable rates2026 = 5000000 - 16500 := by decide

/-! ## 2027

The figures for 2027, enacted: the federal schedule and credit amounts as
the CRA's indexation table for 2024 to 2027 (modified 2026-11-26) states
them, indexed by 2.6% (s. 117.1), with T4127 (124th edition, effective
January 1, 2027), Tables 8.1 and 8.2, agreeing; the OAS recovery threshold
from the same table; the RRSP dollar limit, $35,390, the money purchase limit
for 2026 (s. 146(1)), as the CRA's limits page reports it; and BC's schedule
and credit amounts frozen at 2026's for 2027 to 2030 (BC ITA s. 4.52(4.25)),
as T4127's BC tables and factor S state them. Canada's treatment for 2027
carries them (`Canada.y2027`). -/

-- Begin figures from data/tax/{ca,bc}/brackets_2027.yaml
def federal2027Schedule : Schedule :=
  ⟨[⟨6004400, pct 1400⟩,
    ⟨12008800 - 6004400, pct 2050⟩,
    ⟨18615700 - 12008800, pct 2600⟩,
    ⟨26520300 - 18615700, pct 2900⟩], pct 3300⟩

def federal2027 : Part where
  schedule := federal2027Schedule
  basic := 1687900
  basicCut := 166500
  basicFrom := 18615700
  basicWidth := 26520300 - 18615700
  age := ⟨944800, 4763900, pct 1500⟩
  pension := 200000
  employment := 154000
  reduction := ⟨0, 0, pct 0⟩
  otherCredit := ⟨9, 13, by decide⟩
  eligibleCredit := ⟨6, 11, by decide⟩
  giftRate := pct 2900
  giftFirst := 20000

def bc2027Schedule : Schedule :=
  ⟨[⟨5036300, pct 560⟩,
    ⟨10072800 - 5036300, pct 770⟩,
    ⟨11564800 - 10072800, pct 1050⟩,
    ⟨14043000 - 11564800, pct 1229⟩,
    ⟨19040500 - 14043000, pct 1470⟩,
    ⟨26554500 - 19040500, pct 1680⟩], pct 2050⟩

def bc2027 : Part where
  schedule := bc2027Schedule
  basic := 1321600
  basicCut := 0
  basicFrom := 0
  basicWidth := 0
  age := ⟨592700, 4411900, pct 1500⟩
  pension := 100000
  employment := 0
  reduction := ⟨69000, 2557000, pct 356⟩
  otherCredit := ⟨15, 100, by decide⟩
  eligibleCredit := ⟨828, 1900, by decide⟩
  giftRate := pct 1680
  giftFirst := 20000

def rates2027 : Rates where
  rrspLimit := 3539000
  federal := federal2027
  province := bc2027
  payroll := payroll2027
  oasThreshold := 9780100
  minimumExemption := 18615700
  instalmentThreshold := 300000
-- End Canadian figures

/-- The indexation table, 2027: the basic personal amount is $16,879 for net
income up to $186,157 and $15,214 from $265,203. The first bracket's tax is
14% of $60,044, $8,406.16. The lowest rates are 14% and 5.6%, and BC's
minimum tax is 40% of the federal, as in 2026. -/
example :
    federal2027.basicAmount 18615700 = 1687900 ∧ federal2027.basicAmount 26520300 = 1521400 ∧
      federal2027.basicAmount 30000000 = 1521400 ∧ federal2027.owed 6004400 = 840616000000 ∧
      federal2027.lowest.millionths = 140000 ∧ bc2027.lowest.millionths = 56000 ∧
      Return.provincialShare rates2027 = 400 := by
  decide

/-- BC's amounts are not adjusted for 2027 (BC ITA s. 4.52(4.25)): its part
is 2026's. T4127's factor S: the reduction is $690 up to $25,570 of net
income and nil from $44,953, as in 2026. -/
example : bc2027 = bc2026 ∧ bc2027.reduction.amountAt 2557000 = 69000 ∧
    bc2027.reduction.amountAt 4495300 = 0 := ⟨rfl, by decide⟩

/-! ## 2025

The figures for 2025, as the CRA's 2025 return for British Columbia
(5010-R), its federal worksheet (5000-D1), Form BC428 and its worksheet
(5010-C, 5010-D), Form T691 and Schedules 8 and 9 (5000-S8, 5000-S9) state
them. They leave unstated the RRSP dollar limit and the instalment threshold:
those are the parameters of `rates2025`. -/

-- Begin figures from data/tax/{ca,bc}/brackets_2025.yaml
def federal2025Schedule : Schedule :=
  ⟨[⟨5737500, pct 1450⟩,
    ⟨11475000 - 5737500, pct 2050⟩,
    ⟨17788200 - 11475000, pct 2600⟩,
    ⟨25341400 - 17788200, pct 2900⟩], pct 3300⟩

def federal2025 : Part where
  schedule := federal2025Schedule
  basic := 1612900
  basicCut := 159100
  basicFrom := 17788200
  basicWidth := 25341400 - 17788200
  age := ⟨902800, 4552200, pct 1500⟩
  pension := 200000
  employment := 147100
  reduction := ⟨0, 0, pct 0⟩
  otherCredit := ⟨9, 13, by decide⟩
  eligibleCredit := ⟨6, 11, by decide⟩
  giftRate := pct 2900
  giftFirst := 20000

def bc2025Schedule : Schedule :=
  ⟨[⟨4927900, pct 506⟩,
    ⟨9856000 - 4927900, pct 770⟩,
    ⟨11315800 - 9856000, pct 1050⟩,
    ⟨13740700 - 11315800, pct 1229⟩,
    ⟨18630600 - 13740700, pct 1470⟩,
    ⟨25982900 - 18630600, pct 1680⟩], pct 2050⟩

def bc2025 : Part where
  schedule := bc2025Schedule
  basic := 1293200
  basicCut := 0
  basicFrom := 0
  basicWidth := 0
  age := ⟨579900, 4316900, pct 1500⟩
  pension := 100000
  employment := 0
  reduction := ⟨56200, 2502000, pct 356⟩
  otherCredit := ⟨15, 100, by decide⟩
  eligibleCredit := ⟨828, 1900, by decide⟩
  giftRate := pct 1680
  giftFirst := 20000

def rates2025 (rrspLimit instalmentThreshold : ℕ) : Rates where
  rrspLimit := rrspLimit
  federal := federal2025
  province := bc2025
  payroll := payroll2025
  oasThreshold := 9345400
  minimumExemption := 17788200
  instalmentThreshold := instalmentThreshold
-- End Canadian figures

/-- The 2025 return: the lowest rates are 14.5% (5010-R line 114) and 5.06%
(BC428 line 55), and BC's minimum tax is 34.9% of the federal (BC428 lines 66
and 69: "× 34.9%"). The basic personal amount is $16,129 up to $177,882 of net
income and $14,538 from $253,414 (line 30000). The tax on the first bracket,
14.5% of $57,375, is $8,319.375, the figure the federal worksheet's line 34990
subtracts. -/
example :
    let r := rates2025 0 0
    r.federal.lowest.millionths = 145000 ∧ r.province.lowest.millionths = 50600 ∧
      Return.provincialShare r = 349 ∧
      r.federal.basicAmount 17788200 = 1612900 ∧ r.federal.basicAmount 25341400 = 1453800 ∧
      r.federal.owed 5737500 = 831937500000 := by
  decide

end Merrillfront.Law.Canada

module

public import Merrillfront.Law.Canada.ForeignTaxCredit
public import Merrillfront.Law.Canada.Payroll
public import Merrillfront.Law.Canada.Registered
public import Merrillfront.Core.Time.Spec

/-!
# A Canadian return's tax

One person's Canadian income tax for a year (Canada taxes each person on a
return of their own), federal and British Columbian, encoded from the
statute text: the federal Income Tax Act (ITA) ss. 3, 5, 56(1)(a), 60(e.1),
(w), 82(1), 110(1)(f), 114, 115, 117, 118, 118.7, 118.91, 120.2, 121, 126,
127.5 to 127.55, 146(8), 146.3(5) and 180.2, with Art. XVIII(5) of the Canada–US
treaty; and the BC Income Tax Act (BC ITA) ss. 4.1, 4.3, 4.301, 4.31, 4.32,
4.64, 4.68, 4.69, 4.71, 4.76 and 4.8. The year's amounts
are a `Rates`, which Canada's treatment for the year carries
(`TaxTreatment.rates`; 2026's in `Canada/Rates.lean`).

**One shape for both levels.** BC taxes "taxable income" as the federal Act
computes it (BC ITA s. 4(1), "income for the year"; s. 4.1(1)), on the same
return, with its own schedule and its own amounts for the same credits: the
basic personal amount, the age amount tapered at 15% of income over a
threshold, the pension amount, the CPP and EI credit (BC ITA s. 4.64 applies
s. 118.7), and a credit for each kind of dividend as a fraction of the
gross-up. So a level of tax is a `Part`, and the federal level and BC's are
two of them: what is proved of a part holds for both. A second
`TaxTreatment` for BC would repeat what a treatment holds (shelters, pools,
a death, a loss) for a province that has none of its own; a part is smaller.
Where the two differ, a part says so in its data: only the federal basic
personal amount is reduced at high incomes (s. 118(1.1)), only BC has a tax
reduction (BC ITA s. 4.301), and only the federal level has the Canada
employment amount (s. 118(10)).

* `Income`: a year's income by kind, as s. 3(a) and (b) read it: employment
  income (s. 5(1): salary, wages and other remuneration; s. 6's benefits are
  given within it); pension benefits (s. 56(1)(a)(i)), with a foreign
  retirement arrangement's payments apart ((C.1)), CPP benefits ((B)), OAS
  ((A)) and US social security, which Art. XVIII(5)(a) of the treaty taxes
  "as though it were a benefit under the Canada Pension Plan, except that 15
  per cent ... shall be exempt"; RRSP withdrawals (s. 146(8)) and RRIF
  payments (s. 146.3(5)); interest and other income from property not grossed
  up, such as a foreign company's dividends; dividends from Canadian
  companies, eligible or not, grossed up by s. 82(1)(b); and capital gains
  and losses, of which s. 3(b) counts the taxable half (s. 38) net, never
  below nil; what is below nil is the year's net capital loss (s. 111(8)).
* `Return`: one person's income, whether they are 65 or older at the end of
  the year (s. 118(2), (7)), their RRSP deduction (s. 146(5),
  `Canada.deduction`), their income from US sources and the
  non-business-income tax on it (s. 126(7), `Canada.nonBusinessIncomeTax`),
  the minimum tax they carry into the year (s. 120.2(1)(a),
  `Canada/Carryover.lean`), their net capital losses of earlier years not yet
  deducted (s. 111(1)(b)), and the day they ceased to be resident in Canada,
  in the year of their departure (s. 114).
* `adjusted`, `recovery`, `net`, `taxable`: income less the RRSP deduction and
  the CPP enhancement (s. 60(e.1)), which is s. 180.2's "adjusted income"; the
  OAS recovery tax on it (s. 180.2(2)), deducted in computing income (s.
  60(w)); net income; and taxable income, net income less the treaty's 15% of
  US social security (s. 110(1)(f)(i)) and the net capital losses of earlier
  years deducted (s. 111(1)(b), `lossDeduction`), up to the year's taxable
  capital gains net of its allowable capital losses.
* `amounts`: the amounts each part credits at its lowest rate (s. 118(1),
  (2), (3), (10), 118.7; BC ITA ss. 4.3, 4.31, 4.32, 4.64).
* `regular`: a part's tax: its schedule (s. 117(2); BC ITA s. 4.1(1)) less
  its personal credits, its dividend credit (s. 121; BC ITA s. 4.69) and its
  foreign tax credit (s. 126(1); BC ITA s. 4.71), rounded down to a cent.
* `minimumTax`, `additionalTax`, `carryover`, `federal`, `provincial`: the
  minimum tax (ss. 127.5 to 127.54), the additional tax it carries forward
  (s. 120.2(3)), what is deducted of what was carried in (s. 120.2(1)), and
  BC's share of both (BC ITA ss. 4.8, 4.68); each level's tax for the year;
  `tax`, the return's whole Canadian income tax, with the OAS recovery tax.
* `applicable`: in the year of a departure, the part of the basic personal
  amount, the age amount and BC's tax reduction applicable to the days the
  person was resident (s. 118.91(b)(ii); BC ITA s. 4.76(1)(b)(ii)), which
  never exceeds the whole year's (s. 118.91, closing words; BC ITA s.
  4.76(2)).

Amounts are whole cents. A part's tax is worked out in millionths of a cent
and rounded down once, as `Schedule` does; a reduction of a credit amount
(the age amount's 15%, the basic personal amount's taper) is rounded down to
a cent first, which leaves the credit the larger by under a cent's worth.

What is proved, for every year's rates and every return:

1. **Tax is never negative**: every amount is a natural number, and a credit
   that exceeds the tax leaves it nil.
2. **More income never lowers the tax, for every kind of income no credit
   reads** (`tax_mono`): interest, capital gains (and fewer losses), OAS, CPP,
   RRSP withdrawals, RRIF payments under 65, and a foreign arrangement's
   payments, on returns where neither pays foreign tax nor the minimum tax
   binds, and neither carries minimum tax in. The OAS recovery tax takes 15%
   of the income above its threshold, but less of the OAS than the income
   added (`net_le`).
3. **Canada's two foreign tax credits together never exceed the foreign tax
   creditable** (`credits_le`): BC credits only what the federal credit
   leaves (BC ITA s. 4.71(2)(a)).
4. **A dividend is taxed no more than the same interest, on a part whose
   every rate is at most its dividend credit's fraction of the gross-up**
   (`dividend_le_interest`). Whether a year's part meets it is in
   `Canada/Rates.lean`.
5. **The minimum tax is nil while adjusted taxable income is at most the
   exemption** (`minimumAmount_zero`).
6. **The minimum tax carried in never takes the federal tax below the
   minimum tax** (`minimum_le_federal`), and **a year adds to what is carried
   or has room to deduct it, not both** (`additional_or_room`).
7. **A part-year return credits no more than a whole year's**
   (`applicable_le`; s. 118.91, closing words; BC ITA s. 4.76(2)).

Where the text makes the tax fall as income rises, it is shown there, not
claimed here: wages (the Canada employment amount and the CPP and EI credit
grow with them, and the enhancement is deducted), pension income (the pension
amount), dividends (the credit can exceed the tax the gross-up adds), and
BC's minimum tax, 40% of the federal minimum less the federal regular tax,
which falls as the regular tax rises.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-! ## Arithmetic -/

/-- A flat rate never takes more than the amount. -/
theorem rateOf_le (rate : Rate) (amount : ℕ) : rate.of amount ≤ amount := by
  have := Schedule.tax_raise (Schedule.mk [] rate) 0 amount
  simp only [Schedule.tax_zero, Nat.zero_add] at this
  exact this

/-- A flat rate never falls as the amount rises. -/
theorem rateOf_mono (rate : Rate) {amount more : ℕ} (rises : amount ≤ more) : rate.of amount ≤ rate.of more :=
  Schedule.tax_mono _ rises

/-- A flat rate on a raise takes at most the raise. -/
theorem rateOf_raise (rate : Rate) (amount raise : ℕ) : rate.of (amount + raise) ≤ rate.of amount + raise :=
  Schedule.tax_raise _ _ _

/-- A fraction `num / den` of an amount; `den` is never nil. -/
structure Fraction where
  num : ℕ
  den : ℕ
  pos : 0 < den := by decide

/-- `f` of `amount` cents, in millionths of a cent, rounded down. -/
def Fraction.millionths (f : Fraction) (amount : ℕ) : ℕ := amount * 1000000 * f.num / f.den

/-- An amount reduced by `rate` of the income above `start`, never below nil:
the age amount, by 15% (s. 118(2); BC ITA s. 4.31), and BC's tax reduction,
by 3.56% (BC ITA s. 4.301). -/
structure Tapered where
  amount : ℕ
  start : ℕ
  rate : Rate

/-- The amount at an income. -/
def Tapered.amountAt (t : Tapered) (income : ℕ) : ℕ := t.amount - t.rate.of (income - t.start)

theorem Tapered.amountAt_le (t : Tapered) (income : ℕ) : t.amountAt income ≤ t.amount := Nat.sub_le _ _

theorem Tapered.amountAt_anti (t : Tapered) {income more : ℕ} (rises : income ≤ more) :
    t.amountAt more ≤ t.amountAt income := by
  have := rateOf_mono t.rate (Nat.sub_le_sub_right rises t.start)
  unfold Tapered.amountAt; omega

/-! ## A level of tax -/

/-- **One level of tax on a Canadian return**: the federal level or a
province's. Its schedule (s. 117(2); BC ITA s. 4.1(1)); its basic personal
amount (s. 118(1)(c); BC ITA s. 4.3(1)(c)), less `basicCut` in proportion as
income passes through the `basicWidth` above `basicFrom` (s. 118(1.1));
its age amount (s. 118(2); BC ITA s. 4.31); the most of pension income it
credits (s. 118(3); BC ITA s. 4.32); the most of employment income it
credits (s. 118(10)); its tax reduction (BC ITA s. 4.301); its dividend
credits as fractions of the gross-up (s. 121; BC ITA s. 4.69); the rate
its gift credit takes on gifts above the first $200 that its highest rate
does not (s. 118.1(3), E; BC ITA s. 4.4(2), E); and that first $200, which
its lowest rate takes (s. 118.1(3), B; BC ITA s. 4.4(2), B). The $200 is a
figure the Act fixes, which s. 117.1(2) does not index; it is the year's
amount in the treatment's unit of account, so a treatment counting in
another currency converts it. -/
structure Part where
  schedule : Schedule
  basic : ℕ
  basicCut : ℕ
  basicFrom : ℕ
  basicWidth : ℕ
  age : Tapered
  pension : ℕ
  employment : ℕ
  reduction : Tapered
  otherCredit : Fraction
  eligibleCredit : Fraction
  giftRate : Rate
  giftFirst : ℕ

namespace Part

/-- **The appropriate percentage**, at which the personal credits are taken:
the lowest rate of the schedule (s. 248(1), not supplied, as s. 118(11) and
BC ITA s. 4(1) use it: "the lowest percentage specified in section 4.1
(1)"). The first band's rate, so it cannot differ from the schedule's. -/
def lowest (p : Part) : Rate :=
  match p.schedule.bands with
  | [] => p.schedule.top
  | band :: _ => band.rate

/-- **s. 118(1.1)**, "basic personal amount": A + B, where B = C − D × E and E
is nil up to the threshold I, and the lesser of 1 and (H − I)/J above it. The
part reduced, D, over the width J. -/
def basicAmount (p : Part) (income : ℕ) : ℕ :=
  p.basic - p.basicCut * min (income - p.basicFrom) p.basicWidth / p.basicWidth

theorem basicAmount_anti (p : Part) {income more : ℕ} (rises : income ≤ more) :
    p.basicAmount more ≤ p.basicAmount income := by
  have : p.basicCut * min (income - p.basicFrom) p.basicWidth / p.basicWidth ≤
      p.basicCut * min (more - p.basicFrom) p.basicWidth / p.basicWidth :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  unfold basicAmount; omega

/-- Where the part's highest rate starts: the first dollar amount of s.
117(2)(e), and BC ITA s. 4.1(1)(h)'s, as indexed: the schedule's bands, all
of them. -/
def topFrom (p : Part) : ℕ := (p.schedule.bands.map (·.width)).sum

/-- The part's schedule on a taxable income, in millionths of a cent. -/
def owed (p : Part) (taxable : ℕ) : ℕ := Schedule.owed p.schedule.bands p.schedule.top taxable

/-- **s. 121; BC ITA s. 4.69**: the dividend credit, in millionths of a cent:
its fraction of each gross-up. -/
def dividendCredit (p : Part) (otherUp eligibleUp : ℕ) : ℕ :=
  p.otherCredit.millionths otherUp + p.eligibleCredit.millionths eligibleUp

end Part

/-- **A year's Canadian amounts**: the federal part and the province's, the
contributions on wages, the OAS recovery threshold (s. 180.2(2), indexed),
the minimum tax's exemption, "the first dollar amount for the year referred
to in paragraph 117(2)(d)" (s. 127.51, C), and the instalment threshold of an
individual resident outside Quebec, $3,000 (s. 156.1(1), "instalment
threshold", (b); `Canada/Paying.lean`), fixed by the Act and not indexed (s.
117.1(2) does not name it). Each is in the treatment's unit of account. Which
year they are, and whether enacted, is the treatment's that carries them. -/
structure Rates where
  /-- The RRSP dollar limit for the year (T4040, Chart 3, line 31). -/
  rrspLimit : ℕ
  federal : Part
  province : Part
  payroll : Payroll
  oasThreshold : ℕ
  minimumExemption : ℕ
  instalmentThreshold : ℕ

/-! ## Income -/

/-- **A year's income on one Canadian return**, by kind, in cents. -/
structure Income where
  /-- s. 5(1): salary, wages and other remuneration, with s. 6's benefits. -/
  employment : ℕ := 0
  /-- s. 56(1)(a)(i): a superannuation or pension benefit: payments of a life
  annuity under a pension plan, Canadian or foreign. -/
  pension : ℕ := 0
  /-- s. 56(1)(a)(i)(C.1): payments out of a foreign retirement arrangement,
  such as a US IRA; and, read with them, a foreign plan's superannuation or
  pension benefits that are no life annuity, such as a US 401(k)'s lump sum
  (s. 56(1)(a)(i)). Not pension income for s. 118(3): s. 118(7) names
  neither. -/
  arrangement : ℕ := 0
  /-- s. 56(1)(a)(i)(B): CPP benefits. -/
  cpp : ℕ := 0
  /-- s. 56(1)(a)(i)(A): OAS pension. -/
  oas : ℕ := 0
  /-- US social security: treaty Art. XVIII(5)(a), taxed as a CPP benefit,
  15% exempt. -/
  socialSecurity : ℕ := 0
  /-- s. 146(8): withdrawals from an RRSP. -/
  rrsp : ℕ := 0
  /-- s. 146.3(5): payments out of a RRIF. -/
  rrif : ℕ := 0
  /-- Interest, and other income from property not grossed up. -/
  interest : ℕ := 0
  /-- s. 82(1)(a.1): eligible dividends from Canadian companies. -/
  eligible : ℕ := 0
  /-- s. 82(1)(a): other taxable dividends from Canadian companies. -/
  other : ℕ := 0
  /-- The year's capital gains and capital losses, each in full. -/
  gains : ℕ := 0
  losses : ℕ := 0
  /-- ITA 56(1)(a)(iv). Special benefits are outside the EI Act 145(1)(a)
  repayment base and are neither pensionable nor insurable earnings. -/
  parentalEi : ℕ := 0
  /-- The part of employment paid as a qualifying maternity or parental
  supplement. Qualification is an input, including both EI Regs 38 tests. -/
  topUp : ℕ := 0

namespace Income

/-- s. 82(1)(b)(i): 15%, for taxation years after 2018. -/
def grossUpOther : Rate := ⟨150000, by decide⟩

/-- s. 82(1)(b)(ii): 38%, for taxation years ending after 2011. -/
def grossUpEligible : Rate := ⟨380000, by decide⟩

/-- **s. 3(a)** without the gross-up: every kind of income received. -/
def received (i : Income) : ℕ :=
  i.employment + i.pension + i.arrangement + i.cpp + i.oas + i.socialSecurity + i.rrsp + i.rrif + i.interest +
    i.eligible + i.other + i.parentalEi

/-- The gross-up of other dividends, s. 82(1)(b)(i). -/
def otherUp (i : Income) : ℕ := grossUpOther.of i.other

/-- The gross-up of eligible dividends, s. 82(1)(b)(ii). -/
def eligibleUp (i : Income) : ℕ := grossUpEligible.of i.eligible

/-- **s. 3(b)**: the taxable capital gains less the allowable capital losses
(s. 38(a), (b): half of each), never below nil. -/
def capital (i : Income) : ℕ := taxableCapitalGain i.gains - taxableCapitalGain i.losses

end Income

/-- **One person's Canadian return** for a year. -/
structure Return where
  income : Income
  /-- 65 or older before the end of the year (s. 118(2), (7)). -/
  aged : Bool := false
  /-- s. 146(5), as claimed (`deduction`). -/
  rrspDeduction : ℕ := 0
  /-- The qualifying incomes from sources in the US, less its losses (s.
  126(1)(b)(i)), included above. -/
  foreign : ℕ := 0
  /-- The non-business-income tax paid to the US on it (s. 126(7),
  `nonBusinessIncomeTax`). -/
  foreignTax : ℕ := 0
  /-- s. 120.2(1)(a): the additional taxes of the 7 preceding years not yet
  deducted (`Canada/Carryover.lean`). -/
  carried : ℕ := 0
  /-- s. 111(1)(b): the net capital losses (s. 111(8)) of preceding years not
  yet deducted. -/
  netCapitalLosses : ℕ := 0
  /-- s. 118.1(1), "total charitable gifts", as claimed (s. 118.1(3)): the
  eligible amounts of the gifts made by the individual or their spouse in the
  year and the 5 preceding years, not yet deducted, that the return claims
  (`Returns.claimedGifts`). -/
  gifts : ℕ := 0
  /-- The capital gains on securities given in the year, which s. 38(a.1)
  makes no taxable capital gain, and s. 127.52(1)(d.1) three-tenths one. -/
  donated : ℕ := 0
  /-- s. 114: in the year they ceased to be resident in Canada, the day they
  did, and with it the income is the year's while resident: before that day,
  with the deemed dispositions of s. 128.1(4)(b), "immediately before"; and
  of the rest of the year what s. 115(1)(a) to (c) would tax a non-resident
  on (s. 114(a)(i)): for a household with no business or real property in
  Canada, employment income for duties performed in Canada, or while
  resident, paid after it (s. 115(1)(a)(i)). -/
  departed : Option Date := none
  /-- ITA 127.55(c) exempts this person's year of death from section 127.5.
  The section 127.51 amount still enters the section 120.2 carry-in limit. -/
  deathYear : Bool := false

/-- 20.5%: s. 127.51, A, and s. 127.54(2)(b)(ii). -/
def minimumRate : Rate := ⟨205000, by decide⟩

namespace Return

variable (r : Rates) (x : Return)

/-- **s. 60(e.1)**: the CPP enhancement on the wages, deducted: the lesser of
the contributions payable under s. 8(1.1) and (1.2) of the Canada Pension
Plan, the first and second additional contributions, and the most payable,
which the schedule never exceeds (`Payroll.enhanced_le`). -/
def enhanced : ℕ := r.payroll.enhanced.tax x.income.employment

/-- **s. 180.2(1), "adjusted income"**: income under s. 3 with no deduction
under s. 60(w): every kind received, the gross-up, the taxable capital gains,
less the RRSP deduction and the enhancement (s. 3(c)). -/
def adjusted : ℕ :=
  x.income.received + x.income.otherUp + x.income.eligibleUp + x.income.capital - x.rrspDeduction - enhanced r x

/-- **s. 180.2(2)**: the OAS recovery tax: the lesser of the OAS included in
income and 15% of the adjusted income over the threshold. B, the Part XIII
rate, is nil for a resident. -/
def recovery : ℕ := min x.income.oas (fifteen.of (adjusted r x - r.oasThreshold))

/-- Income for the year (s. 3): adjusted income less the OAS recovery tax, "the
taxpayer's tax payable under Part I.2 for the year" (s. 60(w)). -/
def net : ℕ := adjusted r x - recovery r x

/-- **s. 110(1)(f)(i)**: deducted in computing taxable income, "an amount
exempt from income tax in Canada because of a provision contained in a tax
convention", "to the extent that it is included in computing the taxpayer's
income": 15% of US social security (treaty Art. XVIII(5)(a)), all of which is
included. In a part year, s. 114(b) deducts it as it relates to what was
included, which is the social security received while resident. -/
def exempt : ℕ := fifteen.of x.income.socialSecurity

/-- **s. 111(1)(b)**: the net capital losses of preceding years deducted in
computing taxable income: "such portion as the taxpayer may claim", read as
the most, up to the year's taxable capital gains less its allowable capital
losses (s. 3(b)). s. 111(1.1), which limits it so, was not supplied: **our
reading**, as a net capital loss is deducted against taxable capital gains. -/
def lossDeduction : ℕ := min x.netCapitalLosses x.income.capital

/-- **s. 111(8), "net capital loss"**: A − B, the allowable capital losses
(s. 3(b)(ii)) less the lesser of the taxable capital gains (s. 3(b)(i)) and
them; C and D, business investment losses and s. 80's reductions, are of
property the household does not hold, nil. -/
def netCapitalLoss : ℕ := taxableCapitalGain x.income.losses - taxableCapitalGain x.income.gains

/-- Taxable income: net income less the exempt part of US social security and
the net capital losses deducted. -/
def taxable : ℕ := net r x - exempt x - lossDeduction x

/-- **s. 118(7), "eligible pension income"**: at 65 or older, pension income,
which includes RRIF payments ((a)(iii)); younger, qualified pension income,
a pension plan's life annuity alone. OAS, CPP and US social security are
not (s. 118(8)(a), (b)). -/
def pensionIncome : ℕ := if x.aged then x.income.pension + x.income.rrif else x.income.pension

/-- **s. 118.91(b)(ii); BC ITA s. 4.76(1)(b)(ii)**: in the year of a
departure, "such part of the deductions permitted under sections 118 (other
than subsections 118(3) and (10))", the basic personal amount and the age
amount among them, "as can reasonably be considered applicable to the
period ... throughout which the individual is resident in Canada, computed as
though that period ... were the whole taxation year"; in BC, of ss. 4.3,
4.301 and 4.31 the same: **our reading**, the amount in proportion to the
days resident, the days before the departure, of the year's, rounded down
to a cent. -/
def applicable (amount : ℕ) : ℕ :=
  match x.departed with
  | none => amount
  | some d => amount * (d.days - yearStart d.year) / daysInYear d.year

/-- **The amounts a part credits**: the basic personal amount, the age amount
at 65 or older, each the part applicable to the days resident in a year of
departure; the pension amount, the employment amount, and the base CPP
contribution and EI premium (s. 118.7), those "wholly applicable" to the
period resident, on the income while resident (s. 118.91(b)(i); BC ITA s.
4.76(1)(b)(i)); each at the part's figures. -/
def amounts (p : Part) : ℕ :=
  applicable x (p.basicAmount (net r x)) + applicable x (if x.aged then p.age.amountAt (net r x) else 0) +
    min p.pension (pensionIncome x) + min p.employment x.income.employment + r.payroll.credited x.income.employment x.income.topUp

/-- A part's tax reduction (BC ITA s. 4.301), the part applicable to the days
resident in a year of departure (s. 4.76(1)(b)(ii)). -/
def reduction (p : Part) : ℕ := applicable x (p.reduction.amountAt (net r x))

/-- 75%: s. 118.1(1), "total gifts", (iii). -/
def threeQuarters : Rate := ⟨750000, by decide⟩

/-- **s. 118.1(1), "total gifts"**: the least of the total charitable gifts
and the lesser of income and 0.75A + 0.25(B + C + D − E), A the income for
the year (s. 3, `net`). B is nil: a gift of securities has no taxable capital
gain (s. 38(a.1)), and cash none; C, D and E, of property the household does
not hold, nil. So 75% of income, rounded down to a cent. (ii), income whole
in the year of death or the year before, is not stated. The total charitable
gifts are those the return claims (`gifts`). -/
def totalGifts : ℕ := min x.gifts (threeQuarters.of (net r x))

/-- **s. 118.1(3); BC ITA s. 4.4(2)**: a part's gift credit, in millionths of
a cent: A × B + C × D + E × F. A is the appropriate percentage, B "the
lesser of $200 and the individual's total gifts for the year" (the part's
`giftFirst`); C the highest rate, D the rest of them up to the taxable income
on which the highest rate falls ((b)); E the part's gift rate on what is
left, F. BC's total gifts are the federal ones (BC ITA s. 4.4(1)). -/
def giftCredit (p : Part) : ℕ :=
  p.lowest.millionths * min p.giftFirst (totalGifts r x) +
    p.schedule.top.millionths * min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom) +
    p.giftRate.millionths *
      (totalGifts r x - p.giftFirst - min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom))

/-- **s. 126(7), "tax for the year otherwise payable"**: the part's tax after
its personal credits and before its dividend credit, in cents. BC's "tax
otherwise payable under this Act" (BC ITA s. 4.71(2)(b)) is read the same. -/
def otherwise (p : Part) : ℕ :=
  (p.owed (taxable r x) - p.lowest.millionths * amounts r x p - giftCredit r x p) / 1000000

/-- **s. 126(1); BC ITA s. 4.71(2)**: a part's credit for `paid` foreign tax:
the tax paid, up to the share of the tax otherwise payable that the income
from US sources is of taxable income. -/
def foreignCredit (p : Part) (paid : ℕ) : ℕ := credit (otherwise r x p) (taxable r x) x.foreign paid

/-- **A part's tax before its foreign tax credit**: its schedule on taxable
income, less its personal credits and its dividend credit, rounded down to a
cent. Federally, the tax payable "if the individual were not entitled to any
deduction under section 126" (s. 120.2(1)(b)(i), (3)(b)). -/
def beforeForeign (p : Part) : ℕ :=
  (p.owed (taxable r x) - p.lowest.millionths * amounts r x p - giftCredit r x p -
      p.dividendCredit x.income.otherUp x.income.eligibleUp) / 1000000

/-- **A part's regular tax**: its tax before its foreign tax credit, less the
credit. -/
def regular (p : Part) (paid : ℕ) : ℕ := beforeForeign r x p - foreignCredit r x p paid

/-- The federal foreign tax credit (s. 126(1)). -/
def federalCredit : ℕ := foreignCredit r x r.federal x.foreignTax

/-- **BC ITA s. 4.71(2)**: BC's, on what the federal credit leaves of the tax
paid ((a)). -/
def provincialCredit : ℕ := foreignCredit r x r.province (x.foreignTax - federalCredit r x)

/-- 3/10: s. 127.52(1)(d.1). -/
def threeTenths : Rate := ⟨300000, by decide⟩

/-- **s. 127.52(1)**: adjusted taxable income: taxable income with capital
gains and losses in full ((d)), dividends not grossed up ((f)), and half of
the s. 60(e.1) deduction ((j)(iii)); and three-tenths of the capital gain on
securities given ((d.1)). The RRSP deduction, the OAS recovery,
the treaty exemption ((h)(iii)) and the net capital losses deducted stay: for
a loss of a year beginning after 2023, (i)(ii)(B)(IV) applies only (c.1), of a
partnership's interest, so what may be deducted is what was ((i)(ii)(A)). -/
def adjustedTaxable : ℕ :=
  x.income.received + (x.income.gains - x.income.losses) + threeTenths.of x.donated - x.rrspDeduction -
    enhanced r x / 2 - recovery r x - exempt x - lossDeduction x

/-- **s. 127.51**: the minimum amount, A(B − C) − D, in cents: 20.5% of
adjusted taxable income over the exemption, less the basic minimum tax credit,
half of the personal credits (s. 127.531(a)) and four-fifths of the gift
credit claimed ((c)). -/
def minimumAmount : ℕ :=
  (minimumRate.millionths * (adjustedTaxable r x - r.minimumExemption) -
      r.federal.lowest.millionths * amounts r x r.federal / 2 - 4 * giftCredit r x r.federal / 5) / 1000000

/-- **s. 127.54(2)**: the special foreign tax credit: the greater of the s. 126
credit and the lesser of two-thirds of the non-business-income tax and 20.5%
of the foreign income. -/
def specialCredit : ℕ := max (federalCredit r x) (min (2 * x.foreignTax / 3) (minimumRate.of x.foreign))

/-- s. 127.5(a): the minimum amount less the special foreign tax credit. -/
def minimumTax : ℕ := if x.deathYear then 0 else minimumAmount r x - specialCredit r x

theorem minimumTax_le : minimumTax r x ≤ minimumAmount r x := by
  unfold minimumTax
  split <;> omega

/-- The federal regular tax, with its foreign tax credit. -/
def federalRegular : ℕ := regular r x r.federal x.foreignTax

/-- **s. 120.2(1)(b)**: the room for the minimum tax carried in: the federal
tax before the foreign tax credit over the minimum amount. -/
def carryRoom : ℕ := beforeForeign r x r.federal - minimumAmount r x

/-- **s. 120.2(1)**: the minimum tax carried in that is deducted: all that
may be, the lesser of what was carried ((a)) and the room ((b)); "such amount
as the individual claims", read as the most, as what is not deducted may
expire. -/
def carryover : ℕ := min x.carried (carryRoom r x)

/-- **s. 120.2(3)**: the additional tax the year carries forward: the minimum
amount over the tax before the foreign tax credit ((b)) and the proportion of
the special foreign tax credit over the s. 126 credit ((c)) that the foreign
taxes of s. 127.54(1), two-thirds of the non-business-income tax, are of that
tax ((iii), (iv)): two-thirds of it, rounded down to a cent. Read as written:
it is not limited to a year in which the minimum tax applies. -/
def additionalTax : ℕ :=
  if x.deathYear then 0 else minimumAmount r x - beforeForeign r x r.federal - 2 * (specialCredit r x - federalCredit r x) / 3

/-- **s. 127.5**: the federal tax: the minimum tax where the regular tax is
less, less the federal part's tax reduction, which is nil, and the minimum
tax carried in that is deducted (s. 120.2(1)). -/
def federal : ℕ := max (federalRegular r x) (minimumTax r x) - reduction r x r.federal - carryover r x

/-- **BC ITA s. 4.8(2)**: BC's appropriate percentage over the federal one,
rounded to the nearest thousandth, ties up; in thousandths. -/
def provincialShare : ℕ :=
  (2000 * r.province.lowest.millionths + r.federal.lowest.millionths) / (2 * r.federal.lowest.millionths)

/-- **BC ITA s. 4.8(1)**: "if tax is payable ... under section 127.5", BC adds
its share of "the amount determined under section 120.2 (3)" of the federal
Act (`additionalTax`). -/
def provincialMinimum : ℕ :=
  if federalRegular r x < minimumTax r x then additionalTax r x * provincialShare r / 1000 else 0

/-- **BC ITA s. 4.68**: BC's share of the federal s. 120.2 deduction. The
extract loses the formula's layout; read as s. 4.8's, A × B/C, as (2)'s
rounding of B/C says. -/
def provincialCarryover : ℕ := carryover r x * provincialShare r / 1000

/-- **BC's tax**: its regular tax and its minimum tax, less its share of the
minimum tax carried in and its tax reduction (BC ITA s. 4.2(3): from the tax
under ss. 4.1 and 4.8 after the other credits). -/
def provincial : ℕ :=
  regular r x r.province (x.foreignTax - federalCredit r x) + provincialMinimum r x - provincialCarryover r x -
    reduction r x r.province

/-- **The return's Canadian income tax for the year**: federal, BC and the
OAS recovery tax. -/
def tax : ℕ := federal r x + provincial r x + recovery r x

/-! ## Claims -/

/-- **Canada's two foreign tax credits together never exceed the foreign tax
creditable.** -/
theorem credits_le : federalCredit r x + provincialCredit r x ≤ x.foreignTax := by
  have := (credit_le (otherwise r x r.federal) (taxable r x) x.foreign x.foreignTax).1
  have := (credit_le (otherwise r x r.province) (taxable r x) x.foreign (x.foreignTax - federalCredit r x)).1
  unfold provincialCredit federalCredit foreignCredit at *
  omega

/-- **A gift's credit never exceeds its limits**: the total gifts claimed are
at most the total charitable gifts and 75% of income (s. 118.1(1)), and each
part credits at most them, every rate being at most 100%. -/
theorem totalGifts_le : totalGifts r x ≤ x.gifts ∧ totalGifts r x ≤ threeQuarters.of (net r x) :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem giftCredit_le (p : Part) : giftCredit r x p ≤ 1000000 * totalGifts r x := by
  have a := Nat.mul_le_mul_right (min p.giftFirst (totalGifts r x)) p.lowest.le_whole
  have b := Nat.mul_le_mul_right (min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom)) p.schedule.top.le_whole
  have c := Nat.mul_le_mul_right
    (totalGifts r x - p.giftFirst - min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom))
    p.giftRate.le_whole
  have : min p.giftFirst (totalGifts r x) + min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom) +
      (totalGifts r x - p.giftFirst - min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom)) =
      totalGifts r x := by
    omega
  have whole : 1000000 * min p.giftFirst (totalGifts r x) +
      1000000 * min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom) +
      1000000 * (totalGifts r x - p.giftFirst - min (totalGifts r x - p.giftFirst) (taxable r x - p.topFrom)) =
      1000000 * totalGifts r x := by
    rw [← Nat.mul_add, ← Nat.mul_add, this]
  unfold giftCredit
  omega

theorem giftCredit_zero (p : Part) (none : x.gifts = 0) : giftCredit r x p = 0 := by
  simp [giftCredit, totalGifts, none]

theorem beforeForeign_giftless (p : Part) (none : x.gifts = 0) :
    beforeForeign r x p = (p.owed (taxable r x) - p.lowest.millionths * amounts r x p -
      p.dividendCredit x.income.otherUp x.income.eligibleUp) / 1000000 := by
  simp only [beforeForeign, giftCredit_zero r x p none, Nat.sub_zero]

theorem minimumAmount_giftless (none : x.gifts = 0) :
    minimumAmount r x = (minimumRate.millionths * (adjustedTaxable r x - r.minimumExemption) -
      r.federal.lowest.millionths * amounts r x r.federal / 2) / 1000000 := by
  simp only [minimumAmount, giftCredit_zero r x r.federal none, Nat.mul_zero, Nat.zero_div, Nat.sub_zero]

/-- **The minimum tax is nil while adjusted taxable income is at most the
exemption.** -/
theorem minimumAmount_zero (within : adjustedTaxable r x ≤ r.minimumExemption) : minimumAmount r x = 0 := by
  simp [minimumAmount, Nat.sub_eq_zero_of_le within]

/-- **The minimum tax carried in never takes the federal tax below the
minimum tax**, before the tax reduction: what s. 120.2(1)(b) lets it deduct is
what the tax before the foreign tax credit exceeds the minimum amount by. -/
theorem minimum_le_federal : minimumTax r x ≤ max (federalRegular r x) (minimumTax r x) - carryover r x := by
  have := Nat.le_max_left (federalCredit r x) (min (2 * x.foreignTax / 3) (minimumRate.of x.foreign))
  simp only [minimumTax, specialCredit, federalRegular, regular, carryover, carryRoom, federalCredit] at *
  split <;> omega

/-- **A year adds to the minimum tax carried, or has room to deduct it, not
both.** -/
theorem additional_or_room : additionalTax r x = 0 ∨ carryRoom r x = 0 := by
  simp only [additionalTax, carryRoom]
  split <;> omega

/-- **A part-year return credits no more than a whole year's** (s. 118.91,
"shall not exceed the amount that would have been deductible ... had the
individual been resident in Canada throughout the year"; BC ITA s. 4.76(2)):
the days before the departure are fewer than the year's. -/
theorem applicable_le (amount : ℕ) : applicable x amount ≤ amount := by
  unfold applicable
  split
  · exact le_rfl
  · rename_i d _
    have := d.days_in_year
    rw [yearStart_succ] at this
    have days : d.days - yearStart d.year ≤ daysInYear d.year := by omega
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left amount days)

theorem applicable_mono {amount more : ℕ} (rises : amount ≤ more) : applicable x amount ≤ applicable x more := by
  unfold applicable
  split
  · exact rises
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ rises)

/-- `x` has no more income than `y` of each kind that no credit reads, and the
same of every other: the same age, deduction, wages, pension, dividends, US
social security and foreign income; as much or less arrangement payments,
CPP, OAS, RRSP withdrawals, RRIF payments (the same at 65 or older, as they
are then pension income), interest and gains; as many losses or more; and
the same day of departure, if any. -/
structure Below (x y : Return) : Prop where
  aged : x.aged = y.aged
  deduction : x.rrspDeduction = y.rrspDeduction
  employment : x.income.employment = y.income.employment
  topUp : x.income.topUp = y.income.topUp
  parentalEi : x.income.parentalEi ≤ y.income.parentalEi
  pension : x.income.pension = y.income.pension
  eligible : x.income.eligible = y.income.eligible
  other : x.income.other = y.income.other
  socialSecurity : x.income.socialSecurity = y.income.socialSecurity
  foreign : x.foreign = y.foreign
  arrangement : x.income.arrangement ≤ y.income.arrangement
  cpp : x.income.cpp ≤ y.income.cpp
  oas : x.income.oas ≤ y.income.oas
  rrsp : x.income.rrsp ≤ y.income.rrsp
  rrif : x.income.rrif ≤ y.income.rrif
  rrifAged : x.aged = true → x.income.rrif = y.income.rrif
  interest : x.income.interest ≤ y.income.interest
  gains : x.income.gains ≤ y.income.gains
  losses : y.income.losses ≤ x.income.losses
  departed : x.departed = y.departed
  /-- Neither carries net capital losses in. -/
  lossless : x.netCapitalLosses = 0 ∧ y.netCapitalLosses = 0
  /-- Neither has gifts to claim. -/
  giftless : x.gifts = 0 ∧ y.gifts = 0

variable {x} {y : Return}

theorem adjusted_le (below : Below x y) :
    adjusted r x ≤ adjusted r y ∧ (adjusted r x = 0 ∨ adjusted r x + y.income.oas ≤ adjusted r y + x.income.oas) := by
  obtain ⟨-, deduction, employment, -, parentalEi, pension, eligible, other, socialSecurity, -, arrangement, cpp, oas, rrsp, rrif, -,
    interest, gains, losses, -, -, -⟩ := below
  simp only [adjusted, enhanced, Income.received, Income.otherUp, Income.eligibleUp, Income.capital,
    taxableCapitalGain]
  rw [deduction, employment, pension, eligible, other, socialSecurity]
  omega

/-- **The OAS recovery tax takes less of the OAS than the income added**: net
income and the recovery tax never fall as income rises. -/
theorem net_le (below : Below x y) : net r x ≤ net r y ∧ recovery r x ≤ recovery r y := by
  obtain ⟨le, step⟩ := adjusted_le r below
  have oas := below.oas
  have within := rateOf_le fifteen (adjusted r x - r.oasThreshold)
  have mono := rateOf_mono fifteen (Nat.sub_le_sub_right le r.oasThreshold)
  have raise := Nat.le_trans (rateOf_mono fifteen (show adjusted r y - r.oasThreshold ≤
      (adjusted r x - r.oasThreshold) + (adjusted r y - adjusted r x) by omega))
    (rateOf_raise fifteen (adjusted r x - r.oasThreshold) (adjusted r y - adjusted r x))
  simp only [net, recovery]
  omega

theorem taxable_le (below : Below x y) : taxable r x ≤ taxable r y := by
  have := (net_le r below).1
  simp only [taxable, exempt, lossDeduction, below.socialSecurity, below.lossless.1, below.lossless.2, Nat.zero_min]
  omega

/-- A part credits no more on `y` than on `x`: every amount read of income only
shrinks as it rises, and the others are the same. -/
theorem applicable_same (below : Below x y) (amount : ℕ) : applicable y amount = applicable x amount := by
  simp only [applicable, below.departed]

theorem amounts_anti (p : Part) (below : Below x y) : amounts r y p ≤ amounts r x p := by
  have rises := (net_le r below).1
  have basic := applicable_mono x (p.basicAmount_anti rises)
  have age : applicable x (if y.aged then p.age.amountAt (net r y) else 0) ≤
      applicable x (if x.aged then p.age.amountAt (net r x) else 0) := by
    have := p.age.amountAt_anti rises
    refine applicable_mono x ?_
    rw [← below.aged]
    split <;> omega
  have pension : pensionIncome y = pensionIncome x := by
    unfold pensionIncome
    rw [← below.aged, ← below.pension]
    cases aged : x.aged
    · rfl
    · rw [below.rrifAged aged]
  simp only [amounts, pension, applicable_same below, ← below.employment, ← below.topUp]
  omega

/-- What a part credits never exceeds its amounts in full and the most the
contributions are credited. -/
theorem amounts_le (p : Part) :
    amounts r x p ≤ p.basic + p.age.amount + p.pension + p.employment +
      (r.payroll.baseCpp.tax (r.payroll.exemption + r.payroll.contributory) +
        r.payroll.premium.tax (0 + r.payroll.insurable)) := by
  have := r.payroll.credited_le x.income.employment x.income.topUp
  have := Nat.min_le_left p.pension (pensionIncome x)
  have := Nat.min_le_left p.employment x.income.employment
  have : p.basicAmount (net r x) ≤ p.basic := Nat.sub_le _ _
  have := applicable_le x (p.basicAmount (net r x))
  have : applicable x (if x.aged then p.age.amountAt (net r x) else 0) ≤ p.age.amount :=
    Nat.le_trans (applicable_le x _) (by have := p.age.amountAt_le (net r x); split <;> omega)
  simp only [amounts]
  omega

/-- **A part's tax never falls as income no credit reads rises**, with no
foreign tax. -/
theorem regular_mono (p : Part) (below : Below x y) :
    regular r x p 0 - reduction r x p ≤ regular r y p 0 - reduction r y p := by
  have owed : p.owed (taxable r x) ≤ p.owed (taxable r y) := Schedule.owed_mono _ _ (taxable_le r below)
  have credits := Nat.mul_le_mul_left p.lowest.millionths (amounts_anti r p below)
  have reduction : reduction r y p ≤ reduction r x p := by
    simp only [reduction, applicable_same below]
    exact applicable_mono x (p.reduction.amountAt_anti (net_le r below).1)
  have before : (p.owed (taxable r x) - p.lowest.millionths * amounts r x p -
        p.dividendCredit x.income.otherUp x.income.eligibleUp) / 1000000 ≤
      (p.owed (taxable r y) - p.lowest.millionths * amounts r y p -
        p.dividendCredit y.income.otherUp y.income.eligibleUp) / 1000000 := by
    simp only [Income.otherUp, Income.eligibleUp, below.other, below.eligible]
    exact Nat.div_le_div_right (by omega)
  simp only [regular, beforeForeign, foreignCredit, credit, Nat.zero_min, Nat.sub_zero,
    giftCredit_zero r x p below.giftless.1, giftCredit_zero r y p below.giftless.2]
  omega

set_option maxRecDepth 100000 in
/-- **More income never lowers the tax, for every kind of income no credit
reads**, where neither return pays foreign tax, the minimum tax binds on
neither, and neither carries minimum tax in. -/
theorem tax_mono (below : Below x y) (noTaxX : x.foreignTax = 0) (noTaxY : y.foreignTax = 0)
    (regularX : minimumTax r x ≤ federalRegular r x) (regularY : minimumTax r y ≤ federalRegular r y)
    (noneX : x.carried = 0) (noneY : y.carried = 0) :
    tax r x ≤ tax r y := by
  have federalPart := regular_mono r r.federal below
  have provincePart := regular_mono r r.province below
  have recovery := (net_le r below).2
  have minimumX : provincialMinimum r x = 0 := by simp [provincialMinimum, Nat.not_lt.2 regularX]
  have minimumY : provincialMinimum r y = 0 := by simp [provincialMinimum, Nat.not_lt.2 regularY]
  simp only [federalRegular, noTaxX, noTaxY] at regularX regularY
  simp only [tax, federal, provincial, minimumX, minimumY, provincialCarryover, carryover, federalRegular,
    federalCredit, foreignCredit, credit, noTaxX, noTaxY, noneX, noneY, Nat.zero_min, Nat.sub_zero,
    Nat.max_eq_left regularX, Nat.max_eq_left regularY, Nat.zero_mul, Nat.zero_div, Nat.add_zero] at *
  generalize regular r x r.federal 0 = a at *
  generalize regular r y r.federal 0 = b at *
  generalize regular r x r.province 0 = c at *
  generalize regular r y r.province 0 = d at *
  omega

end Return

/-! ## A dividend against the same interest -/

/-- The highest rate of a schedule, in millionths. -/
def topRate : List Band → Rate → ℕ
  | [], top => top.millionths
  | band :: above, top => max band.rate.millionths (topRate above top)

/-- **No cent of a raise is taxed above the schedule's highest rate.** -/
theorem owed_le_top : ∀ (bands : List Band) (top : Rate) (income raise : ℕ),
    Schedule.owed bands top (income + raise) ≤ Schedule.owed bands top income + topRate bands top * raise
  | [], top, income, raise => by simp [Schedule.owed, topRate, Nat.mul_add]
  | band :: above, top, income, raise => by
    obtain ⟨inside, here, rest⟩ : ∃ inside,
        min (income + raise) band.width = min income band.width + inside ∧
          income + raise - band.width = (income - band.width) + (raise - inside) ∧ inside ≤ raise :=
      ⟨min (income + raise) band.width - min income band.width, by omega, by omega, by omega⟩
    have := owed_le_top above top (income - band.width) (raise - inside)
    have := Nat.mul_le_mul_right inside (Nat.le_max_left band.rate.millionths (topRate above top))
    have := Nat.mul_le_mul_right (raise - inside) (Nat.le_max_right band.rate.millionths (topRate above top))
    have whole : max band.rate.millionths (topRate above top) * inside +
        max band.rate.millionths (topRate above top) * (raise - inside) =
          max band.rate.millionths (topRate above top) * raise := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' rest.2]
    simp only [Schedule.owed, topRate, here, rest.1, Nat.mul_add]
    omega

/-- **A dividend is taxed no more than the same interest, on a part whose every
rate is at most the credit's fraction.** On a taxable income that already
includes the cash, the gross-up `up` adds at most the highest rate of it,
which the credit, `f` of the gross-up, covers: so the schedule on the income
and the gross-up, less the credit, is at most the schedule on the income
alone, whatever the personal credits. -/
theorem dividend_le_interest (p : Part) (f : Fraction) (taxable credits up : ℕ)
    (covered : topRate p.schedule.bands p.schedule.top * f.den ≤ 1000000 * f.num) :
    p.owed (taxable + up) - credits - f.millionths up ≤ p.owed taxable - credits := by
  have := owed_le_top p.schedule.bands p.schedule.top taxable up
  have : topRate p.schedule.bands p.schedule.top * up ≤ f.millionths up := by
    unfold Fraction.millionths
    rw [Nat.le_div_iff_mul_le f.pos]
    calc topRate p.schedule.bands p.schedule.top * up * f.den
        = topRate p.schedule.bands p.schedule.top * f.den * up := Nat.mul_right_comm _ _ _
      _ ≤ 1000000 * f.num * up := Nat.mul_le_mul_right up covered
      _ = up * 1000000 * f.num := by rw [Nat.mul_comm (1000000 * f.num) up, Nat.mul_assoc]
  unfold Part.owed
  omega

end Merrillfront.Law.Canada

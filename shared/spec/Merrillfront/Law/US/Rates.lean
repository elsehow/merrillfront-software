module

public import Merrillfront.Law.Schedule
public import Merrillfront.Law.Treatment

/-!
# The US's rates for a tax year

IRC §1 as amended through Pub. L. 119-21 (2025), with the amounts Rev. Proc.
2025-32 sets for 2026 and Rev. Proc. 2026-35 for 2027. §1(j)(2)'s tables, 10% to 37%, apply "in lieu of" those
of §1(a) to (e) for every taxable year beginning after 2017: Pub. L. 119-21,
§70101, struck their end after 2025. §1(j)(3)(B) has the Secretary prescribe
each later year's tables, adjusted for inflation, and §1(j)(5) sets §1(h)'s
breakpoints the same way.

* `Filing`: how a return is filed, the household's election.
* `capitalGainRates`: the rates §1(h) puts on adjusted net capital gain.
* `Limits`: the year's limits on what a member saves for retirement before
  tax: deferrals (§402(g)(1), §457(e)(15)), their catch-ups (§414(v)), and
  IRA contributions (§219(b)(5)).
* `Rates`: §1's schedule for each filing, and §1(h)'s, with the year's
  standard deduction (§63), deduction for seniors (§151(d)(5)(C)), minimum tax
  amounts (§55) and limits. A year's rates are
  part of the US's treatment for that year (`TaxTreatment.rates`), which says
  whether they are enacted or assumed; an enactment can change them.
* `Rates.inForce`: what of a year's rates a later year keeps, each provision
  enacted for a span of years ending with it (`seniorThrough`), and
  `assume_ends`: an assumed year never applies a provision past its end.
* `rates2026`: 2026, from Rev. Proc. 2025-32, §§4.01, 4.03, 4.10 and 4.14,
  §55(d)(4) and §151(d)(5)(C) as amended, and Notice 2025-67, the rates of
  `US.y2026`.
* `rates2027`: 2027, from Rev. Proc. 2026-35, §§3.01, 3.03, 3.11 and 3.15,
  and Notice 2026-66, the rates of `US.y2027`.

§1's highest rate, which §904(b)(3)(E)(i)(I) divides a gain's rate by, is the
rate of each 2026 schedule's top band: 37%, as it was from 2018 to 2025. So
Pub. 514's factors 0.4054, 0.5405, 0.6757 and 0.7568 still hold for 2026
(`US/ForeignTaxCredit.lean`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- How a US return is filed: the household's election, given. -/
inductive Filing where
  /-- A joint return (§6013), or a surviving spouse (§2(a)): §1(j)(2)(A) and
  §1411(b)(1). -/
  | joint
  /-- A married individual filing a separate return: §1(j)(2)(D) and
  §1411(b)(2). -/
  | separate
  /-- An unmarried individual: §1(j)(2)(C) and §1411(b)(3). A head of
  household (§1(j)(2)(B)) is not a status the spec has. -/
  | other
deriving DecidableEq, Repr

/-- **The rates §1(h)(1)(B) to (D) put on adjusted net capital gain**, as a
schedule of the taxable income the gain is stacked on: 0% up to the maximum
zero rate amount `zeroTop`, 15% for the next `fifteenWidth`, up to the maximum
15-percent rate amount, and 20% above it. §1(j)(5) sets the two amounts, for
every year after 2017, adjusted for inflation. The rates on unrecaptured §1250
gain and 28-percent rate gain ((E), (F)) apply to property the household does
not hold. -/
def capitalGainRates (zeroTop fifteenWidth : ℕ) : Schedule :=
  ⟨[⟨zeroTop, ⟨0, by decide⟩⟩, ⟨fifteenWidth, ⟨150000, by decide⟩⟩], ⟨200000, by decide⟩⟩

/-- The rate, in millionths, on the cent above `income`. -/
def rateAt : List Band → Rate → ℕ → ℕ
  | [], top, _ => top.millionths
  | band :: above, top, income =>
    if income < band.width then band.rate.millionths else rateAt above top (income - band.width)

/-- A schedule whose rate never falls as income rises. -/
def Rising (s : Schedule) : Prop := ∀ income more, income ≤ more → rateAt s.bands s.top income ≤ rateAt s.bands s.top more

/-- §1(h)'s rates rise: 0, 15, then 20 percent. -/
theorem capitalGainRates_rising (zeroTop fifteenWidth : ℕ) : Rising (capitalGainRates zeroTop fifteenWidth) := by
  intro income more le
  simp only [capitalGainRates, rateAt]
  split_ifs <;> omega

/-- **§55(d)(1), (2) for one filing**: the exemption amount, and the
alternative minimum taxable income above which it phases out. -/
structure Exemption where
  amount : ℕ
  phaseOutFrom : ℕ
deriving DecidableEq, Repr

/-- **The year's limits on what a member saves for retirement before tax.**
`deferral`, the applicable dollar amount of both §402(g)(1)(B), on the
elective deferrals excluded from gross income, and §457(e)(15), on what a
§457(b) plan may defer (§457(b)(2)(A), (c)): each is $15,000 adjusted at the
same time and in the same manner as under §415(d), from the same base period,
rounded down to a multiple of $500 (§402(g)(4); §457(e)(15)(B)), so they are
one amount. `catchUp` and `catchUpAt60`, the applicable dollar catch-up
limits of §414(v)(2)(B)(i) and (E)(i) (§1.414(v)-1(c)(2)(i)(A), (B)), for one
whose 50th birthday falls before the year ends and for one who attains 60,
61, 62 or 63 in it (§1.414(v)-1(g)(3)). `rothCatchUp`, the Roth catch-up wage
threshold of §414(v)(7)(A), (E) (§1.414(v)-2(a)(2), (3)): $145,000 adjusted,
applied to the preceding calendar year's wages. `ira` and `iraCatchUp`, the
deductible amount of §219(b)(5)(A), and (B)'s increase for one who has
attained 50 before the close of the year. -/
structure Limits where
  deferral : ℕ
  catchUp : ℕ
  catchUpAt60 : ℕ
  rothCatchUp : ℕ
  ira : ℕ
  iraCatchUp : ℕ
deriving DecidableEq, Repr

namespace Limits

/-- **The catch-up** of a member of `age` at the close of the year: the larger
amount from 60 to 63, the other from 50 (§414(v)(2)(B)(i), (E)(i), (5)(A);
§1.414(v)-1(c)(2)(i)). -/
def catchUpAt (l : Limits) (age : ℕ) : ℕ :=
  if 60 ≤ age ∧ age ≤ 63 then l.catchUpAt60 else if 50 ≤ age then l.catchUp else 0

/-- **§219(b)(5): the deductible amount** of a member of `age` at the close of
the year. -/
def iraAt (l : Limits) (age : ℕ) : ℕ := l.ira + if 50 ≤ age then l.iraCatchUp else 0

end Limits

/-- **The US's figures for a tax year**: the schedule §1 taxes a return's
taxable income at, and the one §1(h) puts on its adjusted net capital gain,
for each filing; the basic standard deduction (§63(c)(2), (7)) and the
additional amount for each member aged 65 (§63(f)); the deduction for each
senior (§151(d)(5)(C)(i): $6,000 in a taxable year beginning before 2029, and
nil after); the minimum tax's exemption and where it phases out (§55(d)(1),
(2), (4)), the share of income it phases out by, and its rates (§55(b)(1)(A),
(C)); and the limits on saving for retirement. -/
structure Figures where
  ordinary : Filing → Schedule
  capitalGains : Filing → Schedule
  basicDeduction : Filing → ℕ
  agedDeduction : Filing → ℕ
  senior : ℕ
  exemption : Filing → Exemption
  phaseOut : Rate
  minimum : Filing → Schedule
  limits : Limits

/-- **The US's rates for a tax year**: its figures, with §1(h)'s schedules
rising by construction. -/
structure Rates extends Figures where
  rising : ∀ f, Rising (capitalGains f)

/-! ## 2026 -/

/-- A rate of `percent` percent. -/
def pct (percent : ℕ) (atMost : percent ≤ 100 := by decide) : Rate := ⟨percent * 10000, by omega⟩

/-- **§55(b)(1)(A)'s rates**: 26 percent of the taxable excess up to
`breakpoint`, and 28 percent above it. -/
def minimumRates (breakpoint : ℕ) : Schedule := ⟨[⟨breakpoint, pct 26⟩], pct 28⟩

/-! Rev. Proc. 2025-32 §4.01 Tables 1, 3 and 4 give the schedules for joint,
 unmarried and separate filers. The bands are differences between thresholds
 in cents. Section 4.03 gives the capital gain thresholds. Section 4.10 gives
 the minimum tax figures, and §4.14 gives the standard deductions. Notice
 2025-67 gives the retirement limits. IRC §151(d)(5)(C)(i) grants the senior
 deduction for tax years beginning before January 1, 2029. -/

-- Begin figures from data/tax/us/brackets*_2026.yaml
def joint2026 : Schedule :=
  ⟨[⟨2480000, pct 10⟩,
    ⟨10080000 - 2480000, pct 12⟩,
    ⟨21140000 - 10080000, pct 22⟩,
    ⟨40355000 - 21140000, pct 24⟩,
    ⟨51245000 - 40355000, pct 32⟩,
    ⟨76870000 - 51245000, pct 35⟩], pct 37⟩

def separate2026 : Schedule :=
  ⟨[⟨1240000, pct 10⟩,
    ⟨5040000 - 1240000, pct 12⟩,
    ⟨10570000 - 5040000, pct 22⟩,
    ⟨20177500 - 10570000, pct 24⟩,
    ⟨25622500 - 20177500, pct 32⟩,
    ⟨38435000 - 25622500, pct 35⟩], pct 37⟩

def single2026 : Schedule :=
  ⟨[⟨1240000, pct 10⟩,
    ⟨5040000 - 1240000, pct 12⟩,
    ⟨10570000 - 5040000, pct 22⟩,
    ⟨20177500 - 10570000, pct 24⟩,
    ⟨25622500 - 20177500, pct 32⟩,
    ⟨64060000 - 25622500, pct 35⟩], pct 37⟩

def lower2026 : List Band := single2026.bands.take 5

def rates2026 : Rates where
  ordinary | .joint => joint2026 | .separate => separate2026 | .other => single2026
  capitalGains
    | .joint => capitalGainRates 9890000 (61370000 - 9890000)
    | .separate => capitalGainRates 4945000 (30685000 - 4945000)
    | .other => capitalGainRates 4945000 (54550000 - 4945000)
  rising f := by cases f <;> exact capitalGainRates_rising _ _
  basicDeduction
    | .joint => 3220000
    | .separate => 1610000
    | .other => 1610000
  agedDeduction
    | .joint => 165000
    | .separate => 165000
    | .other => 205000
  senior := 600000
  exemption
    | .joint => ⟨14020000, 100000000⟩
    | .separate => ⟨7010000, 50000000⟩
    | .other => ⟨9010000, 50000000⟩
  phaseOut := pct 50
  minimum
    | .joint => minimumRates 24450000
    | .separate => minimumRates 12225000
    | .other => minimumRates 24450000
  limits := ⟨2450000, 800000, 1125000, 15000000, 750000, 110000⟩

def seniorThrough : ℕ := 2028
-- End US figures

/-! ## Provisions enacted for a span of years -/

/-- **What of a year's rates a later year keeps**, when its law is assumed from
that year's (`TaxTreatment.lapse`): a provision enacted only through a year
applies in none after it. Of the US's figures only the deduction for seniors
has an end of its own (`seniorThrough`). §1(j)'s tables apply to every
taxable year beginning after 2017, Pub. L. 119-21, §70101, having struck
their end after 2025; §63(c)(7)'s standard deduction ("In the case of a
taxable year beginning after December 31, 2017") and §55(d)(4)'s exemption
("In the case of any taxable year beginning after December 31, 2017") name
no end; §63(f), §55(b) and the limits are not temporary. Indexing a later
year's amounts for inflation is not a lapse: an assumed year keeps the
amounts it assumes. -/
def Rates.inForce (year : TaxYear) (r : Rates) : Rates :=
  if seniorThrough < year.year then { r with senior := 0 } else r

/-- **An assumed year never applies a provision past its enacted end**: law
assumed for a year after 2028 from any year's US treatment, whose rates lapse
as the US's do, has no deduction for seniors; and law assumed for a year up
to 2028 keeps every rate. -/
theorem assume_ends {year : TaxYear} {Person Wrapper Status : Type}
    (t : TaxTreatment year Person Wrapper Status Rates) (lapses : t.lapse = Rates.inForce)
    (later : TaxYear) (assumption : String) :
    (seniorThrough < later.year → (t.assume later assumption).rates.senior = 0) ∧
      (later.year ≤ seniorThrough → (t.assume later assumption).rates = t.rates) := by
  refine ⟨fun past => ?_, fun within => ?_⟩ <;>
    simp only [TaxTreatment.assume, lapses, Rates.inForce]
  · simp [past]
  · simp [Nat.not_lt.mpr within]

/-! ## Examples, from Rev. Proc. 2025-32 -/

/-- Table 1: at each threshold the tax is the table's: $2,480 at $24,800,
$11,600 at $100,800, $35,932 at $211,400, $82,048 at $403,550, $116,896 at
$512,450 and $206,583.50 at $768,700, "plus 37% of the excess". -/
example :
    let s := rates2026.ordinary .joint
    s.tax 2480000 = 248000 ∧ s.tax 10080000 = 1160000 ∧ s.tax 21140000 = 3593200 ∧
      s.tax 40355000 = 8204800 ∧ s.tax 51245000 = 11689600 ∧ s.tax 76870000 = 20658350 ∧
      s.tax 76970000 = 20658350 + 37000 := by
  decide

/-- Table 3: $1,240 at $12,400, $5,800 at $50,400, $17,966 at $105,700,
$41,024 at $201,775, $58,448 at $256,225 and $192,979.25 at $640,600. -/
example :
    let s := rates2026.ordinary .other
    s.tax 1240000 = 124000 ∧ s.tax 5040000 = 580000 ∧ s.tax 10570000 = 1796600 ∧
      s.tax 20177500 = 4102400 ∧ s.tax 25622500 = 5844800 ∧ s.tax 64060000 = 19297925 := by
  decide

/-- Table 4: the same up to $256,225, then $103,291.75 at $384,350, "plus 37%
of the excess". -/
example :
    let s := rates2026.ordinary .separate
    s.tax 25622500 = 5844800 ∧ s.tax 38435000 = 10329175 ∧ s.tax 38535000 = 10329175 + 37000 := by
  decide

/-- §1's highest rate in 2026 is 37% on every return, the rate Pub. 514's
four-place factors divide by. -/
example : ∀ f, (rates2026.ordinary f).top.millionths = 370000 := by
  intro f; cases f <;> decide

/-- §4.03, on invented figures: a joint return with $90,000 of other taxable
income and $20,000 of adjusted net capital gain is taxed at 0% on $8,900 of
the gain, up to the maximum zero rate amount of $98,900, and at 15% on the
other $11,100: $1,665. On a separate return the 0% band ends at $49,450, so
all of it is taxed at 15%: $3,000. -/
example :
    let joint := rates2026.capitalGains .joint
    let separate := rates2026.capitalGains .separate
    Schedule.owed joint.bands joint.top (9000000 + 2000000) - Schedule.owed joint.bands joint.top 9000000 =
        150000 * 1110000 ∧
      Schedule.owed separate.bands separate.top (9000000 + 2000000) -
        Schedule.owed separate.bands separate.top 9000000 = 150000 * 2000000 := by
  decide

/-! ## Examples, from Notice 2025-67 -/

/-- Notice 2025-67, for 2026: §402(g)(1) and §457(e)(15), $24,500; the
catch-up at 50, $8,000, and for those who attain 60, 61, 62 or 63, $11,250;
the Roth catch-up wage threshold for 2025's wages, $150,000; §219(b)(5)(A),
$7,500, and $1,100 more at 50. At 64 the catch-up is $8,000 again, and under
50 there is none. -/
example :
    let l := rates2026.limits
    l.deferral = 2450000 ∧ l.catchUpAt 49 = 0 ∧ l.catchUpAt 50 = 800000 ∧ l.catchUpAt 59 = 800000 ∧
      l.catchUpAt 60 = 1125000 ∧ l.catchUpAt 63 = 1125000 ∧ l.catchUpAt 64 = 800000 ∧
      l.rothCatchUp = 15000000 ∧ l.iraAt 49 = 750000 ∧ l.iraAt 50 = 750000 + 110000 := by
  decide

/-! ## 2027

The figures for 2027, enacted: Rev. Proc. 2026-35, 2026-48 I.R.B. 988,
§§3.01, 3.03, 3.11 and 3.15(1), (3), which sets them out "as in effect on
November 6, 2026"; §55(d)(4) and §151(d)(5)(C) as amended, as for 2026; and
Notice 2026-66, 2026-48 I.R.B. 984, for the retirement limits. The US's
treatment for 2027 carries them (`US.y2027`). -/

-- Begin figures from data/tax/us/brackets*_2027.yaml
def joint2027 : Schedule :=
  ⟨[⟨2560000, pct 10⟩,
    ⟨10405000 - 2560000, pct 12⟩,
    ⟨21825000 - 10405000, pct 22⟩,
    ⟨41665000 - 21825000, pct 24⟩,
    ⟨52910000 - 41665000, pct 32⟩,
    ⟨79365000 - 52910000, pct 35⟩], pct 37⟩

def separate2027 : Schedule :=
  ⟨[⟨1280000, pct 10⟩,
    ⟨5202500 - 1280000, pct 12⟩,
    ⟨10912500 - 5202500, pct 22⟩,
    ⟨20832500 - 10912500, pct 24⟩,
    ⟨26455000 - 20832500, pct 32⟩,
    ⟨39682500 - 26455000, pct 35⟩], pct 37⟩

def single2027 : Schedule :=
  ⟨[⟨1280000, pct 10⟩,
    ⟨5202500 - 1280000, pct 12⟩,
    ⟨10912500 - 5202500, pct 22⟩,
    ⟨20832500 - 10912500, pct 24⟩,
    ⟨26455000 - 20832500, pct 32⟩,
    ⟨66137500 - 26455000, pct 35⟩], pct 37⟩

def rates2027 : Rates where
  ordinary | .joint => joint2027 | .separate => separate2027 | .other => single2027
  capitalGains
    | .joint => capitalGainRates 10210000 (63360000 - 10210000)
    | .separate => capitalGainRates 5105000 (31680000 - 5105000)
    | .other => capitalGainRates 5105000 (56320000 - 5105000)
  rising f := by cases f <;> exact capitalGainRates_rising _ _
  basicDeduction
    | .joint => 3320000
    | .separate => 1660000
    | .other => 1660000
  agedDeduction
    | .joint => 170000
    | .separate => 170000
    | .other => 210000
  senior := 600000
  exemption
    | .joint => ⟨14470000, 103190000⟩
    | .separate => ⟨7235000, 51595000⟩
    | .other => ⟨9300000, 51595000⟩
  phaseOut := pct 50
  minimum
    | .joint => minimumRates 25250000
    | .separate => minimumRates 12625000
    | .other => minimumRates 25250000
  limits := ⟨2550000, 850000, 1175000, 15500000, 750000, 110000⟩
-- End US figures

/-- Rev. Proc. 2026-35, §3.01 Table 1: the joint tax is $2,560 at $25,600,
$11,974 at $104,050, $37,098 at $218,250, $84,714 at $416,650, $120,698 at
$529,100 and $213,290.50 at $793,650, "plus 37% of the excess". -/
example :
    let s := rates2027.ordinary .joint
    s.tax 2560000 = 256000 ∧ s.tax 10405000 = 1197400 ∧ s.tax 21825000 = 3709800 ∧
      s.tax 41665000 = 8471400 ∧ s.tax 52910000 = 12069800 ∧ s.tax 79365000 = 21329050 ∧
      s.tax 79465000 = 21329050 + 37000 := by
  decide

/-- Table 3: $1,280 at $12,800, $5,987 at $52,025, $18,549 at $109,125,
$42,357 at $208,325, $60,349 at $264,550 and $199,237.75 at $661,375. -/
example :
    let s := rates2027.ordinary .other
    s.tax 1280000 = 128000 ∧ s.tax 5202500 = 598700 ∧ s.tax 10912500 = 1854900 ∧
      s.tax 20832500 = 4235700 ∧ s.tax 26455000 = 6034900 ∧ s.tax 66137500 = 19923775 := by
  decide

/-- Table 4: the same up to $264,550, then $106,645.25 at $396,825, "plus 37%
of the excess". -/
example :
    let s := rates2027.ordinary .separate
    s.tax 26455000 = 6034900 ∧ s.tax 39682500 = 10664525 ∧ s.tax 39782500 = 10664525 + 37000 := by
  decide

/-- §3.03, on invented figures: a joint return with $90,000 of other taxable
income and $20,000 of adjusted net capital gain is taxed at 0% on $12,100 of
the gain, up to the maximum zero rate amount of $102,100, and at 15% on the
other $7,900: $1,185. On a separate return the 0% band ends at $51,050, so
all of it is taxed at 15%: $3,000. -/
example :
    let joint := rates2027.capitalGains .joint
    let separate := rates2027.capitalGains .separate
    Schedule.owed joint.bands joint.top (9000000 + 2000000) - Schedule.owed joint.bands joint.top 9000000 =
        150000 * 790000 ∧
      Schedule.owed separate.bands separate.top (9000000 + 2000000) -
        Schedule.owed separate.bands separate.top 9000000 = 150000 * 2000000 := by
  decide

/-- Notice 2026-66, for 2027: §402(g)(1) and §457(e)(15), $25,500; the
catch-up at 50, $8,500, and for those who attain 60, 61, 62 or 63, $11,750;
the Roth catch-up wage threshold for 2026's wages, $155,000; §219(b)(5)(A),
$7,500, and $1,100 more at 50, both "remains". -/
example :
    let l := rates2027.limits
    l.deferral = 2550000 ∧ l.catchUpAt 49 = 0 ∧ l.catchUpAt 50 = 850000 ∧ l.catchUpAt 60 = 1175000 ∧
      l.catchUpAt 63 = 1175000 ∧ l.catchUpAt 64 = 850000 ∧ l.rothCatchUp = 15500000 ∧
      l.iraAt 49 = 750000 ∧ l.iraAt 50 = 750000 + 110000 := by
  decide

/-! ## 2025

The figures for 2025: Rev. Proc. 2024-40, §§2.01, 2.03, 2.11 and 2.15(3),
except the standard deduction, which the 2025 Form 1040 instructions give as
amended by Pub. L. 119-21, $31,500 jointly and $15,750 otherwise, for the Rev.
Proc.'s $30,000 and $15,000; the deduction for seniors, $6,000, from the same
instructions; and the minimum tax's phase-out rate, 25%, from the 2025 Form
6251 instructions. None of the supplied documents states all of 2025's
retirement limits, so they are the parameter of `rates2025`; nor do they say
when the deduction for seniors ends, which only `rates2026`'s `seniorThrough`
does. -/

-- Begin figures from data/tax/us/brackets*_2025.yaml
def joint2025 : Schedule :=
  ⟨[⟨2385000, pct 10⟩,
    ⟨9695000 - 2385000, pct 12⟩,
    ⟨20670000 - 9695000, pct 22⟩,
    ⟨39460000 - 20670000, pct 24⟩,
    ⟨50105000 - 39460000, pct 32⟩,
    ⟨75160000 - 50105000, pct 35⟩], pct 37⟩

def separate2025 : Schedule :=
  ⟨[⟨1192500, pct 10⟩,
    ⟨4847500 - 1192500, pct 12⟩,
    ⟨10335000 - 4847500, pct 22⟩,
    ⟨19730000 - 10335000, pct 24⟩,
    ⟨25052500 - 19730000, pct 32⟩,
    ⟨37580000 - 25052500, pct 35⟩], pct 37⟩

def single2025 : Schedule :=
  ⟨[⟨1192500, pct 10⟩,
    ⟨4847500 - 1192500, pct 12⟩,
    ⟨10335000 - 4847500, pct 22⟩,
    ⟨19730000 - 10335000, pct 24⟩,
    ⟨25052500 - 19730000, pct 32⟩,
    ⟨62635000 - 25052500, pct 35⟩], pct 37⟩

def rates2025 (limits : Limits) : Rates where
  ordinary | .joint => joint2025 | .separate => separate2025 | .other => single2025
  capitalGains
    | .joint => capitalGainRates 9670000 (60005000 - 9670000)
    | .separate => capitalGainRates 4835000 (30000000 - 4835000)
    | .other => capitalGainRates 4835000 (53340000 - 4835000)
  rising f := by cases f <;> exact capitalGainRates_rising _ _
  basicDeduction
    | .joint => 3150000
    | .separate => 1575000
    | .other => 1575000
  agedDeduction
    | .joint => 160000
    | .separate => 160000
    | .other => 200000
  senior := 600000
  exemption
    | .joint => ⟨13700000, 125270000⟩
    | .separate => ⟨6850000, 62635000⟩
    | .other => ⟨8810000, 62635000⟩
  phaseOut := pct 25
  minimum
    | .joint => minimumRates 23910000
    | .separate => minimumRates 11955000
    | .other => minimumRates 23910000
  limits := limits
-- End US figures

/-- Rev. Proc. 2024-40, Table 1: the joint tax is $2,385 at $23,850, $11,157
at $96,950, $35,302 at $206,700, $80,398 at $394,600, $114,462 at $501,050
and $202,154.50 at $751,600, "plus 37% of the excess". Table 3: $40,199 at
$197,300, $57,231 at $250,525 and $188,769.75 at $626,350. Table 4: $101,077.25
at $375,800. -/
example :
    let r := rates2025 ⟨0, 0, 0, 0, 0, 0⟩
    (r.ordinary .joint).tax 2385000 = 238500 ∧ (r.ordinary .joint).tax 9695000 = 1115700 ∧
      (r.ordinary .joint).tax 20670000 = 3530200 ∧ (r.ordinary .joint).tax 39460000 = 8039800 ∧
      (r.ordinary .joint).tax 50105000 = 11446200 ∧ (r.ordinary .joint).tax 75160000 = 20215450 ∧
      (r.ordinary .joint).tax 75260000 = 20215450 + 37000 ∧
      (r.ordinary .other).tax 19730000 = 4019900 ∧ (r.ordinary .other).tax 25052500 = 5723100 ∧
      (r.ordinary .other).tax 62635000 = 18876975 ∧ (r.ordinary .separate).tax 37580000 = 10107725 := by
  decide

end Merrillfront.Law.US

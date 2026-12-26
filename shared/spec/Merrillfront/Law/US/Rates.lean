module

public import Merrillfront.Law.Schedule
public import Merrillfront.Law.Treatment

/-!
# The US's rates for a tax year

IRC §1 as amended through Pub. L. 119-21 (2025), with the amounts each year's
Rev. Proc. sets. §1(j)(2)'s tables, 10% to 37%, apply "in lieu of" those of
§1(a) to (e) for every taxable year beginning after 2017: Pub. L. 119-21,
§70101, struck their end after 2025. §1(j)(3)(B) has the Secretary prescribe
each later year's tables, adjusted for inflation, and §1(j)(5) sets §1(h)'s
breakpoints the same way.

* `Filing`: how a return is filed, the household's election.
* `capitalGainRates`: the rates §1(h) puts on adjusted net capital gain.
* `Rates`: §1's schedule for each filing, and §1(h)'s, with the year's
  standard deduction (§63), deduction for seniors (§151(d)(5)(C)), minimum tax
  amounts (§55): the rates of the US's law for that year
  (`TaxTreatment.rates`).
* `rates2025`, `rates2026`, `rates2027`: what is enacted (`enacted`).
* `Rates.inForce`: what of a year's rates a later year keeps, each provision
  enacted for a span of years ending with it (`seniorThrough`).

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
  ⟨[⟨zeroTop, pct 0⟩, ⟨fifteenWidth, pct 15⟩], pct 20⟩

/-- The rate, in millionths, on the cent above `income`. -/
def rateAt : List Band → Rate → ℕ → ℕ
  | [], top, _ => top.millionths
  | band :: above, top, income =>
    if income < band.width then band.rate.millionths else rateAt above top (income - band.width)

/-- **§55(d)(1), (2) for one filing**: the exemption amount, and the
alternative minimum taxable income above which it phases out. -/
structure Exemption where
  amount : ℕ
  phaseOutFrom : ℕ
deriving DecidableEq, Repr

/-- **The US's rates for a tax year**: the schedule §1 taxes a return's
taxable income at, and the one §1(h) puts on its adjusted net capital gain,
for each filing; the basic standard deduction (§63(c)(2), (7)) and the
additional amount for each member aged 65 (§63(f)); the deduction for each
senior (§151(d)(5)(C)(i): $6,000 in a taxable year beginning before 2029, and
nil after); the minimum tax's exemption and where it phases out (§55(d)(1),
(2), (4)), the share of income it phases out by, and its rates (§55(b)(1)(A),
(C)). -/
structure Rates where
  ordinary : Filing → Schedule
  capitalGains : Filing → Schedule
  basicDeduction : Filing → ℕ
  agedDeduction : Filing → ℕ
  senior : ℕ
  exemption : Filing → Exemption
  phaseOut : Rate
  minimum : Filing → Schedule

/-- **§55(b)(1)(A)'s rates**: 26 percent of the taxable excess up to
`breakpoint`, and 28 percent above it. -/
def minimumRates (breakpoint : ℕ) : Schedule := ⟨[⟨breakpoint, pct 26⟩], pct 28⟩

/-- **§1(j)(2)'s rates**, by where the band of each of the first six ends, as
the year's tables print them. -/
def ordinaryRates (a b c d e f : ℕ) : Schedule :=
  ⟨[⟨a, pct 10⟩, ⟨b - a, pct 12⟩, ⟨c - b, pct 22⟩, ⟨d - c, pct 24⟩, ⟨e - d, pct 32⟩, ⟨f - e, pct 35⟩], pct 37⟩

/-! ## Each year's figures

The senior's $6,000 is §151(d)(5)(C)(i)'s in each. For another year, state it
here and in `enacted.rs`: `Engine/Returned/Enacted.lean` fails if they differ. -/

/-- **2025**: Rev. Proc. 2024-40, §§2.01 (Tables 1, 3 and 4), 2.03, 2.11 and
2.15(3). The standard deduction is not its §2.15(1)'s but the one Pub. L.
119-21 put in its place, as the 2025 instructions for Form 1040 give it; the
$6,000 for seniors is from Schedule 1-A there, and the minimum tax's 25% from
the 2025 instructions for Form 6251 (Exemption Worksheet, line 5). -/
def rates2025 : Rates where
  ordinary
    | .joint => ordinaryRates 2385000 9695000 20670000 39460000 50105000 75160000
    | .separate => ordinaryRates 1192500 4847500 10335000 19730000 25052500 37580000
    | .other => ordinaryRates 1192500 4847500 10335000 19730000 25052500 62635000
  capitalGains
    | .joint => capitalGainRates 9670000 (60005000 - 9670000)
    | .separate => capitalGainRates 4835000 (30000000 - 4835000)
    | .other => capitalGainRates 4835000 (53340000 - 4835000)
  basicDeduction | .joint => 3150000 | .separate => 1575000 | .other => 1575000
  agedDeduction | .joint => 160000 | .separate => 160000 | .other => 200000
  senior := 600000
  exemption | .joint => ⟨13700000, 125270000⟩ | .separate => ⟨6850000, 62635000⟩ | .other => ⟨8810000, 62635000⟩
  phaseOut := pct 25
  minimum | .joint => minimumRates 23910000 | .separate => minimumRates 11955000 | .other => minimumRates 23910000

/-- **2026**: Rev. Proc. 2025-32 (https://www.irs.gov/pub/irs-drop/rp-25-32.pdf),
§§4.01 (Tables 1, 3 and 4), 4.03, 4.10 and 4.14; the minimum tax's 50% is
§55(d)(4)'s, as Pub. L. 119-21 amended it. -/
def rates2026 : Rates where
  ordinary
    | .joint => ordinaryRates 2480000 10080000 21140000 40355000 51245000 76870000
    | .separate => ordinaryRates 1240000 5040000 10570000 20177500 25622500 38435000
    | .other => ordinaryRates 1240000 5040000 10570000 20177500 25622500 64060000
  capitalGains
    | .joint => capitalGainRates 9890000 (61370000 - 9890000)
    | .separate => capitalGainRates 4945000 (30685000 - 4945000)
    | .other => capitalGainRates 4945000 (54550000 - 4945000)
  basicDeduction | .joint => 3220000 | .separate => 1610000 | .other => 1610000
  agedDeduction | .joint => 165000 | .separate => 165000 | .other => 205000
  senior := 600000
  exemption | .joint => ⟨14020000, 100000000⟩ | .separate => ⟨7010000, 50000000⟩ | .other => ⟨9010000, 50000000⟩
  phaseOut := pct 50
  minimum | .joint => minimumRates 24450000 | .separate => minimumRates 12225000 | .other => minimumRates 24450000

/-- **2027**: Rev. Proc. 2026-35, 2026-48 I.R.B. 988, §§3.01 (Tables 1, 3 and
4), 3.03, 3.11 and 3.15(1) and (3), which sets them out "as in effect on
November 6, 2026"; the 50% as for 2026, which §3.11's complete phase-out
amounts confirm. -/
def rates2027 : Rates where
  ordinary
    | .joint => ordinaryRates 2560000 10405000 21825000 41665000 52910000 79365000
    | .separate => ordinaryRates 1280000 5202500 10912500 20832500 26455000 39682500
    | .other => ordinaryRates 1280000 5202500 10912500 20832500 26455000 66137500
  capitalGains
    | .joint => capitalGainRates 10210000 (63360000 - 10210000)
    | .separate => capitalGainRates 5105000 (31680000 - 5105000)
    | .other => capitalGainRates 5105000 (56320000 - 5105000)
  basicDeduction | .joint => 3320000 | .separate => 1660000 | .other => 1660000
  agedDeduction | .joint => 170000 | .separate => 170000 | .other => 210000
  senior := 600000
  exemption | .joint => ⟨14470000, 103190000⟩ | .separate => ⟨7235000, 51595000⟩ | .other => ⟨9300000, 51595000⟩
  phaseOut := pct 50
  minimum | .joint => minimumRates 25250000 | .separate => minimumRates 12625000 | .other => minimumRates 25250000

/-- **What is enacted for a year.** After the last, the last. -/
def enacted (year : ℕ) : Rates :=
  if year ≤ 2025 then rates2025 else if year ≤ 2026 then rates2026 else rates2027

/-! ## Provisions enacted for a span of years -/

def seniorThrough : ℕ := 2028

/-- **What of a year's rates a later year keeps**, when its law is assumed from
that year's: a provision enacted only through a year
applies in none after it. Of the US's figures only the deduction for seniors
has an end of its own (`seniorThrough`). §1(j)'s tables apply to every
taxable year beginning after 2017, Pub. L. 119-21, §70101, having struck
their end after 2025; §63(c)(7)'s standard deduction ("In the case of a
taxable year beginning after December 31, 2017") and §55(d)(4)'s exemption
("In the case of any taxable year beginning after December 31, 2017") name
no end; §63(f) and §55(b) are not temporary. Indexing a later
year's amounts for inflation is not a lapse: an assumed year keeps the
amounts it assumes. -/
def Rates.inForce (year : TaxYear) (r : Rates) : Rates :=
  if seniorThrough < year.year then { r with senior := 0 } else r

/-- 2026's rules assumed for 2028 keep §151(d)(5)(C)'s $6,000; assumed for
2029 they do not, the deduction having ended with 2028. -/
example : (Rates.inForce 2028 rates2026).senior = 600000 ∧ (Rates.inForce 2029 rates2026).senior = 0 := by decide

/-! ## Examples, from the tables -/

/-- Rev. Proc. 2024-40, Table 1: the joint tax is $2,385 at $23,850, $11,157
at $96,950, $35,302 at $206,700, $80,398 at $394,600, $114,462 at $501,050
and $202,154.50 at $751,600, "plus 37% of the excess". Table 3: $40,199 at
$197,300, $57,231 at $250,525 and $188,769.75 at $626,350. Table 4: $101,077.25
at $375,800. -/
example :
    let r := rates2025
    (r.ordinary .joint).tax 2385000 = 238500 ∧ (r.ordinary .joint).tax 9695000 = 1115700 ∧
      (r.ordinary .joint).tax 20670000 = 3530200 ∧ (r.ordinary .joint).tax 39460000 = 8039800 ∧
      (r.ordinary .joint).tax 50105000 = 11446200 ∧ (r.ordinary .joint).tax 75160000 = 20215450 ∧
      (r.ordinary .joint).tax 75260000 = 20215450 + 37000 ∧
      (r.ordinary .other).tax 19730000 = 4019900 ∧ (r.ordinary .other).tax 25052500 = 5723100 ∧
      (r.ordinary .other).tax 62635000 = 18876975 ∧ (r.ordinary .separate).tax 37580000 = 10107725 := by
  decide

/-- Rev. Proc. 2025-32, Table 1: at each threshold the tax is the table's: $2,480 at $24,800,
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

end Merrillfront.Law.US

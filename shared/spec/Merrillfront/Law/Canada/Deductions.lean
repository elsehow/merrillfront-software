module

public import Merrillfront.Law.Canada.Payroll

/-!
# What an employer deducts from each payment, and the weekly EI benefit

`Payroll.lean` states what a year's wages owe. This file states what the
employer deducts from each payment of ordinary pay, so that a pay calculator
needs no formulas of its own.

**CPP, base and first additional** (CPP Regulations, C.R.C., c. 385, s. 5).
Subsection (2): the amount to be deducted from a qualifying payment of
remuneration in a pay period is "(A − B) × (C + D)", A the payment, B "the
employee's basic exemption in respect of the pay period", C and D the
contribution rate and "the first additional contribution rate for employees
for the year", "rounding the result to the nearest multiple of $0.01 or, if
that result is equidistant from two such multiples, to the higher of them"
(`nearest`). Subsection (5)(a) fixes the exemption of each pay period: $67.30
weekly, $134.61 bi-weekly, $145.83 semi-monthly, $291.66 monthly, $3,500
annually, and so on, which is the year's $3,500 divided by the number of
periods and cut to a cent (`periodExemption`); (5)(b) gives 22 payments
$159.09. Subsection (7): when a payment exceeds the exemption, the
contributions are "at least $0.01". Subsection (8): the year's total "shall not
exceed the sum of the year's maximum base contribution and the year's maximum
first additional contribution" (`maxCpp`).

**CPP2** (s. 5.1). The second additional contribution is deducted from a
payment when "(A + B) − C" exceeds zero, A the payment, B "the total
remuneration paid by the employer to that employee for the year up to the date
of the payment", C "the greater of" that total and "the amount of the
employee's maximum pensionable earnings for the year"; it is E × F, E that
result and F "the second additional contribution rate", rounded as in s. 5(2)
(`chequeCpp2`). Subsection (3): the year's total "shall not exceed the year's
maximum second additional contribution" (`maxCpp2`).

**EI** (Insurable Earnings and Collection of Premiums Regulations, SOR/97-33,
s. 3). Subsection (3): the premium to be deducted from insurable earnings is
"the greater of (a) $0.01; and (b) the product obtained when the insurable
earnings are multiplied by the premium rate for the year"; (4): a fraction of
a cent is "rounded to the nearest whole cent or, if that product is equidistant
from two whole cents, to the higher of the two"; (5): the premium "shall not
exceed the premium payable on maximum insurable earnings" (`maxEi`).

**The weekly benefit** (Employment Insurance Act, S.C. 1996, c. 23). Section
14(1): "55% of their weekly insurable earnings"; (1.1)(b): the maximum weekly
insurable earnings is "the maximum yearly insurable earnings divided by 52";
s. 17: "The maximum rate of weekly benefits is 55 %" of it (`weeklyBenefit`).

The CRA's T4127, 124th Edition, effective January 1, 2027, states the same
formulas (chapters 6 and 7, Table 6.1), with 2027 maxima of $4,209.00 (CPP),
$428.00 (CPP2) and $1,161.12 (EI); the examples below use its figures.

What is proved, for every year's figures:

1. **No year's deductions exceed the year's maximum** (`year_le`): whatever the
   payments, what the employer has deducted of each kind is at most `maxCpp`,
   `maxCpp2` and `maxEi`.
2. **No CPP2 until the year's pay passes the ceiling** (`chequeCpp2_eq_zero`).
3. **No CPP on a payment within the period's exemption** (`chequeCpp_eq_zero`).
4. **The benefit never exceeds s. 17's maximum** (`weeklyBenefit_le`).

Not stated: payments that are not ordinary remuneration (s. 5(3)); pay periods
outside the table (s. 5(5)(c)), and the extra period of s. 5(6) (a year of 27
bi-weekly or 53 weekly periods takes the year's exemption divided by the
number of periods, which `periodExemption` does without the adjustment of
(6)); a part year or an election to stop contributing (T4127's `PM`); Quebec;
and a second employer: each deducts on its own, and the return settles the
excess. The whole-dollar rounding of the weekly benefit is the published
practice (the 2026 maximum is published as $729, where 55% of $68,900 / 52 is
$728.75), not a provision of the Act. The weekly benefit assumes level pay, so
the weekly insurable earnings are a 52nd of the year's (the Act's s. 14(2)
uses the best weeks).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

namespace Payroll

/-- To the nearest cent, a half cent to the higher (CPP Regulations s. 5(2); IECPR s. 3(4)). In: millionths of a cent. -/
def nearest (millionths : ℕ) : ℕ := (millionths + 500000) / 1000000

/-- s. 5(5), (6): the basic exemption of one of `periods` equal pay periods in the year. -/
def periodExemption (p : Payroll) (periods : ℕ) : ℕ := p.exemption / periods

/-- The year's pensionable ceiling (YMPE). -/
def ceiling (p : Payroll) : ℕ := p.exemption + p.contributory

/-- s. 5(8): the year's maximum base and first additional contributions. -/
def maxCpp (p : Payroll) : ℕ := p.baseCpp.tax p.ceiling + p.enhanced.tax p.ceiling
/-- s. 5.1(3): the year's maximum second additional contribution. -/
def maxCpp2 (p : Payroll) : ℕ := p.enhanced.tax (p.ceiling + p.additional) - p.enhanced.tax p.ceiling
/-- IECPR s. 3(5): the premium payable on maximum insurable earnings. -/
def maxEi (p : Payroll) : ℕ := p.premium.tax p.insurable

/-- s. 5(2), (7), (8): the base and first additional contributions deducted from a pay period's ordinary pay,
given what the employer has deducted so far in the year. -/
def chequeCpp (p : Payroll) (periods pay deducted : ℕ) : ℕ :=
  let over := pay - p.periodExemption periods
  let due := if over = 0 then 0 else max 1 (nearest ((p.base.millionths + p.first.millionths) * over))
  min due (p.maxCpp - deducted)

/-- s. 5.1: the second additional contribution, on the part of a payment that takes what the employer has paid
in the year (`paid`, before this payment) above the year's maximum pensionable earnings. -/
def chequeCpp2 (p : Payroll) (pay paid deducted : ℕ) : ℕ :=
  min (nearest (p.second.millionths * ((paid + pay) - max paid p.ceiling))) (p.maxCpp2 - deducted)

/-- IECPR s. 3(3) to (5): the premium deducted from insurable earnings. -/
def chequeEi (p : Payroll) (insurable deducted : ℕ) : ℕ :=
  let due := if insurable = 0 then 0 else max 1 (nearest (p.ei.millionths * insurable))
  min due (p.maxEi - deducted)

/-- What one employer has paid and deducted so far in a year. -/
structure Sofar where
  paid : ℕ
  cpp : ℕ
  cpp2 : ℕ
  ei : ℕ
  deriving DecidableEq

/-- One payment of ordinary pay, all of it pensionable and insurable. -/
def pay (p : Payroll) (periods : ℕ) (s : Sofar) (amount : ℕ) : Sofar where
  paid := s.paid + amount
  cpp := s.cpp + p.chequeCpp periods amount s.cpp
  cpp2 := s.cpp2 + p.chequeCpp2 amount s.paid s.cpp2
  ei := s.ei + p.chequeEi amount s.ei

/-- EI Act ss. 14(1), (1.1), 17: the weekly benefit on level pay of `annual` cents a year, in whole dollars, a
half dollar to the higher: `replacement` (55%) of the weekly insurable earnings, which are at most the maximum
yearly insurable earnings divided by 52. -/
def weeklyBenefit (p : Payroll) (replacement : Rate) (annual : ℕ) : ℕ :=
  (replacement.millionths * min annual p.insurable + 2600000000) / 5200000000

/-- One payment keeps every deduction within the year's maximum. -/
theorem pay_le (p : Payroll) (periods : ℕ) (s : Sofar) (amount : ℕ)
    (h : s.cpp ≤ p.maxCpp ∧ s.cpp2 ≤ p.maxCpp2 ∧ s.ei ≤ p.maxEi) :
    (p.pay periods s amount).cpp ≤ p.maxCpp ∧ (p.pay periods s amount).cpp2 ≤ p.maxCpp2 ∧
      (p.pay periods s amount).ei ≤ p.maxEi := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [pay, chequeCpp, chequeCpp2, chequeEi]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **No year's deductions exceed the year's maximum**: folding the payments of a year, the employer has
deducted at most `maxCpp`, `maxCpp2` and `maxEi`. -/
theorem year_le (p : Payroll) (periods : ℕ) (amounts : List ℕ) :
    (amounts.foldl (p.pay periods) ⟨0, 0, 0, 0⟩).cpp ≤ p.maxCpp ∧
    (amounts.foldl (p.pay periods) ⟨0, 0, 0, 0⟩).cpp2 ≤ p.maxCpp2 ∧
    (amounts.foldl (p.pay periods) ⟨0, 0, 0, 0⟩).ei ≤ p.maxEi := by
  have : ∀ (amounts : List ℕ) (s : Sofar), (s.cpp ≤ p.maxCpp ∧ s.cpp2 ≤ p.maxCpp2 ∧ s.ei ≤ p.maxEi) →
      ((amounts.foldl (p.pay periods) s).cpp ≤ p.maxCpp ∧ (amounts.foldl (p.pay periods) s).cpp2 ≤ p.maxCpp2 ∧
        (amounts.foldl (p.pay periods) s).ei ≤ p.maxEi) := by
    intro amounts
    induction amounts with
    | nil => intro s h; exact h
    | cons a rest ih => intro s h; exact ih _ (pay_le p periods s a h)
  exact this amounts _ (by simp)

/-- **No second additional contribution until the year's pay passes the ceiling.** -/
theorem chequeCpp2_eq_zero (p : Payroll) (pay paid deducted : ℕ) (h : paid + pay ≤ p.ceiling) :
    p.chequeCpp2 pay paid deducted = 0 := by
  have : (paid + pay) - max paid p.ceiling = 0 := by omega
  simp [chequeCpp2, this, nearest]

/-- **No base or first additional contribution on a payment within the period's exemption.** -/
theorem chequeCpp_eq_zero (p : Payroll) (periods pay deducted : ℕ) (h : pay ≤ p.periodExemption periods) :
    p.chequeCpp periods pay deducted = 0 := by
  have : pay - p.periodExemption periods = 0 := by omega
  simp [chequeCpp, this]

/-- **The benefit on any pay is at most the maximum benefit of s. 17.** -/
theorem weeklyBenefit_le (p : Payroll) (r : Rate) (annual : ℕ) :
    p.weeklyBenefit r annual ≤ p.weeklyBenefit r p.insurable := by
  unfold weeklyBenefit
  apply Nat.div_le_div_right
  have : min annual p.insurable ≤ min p.insurable p.insurable := by omega
  have := Nat.mul_le_mul_left r.millionths this
  omega

end Payroll

/-! ## Examples

The exemption of s. 5(5) and T4127 Table 6.1, on $3,500. -/

/-- Table 6.1: weekly $67.30, bi-weekly $134.61, 13 periods $269.23, semi-monthly $145.83, monthly $291.66,
quarterly $875, semi-annual $1,750, annual $3,500; 27 bi-weekly $129.62 and 53 weekly $66.03 (the year's
exemption divided by 27 or 53, cut to a cent, s. 5(6)(a)); 22 payments $159.09. -/
example :
    payroll2026.periodExemption 52 = 6730 ∧ payroll2026.periodExemption 26 = 13461 ∧
    payroll2026.periodExemption 13 = 26923 ∧ payroll2026.periodExemption 24 = 14583 ∧
    payroll2026.periodExemption 12 = 29166 ∧ payroll2026.periodExemption 4 = 87500 ∧
    payroll2026.periodExemption 2 = 175000 ∧ payroll2026.periodExemption 1 = 350000 ∧
    payroll2026.periodExemption 27 = 12962 ∧ payroll2026.periodExemption 53 = 6603 ∧
    payroll2026.periodExemption 22 = 15909 := by
  decide

/-- The maxima: 2027 $4,209.00 (= 3,477.00 + 732.00), $428.00 and $1,161.12 (T4127); 2026 $4,230.45,
$416.00 and $1,123.07. -/
example :
    (Payroll.inForce 2027 payroll2026).maxCpp = 420900 ∧ (Payroll.inForce 2027 payroll2026).maxCpp2 = 42800 ∧
    (Payroll.inForce 2027 payroll2026).maxEi = 116112 ∧
    payroll2026.maxCpp = 423045 ∧ payroll2026.maxCpp2 = 41600 ∧ payroll2026.maxEi = 112307 := by
  decide

/-- An invented 2027 semi-monthly payment of $4,000.00, nothing yet deducted or paid. CPP:
0.0575 × (4,000.00 − 145.83) = 0.0575 × 3,854.17 = 221.614775, to 221.61; EI: 0.0164 × 4,000.00 = 65.60;
no CPP2, the year's pay is far below the ceiling of $76,700. -/
example :
    let p := Payroll.inForce 2027 payroll2026
    p.chequeCpp 24 400000 0 = 22161 ∧ p.chequeEi 400000 0 = 6560 ∧ p.chequeCpp2 400000 0 0 = 0 := by
  decide

/-- A payment that reaches a maximum: with $4,200.00 of CPP and $1,150.00 of EI deducted in 2027, the same
payment would owe $221.61 and $65.60, but only the $9.00 and the $11.12 that remain to the maxima of
$4,209.00 and $1,161.12 are deducted. -/
example :
    let p := Payroll.inForce 2027 payroll2026
    p.chequeCpp 24 400000 420000 = 900 ∧ p.chequeEi 400000 115000 = 1112 := by
  decide

/-- A payment that crosses the ceiling: in 2027 with $75,000.00 paid in the year before it, a payment of
$4,000.00 takes the year's pay to $79,000.00, $2,300.00 above the ceiling of $76,700.00, and
0.04 × 2,300.00 = 92.00 is the second additional contribution. -/
example :
    let p := Payroll.inForce 2027 payroll2026
    p.chequeCpp2 400000 7500000 0 = 9200 := by
  decide

/-- The payments of a full year in `pay` agree with the single payment above: from nothing, the year's
first semi-monthly payment of $4,000.00 leaves $4,000.00 paid, $221.61 of CPP and $65.60 of EI. -/
example :
    let p := Payroll.inForce 2027 payroll2026
    p.pay 24 ⟨0, 0, 0, 0⟩ 400000 = ⟨400000, 22161, 0, 6560⟩ := by
  decide

/-- The weekly benefit at 55%: the maximum is $729 in 2026 (55% of $68,900 / 52 is $728.75, published as
$729) and $749 in 2027 (55% of $70,800 / 52 is $748.85, published as $749 and not $748); $520.00 a year is
$10.00 a week, 55% of which is $5.50, to the higher dollar, $6; $519.99 a year is $5. -/
example :
    payroll2026.weeklyBenefit ⟨550000, by decide⟩ payroll2026.insurable = 729 ∧
    (Payroll.inForce 2027 payroll2026).weeklyBenefit ⟨550000, by decide⟩ 7080000 = 749 ∧
    payroll2026.weeklyBenefit ⟨550000, by decide⟩ 52000 = 6 ∧
    payroll2026.weeklyBenefit ⟨550000, by decide⟩ 51999 = 5 := by
  decide

end Merrillfront.Law.Canada

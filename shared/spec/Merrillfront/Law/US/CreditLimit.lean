module

public import Merrillfront.Law.US.Return

/-!
# The regular foreign tax credit on a classified return

IRC §904(a), (b)(2), (b)(3)(E), (d)(2)(F) and Treas. Reg. §§1.904(b)-1
and 1.904-4(c). This calculation takes the return's actual schedules,
taxable income and regular tax. It requires the caller to supply the
limitation groups after expenses, loss adjustments and treaty sourcing.
Ordinary and preferential amounts are taxable dollars in cents. Foreign
taxes are in US cents. The top ordinary band must be the highest §1 rate.

Each passive group is tested before the rate differential adjustment.
In the two-category model a high-taxed group goes to general along with
its tax. The source stays the same. The adjustment then reduces both
the numerator and denominator of the regular credit limit. The calculation
covers the usual 0%, 15% and 20% capital gain rates. Special rate groups,
formation of groups, carryovers and the AMT limit are separate issues.
Whether the household is eligible to elect out of the adjustment, and so
taken to, is derived from the return (`US.electsOut`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- A group as specified by Treas. Reg. §1.904-4(c), after allocating
deductions and foreign tax to it. -/
structure CreditGroup where
  category : Category
  source : Source
  ordinary : ℕ
  preferred : ℕ
  paid : ℕ

namespace CreditGroup

/-- Section 904(d)(2)(F) says "exceeds". Compare before rounding. -/
def basket (top : Rate) (g : CreditGroup) : Category × Source :=
  let high := g.paid * 1000000 > (g.ordinary + g.preferred) * top.millionths
  (if g.category = .passive ∧ high then .general else g.category, g.source)

/-- The same assignment carries the group's income and tax. -/
def inBasket (top : Rate) (groups : List CreditGroup) (amount : CreditGroup → ℕ)
    (c : Category) (s : Source) : ℕ :=
  (groups.map fun g => if g.basket top = (c, s) then amount g else 0).sum

theorem assigned_once (top : Rate) (groups : List CreditGroup) (amount : CreditGroup → ℕ) :
    (groupings.map fun b => inBasket top groups amount b.1 b.2).sum = (groups.map amount).sum := by
  induction groups with
  | nil => simp [groupings, inBasket]
  | cons g groups ih =>
    obtain ⟨c, s, assigned⟩ : ∃ c s, g.basket top = (c, s) := ⟨_, _, rfl⟩
    cases c <;> cases s <;> simp [groupings, inBasket, assigned] at ih ⊢ <;> omega

end CreditGroup

namespace CreditLimit

variable (y : Rates) (f : Filing) (t : Totals)

/-- The amount receiving §1(h) rates on this return (`preferredTaxed`). -/
def gain : ℕ := preferredTaxed y f t

def below : ℕ := regularBase y f t

variable (groups : List CreditGroup)

/-- The groups' preferential income in each basket. -/
def preferredIn : Category → Source → ℕ := CreditGroup.inBasket (y.ordinary f).top groups CreditGroup.preferred

/-- The rate differential adjustment, unless the household is eligible to elect out and so taken to
(`US.adjusts`, Treas. Reg. §1.904(b)-1(b)). -/
def adjusted (part : ℕ) : ℕ :=
  if US.adjusts y f t (preferredIn y f groups) then countedPart y f t part else part

def whole : ℕ := below y f t + adjusted y f t groups (gain y f t)

def income (c : Category) (s : Source) : ℕ :=
  let amount := CreditGroup.inBasket (y.ordinary f).top groups
  amount CreditGroup.ordinary c s + adjusted y f t groups (amount CreditGroup.preferred c s)

def credit : ℕ :=
  creditOn (regularTax y f t) (whole y f t groups) (income y f t groups)
    (CreditGroup.inBasket (y.ordinary f).top groups CreditGroup.paid)

/-- Even after moving high-taxed groups and adjusting the rate differential,
the credit cannot exceed the taxes paid or reach tax on domestic income. -/
theorem credit_le (ordinary : (groups.map CreditGroup.ordinary).sum ≤ below y f t)
    (preferred : (groups.map CreditGroup.preferred).sum ≤ gain y f t) :
    credit y f t groups ≤ (groups.map CreditGroup.paid).sum ∧
    credit y f t groups + share (regularTax y f t) (home (income y f t groups))
      (whole y f t groups) ≤ regularTax y f t := by
  let top := (y.ordinary f).top
  let amount := CreditGroup.inBasket top groups
  have fit : (groupings.map fun b => amount CreditGroup.preferred b.1 b.2).sum ≤ gain y f t :=
    (CreditGroup.assigned_once top groups _).trans_le preferred
  have parts : (groupings.map fun b => adjusted y f t groups (amount CreditGroup.preferred b.1 b.2)).sum ≤
      adjusted y f t groups (gain y f t) := by
    unfold adjusted countedPart
    split_ifs
    · exact sum_counted_le _ _ _ _ _ _ fit
    · exact fit
  have total : (groupings.map fun b => income y f t groups b.1 b.2).sum ≤ whole y f t groups := by
    simp only [income, List.sum_map_add]
    exact Nat.add_le_add ((CreditGroup.assigned_once top groups _).trans_le ordinary) parts
  rw [← CreditGroup.assigned_once top groups CreditGroup.paid]
  apply creditOn_le
  simp only [groupings, home, baskets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at total ⊢
  omega

end CreditLimit

/-- One cent above the 37% boundary moves income and tax together. -/
example :
    let g : CreditGroup := ⟨.passive, .canada, 100_00, 0, 37_00⟩
    g.basket (pct 37) = (.passive, .canada) ∧
      ({ g with paid := 37_01 } : CreditGroup).basket (pct 37) = (.general, .canada) := by decide


/-- **Eligible, and so taken to elect out** (Treas. Reg. §1.904(b)-1(b)(3); Form 1116 instructions,
"Adjustment exception"). A single filer has $100,000 of taxable ordinary income after the standard
deduction, taxed at 22% at the top, and $10,000 of qualified dividends from Canada, less than $20,000:
the limit counts the dividends whole, $110,000 in all, and the $1,500 withheld is credited in full. -/
example :
    let t := { Totals.zero with wages := 116_100_00, qualified := 10_000_00 }
    CreditLimit.below rates2026 .other t = 100_000_00 ∧ regularTax rates2026 .other t = 18_212_00 ∧
    CreditLimit.whole rates2026 .other t [⟨.passive, .canada, 0, 10_000_00, 1_500_00⟩] = 110_000_00 ∧
    CreditLimit.credit rates2026 .other t [⟨.passive, .canada, 0, 10_000_00, 1_500_00⟩] = 1_500_00 := by decide

/-- **Not eligible: $20,000 is not less than $20,000.** The dividends, all in the 15% band, count at
15/37: $8,108.10, and the whole $108,108.10. Of $3,000 withheld the credit is the limit, $19,712 ×
$8,108.10 / $108,108.10, rounded down. -/
example :
    let t := { Totals.zero with wages := 116_100_00, qualified := 20_000_00 }
    CreditLimit.whole rates2026 .other t [⟨.passive, .canada, 0, 20_000_00, 3_000_00⟩] = 108_108_10 ∧
    CreditLimit.credit rates2026 .other t [⟨.passive, .canada, 0, 20_000_00, 3_000_00⟩] = 1_478_39 := by decide

/-- With only preferred income left after deductions there is no differential adjustment. -/
example :
    let t := { Totals.zero with qualified := 26_100_00 }
    CreditLimit.whole rates2026 .other t [] = 10_000_00 := by decide

/-- **The Form 1116 instructions' first condition is §1(h)'s 28 percent.** Their adjustment exception
(2025) asks that the worksheet's line 5, taxable income less the gain, not exceed $197,300 single or
separate and $394,600 joint. The 2025 schedules' rate on the cent after each is 32 percent, and at it
24 percent: the cents §1 taxes at most at the highest rate in effect under §1(h), as
Treas. Reg. §1.904(b)-1(b)(3) words it. -/
example :
    let r := (rates2025 rates2026.limits).ordinary
    let at_ (f : Filing) (i : ℕ) := rateAt (r f).bands (r f).top i
    (at_ .other (197_300_00 - 1) ≤ highestGainRate.millionths ∧ highestGainRate.millionths < at_ .other 197_300_00) ∧
    (at_ .separate (197_300_00 - 1) ≤ highestGainRate.millionths ∧
      highestGainRate.millionths < at_ .separate 197_300_00) ∧
    (at_ .joint (394_600_00 - 1) ≤ highestGainRate.millionths ∧ highestGainRate.millionths < at_ .joint 394_600_00) := by
  decide

/-! ### Invented households: Canadian wages beside a gain the treaty re-sources

A single filer in Canada, under 65 unless said, with wages taxed by Canada and a long-term gain in the
treaty's separate passive category. `paid` is Canada's tax on each, as the engine apportions it. -/

/-- **Canadian tax above the US rate on the wages: the adjustment lowers US tax.** Wages $60,000 and a
$30,000 gain, Canada's tax $9,708.54 on the wages and $2,427.13 on the gain. The credit was
$8,218.79 of $8,687.50, leaving $468.71; the gain counted at 15/37 of its taxed part makes it
$8,687.48. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with wages := 60_000_00, capital := ⟨30_000_00, 0, 0, 0⟩, foreign := basket 60_000_00 30_000_00 }
    let paid := basket 9_708_54 2_427_13
    regularTax rates2026 .other t = 8_687_50 ∧
    creditOn (regularTax rates2026 .other t) (taxableIncome rates2026 .other t)
      (bears .other t (taxableIncome rates2026 .other t)) paid = 8_218_79 ∧
    regularCredit rates2026 .other t (basket 0 30_000_00) paid = 8_687_48 := by decide

/-- **What the presumption leaves at the threshold.** The same wages with a gain of $19,999.99 is
eligible and taken to elect out: the credit is $6,922.85 of $7,187.49, leaving $264.64, where adjusting
would leave nothing. One cent more gain is not eligible, adjusts, and leaves one cent. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t (gain : ℕ) := { Totals.zero with wages := 60_000_00, capital := ⟨gain, 0, 0, 0⟩, foreign := basket 60_000_00 gain }
    let paid := basket 9_193_44 1_532_24
    regularTax rates2026 .other (t 19_999_99) = 7_187_49 ∧
    regularCredit rates2026 .other (t 19_999_99) (basket 0 19_999_99) paid = 6_922_85 ∧
    regularTax rates2026 .other (t 20_000_00) = 7_187_50 ∧
    regularCredit rates2026 .other (t 20_000_00) (basket 0 20_000_00) paid = 7_187_49 := by decide

/-- **Canada's tax mostly on the gain: the adjustment raises US tax.** A filer aged 68 with $30,000 of
ordinary income and a $100,000 gain, Canada's tax $5,023.00 on the first and $8,371.67 on the gain.
The gain's basket loses limit to the general one, which has too little Canadian tax to fill it: the
credit falls from $9,869.99 to $7,439.02 of $9,870.00. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 30_000_00, capital := ⟨100_000_00, 0, 0, 0⟩, aged := 1, foreign := basket 30_000_00 100_000_00 }
    let paid := basket 5_023_00 8_371_67
    regularTax rates2026 .other t = 9_870_00 ∧
    creditOn (regularTax rates2026 .other t) (taxableIncome rates2026 .other t)
      (bears .other t (taxableIncome rates2026 .other t)) paid = 9_869_99 ∧
    regularCredit rates2026 .other t (basket 0 100_000_00) paid = 7_439_02 := by decide

end Merrillfront.Law.US

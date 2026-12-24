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
formation of groups and carryovers are separate issues; the minimum tax's
limit is `US.amtCredit`, and a foreign capital loss's part in both is
`US.withLoss`, with examples of each at the end.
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

/-! ### The minimum tax's credit

The Form 6251 instructions (2025), "Line 8": a gain the minimum tax taxes at 15 percent counts 0.5357 of
itself, at 20 percent 0.7143, so that 0.4643 and 0.2857 of it come off the whole ("AMT Worksheet for
Line 18"). Then invented households: a single filer in Canada with wages taxed by Canada above the US
rate and a long-term gain in the treaty's separate passive category, as above. -/

/-- **The instructions' factors**: $10,000 of gain at 15 percent counts $5,357.14 (0.5357), at 20 percent
$7,142.85 (0.7143). -/
example :
    counted (rates2026.minimum .other).top (rates2026.capitalGains .other) 100_000_00 10_000_00 10_000_00 = 5_357_14 ∧
    counted (rates2026.minimum .other).top (rates2026.capitalGains .other) 700_000_00 10_000_00 10_000_00 = 7_142_85 := by
  decide

/-- **The regular adjustment leaves a minimum tax, which the minimum tax's own takes back.** Wages
$200,000 and a $100,000 gain, Canada's tax $66,000 on the wages and $13,500 on the gain. The regular
credit is all but two cents of the regular tax of $51,734. Counted whole, the gain's basket keeps limit
its Canadian tax does not fill, and the minimum tax's credit was $42,549.33 of $43,574, a minimum tax of
$1,024.65; counted at 15/28, that limit moves to the wages, whose Canadian tax fills it, and the
minimum tax is nothing. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 200_000_00
      capital := ⟨100_000_00, 0, 0, 0⟩
      foreign := basket 200_000_00 100_000_00
      preferredIn := basket 0 100_000_00 }
    let paid := basket 66_000_00 13_500_00
    regularTax rates2026 .other t = 51_734_00 ∧ (owedOn rates2026 .other t paid).credit = 51_733_98 ∧
    tentativeTax rates2026 .other t = 43_574_00 ∧
    creditOn (tentativeTax rates2026 .other t) (amti rates2026 .other t)
      (bears .other t (amti rates2026 .other t)) paid = 42_549_33 ∧
    amtCredit rates2026 .other t t.preferredIn paid = 43_573_99 ∧ (owedOn rates2026 .other t paid).minimum = 0 := by
  decide

/-- **The same at a larger gain.** Wages $250,000 and a $200,000 gain, Canada's tax $85,000 and $27,000:
the minimum tax counted whole was $4,810.65, and is nothing. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 250_000_00
      capital := ⟨200_000_00, 0, 0, 0⟩
      foreign := basket 250_000_00 200_000_00
      preferredIn := basket 0 200_000_00 }
    let paid := basket 85_000_00 27_000_00
    tentativeTax rates2026 .other t = 71_574_00 ∧
    creditOn (tentativeTax rates2026 .other t) (amti rates2026 .other t)
      (bears .other t (amti rates2026 .other t)) paid = 66_763_33 ∧
    amtCredit rates2026 .other t t.preferredIn paid = 71_573_99 ∧ (owedOn rates2026 .other t paid).minimum = 0 := by
  decide

/-- **Canada's tax mostly on the gain: the minimum tax's credit falls.** Wages $100,000 taxed by Canada
below the US rate, $15,000, and a $400,000 gain taxed $54,000. The gain's basket has more Canadian tax
than its limit and the wages' too little: counted at 15/28 the gain moves limit to the wages, which
cannot fill it, and the minimum tax's credit falls from $62,574 to $57,664.09. The regular tax less its
credit is still the larger, so the tax does not change here. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 100_000_00
      capital := ⟨400_000_00, 0, 0, 0⟩
      foreign := basket 100_000_00 400_000_00
      preferredIn := basket 0 400_000_00 }
    let paid := basket 15_000_00 54_000_00
    creditOn (tentativeTax rates2026 .other t) (amti rates2026 .other t)
      (bears .other t (amti rates2026 .other t)) paid = 62_574_00 ∧
    amtCredit rates2026 .other t t.preferredIn paid = 57_664_09 ∧ (owedOn rates2026 .other t paid).minimum = 0 := by
  decide

/-! ### A foreign capital loss

Treas. Reg. §1.904(b)-1(d) and (h). First the regulation's own examples, in dollars and cents, with its 35
percent top rate and 15 percent on the gain (`reg`), so that 20/35 of a gain is not counted. The category with
the loss is read here as passive income arising in Canada, the only one the household's losses fall in. What
is not counted is rounded up to a cent. -/

/-- The uncounted loss at the examples' rates, for a net gain `gain`. -/
private abbrev reg (t : Totals) (gain : ℕ) : ℕ := lossUncounted t t.preferredIn (pct 35) ⟨[], pct 15⟩ 0 gain

/-- **(g), Example 4** (DD), its general category read as Canada's and its passive one as the re-sourced one:
short-term gains of $500 and $100, a long-term gain of $300 in the second, a long-term loss of $100 in the
first and of $80 in the US, $500 of US ordinary income. Before any rate adjustment (a)(1) leaves $360 in
each. The first's loss is adjusted to $100 (15%/35%), so that it has $417.14 (a cent more here); the second's gain is adjusted
on $220 of it, (c)(1)(ii)'s amount, so that it has $234.29. -/
example :
    let at_ (us ca re : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .passive then (match s with | .us => us | .canada => ca | .resourced => re) else 0
    let t := { Totals.zero with
      ordinary := 500_00, capital := ⟨300_00, 600_00, 0, 180_00⟩, foreign := at_ 500_00 360_00 360_00
      preferredIn := at_ 0 0 300_00, foreignLoss := 100_00, ownGain := 500_00 }
    lossOffset t t.preferredIn = 100_00 ∧
    withLoss .other t t.preferredIn 1_220_00 120_00 68_57 (reg t 120_00) .passive .canada = 417_15 ∧
    withLoss .other t t.preferredIn 1_220_00 120_00 68_57 (reg t 120_00) .passive .resourced = 234_29 := by decide

/-- **(h)(2), Example 5** (O): $1,000 of ordinary income and a $500 loss in the first category, $500 of
ordinary income in the second, a $1,100 gain and a $1,000 ordinary loss in the US. The loss counts
$214.29, which leaves the first category $785.71 (a cent more here) and the second its $500. -/
example :
    let at_ (us ca re : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .passive then (match s with | .us => us | .canada => ca | .resourced => re) else 0
    let t := { Totals.zero with
      ordinary := 500_00, capital := ⟨1_100_00, 0, 0, 500_00⟩, foreign := at_ 100_00 500_00 500_00
      preferredIn := at_ 1_100_00 0 0, foreignLoss := 500_00, ownIncome := 1_000_00 }
    withLoss .other t t.preferredIn 1_100_00 600_00 342_85 (reg t 600_00) .passive .canada = 785_72 ∧
    withLoss .other t t.preferredIn 1_100_00 600_00 342_85 (reg t 600_00) .passive .resourced = 500_00 := by decide

/-- **(h)(2), Example 1** (W): a $400 loss alone in the first category, $100 of ordinary income and a $100
gain in the second, $900 of ordinary income and a $500 gain in the US. The adjusted loss of $171.43 is more
than the second category's adjusted $142.86, and leaves it nothing. -/
example :
    let at_ (us ca re : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .passive then (match s with | .us => us | .canada => ca | .resourced => re) else 0
    let t := { Totals.zero with
      ordinary := 1_000_00, capital := ⟨600_00, 0, 0, 400_00⟩, foreign := at_ 1_200_00 0 0
      preferredIn := at_ 500_00 0 100_00, foreignLoss := 400_00 }
    withLoss .other t t.preferredIn 1_200_00 200_00 114_28 (reg t 200_00) .passive .canada = 0 ∧
    withLoss .other t t.preferredIn 1_200_00 200_00 114_28 (reg t 200_00) .passive .resourced = 0 := by decide

/-- **An invented household, the regular tax.** A single filer in Canada with $60,000 of wages, a long-term
gain of $60,000 the treaty re-sources and a $20,000 loss on another sale, Canada's tax $9,708.54 on the wages
and $2,427.13 on the gains. The $20,000 loss, spread over the two baskets, leaves $50,000 in each. Counted
whole, it took as much limit from the wages as from the gain, and the credit was $9,812.53 of $10,187.50,
leaving $374.97. Part of the net gain is taxed at nothing and the rest at 15 percent; the loss offset only
gain of the 15 percent group, so it counts at 15/37, and the credit is $9,989.43, leaving $198.07. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 60_000_00, capital := ⟨60_000_00, 0, 0, 20_000_00⟩, foreign := basket 50_000_00 50_000_00
      preferredIn := basket 0 60_000_00, foreignLoss := 20_000_00 }
    let paid := basket 9_708_54 2_427_13
    lossOffset t t.preferredIn = 20_000_00 ∧ regularTax rates2026 .other t = 10_187_50 ∧
    regularCredit rates2026 .other { t with foreignLoss := 0 } t.preferredIn paid = 9_812_53 ∧
    regularCredit rates2026 .other t t.preferredIn paid = 9_989_43 ∧
    (owedOn rates2026 .other t paid).minimum = 0 := by decide

/-- **An invented household, the minimum tax.** Wages $300,000, a gain of $400,000 and a loss of $42,000,
Canada's tax $120,000 on the wages and $56,000 on the gains. The loss offset only gain of the 20 percent
group, so it counts at 20/37, and in the minimum tax at 20/28, $30,000. The minimum tax's credit rises from
$130,528.88 to $130,827.76 of $134,522. The regular credit falls from $126,654.24 to $125,465.99: the gain
counts at a mix of 15 and 20 percent and the loss at 20. The minimum tax falls from $3,993.11 to $2,505.98,
and the whole tax from $3,993.12 to $3,694.24. -/
example :
    let basket (gen res : ℕ) : Category → Source → ℕ := fun c s =>
      if c = .general ∧ s = .canada then gen else if c = .passive ∧ s = .resourced then res else 0
    let t := { Totals.zero with
      wages := 300_000_00, capital := ⟨400_000_00, 0, 0, 42_000_00⟩, foreign := basket 282_000_00 376_000_00
      preferredIn := basket 0 400_000_00, foreignLoss := 42_000_00 }
    let paid := basket 120_000_00 56_000_00
    regularTax rates2026 .other t = 126_654_25 ∧ (owedOn rates2026 .other { t with foreignLoss := 0 } paid).credit = 126_654_24 ∧
    (owedOn rates2026 .other t paid).credit = 125_465_99 ∧
    tentativeTax rates2026 .other t = 134_522_00 ∧
    amtCredit rates2026 .other { t with foreignLoss := 0 } t.preferredIn paid = 130_528_88 ∧
    amtCredit rates2026 .other t t.preferredIn paid = 130_827_76 ∧
    (owedOn rates2026 .other { t with foreignLoss := 0 } paid).minimum = 3_993_11 ∧
    (owedOn rates2026 .other t paid).minimum = 2_505_98 := by decide

/-- **The loss at two rates of gain** (Treas. Reg. §1.904(b)-1(d)(2), (f)(4)(ii)). A single filer with
$395,000 of long-term gain in the US and a foreign loss of $60,000, so $335,000 of net gain, on ordinary
taxable income of $240,500, $200,000 or $300,000; 20 percent starts at $545,500.

* On $240,500, $30,000 of the net gain is taxed at 20 percent, so $35,373.13 of the $395,000 is in the 20
  percent group; the loss uses that up, then $24,626.87 of the 15 percent group, and counts $29,104.47.
* On $200,000 all of it is taxed at 15 percent, and the loss counts at 15/37, $24,324.32, though the
  $395,000 would reach past $545,500.
* On $300,000, $89,500 is taxed at 20 percent, the 20 percent group holds the whole loss, and it counts
  $60,000 (20/37) = $32,432.43; in the minimum tax $60,000 (20/28) = $42,857.14. -/
example :
    let t (ordinary : ℕ) := { Totals.zero with
      wages := ordinary + 16_100_00, capital := ⟨395_000_00, 0, 0, 60_000_00⟩
      preferredIn := fun c s => if c = .passive ∧ s = .us then 395_000_00 else 0, foreignLoss := 60_000_00 }
    let loss (top : Rate) (t : Totals) (gain : ℕ) := 60_000_00 -
      lossUncounted t t.preferredIn top (rates2026.capitalGains .other) (regularBase rates2026 .other t) gain
    let regular (t : Totals) := loss (rates2026.ordinary .other).top t (preferredTaxed rates2026 .other t)
    let minimum (t : Totals) := loss (rates2026.minimum .other).top t (amtGain rates2026 .other t)
    regularBase rates2026 .other (t 240_500_00) = 240_500_00 ∧
    preferredTaxed rates2026 .other (t 240_500_00) = 335_000_00 ∧
    regular (t 240_500_00) = 29_104_47 ∧ regular (t 200_000_00) = 24_324_32 ∧
    regular (t 300_000_00) = 32_432_43 ∧ minimum (t 300_000_00) = 42_857_14 := by decide

end Merrillfront.Law.US

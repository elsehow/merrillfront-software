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
formation of groups, eligibility to elect out, carryovers and the AMT
limit are separate issues.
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

/-- The amount receiving §1(h) rates on this return. -/
def gain : ℕ := min t.preferred (taxableIncome y f t)

def below : ℕ := taxableIncome y f t - gain y f t

/-- Check the rate differential using the unrounded §1 schedules. -/
def differential : Prop :=
  0 < below y f t ∧
  stacked (y.ordinary f) (y.capitalGains f) (below y f t) (gain y f t) (below y f t) <
    Schedule.owed (y.ordinary f).bands (y.ordinary f).top (taxableIncome y f t)

instance : Decidable (differential y f t) := by unfold differential; infer_instance

/-- An eligible election out of the adjustment is supplied by the filer. -/
def adjusted (electOut : Bool) (part : ℕ) : ℕ :=
  if electOut = false ∧ differential y f t then
    counted (y.ordinary f).top (y.capitalGains f) (below y f t) (gain y f t) part
  else part

variable (electOut : Bool) (groups : List CreditGroup)

def whole : ℕ := below y f t + adjusted y f t electOut (gain y f t)

def income (c : Category) (s : Source) : ℕ :=
  let amount := CreditGroup.inBasket (y.ordinary f).top groups
  amount CreditGroup.ordinary c s + adjusted y f t electOut (amount CreditGroup.preferred c s)

def credit : ℕ :=
  creditOn (regularTax y f t) (whole y f t electOut) (income y f t electOut groups)
    (CreditGroup.inBasket (y.ordinary f).top groups CreditGroup.paid)

/-- Even after moving high-taxed groups and adjusting the rate differential,
the credit cannot exceed the taxes paid or reach tax on domestic income. -/
theorem credit_le (ordinary : (groups.map CreditGroup.ordinary).sum ≤ below y f t)
    (preferred : (groups.map CreditGroup.preferred).sum ≤ gain y f t) :
    credit y f t electOut groups ≤ (groups.map CreditGroup.paid).sum ∧
    credit y f t electOut groups + share (regularTax y f t) (home (income y f t electOut groups))
      (whole y f t electOut) ≤ regularTax y f t := by
  let top := (y.ordinary f).top
  let amount := CreditGroup.inBasket top groups
  have fit : (groupings.map fun b => amount CreditGroup.preferred b.1 b.2).sum ≤ gain y f t :=
    (CreditGroup.assigned_once top groups _).trans_le preferred
  have parts : (groupings.map fun b => adjusted y f t electOut (amount CreditGroup.preferred b.1 b.2)).sum ≤
      adjusted y f t electOut (gain y f t) := by
    unfold adjusted
    split_ifs
    · exact sum_counted_le _ _ _ _ _ _ fit
    · exact fit
  have total : (groupings.map fun b => income y f t electOut groups b.1 b.2).sum ≤ whole y f t electOut := by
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

/-- A single filer has $100,000 of taxable ordinary income after the
standard deduction. All $10,000 of qualified dividends fall in the 15%
band. The share counted at 15/37 is $4,054.05. With $1,500 withheld,
the credit reaches its limit of $18,212 × $4,054.05 / $104,054.05. -/
example :
    let t := { Totals.zero with wages := 116_100_00, qualified := 10_000_00 }
    CreditLimit.below rates2026 .other t = 100_000_00 ∧
    CreditLimit.whole rates2026 .other t false = 104_054_05 ∧
    CreditLimit.whole rates2026 .other t true = 110_000_00 ∧
    regularTax rates2026 .other t = 18_212_00 ∧
    CreditLimit.credit rates2026 .other t false [⟨.passive, .canada, 0, 10_000_00, 1_500_00⟩] =
      709_55 := by decide

/-- With only preferred income left after deductions there is no
differential adjustment. -/
example :
    let t := { Totals.zero with qualified := 26_100_00 }
    CreditLimit.whole rates2026 .other t false = 10_000_00 := by decide

end Merrillfront.Law.US

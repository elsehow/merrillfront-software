module

public import Merrillfront.Law.Canada.IncomeTax
public import Merrillfront.Law.Nearest
public import Mathlib.Data.Rat.Defs

/-!
# Canada's figures in another currency

The engine has one unit of account. A forecast settles in US cents, so each of
Canada's amounts for the year, in Canadian cents, is read at the year's rate:
`x` US cents a Canadian cent, to the nearest cent, a half to the
even one, with the specification's one rounding (`nearest`). A width between
two amounts is the difference of the two converted, so that a schedule's
thresholds, the basic personal amount's taper and the contributions' ceilings
convert as the amounts they are; the rates and fractions are as they are.
This is the conversion `taxes::canada::at_rate::canada_at` computes
(`RustTaxes.Returned.Currency.canada_at`). It is a choice of the forecast's unit, not law:
a schedule's tax is homogeneous in its thresholds and the income it taxes, so
the tax on converted income under converted figures is the Canadian tax,
converted, up to a cent's rounding.
-/

@[expose] public section

/-- The nearest whole number to `x`, a half to the even one (`nearest`), and
nothing if `x` is below nothing. -/
def Merrillfront.rounded (x : ℚ) : ℕ := nearest x.num.toNat x.den

namespace Merrillfront.Law.Canada

variable (x : ℚ)

/-- `cents` at `x` of the other currency's cents a cent, to the nearest cent. -/
def atRate (cents : ℕ) : ℕ := rounded (cents * x)

/-- The width from `start` to `start + width`, both converted. -/
def widthAt (start width : ℕ) : ℕ := atRate x (start + width) - atRate x start

/-- Bands from `start` up, each as wide as the converted thresholds it lies
between. -/
def bandsAt : ℕ → List Band → List Band
  | _, [] => []
  | start, b :: rest => ⟨widthAt x start b.width, b.rate⟩ :: bandsAt (start + b.width) rest

/-- A schedule's bands from nothing, converted; its top rate as it is. -/
def scheduleAt (s : Schedule) : Schedule := ⟨bandsAt x 0 s.bands, s.top⟩

def Tapered.at (t : Tapered) : Tapered := ⟨atRate x t.amount, atRate x t.start, t.rate⟩

def Part.at (p : Part) : Part :=
  { p with
    schedule := scheduleAt x p.schedule
    basic := atRate x p.basic
    basicCut := widthAt x (p.basic - p.basicCut) p.basicCut
    basicFrom := atRate x p.basicFrom
    basicWidth := widthAt x p.basicFrom p.basicWidth
    age := p.age.at x
    pension := atRate x p.pension
    employment := atRate x p.employment
    reduction := p.reduction.at x
    giftFirst := atRate x p.giftFirst }

def Payroll.at (p : Payroll) : Payroll :=
  { p with
    exemption := atRate x p.exemption
    contributory := widthAt x p.exemption p.contributory
    additional := widthAt x (p.exemption + p.contributory) p.additional
    insurable := atRate x p.insurable }

/-- **Canada's figures at `x` of another currency's cents a cent.** -/
def Rates.at (r : Rates) : Rates where
  rrspLimit := atRate x r.rrspLimit
  federal := r.federal.at x
  province := r.province.at x
  payroll := r.payroll.at x
  oasThreshold := atRate x r.oasThreshold
  minimumExemption := atRate x r.minimumExemption
  instalmentThreshold := atRate x r.instalmentThreshold

end Merrillfront.Law.Canada

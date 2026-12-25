module

public import Merrillfront.Law.Canada.IncomeTax
public import Merrillfront.Core.Shares.Spec

/-!
# Canada's figures in another currency

The engine has one unit of account. A forecast settles in US cents, so each of
Canada's amounts for the year, in Canadian cents, is read at the year's rate:
`num` over `den` US cents a Canadian cent, to the nearest cent, a half to the
even one, with the specification's one rounding (`nearest`). A width between
two amounts is the difference of the two converted, so that a schedule's
thresholds, the basic personal amount's taper and the contributions' ceilings
convert as the amounts they are; the rates and fractions are as they are.
This is the conversion `taxes::currency::canada_at` computes
(`RustTaxes.Returned.Currency.canada_at`). It is a choice of the forecast's unit, not law:
a schedule's tax is homogeneous in its thresholds and the income it taxes, so
the tax on converted income under converted figures is the Canadian tax,
converted, up to a cent's rounding.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

variable (num den : ℕ)

/-- `cents` at `num` over `den` of the other currency's cents a cent, to the
nearest cent. -/
def atRate (cents : ℕ) : ℕ := nearest (cents * num) den

/-- The width from `start` to `start + width`, both converted. -/
def widthAt (start width : ℕ) : ℕ := atRate num den (start + width) - atRate num den start

/-- Bands from `start` up, each as wide as the converted thresholds it lies
between. -/
def bandsAt : ℕ → List Band → List Band
  | _, [] => []
  | start, b :: rest => ⟨widthAt num den start b.width, b.rate⟩ :: bandsAt (start + b.width) rest

/-- A schedule's bands from nothing, converted; its top rate as it is. -/
def scheduleAt (s : Schedule) : Schedule := ⟨bandsAt num den 0 s.bands, s.top⟩

def Tapered.at (t : Tapered) : Tapered := ⟨atRate num den t.amount, atRate num den t.start, t.rate⟩

def Part.at (p : Part) : Part :=
  { p with
    schedule := scheduleAt num den p.schedule
    basic := atRate num den p.basic
    basicCut := widthAt num den (p.basic - p.basicCut) p.basicCut
    basicFrom := atRate num den p.basicFrom
    basicWidth := widthAt num den p.basicFrom p.basicWidth
    age := p.age.at num den
    pension := atRate num den p.pension
    employment := atRate num den p.employment
    reduction := p.reduction.at num den
    giftFirst := atRate num den p.giftFirst }

def Payroll.at (p : Payroll) : Payroll :=
  { p with
    exemption := atRate num den p.exemption
    contributory := widthAt num den p.exemption p.contributory
    additional := widthAt num den (p.exemption + p.contributory) p.additional
    insurable := atRate num den p.insurable }

/-- **Canada's figures at `num` over `den` of another currency's cents a
cent.** -/
def Rates.at (r : Rates) : Rates where
  rrspLimit := atRate num den r.rrspLimit
  federal := r.federal.at num den
  province := r.province.at num den
  payroll := r.payroll.at num den
  oasThreshold := atRate num den r.oasThreshold
  minimumExemption := atRate num den r.minimumExemption
  instalmentThreshold := atRate num den r.instalmentThreshold

end Merrillfront.Law.Canada

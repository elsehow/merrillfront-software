module

public import Merrillfront.Law.Canada.Shelters
public import Merrillfront.Law.Canada.Taxpayers
public import Merrillfront.Law.Canada.IdenticalProperties
public import Merrillfront.Law.Canada.Death
public import Merrillfront.Law.Canada.SuperficialLoss
public import Merrillfront.Law.Canada.Rates
public import Merrillfront.Law.Canada.Paying

/-!
# Canada

Canada's treatment for each tax year written down: 2025, 2026 and 2027, put together
from its statute modules (`Canada/Taxpayers.lean`, from Folio S5-F2-C1 and
the treaty; `Canada/Shelters.lean`, our reading;
`Canada/IdenticalProperties.lean`, from ITA s. 47; `Canada/Death.lean`, from ITA
s. 70(5) and 70(6); `Canada/SuperficialLoss.lean`,
from ITA s. 54, 40(2)(g)(i) and 53(1)(f)). A later year, enacted or assumed,
is another `TaxTreatment` for that year, built from these modules where its
law is the same.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- Canada Pension Plan, Schedule 1 (2026, c. 22, ss. 42–43).
The employee base rate is 4.95% through 2026 and 4.75% from 2027.
Schedule 2 leaves the additional rates at 1% and 4%. The Employment
Insurance Commission announced a 1.64% premium outside Quebec on up to
$70,800 in 2027. Continue these parameters in later years before applying
any separate indexation assumption.
[EI](https://www.canada.ca/en/employment-social-development/news/2026/09/canada-employment-insurance-commission-confirms-2027-employment-insurance-premium-rate.html)
[CPP](https://laws-lois.justice.gc.ca/eng/acts/C-8/FullText.html). -/
def Rates.inForce (year : TaxYear) (r : Rates) : Rates :=
  { r with payroll := r.payroll.inForce year.year }

/-- Canada for 2026, with the enacted change to the base contribution
for years assumed from it. -/
def y2026 {Person : Type} [DecidableEq Person] : TaxTreatment 2026 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2026
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

theorem assumed_base (year : TaxYear) (after : 2027 ≤ year.year) :
    (((y2026 (Person := Unit)).assume year "continue enacted rates").rates.payroll.base).millionths =
      47_500 := by
  simp [TaxTreatment.assume, y2026, Rates.inForce, Payroll.inForce, after]

example : (Rates.inForce 2027 rates2026).payroll.premium.tax 8000000 = 116112 := by decide

/-- Canada for 2027, enacted (`rates2027`): BC's amounts frozen at 2026's
(BC ITA s. 4.52(4.25)). -/
def y2027 {Person : Type} [DecidableEq Person] : TaxTreatment 2027 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2027
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

/-- 2027's rates are in force in 2027 as written: its payroll is already 2027's. -/
example : Rates.inForce 2027 rates2027 = rates2027 := rfl

/-- Canada for 2025, a year already past, assessed on its own figures
(`rates2025`). What its supplied sources leave unstated is a parameter: the
RRSP dollar limit and the instalment threshold. -/
def y2025 {Person : Type} [DecidableEq Person] (rrspLimit instalmentThreshold : ℕ) :
    TaxTreatment 2025 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2025 rrspLimit instalmentThreshold
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

end Merrillfront.Law.Canada

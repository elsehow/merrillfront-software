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

Canada's treatment for each tax year written down: only 2026, put together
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
  if 2027 ≤ year.year then
    { r with payroll := { r.payroll with
        base := ⟨47_500, by decide⟩
        ei := ⟨16_400, by decide⟩
        insurable := 7_080_000 } }
  else r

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
  simp [TaxTreatment.assume, y2026, Rates.inForce, after]

example : (Rates.inForce 2027 rates2026).payroll.premium.tax 8000000 = 116112 := by decide

end Merrillfront.Law.Canada

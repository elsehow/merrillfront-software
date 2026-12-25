module

public import Merrillfront.Law.Canada.Shelters
public import Merrillfront.Law.Canada.Taxpayers
public import Merrillfront.Law.Canada.Rates

/-!
# Canada's law for a year

Whom it taxes (`Canada/Taxpayers.lean`), the accounts it shelters
(`Canada/Shelters.lean`) and the year's rates (`Canada/Rates.lean`, or a later
year's indexed from them).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **Canada's law for `year`**, at its `rates`. -/
def law {Person : Type} (year : TaxYear) (rates : Rates) : TaxTreatment year Person Wrapper Status Rates :=
  { rates, view, shelters }

end Merrillfront.Law.Canada

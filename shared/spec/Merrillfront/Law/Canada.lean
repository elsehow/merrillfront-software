module

public import Merrillfront.Law.Treatment
public import Merrillfront.Law.Canada.Rates

/-!
# Canada's law for a year

The year's rates: `Canada/Rates.lean`'s, or a later year's indexed from them.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **Canada's law for `year`**, at its `rates`. -/
def law (year : TaxYear) (rates : Rates) : TaxTreatment year Rates := ⟨rates⟩

end Merrillfront.Law.Canada

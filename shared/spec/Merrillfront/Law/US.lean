module

public import Merrillfront.Law.US.Taxpayers
public import Merrillfront.Law.US.Rates

/-!
# The US's law for a year

Whom it taxes (`US/Taxpayers.lean`) and the year's rates (`US/Rates.lean`, or a
later year's indexed from them).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The US's law for `year`**, at its `rates`. -/
def law {Person : Type} (year : TaxYear) (rates : Rates) : TaxTreatment year Person Status Rates :=
  { rates, view }

end Merrillfront.Law.US

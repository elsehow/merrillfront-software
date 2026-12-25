module

public import Merrillfront.Law.Engine.Returned
public import Merrillfront.Law.US.Death

/-!
# Whatever the Rust's US return gives is the law's

One lemma for each function of `us.rs`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.USA

/-- What a death does to a cost (IRC §1014(a)). -/
theorem at_death {died : taxes.Status} {spouse : Option taxes.Status} {b : Bool} : taxes.us.at_death died spouse = .ok b →
    b = decide (US.atDeath (status died) (spouse.map status) = .stepUp) := by
  unfold taxes.us.at_death; back; rintro rfl; rfl

end Merrillfront.Law.RustTaxes.Returned.USA

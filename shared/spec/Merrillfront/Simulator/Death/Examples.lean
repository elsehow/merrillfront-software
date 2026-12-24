module

public import Merrillfront.Simulator.Life.Spec
public import Merrillfront.Household.Examples

/-!
# A block's cost in each country

What the ledger's worked death gives the lots of `Household/Examples.lean`'s household.
-/

@[expose] public section

namespace Merrillfront.DeathExamples

open Merrillfront.HouseholdExamples

/-- A block's basis in the US and cost in Canada. -/
def cost (us canada : ℕ) : Country → ℕ
  | .us => us
  | .canada => canada

end Merrillfront.DeathExamples

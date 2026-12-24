module

public import Merrillfront.Simulator.Tax.Wages
public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Engine.Proof.Year
public import Merrillfront.Law.Engine.Proof.Basis
public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.SalesAssembly
public import Merrillfront.Law.Engine.Proof.SalesAllocation

/-!
# From monthly reports to the annual balance

A payment is recorded gross. The ledger receives the net deposit. Withholding
is an advance on the annual bill, even if the return implies a refund.
The tax attributable to sales is useful for comparisons but is already in
the return. All amounts here are signed or unsigned cents in a common unit.
-/

@[expose] public section

namespace Merrillfront.Annual

open Law

variable {J P A : Type}

/-- US and Canadian returns already include the tax on sales. -/
def liability (r : Returns P A) : ℤ :=
  (r.due : ℤ) - r.refund

/-- The month's closing entry. A negative balance is a receivable. -/
def balance (r : Returns P A) (prepaid : ℕ) : ℤ :=
  liability r - prepaid

end Merrillfront.Annual

module

public import Merrillfront.Law.Carryover

/-!
# A person's year in Canada: what it leaves for the next
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **What one person carries from year to year in Canada**: the minimum tax of the 7 preceding years (s. 120.2), and the gifts of the 5
preceding years not yet claimed (s. 118.1(1), "total charitable gifts"). -/
structure Carry where
  minimum : Forward 7
  /-- The RRSP deduction limit for the year (s. 146(1); T4040, Chart 3): the
  room left, with what the year before's earned income adds. -/
  rrspRoom : ℕ
  /-- Their net capital losses of earlier years not yet deducted (s. 111(1)(b)). -/
  losses : ℕ
  gifts : Forward 5
  /-- Their net tax owing for the year before (s. 156.1(1)), which the next
  year's instalments read (s. 156.1(2)(b)). Read with what was withheld,
  which the tax engine knows and the returns do not. -/
  owing : ℕ

/-- Nothing carried. -/
def Carry.none : Carry := ⟨.none 7, 0, 0, .none 5, 0⟩

end Merrillfront.Law.Canada

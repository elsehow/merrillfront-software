module

public import Merrillfront.Law.US.Carryover
public import Merrillfront.Law.US.CapitalLoss

/-!
# A person's year in the US: what it leaves for the next
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What one person carries from year to year in the US**: their unused foreign tax in each separate limitation (§904(c)), and their capital
losses, short-term and long-term (§1212(b)(1)). -/
structure Carry where
  foreign : Category → Source → Carried
  losses : Losses

/-- Nothing carried. -/
def Carry.none : Carry := ⟨fun _ _ => .none, .none⟩

end Merrillfront.Law.US

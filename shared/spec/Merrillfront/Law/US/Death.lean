module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment

/-!
# Property passing at a death, in the US

What a death does in the US to the basis of what the dead person owned, from
the text of IRC §1014.

**Not encoded:** how much of a joint interest is in the decedent's estate
(§2040, §2056(d)). An account has one owner, so all of a lot passes.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What a death does to what the dead person owned, from IRC §1014(a).** Its basis is its
value, whoever died and whoever survives. Nothing is realized: §1014 sets the
basis of what is acquired, and no provision supplied treats a death as a sale.
Which value, fair market value at the death (§1014(a)(1)) or another under
(a)(2) to (4), is given with the death, as each lot's value. -/
def atDeath (_died : Status) (_spouse : Option Status) : Passing := .stepUp

/-! ## Examples, from the statute text -/

/-- §1014(a): the share of two US citizens resident in Canada that passes at
the first death is stepped up (Canada rolls it over). -/
example : atDeath usCitizenInCanada (some usCitizenInCanada) = .stepUp := by decide

end Merrillfront.Law.US

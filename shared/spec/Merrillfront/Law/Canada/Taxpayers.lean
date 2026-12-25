module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment

/-!
# What Canada reads of a person

Whom Canada taxes and a person's spouse for its purposes (`view`), from the text
supplied:

* Income Tax Folio S5-F2-C1 (effective March 31, 2026), ¶1.1: "Residents of
  Canada are generally taxed on their worldwide income"; the treaty with the
  US, Art. XXIX(2)(a), leaves Canada taxing "its residents".
* ITA s. 70(6) and 251.1(1)(a): a "spouse or common-law partner". s. 252(3): a
  spouse includes a party to a void or voidable marriage, for s. 70(6), 73(1),
  146(16) and the others it lists.

**Open.** s. 2(1), which charges tax on a person resident in Canada at any
time in the year, and s. 2(3) and 115, which tax a non-resident's taxable
Canadian property, were not supplied; residence is read as given, for the
whole person. A common-law partner (s. 248(1)) is not stated: Canada would read
one as a spouse, and the US would not.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **What Canada reads of a person**: it taxes a resident (Folio S5-F2-C1
¶1.1; treaty Art. XXIX(2)(a)), and their spouse (s. 70(6), 251.1(1)(a)) is the
person they married. -/
def view {Person : Type} (f : Facts Person Status) : Legal Person := ⟨f.status.residentInCanada, f.spouse⟩

end Merrillfront.Law.Canada

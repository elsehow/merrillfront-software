module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment

/-!
# What Canada reads of a person

Whom Canada taxes, a person's spouse for its purposes, and when its rule at a
death applies (`view`, `moment`), from the text supplied:

* Income Tax Folio S5-F2-C1 (effective March 31, 2026), ¶1.1: "Residents of
  Canada are generally taxed on their worldwide income"; the treaty with the
  US, Art. XXIX(2)(a), leaves Canada taxing "its residents".
* ITA s. 70(6) and 251.1(1)(a): a "spouse or common-law partner". s. 248(1):
  a common-law partner "cohabits ... in a conjugal relationship with the
  taxpayer" and has "throughout the 12-month period that ends at that time",
  or would be a parent of a child of whom the taxpayer is a parent, and they
  stay partners until "living separate and apart ... for a period of at least
  90 days ... because of a breakdown". s. 252(3): a spouse includes a party to
  a void or voidable marriage, for s. 70(6), 73(1), 146(16) and the others it
  lists.
* ITA s. 70(5)(a): disposed of "immediately before the taxpayer's death".

**Open.** s. 2(1), which charges tax on a person resident in Canada at any
time in the year, and s. 2(3) and 115, which tax a non-resident's taxable
Canadian property, were not supplied; residence is read as given, for the
whole person. A common-law partner is given as the person the facts say they
married, with `Status.commonLaw`; whether the 12 months have run, a child
makes them partners, or 90 days apart end it, is the household's to give, as
a marriage is. The US reads the partner as no spouse (`US.view`).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **What Canada reads of a person**: it taxes a resident (Folio S5-F2-C1
¶1.1; treaty Art. XXIX(2)(a)), and their spouse or common-law partner (s.
70(6), 251.1(1)(a), 248(1)) is the person the facts say they married,
whether they did or are partners (`Status.commonLaw`). -/
def view {Person : Type} (f : Facts Person Status) : Legal Person := ⟨f.status.residentInCanada, f.spouse⟩

/-- **Canada's rule at a death applies immediately before it** (s. 70(5)(a)),
reading the facts as they stood then. -/
def moment : Moment := .immediatelyBefore

/-- A US citizen resident in Canada is taxed by Canada; one resident in the US
is not. -/
example : (view (⟨true, none, usCitizenInCanada⟩ : Facts Unit Status)).taxes = true ∧
    (view (⟨true, none, usCitizenInUS⟩ : Facts Unit Status)).taxes = false := by decide

/-- s. 248(1): a common-law partner is Canada's spouse as a married one is. -/
example : (view (⟨true, some (), { usCitizenInCanada with commonLaw := true }⟩ : Facts Unit Status)).spouse = some () := by
  decide

end Merrillfront.Law.Canada

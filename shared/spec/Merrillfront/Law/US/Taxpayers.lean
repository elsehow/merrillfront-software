module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment

/-!
# What the US reads of a person

Whom the US taxes, a person's spouse for its purposes, and when its rule at a
death applies (`view`, `moment`), from the text supplied:

* IRS Pub. 54 (12/2025), "If you are a U.S. citizen or resident alien, your
  worldwide income is generally subject to U.S. income tax, regardless of
  where you are living"; the treaty with Canada, Art. XXIX(2)(a), leaves the
  US taxing "its residents ... and ... its citizens".
* IRC §6013(g)(1), (h)(1): a nonresident alien married to a citizen or
  resident who elects with them is "treated as a resident of the United
  States ... for purposes of chapter 1 for all of such taxable year", so the
  US taxes them as a resident, on a joint return or not, and §6013(a)(1) no
  longer bars a joint one (`US.nonresidentFiling` is for a nonresident
  alien). Read only while the facts say they are married.
* IRC §2040(b), "the decedent and the decedent's spouse"; Pub. 550, a sale
  whose replacement "your spouse" buys. Treas. Reg. §301.7701-18(a): "For
  federal tax purposes, the terms spouse, husband, and wife mean an individual
  lawfully married to another individual"; a marriage under a foreign law is
  one if it is a "relationship denominated as marriage" there that a state
  would recognize ((b)(2)). A common-law partner (`Status.commonLaw`) married
  no one: Canada's Act defines one as "a person who cohabits ... in a
  conjugal relationship with the taxpayer" (ITA s. 248(1)), not a marriage,
  so the US reads them as no spouse.
* IRC §1014(a)(1): the value "at the date of the decedent's death".

**Open.** A resident alien (Pub. 54's green card and substantial presence
tests) is taxed as a citizen is; no fact here says a person is resident in
the US, so only citizenship and the election are read. A nonresident alien's
US-source income (§871) is not stated. A marriage a state recognizes
((b)(1)), a common-law marriage under its law among them, is a marriage: the
facts give it as one, not as a common-law partnership.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What the US reads of a person**: it taxes a citizen (Pub. 54; treaty
Art. XXIX(2)(a)) and a married person who elects to be treated as a resident
(§6013(g), (h)), and their spouse is the person they married (§2040(b);
Pub. 550; §301.7701-18(a)), never a common-law partner. -/
def view {Person : Type} (f : Facts Person Status) : Legal Person :=
  let spouse := if f.status.commonLaw then none else f.spouse
  ⟨f.status.usCitizen || f.status.electsUSResidence && spouse.isSome, spouse⟩

/-- **The US's rule at a death applies at it** (§1014(a)(1), "at the date of
the decedent's death"), reading the facts as the death leaves them. -/
def moment : Moment := .atDeath

/-- A US citizen resident in Canada is taxed by the US; a Canadian resident who
is not a citizen is not. -/
example : (view (⟨true, none, usCitizenInCanada⟩ : Facts Unit Status)).taxes = true ∧
    (view (⟨true, none, nonCitizenInCanada⟩ : Facts Unit Status)).taxes = false := by decide

/-- §6013(g): a Canadian resident who is not a citizen, married and electing,
is taxed by the US; unmarried, or a common-law partner, the election is read
as nothing. A common-law partner is no spouse to the US. -/
example : (view (⟨true, some (), { nonCitizenInCanada with electsUSResidence := true }⟩ : Facts Unit Status)).taxes ∧
    (view (⟨true, none, { nonCitizenInCanada with electsUSResidence := true }⟩ : Facts Unit Status)).taxes = false ∧
    (view (⟨true, some (), { nonCitizenInCanada with electsUSResidence := true, commonLaw := true }⟩ :
      Facts Unit Status)).taxes = false ∧
    (view (⟨true, some (), { usCitizenInCanada with commonLaw := true }⟩ : Facts Unit Status)).spouse = none := by
  decide

end Merrillfront.Law.US

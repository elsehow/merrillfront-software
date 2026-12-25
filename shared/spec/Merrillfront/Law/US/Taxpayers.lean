module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment

/-!
# What the US reads of a person

Whom the US taxes and a person's spouse for its purposes (`view`), from the text
supplied:

* IRS Pub. 54 (12/2025), "If you are a U.S. citizen or resident alien, your
  worldwide income is generally subject to U.S. income tax, regardless of
  where you are living"; the treaty with Canada, Art. XXIX(2)(a), leaves the
  US taxing "its residents ... and ... its citizens".
* IRC §2040(b), "the decedent and the decedent's spouse"; Pub. 550, a sale
  whose replacement "your spouse" buys. Treas. Reg. §301.7701-18(a): "For
  federal tax purposes, the terms spouse, husband, and wife mean an individual
  lawfully married to another individual"; a marriage under a foreign law is
  one if it is a "relationship denominated as marriage" there that a state
  would recognize ((b)(2)).

**Open.** A resident alien (Pub. 54's green card and substantial presence
tests) is taxed as a citizen is; no fact here says a person is resident in
the US, so only citizenship is read, and no election to be treated as a
resident (§6013(g), (h)). A nonresident alien's US-source income (§871) is not
stated.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What the US reads of a person**: it taxes a citizen (Pub. 54; treaty
Art. XXIX(2)(a)), and their spouse is the person they married (§2040(b); Pub.
550; §301.7701-18(a)). -/
def view {Person : Type} (f : Facts Person Status) : Legal Person := ⟨f.status.usCitizen, f.spouse⟩

end Merrillfront.Law.US

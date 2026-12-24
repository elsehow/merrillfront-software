module

public import Merrillfront.Law.Canada.Rates
public import Merrillfront.Law.Carryover

/-!
# The minimum tax, net capital losses and gifts carried forward, per person

ITA s. 120.2, encoded from the statute text. A year's additional tax, the
minimum amount over the regular tax before the foreign tax credit and
two-thirds of the special foreign tax credit's excess (s. 120.2(3),
`Return.additionalTax`), may be deducted in any of the next 7 years, "the
portion ... for the 7 taxation years immediately preceding the particular year
that was not deducted ... for a taxation year preceding the particular year"
((1)(a)), up to the year's room: its tax before the foreign tax credit over
its minimum amount ((1)(b), `Return.carryRoom`). BC deducts its share of what
is deducted (BC ITA s. 4.68). It is a person's: Canada taxes each on a return
of their own, and nothing in s. 120.2 passes it to a spouse.

It is carried as any amount carried forward is (`Forward`, seven years,
`Law/Carryover.lean`): the year's room deducts what was carried, the earliest
year's first, what is left of the year 7 years before expires, and the year's
additional tax is carried on.

What is proved:

1. **Carried tax is never deducted twice** (`Forward.year_conserves`): what a
   person carries into a year, with the year's additional tax, is what the
   year deducts, lets expire and carries on.

**Net capital losses** (s. 111(1)(b), (8)): a year's allowable capital
losses over its taxable capital gains are its net capital loss, deducted in
computing the taxable income of later years (`Return.lossDeduction`). A
person carries one total: no year ends a net capital loss, so the year of
each need not be kept. Each person's own, as Canada taxes each on a return of
their own.

**Gifts** (s. 118.1(1), "total charitable gifts", (c)(i)(A); (2.1), (3)):
the eligible amounts of a year's gifts, "made by the individual, or the
individual's spouse or common-law partner", are claimed in it and the 5
following years, the earliest year's first, and none is claimed twice ("to
the extent it is not otherwise included in determining an amount that is
deducted under this section in computing any individual's tax"). What is
left of a year 5 years back expires (`Forward`, `Law/Carryover.lean`). Each
person's gifts, carried and given, are claimed on one return of the year:
their own, or, as the household chooses (`GiftClaim`), their spouse's, if
each is the other's for Canada and both are members of the household Canada
taxes (`Returns.claimant`). A return claims what it names of the gifts it
may claim, all of them by default, and its total gifts are those, up to 75%
of income (`Return.totalGifts`). They use its own person's gifts and its
spouse's together, the earliest year first and, within a year, its own
person's first (`Forward.both`).

**Open.** Which spouse's gifts of a year a return claims first is not in the
text: its own person's is **our reading**. What a return claims is read as an
amount of its gifts, the credit figured on it (**our reading** of "such
amount as the individual claims", s. 118.1(3), as the CRA's Schedule 9
reads it); a part of one spouse's gifts claimed on each return in a year is
not stated. s. 111(1)(b) also deducts the net capital losses of the three
years after: a loss carried back, which would reassess a year already paid,
is not stated. s. 111(1.1), which limits the deduction to the taxable capital
gains and adjusts it to the inclusion rate of the loss year, was not
supplied; both years' rates are one half here. Which year's portion a
minimum tax deduction uses is not in the text: s. 120.2(1)(a)
reads the total of the 7 years', so the earliest first is **our reading**, the
order in which none expires that need not. s. 120.2(4) denies the deduction on
the separate returns of s. 70(2), 104(23)(d), 128(2)(f) and 150(4), which the
spec does not file.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-! ## Net capital losses -/

/-- **A person's net capital losses carried out of a year** (s. 111(1)(b)):
what they carried in less what the year deducted, and the year's net capital
loss (s. 111(8)). -/
def Return.lossesOut (x : Return) : ℕ := x.netCapitalLosses - x.lossDeduction + x.netCapitalLoss

/-! ## Gifts -/

/-- **What the household chooses of a person's gifts for a year** (s.
118.1(1), "total charitable gifts", (A); (3)): the spouse or common-law
partner whose return claims them, carried and given in the year, `none` for
their own; and the most of the gifts it may claim that the person's own
return claims, `none` for all of them. The default claims each person's own,
all of them. -/
structure GiftClaim (Person : Type) where
  claimedBy : Option Person := none
  upTo : Option ℕ := none
deriving DecidableEq, Repr

/-- What a return claims of the gifts `may` it may claim (s. 118.1(3), "such
amount as the individual claims"): all of them, or what it names, up to
them. -/
def claimedOf (upTo : Option ℕ) (may : ℕ) : ℕ := upTo.elim may (min · may)

/-! ## Examples, on invented 2026 returns -/

/-- A deemed gain of $600,000 and no other income: the minimum tax binds
(`Canada/Rates.lean`), and the year adds $13,866.78, the minimum amount over the
regular tax, with no foreign tax; it has no room to deduct. -/
example :
    let gain : Return := { income := { gains := 60000000 } }
    gain.additionalTax rates2026 = 8476677 - 7089999 ∧ gain.carryRoom rates2026 = 0 := by
  decide

end Merrillfront.Law.Canada

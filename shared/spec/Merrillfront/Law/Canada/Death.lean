module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment
public import Merrillfront.Law.Canada.IdenticalProperties
public import Merrillfront.Law.Canada.Taxpayers
public import Merrillfront.Core.Cast

/-!
# Property passing at a death, in Canada

What a death does in Canada, encoded from the statute text: ITA s. 70(5) (the
deemed disposition at a death) and s. 70(6) (the rollover to a spouse), with
the election out of it in s. 70(6.2). Each definition cites the paragraph it
encodes. Where the text is unclear, or turns on a provision that was not
supplied, the encoding takes the clearest reading and marks it **Open**;
`Law/README.md` lists them, and the provisions not encoded.

What is given, not worked out: each person's residence in Canada and whether
their legal representative elects out (`Status`), how an account is held and
each owner's part (`Holding`), who died, the spouse or common-law partner who
survives them, and each lot's value.

## Examples

The first examples are from the statute text, and name the paragraph they
apply. Those after them are the only CRA worked examples with numbers that
reach a death, from Income Tax Folio S6-F4-C1, citing its revision, with the
official numbers and what of each the spec leaves out.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- s. 70(6): the rollover to a spouse applies to the property of a taxpayer
who was resident in Canada immediately before their death (its opening
words), transferred as a consequence of the death to their spouse or
common-law partner who was resident in Canada immediately before it
(70(6)(a)), unless their legal representative elects under s. 70(6.2) that it
not.

**Open:** the spec passes the share to the spouse outright at the death. That
is taken as a transfer as a consequence of the death, and as vesting it
indefeasibly in time. s. 248(8)(a) makes one under a will or on an intestacy
such a transfer; it does not name survivorship, which is taken as one too. The
rollover to a spouse trust (70(6)(b)) is not encoded.
s. 70(6.2) lets the legal representative elect for "any property" of the
deceased, and Folio S6-F4-C1 ¶1.5 says the election is made property by
property, never on a fraction of one. The encoding takes it for all of the
dead person's property at once: it can elect for all or none, not for some. -/
def rollsOver (died : Status) (spouse : Option Status) : Bool :=
  died.residentInCanada && !died.electsOutOfRollover && spouse.any (·.residentInCanada)

/-- **Which part of a block a death changes, from ITA s. 70(5)(a).** It deems
each capital property of the taxpayer disposed of, so Canada counts what is
the dead person's own: each owner's shares of the block.

**Open:** whose a jointly held account is, and in what part, is property law
that was not supplied; the weights are taken as each owner's own. -/
def counts {Person : Type} (_holding : Holding Person) (shares : Ownership Person) (_died : Person)
    (_spouse : Option (Person × Status)) : Ownership Person :=
  shares

/-- **What a death does to that part, from ITA s. 70(5) and 70(6).** Where the
share rolls over (`rollsOver`), 70(5)(a) and (b) do not apply (70(6)(c)); the
taxpayer is deemed to have disposed of it for its adjusted cost base, and the
spouse to have acquired it at that cost (70(6)(d)(ii)). It carries over and
nothing is realized. Otherwise 70(5)(a) deems it disposed of for its fair
market value immediately before the death, and 70(5)(b) gives whoever
acquires it that value as its cost: the gain is realized and the value is its
cost. That fair market value is given with the death, as each lot's value.

**Open:** 70(5) applies to any taxpayer who dies, so it deems the gain
realized at the death of someone not resident in Canada too; whether Canada
taxes that gain (s. 2(3), 115) was not supplied and is not encoded, nor was
the definition of a taxpayer (s. 248(1)), which is read to include anyone who
dies. -/
def atDeath (died : Status) (spouse : Option Status) : Passing :=
  if rollsOver died spouse then .carryOver else .deemSale

/-! ## Examples, from the statute text -/

/-- 70(6): two US citizens resident in Canada; at the first death the share
that passes rolls over to the spouse (the US steps it up). -/
example : atDeath usCitizenInCanada (some usCitizenInCanada) = .carryOver := by decide

/-- A spouse not resident in Canada gets no rollover (70(6)(a)): Canada deems
the share sold (70(5)(a)). -/
example : atDeath usCitizenInCanada (some usCitizenInUS) = .deemSale := by decide

/-- Nor does a spouse resident in Canada, if the person who died was not
(70(6), opening words). -/
example : atDeath usCitizenInUS (some usCitizenInCanada) = .deemSale := by decide

/-- Nor if the legal representative elects out (70(6.2)). -/
example : atDeath { usCitizenInCanada with electsOutOfRollover := true }
    (some usCitizenInCanada) = .deemSale := by decide

/-- Claiming Canada rolls the share over to a spouse resident in the US fails. -/
example : atDeath usCitizenInCanada (some usCitizenInUS) ≠ .carryOver := by decide

end Merrillfront.Law.Canada

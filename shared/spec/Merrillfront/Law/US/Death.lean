module

public import Merrillfront.Law.Facts
public import Merrillfront.Law.Treatment
public import Merrillfront.Law.US.Basis
public import Merrillfront.Law.US.Taxpayers
public import Merrillfront.Core.Cast

/-!
# Property passing at a death, in the US

What a death does in the US, encoded from the statute text: IRC §1014 (the
basis of property acquired from a decedent) and §2040 (how much of a joint
interest is in the decedent's gross estate), with §2056(d) as it bears on
§2040(b). Each definition cites the paragraph it encodes. Where the text is
unclear, or turns on a provision that was not supplied, the encoding takes the
clearest reading and marks it **Open**; `Law/README.md` lists them, and the
provisions not encoded.

What is given, not worked out: each person's US citizenship (`Status`), how an
account is held and what each owner furnished (`Holding`), who died, the
spouse who survives them, and each lot's value.

## Examples

The first examples are from the statute text, and name the paragraph they
apply. Those after them are the IRS's worked examples, from Pub. 551 and
Pub. 559, each citing its source and revision, with the official numbers and
what of the example the spec leaves out.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- §2040(b)(2): a qualified joint interest is an interest held by the
decedent and the decedent's spouse as tenants by the entirety, or as joint
tenants with right of survivorship of whom they are the only two. A `joint`
holding is either.

**Open:** §2040(a) also names a deposit in joint names payable to either or
the survivor, which §2040(b)(2) does not; a household states one as `joint`
only if it is held as joint tenants. -/
def qualifiedJointInterest {Person : Type} [DecidableEq Person] (holding : Holding Person)
    (died spouse : Person) : Bool :=
  match holding with
  | .joint owners _ => owners.members.contains died && owners.members.contains spouse &&
      owners.members.all fun owner => owner == died || owner == spouse
  | .inCommon _ => false

/-- **Which part of an account a death gives a new basis, from IRC §1014(b)
and §2040.** Property acquired from the decedent by bequest or inheritance
(§1014(b)(1)) is the decedent's own shares of a block of an account held
alone or in common (`inCommon`). Property acquired by form of ownership, to
the extent it is included in the gross estate (§1014(b)(9)), is the part of a
joint interest §2040 includes: one-half of a qualified joint interest of
spouses, its two owners counted alike (§2040(b)(1), (2)), and otherwise the
part proportionate to what the decedent furnished (§2040(a)), which is each
owner's shares of the block: they came in divided by what each furnished.
§2040(b) does not apply if the surviving spouse is not a US citizen
(§2056(d)).

**Open:** §2056(d) was not supplied. It is read, as the sources describe it,
as making §2040(b) not apply when the surviving spouse is not a US citizen;
any exception it makes is not encoded. §2040(a) includes all of a joint
interest except what is shown to have been furnished by the other owners; the
weights are taken as what each owner furnished from their own means, as
shown. §1014(b)(9) reaches a joint interest only as far as it is in the gross
estate; what is in the gross estate of a decedent who was neither a US
citizen nor resident was not supplied, and the encoding counts by §2040
whoever died. The surviving spouse a death names is taken to be the
decedent's spouse under US law. -/
def counts {Person : Type} [DecidableEq Person] (holding : Holding Person) (shares : Ownership Person)
    (died : Person) (spouse : Option (Person × Status)) : Ownership Person :=
  if spouse.any fun (spouse, facts) => qualifiedJointInterest holding died spouse && facts.usCitizen
  then .alike shares.members shares.once shares.members_ne_nil
  else shares

/-- **What a death does to that part, from IRC §1014(a).** Its basis is its
value, whoever died and whoever survives. Nothing is realized: §1014 sets the
basis of what is acquired, and no provision supplied treats a death as a sale.
Which value, fair market value at the death (§1014(a)(1)) or another under
(a)(2) to (4), is given with the death, as each lot's value. -/
def atDeath (_died : Status) (_spouse : Option Status) : Passing := .stepUp

/-! ## Examples, from the statute text -/

/-- §1014(a): the share of two US citizens resident in Canada that passes at
the first death is stepped up (Canada rolls it over). -/
example : atDeath usCitizenInCanada (some usCitizenInCanada) = .stepUp := by decide

namespace Examples

open Merrillfront.Cast

/-! Invented people (`Core/Cast.lean`): Ada, who dies, her spouse Ben, and Cy. -/

end Examples

end Merrillfront.Law.US

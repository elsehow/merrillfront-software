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

/-- **One-half of spouses' joint interest** (§2040(b)(1), (2)): of a joint holding of the decedent and a
surviving spouse who is a US citizen, the count gives the decedent one weight in two of a block both are
listed owners of, whatever each furnished and however many shares it has. -/
theorem counts_half {Person : Type} [DecidableEq Person] (holding : Holding Person) (shares : Ownership Person)
    (died spouse : Person) (facts : Status) (citizen : facts.usCitizen = true)
    (joint : qualifiedJointInterest holding died spouse = true)
    (listed : shares.members = [died, spouse] ∨ shares.members = [spouse, died]) (ne : died ≠ spouse) :
    2 * (counts holding shares died (some (spouse, facts))).weightOf died =
      (counts holding shares died (some (spouse, facts))).total := by
  have e : counts holding shares died (some (spouse, facts)) =
      .alike shares.members shares.once shares.members_ne_nil := by
    simp [counts, joint, citizen]
  rw [e]
  rcases listed with l | l <;>
    simp [Ownership.alike, Ownership.weightOf, Ownership.total, l, Ownership.amountOf, Ne.symm ne]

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

/-- §1014(a): the US steps up whoever died, and whoever survives. -/
example : atDeath usCitizenInUS none = .stepUp ∧
    atDeath usCitizenInCanada (some nonCitizenInCanada) = .stepUp := by decide

namespace Examples

open Merrillfront.Cast

/-! Invented people (`Core/Cast.lean`): Ada, who dies, her spouse Ben, and Cy. -/

/-- A joint account of the spouses that Ben furnished all of: §2040(b)(1)
still counts half as Ada's (Canada counts none of it hers). -/
def bensAll : Holding Person := .joint ⟨[(.ada, 0), (.ben, 1)], by decide, by decide⟩ (by decide)

example : (counts bensAll bensAll.ownership .ada (some (.ben, usCitizenInCanada))).owners
    = [(.ada, 1), (.ben, 1)] := by decide

/-- A joint account Cy holds too is not one of which the spouses are the only
joint tenants (§2040(b)(2)(B)): §2040(a) counts what each furnished. -/
def withCy : Ownership Person := ⟨[(.ada, 1), (.ben, 1), (.cy, 2)], by decide, by decide⟩

example : counts (.joint withCy (by decide)) withCy .ada (some (.ben, usCitizenInCanada)) = withCy := by
  decide

end Examples

/-! ## Examples, from official guidance

The IRS's worked examples of property passing at a death, run on the books
the US keeps: the property is bought as a few shares, divided among its
owners by what each paid, so each owner's record holds their part and its
cost; at the death the US's rule gives the shares it counts as the
decedent's their value (`TaxTreatment.atDeathOn`, from `counts` and
`atDeath`); then
the decedent's shares pass to whoever takes them, with their basis
(`Books.pass`). The survivor's basis is then read from their record.
Amounts are in cents, with the cents after the last `_`: `60_000_00` is
$60,000.00.

The examples do not say of what country anyone is a citizen, or where they
live. The US steps up whoever died, and §2040(b) needs a surviving spouse who
is a US citizen (§2056(d)), so each person is taken to be a US citizen
resident in the US (`usCitizenInUS`). Each example of a joint interest also
subtracts depreciation allowed before the death (§1014(b)(9), second
sentence), split by each owner's interest in the income under local law; the
spec has no depreciation, so each basis here is the example's before that
subtraction. -/

namespace Official

/-- The people of the IRS's examples. -/
inductive Person where
  | john
  | jim
  | fMaple
  | aMaple
  | dGilbert
  | jGilbert
  | you
  | yourSpouse
deriving DecidableEq, Repr

instance : FinEnum Person :=
  FinEnum.ofList [.john, .jim, .fMaple, .aMaple, .dGilbert, .jGilbert, .you, .yourSpouse] (by
    intro p; cases p <;> simp)

/-- The US's rules at a death, as this file encodes them. The property is held
in an ordinary account, which no rule here shelters; matching a loss, and
when tax is paid, are other files'. -/
def rules : TaxTreatment 2026 Person Wrapper Status Unit :=
  { standing := .enacted, rates := (), view := view, moment := moment, shelters := fun _ => false, pools, counts, atDeath,
    replacing := ⟨30, false⟩,
    paying := ⟨[], .mk true 4 30, false⟩ }

/-- The property, held as `holding`, bought as `shares` whole shares for `cost`, in
books the US alone keeps: one account, one security. -/
def bought (holding : Holding Person) (shares cost : ℕ) : Option (Books Unit Person Unit Unit Wrapper) :=
  ((Books.opening (fun _ => .ordinary) (fun _ => holding) (fun _ => 0) (fun _ => pools)).acquire () ()
    (Date.mk 2000 1 1) (shares * Share.unit) 0 (fun _ => cost)).map (·.1)

/-- `died`'s death, married to `spouse` if anyone, the property worth `price` a
share: the decedent's shares pass to `successors` at their cost, then the US's
rule steps up the cost of what its heirs hold, the lot's one formula. Gives `owner`'s basis afterwards. -/
def basisAfter (holding : Holding Person) (shares cost : ℕ) (died : Person) (spouse : Option Person)
    (successors : Ownership Person) (price : ℕ) (owner : Person) : Option ℕ :=
  let facts : Person → Facts Person Status := fun person =>
    ⟨person ≠ died, if person = died then spouse else none, usCitizenInUS⟩
  (bought holding shares cost).bind fun b =>
    (b.run [.pass () 0 died successors fun _ => none]).bind fun (mid, _) =>
      (mid.run ((rules.steppedOn b mid () facts died (fun _ => successors) (fun _ => price * Share.unit) id).map (·.1))).map
        fun (after, _) => ((after.records () owner).get (.lot () 0)).elim 0 (·.basis)

/-- IRS Pub. 551 (Rev. December 2025), "Inherited Property", "Property Held by
Surviving Tenant", Example: John and Jim hold business property as joint
tenants with right of survivorship, bought for $30,000, of which John
furnished two-thirds and Jim one-third: three shares, John's two and Jim's
one. -/
def johnAndJim : Holding Person :=
  .joint ⟨[(.john, 20_000_00), (.jim, 10_000_00)], by decide, by decide⟩ (by decide)

/-- At John's death the property is worth $60,000, "two-thirds of which is
includible in John's estate": §2040(a), by what each furnished (the example
does not make them spouses). Jim's basis is the "Interest Jim bought with his
own funds", $10,000, plus the "Interest Jim received on John's death", $40,000:
$50,000. Left out: the $6,000 of depreciation that takes it to $44,000. -/
example : basisAfter johnAndJim 3 30_000_00 .john none (.sole .jim) 20_000_00 .jim = some (10_000_00 + 40_000_00) := by
  decide

/-- The same example's variants: had Jim contributed nothing, all of it would
be in John's estate (§2040(a)), and Jim's basis would be the $60,000 value.
Had he also no interest in the income, the example's basis is that $60,000.
Where he had a half interest in the income, it is $54,000: left out is the
$6,000 of depreciation allocated to that half. -/
def johnPaidAll : Holding Person :=
  .joint ⟨[(.john, 30_000_00), (.jim, 0)], by decide, by decide⟩ (by decide)

example : basisAfter johnPaidAll 3 30_000_00 .john none (.sole .jim) 20_000_00 .jim = some 60_000_00 := by decide

/-- IRS Pub. 559 (2025), "Basis of Inherited Property", "Joint interest",
Example: the siblings F. Maple and A. Maple hold rental property as joint
tenants with right of survivorship, bought for $60,000, of which A paid $15,000
and F $45,000: four shares, F's three and A's one. -/
def maples : Holding Person :=
  .joint ⟨[(.fMaple, 45_000_00), (.aMaple, 15_000_00)], by decide, by decide⟩ (by decide)

/-- At F's death the property is worth $100,000. A's basis is "A. Maple's
original basis", $15,000, plus the "Interest acquired from F. Maple (3/4 of
$100,000)", $75,000: $90,000 (§2040(a); §1014(a)(1), (b)(9)). Left out: half
of the $20,000 of depreciation, which takes it to $80,000. -/
example : basisAfter maples 4 60_000_00 .fMaple none (.sole .aMaple) 25_000_00 .aMaple
    = some (15_000_00 + 75_000_00) := by
  decide

/-- IRS Pub. 559 (2025), "Basis of Inherited Property", "Qualified joint
interest", Example: D. Gilbert and J. Gilbert hold rental property as tenants
by the entirety, bought for $60,000, of which D paid $15,000 and J $45,000:
four shares, D's one and J's three. -/
def gilberts : Holding Person :=
  .joint ⟨[(.dGilbert, 15_000_00), (.jGilbert, 45_000_00)], by decide, by decide⟩ (by decide)

/-- At J's death the property is worth $100,000. One-half is in J's gross
estate whatever each paid (§2040(b)(1)): two of J's three shares take their
value, and the third passes at its cost. So D's basis is "One-half of cost
basis", $30,000, plus the "Interest acquired from J. Gilbert (½ of
$100,000)", $50,000: $80,000. Pub. 551 (Rev. December 2025), "Qualified Joint
Interest", adds that "it doesn't matter which spouse dies first": had D died,
D's one share and one of J's would take their value, and J's basis would be
the same. Left out: half of the $20,000 of depreciation, which takes it to
$70,000. -/
example : basisAfter gilberts 4 60_000_00 .jGilbert (some .dGilbert) (.sole .dGilbert) 25_000_00 .dGilbert
      = some (30_000_00 + 50_000_00) ∧
    basisAfter gilberts 4 60_000_00 .dGilbert (some .jGilbert) (.sole .jGilbert) 25_000_00 .jGilbert
      = some (30_000_00 + 50_000_00) := by
  decide

/-- Claiming D's basis is what counting by what each paid would give, as for
the Maples, $15,000 + $75,000, fails: a qualified joint interest is counted
half each. -/
example : basisAfter gilberts 4 60_000_00 .jGilbert (some .dGilbert) (.sole .dGilbert) 25_000_00 .dGilbert
    ≠ some (15_000_00 + 75_000_00) := by
  decide

/-- IRS Pub. 551 (Rev. December 2025), "Inherited Property", "Community
Property": spouses own community property with a basis of $80,000, worth
$100,000 when one dies, half of it includible in the decedent's estate. "The
basis of the other half to your spouse's heirs is also $50,000": the dead
spouse's half passes at its value (§1014(a)(1), (b)(1)). Held in common, half
each, as two shares, the dead spouse's share takes its $50,000 value.

Left out: the example's point, that the survivor's own half takes its value
too, $50,000 (§1014(b)(6)). The spec has no community property and does not
encode (b)(6); held in common, the survivor's half keeps its cost, $40,000,
so the survivor's basis in the whole is $90,000, not $100,000.
`Law/README.md` lists it as open. -/
def community : Holding Person :=
  .inCommon ⟨[(.you, 1), (.yourSpouse, 1)], by decide, by decide⟩

example : basisAfter community 2 80_000_00 .yourSpouse (some .you) (.sole .you) 50_000_00 .you
    = some (40_000_00 + 50_000_00) := by
  decide

end Official

end Merrillfront.Law.US

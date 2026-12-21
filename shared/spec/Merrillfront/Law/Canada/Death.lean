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
rollover to a spouse trust (70(6)(b)) has a separate property calculation
in `SpouseTrust.lean`.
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

/-- With no spouse, Canada deems the share sold, whoever died: 70(5) applies
to every taxpayer. -/
example : atDeath usCitizenInCanada none = .deemSale ∧
    atDeath usCitizenInUS none = .deemSale := by decide

/-- Claiming Canada rolls the share over to a spouse resident in the US fails. -/
example : atDeath usCitizenInCanada (some usCitizenInUS) ≠ .carryOver := by decide

namespace Examples

open Merrillfront.Cast

/-! Invented people (`Core/Cast.lean`): Ada, who dies, and her spouse Ben. -/

/-- A joint account of the spouses that Ben furnished all of: 70(5)(a) counts
none of it Ada's (the US counts half). -/
def bensAll : Holding Person := .joint ⟨[(.ada, 0), (.ben, 1)], by decide, by decide⟩ (by decide)

example : (counts bensAll bensAll.ownership .ada (some (.ben, usCitizenInCanada))).weightOf .ada = 0 := by
  decide

end Examples

/-! ## Examples, from official guidance

The CRA publishes almost no worked examples with numbers for a death. Guide
T4011 was cancelled in 2025, and the web pages that replace it have none. The
only ones are Examples 1 and 2 of Income Tax Folio S6-F4-C1, Testamentary
Spouse or Common-law Partner Trusts (effective March 17, 2023), which untaint
a spouse trust under s. 70(7). Of them the spec can check the deemed
disposition of 70(5)(a) and (b) on property the taxpayer held alone, run on
the books Canada keeps: the gain or loss before 70(7)(b)(iii) reduces any, and
the cost to whoever acquires it. Amounts are in cents, with the cents after
the last `_`: `410_000_00` is $410,000.00.

Left out of both examples: why the property is deemed disposed of, which is
that the legal representative lists it under 70(7) to untaint the trust; the
trust itself, so the property passes here to an heir; the reduction of the
designated share's gain or loss (70(7)(b)(iii)) and so the share's cost to the
trust; the mortgage on the land, which counts only in listing it (70(8)(a));
and the apartment building, depreciable property that rolls over to the trust
(70(6)(b), (d)(i)). -/

namespace Official

/-- The taxpayer of the folio's examples, who dies, and whoever acquires the
property. -/
inductive Person where
  | taxpayer
  | heir
deriving DecidableEq, Repr

instance : FinEnum Person := FinEnum.ofList [.taxpayer, .heir] (by intro p; cases p <;> simp)

/-- What the taxpayer holds: a share and vacant land. -/
inductive Asset where
  | share
  | land
deriving DecidableEq, Repr

/-- Canada's rules at a death, as this file encodes them. The property is held
in an ordinary account, which no rule here shelters; matching a loss, and
when tax is paid, are other files'. -/
def rules : TaxTreatment 2026 Person Wrapper Status Unit :=
  { standing := .enacted, rates := (), view := view, moment := moment, shelters := fun _ => false, pools, counts, atDeath,
    replacing := ⟨30, true⟩,
    paying := ⟨[], .mk true 4 30, false⟩ }

/-- The taxpayer's share and vacant land, held alone, at their adjusted cost
bases immediately before the death, in books Canada alone keeps. -/
def held (share : ℕ) : Option (Books Unit Person Unit Asset Wrapper) :=
  let opening := Books.opening (fun _ => .ordinary) (fun _ => .inCommon (.sole Person.taxpayer)) (fun _ => 0)
    (fun _ => pools)
  (opening.run [.acquire () .share (Date.mk 2000 1 1) Share.unit 0 (fun _ => share),
    .acquire () .land (Date.mk 2000 1 1) Share.unit 0 (fun _ => 300_000_00)]).map (·.1)

/-- The death, with no spouse, the share worth `shareValue` and the land
$410,000: Canada's rule deems each block sold, then each passes to the heir at that value.
Gives what the taxpayer realized and the heir's cost of the land. -/
def dies (share shareValue : ℕ) : Option (ℤ × Option Lot) :=
  (held share).bind fun b =>
    let price : Asset → ℕ := fun | .share => shareValue * Share.unit | .land => 410_000_00 * Share.unit
    (b.run ((rules.atDeathOn b () (fun _ => ⟨true, none, nonCitizenInCanada⟩) .taxpayer (fun _ => .sole .heir) price id
        (FinEnum.toList Person)).map (·.1) ++
      [0, 1].map fun slot => .pass () slot .taxpayer (.sole .heir) fun _ => none)).map
      fun (after, changes) => ((changes () .taxpayer).gain, (after.records () .heir).get (.pool .land))

/-- S6-F4-C1, Example 1, Step 4: the share and the vacant land are deemed
disposed of under 70(5) at their fair market values, $90,000 and $410,000, for
gains of $30,000 and $110,000, "$140,000" in all before any reduction. Step 7:
"By virtue of paragraph 70(5)(b), the cost to the trust of the vacant land is
equal to its FMV", $410,000. The land is the taxpayer's alone, so all of it is
counted (70(5)(a)). -/
example : dies 60_000_00 90_000_00 = some (30_000_00 + 110_000_00, some ⟨Share.unit, 410_000_00, by decide⟩) := by decide

/-- S6-F4-C1, Example 2: the same facts, but the share's adjusted cost base is
$160,000, so its deemed disposition at $90,000 is a capital loss of $70,000
before any reduction, beside the land's $110,000 gain. Left out: the
reduction to $38,889 and the share's cost to the trust, $121,111
(70(7)(b)(iii)). -/
example : (dies 160_000_00 90_000_00).map (·.1) = some (-70_000_00 + 110_000_00) := by decide

end Official

end Merrillfront.Law.Canada

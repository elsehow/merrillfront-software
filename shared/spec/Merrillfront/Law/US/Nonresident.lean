module

public import Merrillfront.Law.US.Rates

/-!
# A nonresident alien's schedule

What the US taxes a nonresident alien on at §1's rates, and at which of them.
Encoded from the statute text: IRC §§2(b), (d), 864(b), (c), 871(b) and
6013(a).

§2(d): for a nonresident alien, the taxes of §§1 and 55 "shall apply only as
provided by section 871 or 877". §871(b)(1): one "engaged in trade or business
within the United States during the taxable year shall be taxable as provided
in section 1 or 55 on his taxable income which is effectively connected" with
it. §864(b): that trade or business "includes the performance of personal
services within the United States at any time within the taxable year", but
not ((b)(1)) by a nonresident alien present for no more than 90 days in the
year whose compensation for them is no more than $3,000 in all, working for a
foreign employer or for a US person's office abroad. §864(c)(2) and (3): such
income from US sources is effectively connected where the trade or business
was a material factor in realizing it, as the services are in earning their
pay. So wages for work in the US are effectively connected, outside (b)(1),
and §871(a)(1)(A)'s 30% on "salaries, wages" applies "only to the extent the
amount so received is not effectively connected".

Which of §1's schedules: §6013(a)(1): "no joint return shall be made if either
the husband or wife at any time during the taxable year is a nonresident
alien", so a married nonresident alien files a separate return (§1(j)(2)(D)),
and an unmarried one is taxed as an unmarried individual (§1(j)(2)(C)): never
as a head of household (§2(b)(3)(A)). §63(c)(6)(B) gives them no standard
deduction.

* `nonresidentFiling`: the schedule a nonresident alien's effectively
  connected income is taxed at.

`Treaty/CanadaUS.lean` uses them for what the US would tax a resident of
Canada who is not a citizen (`CanadaUS.nonCitizenTax`).

**Not here:** §6013(g) and (h), elections that treat a nonresident alien
married to a citizen or resident as a resident for all of the year, so that
`nonresidentFiling` no longer applies and the couple may file jointly
(`US/Taxpayers.lean`, `Status.electsUSResidence`); §2(a)'s surviving spouse.
§861(a)(3) sources pay for work in the US outside it on the same three
conditions as (b)(1)'s, for a nonresident alien only; a citizen's pay is
sourced where the work is done (`CanadaUS.atHome`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The schedule a nonresident alien is taxed at, from §2(d), §871(b)(1) and
§6013(a)(1)**: a separate return's if married, an unmarried individual's if
not. -/
def nonresidentFiling (married : Bool) : Filing := if married then .separate else .other

end Merrillfront.Law.US

module

public import Merrillfront.Law.Facts

/-!
# Accounts Canada shelters

Which wrappers Canada shelters: a country taxes nothing in an account it
shelters as it happens. This is **our reading**, not yet encoded from the
statute text: ITA s. 146 (RRSPs), s. 146.2 (TFSAs), and a US IRA as a foreign
retirement arrangement (s. 248(1)). A 529 plan and an HSA are not sheltered.

A US employer's plan, a 401(k) or 403(b) or a governmental §457(b) plan, is
sheltered under the treaty: "A natural person who is a citizen or resident of
a Contracting State and a beneficiary of a trust ... that is a resident of
the other Contracting State, generally exempt from income taxation in that
other State and operated exclusively to provide pension or employee benefits
may elect to defer taxation in the first-mentioned State ... with respect to
any income accrued in the plan but not distributed by the plan, until such
time as and to the extent that a distribution is made" (Art. XVIII(7)). Each
plan's trust is exempt in the US (§402(a); §457(g)(2)(A)) and provides
retirement benefits. The General Note of 2007, ¶10(b), part of the treaty as
its Annex B, says which US plans are "qualifying retirement plans": "qualified
plans under section 401(a) of the Internal Revenue Code (including section
401(k) arrangements), individual retirement plans that are part of a
simplified employee pension plan that satisfies section 408(k), section
408(p) simple retirement accounts, section 403(a) qualified annuity plans,
section 403(b) plans, section 457(g) trusts providing benefits under section
457(b) plans, the Thrift Savings Fund (section 7701(j)), and any individual
retirement account under section 408(a) that is funded exclusively by
rollover contributions from one or more of the preceding plans", and any
identical or substantially similar later plan. So a 401(k), a 403(b) and a
governmental §457(b) plan, whose assets a §457(g) trust holds, are each named;
a §457(b) plan of a tax-exempt employer, which has no §457(g) trust, is not,
nor is an IRA but a SEP, a SIMPLE or one funded only by rollovers from the
named plans (a Roth IRA among them). **Our reading:** ¶10 defines the term
"for purposes of paragraph 15 of Article XVIII", which serves paragraphs 8
to 13, not 7; that the plans it names are also the trusts paragraph 7
describes, and that the member elects under it, Canada's competent authority
having prescribed no rules (Treasury's Technical Explanation (2007), Article
13), is ours. What is withdrawn is a superannuation or pension benefit
(s. 56(1)(a)(i)). An IRA is sheltered by our reading of s. 248(1), not by the
treaty.

## Examples

The examples are from our reading, except the last, from a CRA web page. No
official worked example with numbers says which accounts Canada shelters.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- Whether Canada shelters an account with this wrapper. **Our reading:** an
RRSP, a TFSA and a US IRA; not a 529 plan, an HSA or an ordinary account. A
401(k), 403(b) or governmental §457(b) plan, each a qualifying retirement
plan (General Note ¶10(b)), under the treaty's election (Art. XVIII(7)).

A Roth IRA from the treaty's text, on two conditions. It is a pension
(Art. XVIII(3)(b)); its owner may elect to defer Canadian tax on the income
accrued in it until it is distributed (Art. XVIII(7)); and a distribution that
the US would exclude from the income of a US resident is exempt in Canada
(Art. XVIII(1)), so in most cases none of it is taxed in Canada (Treasury's
Technical Explanation (2007), Article 13). Sheltered when the election is in
force and no contribution has been made to it while its owner was resident in
Canada. From such a contribution its accretions are no pension
(Art. XVIII(3)(b)) and are taxed in Canada as they accrue, the account split
into a frozen pension and a savings account (Technical Explanation); this
encoding does not split it, and reads such an account as not sheltered, the
frozen part included (a gap, `Law/README.md`). Without the election, the
accrued income is not deferred. -/
def shelters : Wrapper → Bool
  | .ordinary | .plan529 | .hsa => false
  | .rrsp | .tfsa | .ira | .elective | .governmental => true
  | .rothIra deferred contributed _ => deferred && !contributed

/-! ## Examples, from our reading -/

/-- A Roth IRA is sheltered under the election, while nothing is contributed in Canada. -/
example : shelters (.rothIra true false true) = true := by decide

/-- Without the election, or after a contribution made while resident, it is not. -/
example : shelters (.rothIra false false true) = false ∧ shelters (.rothIra true true true) = false := by decide

/-- A TFSA is sheltered in Canada (and not in the US). -/
example : shelters .tfsa = true := by decide

/-- An RRSP and an IRA are sheltered (as they are in the US). -/
example : shelters .rrsp ∧ shelters .ira := by decide

/-- A 529 plan and an HSA are not (the US shelters them). -/
example : shelters .plan529 = false ∧ shelters .hsa = false := by decide

/-- An ordinary account is not (nor is it in the US). -/
example : shelters .ordinary = false := by decide

/-- A 401(k) and a governmental §457(b) plan are, by the election of Art.
XVIII(7) (as they are in the US); the General Note's ¶10(b) names "section
401(k) arrangements" and "section 457(g) trusts providing benefits under
section 457(b) plans". -/
example : shelters .elective ∧ shelters .governmental := by decide

/-! ## Examples, from official guidance -/

/-- CRA, "Taxable capital gains on property, investments, and belongings"
(Prepare tax returns for someone who died; modified 2026-01-20),
"Investments": "Capital gains on investments made outside of a registered plan
or TFSA must be reported as part of the final return." So a death deems
nothing sold in an RRSP or a TFSA, and does in an ordinary account. The CRA's
TFSA page in the same series (modified 2023-05-25) says no income is reported
by the deceased for a TFSA. Its RRSP page says the value of an unmatured RRSP
is the deceased's income instead, unless it rolls over to the spouse; the spec
does not encode that (roadmap item 6 in the spec's README). The pages have no
numbers, and say nothing of a US IRA. -/
example : shelters .rrsp ∧ shelters .tfsa ∧ shelters .ordinary = false := by decide

end Merrillfront.Law.Canada

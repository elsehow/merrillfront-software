module

public import Merrillfront.Law.US.ForeignTaxCredit

/-!
# Retirement distributions in a US return

What part of a distribution from a retirement plan a US return includes in
gross income, and §72(t)'s additional tax on an early one. Encoded from the
statute text (IRC §§72, 402(a), 457 and 4974(c)) and Rev. Proc. 2014-55, with IRS
Pub. 575 (2025).

* `Plan`: what pays a distribution, carrying what its rule reads.
  - A plan described in §401(a), 403(a) or 403(b), such as a 401(k): its
    distributions are taxable "under section 72" (§402(a)). Amounts received
    before the annuity starting date recover the investment in the contract
    ratably: in the proportion of the investment to the account balance
    (§72(e)(8)(B), (e)(2)(B)).
  - An eligible deferred compensation plan of a governmental employer
    (§457(b), (e)(1)(A)): what it defers, and the income on it, is
    "includible in gross income only for the taxable year in which" it "is
    paid" (§457(a)(1)(A)). Nothing deferred was included, so there is no
    investment to recover: all of a distribution is included.
  - A Canadian retirement plan, an RRSP or RRIF, whose undistributed income a
    US citizen or resident has elected under Art. XVIII(7) of the treaty to
    defer (Rev. Proc. 2014-55 §4.02 treats an eligible individual as having
    elected): its distributions are included "in the manner provided under
    section 72" (§6). It is no trust of §72(e)(5)(D), so an amount not received
    as an annuity before the annuity starting date is income first, to the
    excess of the cash value over the investment (§72(e)(2)(B), (3)).
  - A Canadian social security benefit a US return includes as an annuity
    (`CanadaUS.benefit`; Pub. 915): all of it, as no investment is stated.
* `Distribution.excluded`, `.taxable`: the part not included, and the part
  included. The investment is never recovered past what remains of it
  (§72(b)(2)). What remains is the member's, carried from year
  to year beside the books; the return is told it.
* `Distribution.early`: §72(t)(1) adds 10 percent of the part
  included of an amount from a qualified retirement plan (§4974(c)): a §401(a),
  403(a) or 403(b) plan. Not a governmental §457(b) plan, which §4974(c) does
  not list, except for what was rolled into it from one ((t)(9); §457(a)(2):
  not stated), and not a Canadian plan. Nor on or after the day the employee
  attains age 59½ ((t)(2)(A)(i)). The other exceptions are not stated, so tax
  is never too low: a beneficiary's after a death ((A)(ii)), and one after
  separation from service at 55 ((A)(v)).

What is proved:

1. **A distribution never includes more than it pays** (`taxable_le`).
2. **No additional tax falls on an amount the return does not include**
   (`early_le`).

**Not encoded:** disability ((t)(2)(A)(iii)) and substantially equal periodic
payments ((A)(iv)), whose recapture ((t)(4)) needs the series over years; the
distributions of a designated Roth account (§402A(d)), in a 401(k), 403(b) or
§457(b) plan; a §457(b) plan's distribution of what was rolled into it from a
qualified retirement plan, which §72(t)(9) reaches; how an annuity recovers the
investment in its contract, by the simplified method for a qualified plan's
(§72(d)(1)) and by the general rule for any other's (§72(b)); and rollovers
(§402(c)), which are moves between accounts and include nothing.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What pays a distribution**, carrying what its rule reads. -/
inductive Plan where
  /-- A plan described in §401(a), 403(a) or 403(b) (§402(a); §72(e)(8)),
  `after` being the account balance after the distribution. -/
  | employer (after : ℕ)
  /-- An eligible deferred compensation plan of a governmental employer
  (§457(b), (e)(1)(A)): included when paid (§457(a)(1)(A)). -/
  | governmental
  /-- An RRSP or RRIF under Art. XVIII(7) (Rev. Proc. 2014-55 §6), `value`
  being its cash value immediately before the distribution. -/
  | canadian (value : ℕ)
  /-- A social security benefit of Canada that the return includes as an
  annuity (`CanadaUS.benefit`; Pub. 915: foreign benefits "are taxable as
  annuities, unless they are exempt from U.S. tax or treated as a U.S. social
  security benefit under a tax treaty"); or a pension that a US employer's plan
  pays for life (§§402(a), 72(a)(1)), to which no additional tax applies
  (§72(t)(2)(A)(iv)). **Our reading:** no investment in it, so all of it is
  included; what a member contributed is not stated. -/
  | benefit
deriving DecidableEq, Repr

/-- A distribution in a year: what pays it, the amount, the investment in the
contract that remains before it, whether they had attained age 59½
(§72(t)(2)(A)(i)), and, for the foreign tax credit, the category and source of
the part included, which the facts of the plan decide. §861(a)(3) sources
compensation for services where they were performed, which settles the part of
an employer plan's distribution that pays for them; the part that is the plan's
earnings is not settled by the text supplied (Pub. 514, Table 2: where the plan
is). So both are given. -/
structure Distribution where
  plan : Plan
  amount : ℕ
  investment : ℕ
  aged : Bool
  category : Category
  source : Source
deriving DecidableEq, Repr

namespace Distribution

/-- **The part of a distribution not included in gross income.** -/
def excluded (d : Distribution) : ℕ :=
  match d.plan with
  | .employer after => min d.investment (share d.amount d.investment (after + d.amount))
  | .canadian value => min d.investment (d.amount - min d.amount (value - d.investment))
  | .governmental | .benefit => 0

/-- **The part of a distribution included in gross income.** -/
def taxable (d : Distribution) : ℕ := d.amount - d.excluded

/-- **The part of a distribution §72(t)(1) adds 10 percent of**: all of the
part included, from a qualified retirement plan of §4974(c), before the day they
attain age 59½. -/
def early (d : Distribution) : ℕ :=
  match d.plan with
  | .employer _ => if d.aged then 0 else d.taxable
  | .governmental | .canadian _ | .benefit => 0

/-- **A distribution never includes more than it pays.** -/
theorem taxable_le (d : Distribution) : d.taxable ≤ d.amount := Nat.sub_le _ _

/-- **No additional tax falls on an amount the return does not include.** -/
theorem early_le (d : Distribution) : d.early ≤ d.taxable := by
  unfold early; split <;> [split <;> omega; omega; omega; omega]

end Distribution

/-- 10 percent, §72(t)(1). -/
def earlyRate : Rate := pct 10

end Merrillfront.Law.US

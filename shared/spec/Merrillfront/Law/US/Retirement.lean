module

public import Merrillfront.Law.US.ForeignTaxCredit

/-!
# Retirement distributions in a US return

What part of a distribution from a retirement plan a US return includes in
gross income, and §72(t)'s additional tax on an early one. Encoded from the
statute text (IRC §§72, 402(a), (g), 402A, 408(d), 408A(d), 414(v), 457 and
4974(c)), Treas. Reg. §§1.414(v)-1 and 1.414(v)-2 and Rev. Proc. 2014-55, with
the worked examples of IRS Pubs. 575 and 590-B (2025) and of the
regulations, and the limits of Notice 2025-67.

* `Plan`: what pays a distribution, carrying what its rule reads.
  - A plan described in §401(a), 403(a) or 403(b), such as a 401(k): its
    distributions are taxable "under section 72" (§402(a)). Amounts received
    as an annuity recover the investment in the contract by the simplified
    method (§72(d)(1)): so much of each monthly payment as does not exceed the
    investment over the number of anticipated payments of the table in
    (d)(1)(B)(iii) or (iv). Other amounts, before the annuity starting date,
    recover it ratably: in the proportion of the investment to the account
    balance (§72(e)(8)(B), (e)(2)(B)).
  - An eligible deferred compensation plan of a governmental employer
    (§457(b), (e)(1)(A)): what it defers, and the income on it, is
    "includible in gross income only for the taxable year in which" it "is
    paid" (§457(a)(1)(A)). Nothing deferred was included, so there is no
    investment to recover: all of a distribution is included. §72(d)'s
    simplified method is for a "qualified employer retirement plan", a plan
    of §4974(c)(1) to (3) ((d)(1)(G)), which a §457(b) plan is not.
  - A traditional IRA: "in the manner provided under section 72" (§408(d)(1)),
    all of the member's IRAs as one contract and all of a year's distributions
    as one, valued at the close of the year with the distributions added back
    ((d)(2)): ratably, as Form 8606 and Pub. 590-B's Worksheet 1-1 figure it.
  - A Roth IRA: a qualified distribution is not included (§408A(d)(1)); any
    other is first out of contributions ((d)(4)(B)), the investment, and the
    rest is included.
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
  (§72(b)(2), (d)(1)(B)(ii)). What remains is the member's, carried from year
  to year beside the books; the return is told it.
* `Exception`, `Distribution.early`: §72(t)(1) adds 10 percent of the part
  included of an amount from a qualified retirement plan (§4974(c)): a §401(a),
  403(a) or 403(b) plan, or an IRA, traditional or Roth (§408A(a)). Not a
  governmental §457(b) plan, which §4974(c) does not list, except for what was
  rolled into it from one ((t)(9); §457(a)(2): not stated), and not a
  Canadian plan. Of the exceptions in (t)(2),
  those a household of retirees meets: on or after the day the employee
  attains age 59½ ((A)(i)); to a beneficiary after the employee's death
  ((A)(ii)); after separation from service in or after the year they attain
  55, from a plan but not an IRA ((A)(v), (3)(A)); and an IRA's amount
  converted to a Roth IRA, which §408A(d)(3)(A)(ii) takes out of §72(t).
* `Deferring`, `Limits.deferralAt`: the two kinds of plan a member defers
  wages into before tax, and the most of a year's deferrals into each that is
  excluded from gross income: a 401(k)'s or 403(b)'s elective deferrals up
  to §402(g)(1)'s limit with the catch-up, unless the catch-up must be Roth
  (§414(v)(7)), and a governmental §457(b) plan's up to its own
  (`Return.lean` applies them). Designated Roth contributions are elective
  deferrals that are never excluded (§402A(a)(1)); the excess over the limit
  falls on them first, so they never change what is (`roth_excess`).

What is proved:

1. **A distribution never includes more than it pays, and never recovers more
   of the investment than remains** (`taxable_le`, `excluded_le`).
2. **A qualified Roth distribution adds nothing**: it includes nothing and
   bears no additional tax (`taxable_qualifiedRoth`, `early_qualifiedRoth`), so
   a return with one more is taxed exactly the same (`Return.lean`).
3. **No additional tax falls on an amount the return does not include**
   (`early_le`).
4. **A governmental §457(b) plan's distribution is included whole and bears
   no additional tax** (`governmental_taxable`, `governmental_early`).

**Not encoded:** disability ((t)(2)(A)(iii); §408A(d)(2)(A)(iii)) and
substantially equal periodic payments ((A)(iv)), whose recapture ((t)(4))
needs the series over years; a conversion's own five-year rule
(§408A(d)(3)(F)); the distribution of excess deferrals (§402(g)(2)); the
distributions of a designated Roth account (§402A(d)), in a 401(k), 403(b)
or §457(b) plan; a
§457(b) plan's distribution of what was rolled into it from a qualified
retirement plan, which §72(t)(9) reaches; the special catch-up of a §457(b)
plan's last three years before normal retirement age (§457(b)(3)); the
general rule for annuities outside a qualified plan (§72(b)), whose expected
return needs the actuarial tables; rollovers (§402(c), §408(d)(3)), which are
moves between accounts and include nothing; and qualified charitable
distributions (§408(d)(8)).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **How §72 recovers the investment in the contract from what a plan pays.** -/
inductive Recovery where
  /-- §72(e)(8)(B): ratably, in the proportion the investment bears to the
  account balance, `after` being the balance after the distribution. -/
  | ratably (after : ℕ)
  /-- §72(d)(1)(B): annuity payments, `months` of them in the year, each
  excluding up to the investment `cost` at the annuity starting date over the
  number of anticipated payments `anticipated` of the table. -/
  | monthly (cost anticipated months : ℕ)
deriving DecidableEq, Repr

/-- **What pays a distribution**, carrying what its rule reads. -/
inductive Plan where
  /-- A plan described in §401(a), 403(a) or 403(b) (§402(a); §72). -/
  | employer (recovery : Recovery)
  /-- An eligible deferred compensation plan of a governmental employer
  (§457(b), (e)(1)(A)): included when paid (§457(a)(1)(A)). -/
  | governmental
  /-- A traditional IRA (§408(d)(1), (2)), `after` being the value of all the
  member's IRAs at the close of the year. -/
  | ira (after : ℕ)
  /-- A Roth IRA (§408A(d)), and whether the distribution is a qualified one:
  made on or after the day the owner attains 59½, after their death, or on
  their disability, and not within five years of their first contribution
  ((d)(2)). -/
  | roth (qualified : Bool)
  /-- An RRSP or RRIF under Art. XVIII(7) (Rev. Proc. 2014-55 §6), `value`
  being its cash value immediately before the distribution. -/
  | canadian (value : ℕ)
  /-- A social security benefit of Canada that the return includes as an
  annuity (`CanadaUS.benefit`; Pub. 915: foreign benefits "are taxable as
  annuities, unless they are exempt from U.S. tax or treated as a U.S. social
  security benefit under a tax treaty"). **Our reading:** no investment in
  it, so all of it is included; what a member contributed is not stated. -/
  | benefit
deriving DecidableEq, Repr

/-- Why §72(t)(1) does not apply, of the reasons a household of retirees
meets. -/
inductive Exception where
  /-- (t)(2)(A)(i): made on or after the day the employee attains age 59½. -/
  | aged
  /-- (t)(2)(A)(ii): made to a beneficiary or the estate after the employee's
  death. -/
  | afterDeath
  /-- (t)(2)(A)(v): made to an employee after separation from service after
  attaining age 55. Not from an IRA ((t)(3)(A)). -/
  | separatedAt55
  /-- §408A(d)(3)(A)(ii): converted to a Roth IRA. -/
  | converted
deriving DecidableEq, Repr

/-- A distribution in a year: what pays it, the amount, the investment in the
contract that remains before it (on a Roth IRA, the contributions not yet
recovered), why §72(t) does not apply if it does not, and, for the foreign
tax credit, the category and source of the part included, which the facts
of the plan decide. §861(a)(3) sources compensation for services where they
were performed, which settles the part of an employer plan's distribution
that pays for them; the part that is the plan's earnings, and an IRA's, are
not settled by the text supplied (Pub. 514, Table 2: where the plan is). So
both are given. -/
structure Distribution where
  plan : Plan
  amount : ℕ
  investment : ℕ
  exception : Option Exception
  category : Category
  source : Source
deriving DecidableEq, Repr

/-- Whether §72(t)(1) reaches what pays it: a qualified retirement plan of
§4974(c): a plan of §401(a) with a trust exempt under §501(a), an annuity
plan of §403(a), an annuity contract of §403(b), or an individual retirement
account or annuity of §408(a), (b), which §408A(a) makes a Roth IRA. -/
def Plan.qualifiedRetirement : Plan → Bool
  | .employer _ | .ira _ | .roth _ => true
  | .governmental | .canadian _ | .benefit => false

/-- Whether an exception applies to what pays the distribution. -/
def Exception.applies : Exception → Plan → Bool
  | .separatedAt55, .ira _ | .separatedAt55, .roth _ => false
  | _, _ => true

namespace Distribution

/-- **The part of a distribution not included in gross income.** -/
def excluded (d : Distribution) : ℕ :=
  match d.plan with
  | .employer r =>
    min d.investment <| match r with
      | .ratably after => share d.amount d.investment (after + d.amount)
      | .monthly cost anticipated months => min d.amount (months * (cost / anticipated))
  | .ira after => min d.investment (share d.amount d.investment (after + d.amount))
  | .roth qualified => if qualified then d.amount else min d.amount d.investment
  | .canadian value => min d.investment (d.amount - min d.amount (value - d.investment))
  | .governmental | .benefit => 0

/-- **The part of a distribution included in gross income.** -/
def taxable (d : Distribution) : ℕ := d.amount - d.excluded

/-- **The part of a distribution §72(t)(1) adds 10 percent of**: all of the
part included, from a qualified retirement plan, unless an exception
applies. -/
def early (d : Distribution) : ℕ :=
  if d.plan.qualifiedRetirement && !(d.exception.any fun e => e.applies d.plan) then d.taxable else 0

/-- **A distribution never includes more than it pays.** -/
theorem taxable_le (d : Distribution) : d.taxable ≤ d.amount := Nat.sub_le _ _

/-- **A distribution never recovers more of the investment than remains**,
unless it is a qualified Roth distribution, which is excluded whole. -/
theorem excluded_le (d : Distribution) (notQualified : d.plan ≠ .roth true) : d.excluded ≤ d.investment := by
  unfold excluded
  split
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · rename_i q _
    cases q
    · exact Nat.min_le_right _ _
    · simp_all
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **No additional tax falls on an amount the return does not include.** -/
theorem early_le (d : Distribution) : d.early ≤ d.taxable := by
  unfold early; split <;> omega

/-- **A qualified Roth distribution includes nothing.** -/
theorem taxable_qualifiedRoth (d : Distribution) (roth : d.plan = .roth true) : d.taxable = 0 := by
  simp [taxable, excluded, roth]

/-- **A qualified Roth distribution bears no additional tax.** -/
theorem early_qualifiedRoth (d : Distribution) (roth : d.plan = .roth true) : d.early = 0 := by
  have := early_le d
  rw [taxable_qualifiedRoth d roth] at this
  omega

/-- **A governmental §457(b) plan's distribution is included whole**
(§457(a)(1)(A)). -/
theorem governmental_taxable (d : Distribution) (governmental : d.plan = .governmental) : d.taxable = d.amount := by
  simp [taxable, excluded, governmental]

/-- **A governmental §457(b) plan's distribution bears no additional tax**: it
is no qualified retirement plan of §4974(c). -/
theorem governmental_early (d : Distribution) (governmental : d.plan = .governmental) : d.early = 0 := by
  simp [early, governmental, Plan.qualifiedRetirement]

end Distribution

/-- 10 percent, §72(t)(1). -/
def earlyRate : Rate := pct 10

/-! ## Deferring wages -/

/-- **What a member defers wages into before tax**: a plan whose elective
deferrals §402(g) limits, a 401(k) or a 403(b) ((g)(3)(A), (C)), or a
governmental §457(b) plan, whose deferrals §457(b)(2) and (c) limit apart:
§402(g)(3) does not count them. -/
inductive Deferring where
  | elective
  | governmental
deriving DecidableEq, Repr

/-- **The most of a year's deferrals before tax into a kind of plan excluded
from gross income**, for a member of `age` at the close of the year whose
wages (§3121(a)) from the employer sponsoring the plan were `prior` the
preceding calendar year.

Elective deferrals are included "to the extent the amount of such deferrals
... exceeds the applicable dollar amount" (§402(g)(1)(A)). A catch-up
eligible participant's deferrals beyond it, up to the catch-up, are catch-up
contributions (§414(v)(1), (2), (5); §1.414(v)-1(a)(1), (c)), and excluded
too (§402(g)(1)(C) and §1.402(g)-2, not supplied, are read through
§1.414(v)-2(c)(3)(iii)(A)); one whose wages the preceding year
exceeded the threshold may make them only as designated Roth contributions
(§414(v)(7)(A); §1.414(v)-2(a)(2)), which are not excludable (§402A(a)(1)):
a deferral before tax beyond the limit is then an excess deferral
(§1.414(v)-2(c)(3)(iii)(A), and its Example 5), and none of it is excluded.

A governmental §457(b) plan's catch-up is not subject to §457(b)(2)'s limit
(§414(v)(3)(A)(i)), but what "may be deferred under subsection (a)" is still
at most the applicable dollar amount (§457(c)), which §457(e)(18) raises
only by "the lesser of any designated Roth contributions made by the
participant to the plan" and the catch-up: so the deferral excluded is never
raised, as a designated Roth contribution is included. -/
def Limits.deferralAt (l : Limits) : Deferring → (age prior : ℕ) → ℕ
  | .elective, age, prior => l.deferral + if l.rothCatchUp < prior then 0 else l.catchUpAt age
  | .governmental, _, _ => l.deferral

/-- **Designated Roth contributions never change what is excluded**
(§402(g)(1)(A); §402A(a)(1), (c)(2)). They are elective deferrals, so they
count toward the limit: the year's elective deferrals, `pretax + roth`, are
included to the extent they exceed it. But "the preceding sentence shall not
apply to the portion of such excess as does not exceed the designated Roth
contributions", which are not excludable and so are in gross income
already. What the limit adds to gross income is then what the deferrals
before tax exceed it by, whatever was designated Roth. -/
theorem roth_excess (limit pretax roth : ℕ) :
    pretax + roth - limit - min (pretax + roth - limit) roth = pretax - limit := by
  omega

/-! ## Examples, from Pubs. 575 and 590-B (2025) and Rev. Proc. 2014-55 -/

/-- An invented distribution from `plan`, of `amount`, with `investment`
remaining, and no exception. -/
def paid (plan : Plan) (amount investment : ℕ) (exception : Option Exception := none) : Distribution :=
  ⟨plan, amount, investment, exception, .general, .us⟩

/-- Pub. 575, Worksheet A, Bill Smith: a joint and survivor annuity from a
qualified plan starting January 1, 2025, $1,200 a month; his investment
$31,000; combined ages 130, so 310 anticipated payments (Table 2). Line 4,
$100; line 8, the $1,200 recovered tax free; line 9, $13,200 taxable. -/
example : let d := paid (.employer (.monthly 3100000 310 12)) 1440000 3100000
    d.excluded = 120000 ∧ d.taxable = 1320000 := by decide

/-- Pub. 575, "Exclusion limited to cost", Example 1: $100 a month excluded on a
cost of $12,000 ends after 120 months. In the year the last $600 is recovered,
$600 is excluded, and after it nothing. -/
example : (paid (.employer (.monthly 1200000 120 12)) 1440000 60000).excluded = 60000 ∧
    (paid (.employer (.monthly 1200000 120 12)) 1440000 0).taxable = 1440000 := by decide

/-- Pub. 575, "Distributions Before Annuity Starting Date From a Nonqualified
Plan", Example: a $7,000 distribution when the cash value is $16,000 and the
investment $10,000 is "allocated first to earnings, so you must include
$6,000"; "the remaining $1,000 ... is a tax-free return". The rule an RRSP's
distribution takes under Rev. Proc. 2014-55. -/
example : let d := paid (.canadian 1600000) 700000 1000000
    d.taxable = 600000 ∧ d.excluded = 100000 := by decide

/-- Rev. Proc. 2014-55, §7, Example: a US citizen resident in Canada with an
RRSP, treated as electing under Art. XVIII(7), who never included its income:
"the entire amount of each distribution will be subject to U.S. Federal
income tax". With no investment in the contract, an invented $20,000 is all
included, and bears no §72(t) tax. -/
example : let d := paid (.canadian 5000000) 2000000 0
    d.taxable = 2000000 ∧ d.early = 0 := by decide

/-- Pub. 590-B, Worksheet 1-1, Rose Green: basis $2,300 (lines 1 to 3), IRAs
worth $20,000 at the end of 2025, and $5,000 distributed for conversion:
$2,300/$25,000 of it, $460, is not taxable (line 8), and $4,540 is (line 9).
Converted, it bears no §72(t) tax. On Form 8606 her basis is $800, and $340
remains after the $460 (line 14). -/
example : let d := paid (.ira 2000000) 500000 230000 (some .converted)
    d.excluded = 46000 ∧ d.taxable = 454000 ∧ d.early = 0 ∧ 80000 - d.excluded = 34000 := by decide

/-- On invented figures: $10,000 from a traditional IRA with no basis, before
59½, is all included, and §72(t) adds $1,000. At 59½ it adds nothing; and
leaving a job at 55 excepts a 401(k)'s distribution but not an IRA's. -/
example : (paid (.ira 0) 1000000 0).early = 1000000 ∧ earlyRate.of 1000000 = 100000 ∧
    (paid (.ira 0) 1000000 0 (some .aged)).early = 0 ∧
    (paid (.employer (.ratably 0)) 1000000 0 (some .separatedAt55)).early = 0 ∧
    (paid (.ira 0) 1000000 0 (some .separatedAt55)).early = 1000000 := by decide

/-- On invented figures: a Roth IRA's nonqualified distribution of $10,000, with
$6,000 of contributions not yet recovered, includes $4,000, and before 59½
bears $400 of §72(t) tax; a qualified one includes nothing. A governmental
§457(b) plan's $10,000 before 59½ is included whole and bears no §72(t)
tax. -/
example : (paid (.roth false) 1000000 600000).taxable = 400000 ∧ (paid (.roth false) 1000000 600000).early = 400000 ∧
    (paid (.roth true) 1000000 0).taxable = 0 ∧ (paid .governmental 1000000 0).taxable = 1000000 ∧
    (paid .governmental 1000000 0).early = 0 := by decide

/-- Notice 2025-67, for 2026: a member of 55 excludes up to $24,500 of elective
deferrals and $8,000 of catch-up, $32,500, and up to $24,500 deferred under a
governmental §457(b) plan besides; at 61, $35,750 of elective deferrals. Paid
more than $150,000 in 2025 by the employer sponsoring the plan, they exclude
$24,500 at either age: the catch-up must be Roth. -/
example : rates2026.limits.deferralAt .elective 55 15000000 = 3250000 ∧
    rates2026.limits.deferralAt .governmental 55 0 = 2450000 ∧
    rates2026.limits.deferralAt .elective 61 0 = 3575000 ∧
    rates2026.limits.deferralAt .elective 55 15000001 = 2450000 ∧
    rates2026.limits.deferralAt .elective 61 20000000 = 2450000 := by decide

/-- §1.414(v)-1(h), Example 1: with a limit of $15,000 and a catch-up of
$5,000, Participant A, 55, defers $18,000: "the $3,000 is a catch-up
contribution", and all of it is within what is excluded. Section 414(v)(7)
did not apply in 2006, so no wages are given. -/
example : let l : Limits := ⟨1500000, 500000, 500000, 0, 0, 0⟩
    1800000 - l.deferral = 300000 ∧ 1800000 ≤ l.deferralAt .elective 55 0 := by decide

/-- §1.414(v)-2(d), on its assumed figures for 2027: a limit of $25,000, a
catch-up of $8,000 and a threshold of $155,000. Example 4: Participant C,
55, whose deferrals come from Employer G's pay, which was $35,000 in 2026,
is not required to designate any catch-up Roth, although Employer F paid
them $160,000: $33,000 is excludable. Example 5: Participant D, 55, paid
$156,000 in 2026, defers $30,000 before tax: the $5,000 over the limit had to
be Roth, and $25,000 is excludable. Example 6: the first $3,750 designated
Roth, then $26,250 before tax: $1,250 had to be Roth, which, uncorrected,
is what the limit adds to gross income (`roth_excess`). -/
example : let l : Limits := ⟨2500000, 800000, 800000, 15500000, 0, 0⟩
    l.deferralAt .elective 55 3500000 = 3300000 ∧
      3000000 - l.deferralAt .elective 55 15600000 = 500000 ∧
      2625000 - l.deferralAt .elective 55 15600000 = 125000 ∧
      2625000 + 375000 - l.deferral - min (2625000 + 375000 - l.deferral) 375000 = 125000 := by decide

end Merrillfront.Law.US

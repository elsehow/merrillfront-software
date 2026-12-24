module

public import Merrillfront.Law.US.MinimumTax
public import Merrillfront.Law.US.SocialSecurity
public import Merrillfront.Law.US.Retirement
public import Merrillfront.Law.US.NetInvestmentIncome
public import Merrillfront.Law.US.CapitalLoss

/-!
# A US return

A return's tax for a year from all of its members' income: IRC §61's gross
income, §62's adjusted gross income, §63's taxable income, §1's tax with
§1(h), the foreign tax credit (§§901, 904), the alternative minimum tax
(§§55 to 59), the net investment income tax (§1411) and §72(t)'s additional
tax. Encoded from the statute text, with the 2026 amounts of Rev. Proc.
2025-32 and Notice 2025-67, which are in the year's rates (`Rates`,
`rates2026`).

**Gross income** (§61(a)) by kind, each member's (`Received`): wages, interest,
dividends and gains, by where they arise (`Income`); of the dividends, the
qualified dividends §1(h)(11) taxes as net capital gain; retirement
distributions, of which the part §72 includes (`Retirement.lean`); and social
security benefits, of which the part §86 includes (`SocialSecurity.lean`).
Wages are compensation as paid, before what the member defers out of them
into a 401(k) or 403(b) or a governmental §457(b) plan; the return excludes
the deferrals before tax up to the year's limit for each kind of plan, at the
member's age and, for a catch-up, their wages the year before (§402(e)(3),
(g)(1); §414(v); §457(a)(1), (b)(2), (c); `Limits.deferralAt`). Designated
Roth contributions stay in wages (§402A(a)(1)). Each member reports a signed net for each
holding period. A joint return combines the members' gains and losses by
term, including their carryovers. After offsetting opposite signs, the
remaining short-term gain enters ordinary income and the remaining long-term
gain enters the preferential rate schedule (§§1(h), 1222).

**Adjusted gross income** (§62(a)) is gross income less the losses §1211(b)
allows against other income ((a)(3)) and the §219 deduction ((a)(7)): the
capital losses the gains do not absorb, up to $3,000 ($1,500 separately); the
IRA contributions each member deducts, up to their deductible
amount ($7,500 in 2026, and $1,100 more at 50: §219(b)(5)), and in all up to
the compensation the return includes (§219(b)(1)(B), and on a joint return
the spouses' together, (c)). **Taxable income** (§63(b)) is adjusted gross
income less the standard deduction ((b)(1)): the basic standard deduction,
$32,200 on a joint return and $16,100 otherwise in 2026 ((c)(2), (7); Rev.
Proc. 2025-32 §4.14), and $1,650 for each member who has attained 65 before
the close of the year, $2,050 if unmarried ((f)(1), (3)); and less the
deduction for personal exemptions ((b)(2)), which from 2018 is §151(d)(5)(C)'s
for seniors alone: $6,000 for each member who has attained 65 before the
close of the year, on a return that is not a married individual's separate
one, each reduced by 6 percent of modified adjusted gross income over
$75,000, or $150,000 on a joint return (`senior`).

**The tax** (`owed`, `Owed`): the regular tax, §1(j)(2)'s schedule for the
filing with §1(h) on the qualified dividends and gain (`gainsTax`); less the
foreign tax credit (`creditOn`), each basket's taxable income being its share
of the return's taxable income by gross income (the standard deduction is
apportioned ratably, Form 1116 line 3; Pub. 514, "Determining Taxable Income
From Sources Outside the United States"); plus §55(a)'s alternative minimum
tax, the tentative minimum tax less its own credit, taken against the
pre-credit tentative minimum tax (§59(a)(1)(A), (2)), over the regular tax
less the credit (§55(c)(1)), alternative minimum taxable income being
adjusted gross income, as neither the standard deduction nor §151's is
allowed (§56(b)(1)(D)); plus the NIIT on adjusted gross income and net
investment income, the capital loss §1211(b) allows taken off it (Form 8960,
line 5a); plus §72(t)'s 10 percent. The regular tax is §26(b)'s
regular tax liability, which leaves out §55's tax and §72(t)'s
((b)(2)(A), (C)): the tax §55(c)(1) compares the tentative minimum tax with.

**Capital losses carried** (§1212(b), `lossesOut`): what the year carries to
the next, each character's excess, with the lesser of the amount §1211(b)
allowed and adjusted taxable income (taxable income with that amount and the
§151 deduction added back, (b)(2)(B)) treated as a short-term gain
(`deemed`). A negative adjusted taxable income is read as nil: (2)(A) then
treats nothing as a gain (**our reading**).

A return is a grouping of members: the household's election, one joint return
or two separate ones for a married couple (§6013(a)), and one for anyone else.
A year's returns are assembled from what the household's run reported, with
each member's status read through the treatment's `view` (`Returns.lean`).

What is proved, for every year's amounts, filing and income:

1. **No member deducts or excludes more than the year's limits**
   (`Received.excluded_le`): the deferrals excluded at most each
   kind of plan's limit at the member's age and wages the year before, and at
   most what was deferred before tax.
2. **A carried loss is never used twice, and the year's deduction never
   exceeds its limit** (`Capital.allowed_le`): what the
   members carry in and lose in the year is what the gains absorb, what
   (2)(A) counts as deducted, and what is carried out.

**Not stated, and open** (the Law README): itemized deductions (§63(d), (e)),
and with them the deduction of foreign income taxes (`Relief.deduction`);
§§911, 931 and 933's exclusions, which §151(d)(5)(C)(iii)(II) adds back to
adjusted gross income; and a head of household. The treaty's
additional credit on US-source income (`CanadaUS.usCredit`) is `owed`'s
`treaty`, and the carried tax a year absorbs (`Carryover.lean`) is in its
`paid` (`Returns.lean`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-! ## A member's year -/

/-- **One member's year, as a US return reads it**: income of the credits'
kinds by where it arises, wages as compensation paid; the qualified dividends
among the dividends; what they deferred into each kind of plan before tax
out of their wages from each source (§402(g)(3); §457(a)), designated Roth
contributions not among them (§402A(a)(1)); the wages the
employer sponsoring their 401(k) or 403(b) paid them the preceding calendar
year (§414(v)(7)(A); §1.414(v)-2(a)(2), (b)(4)); the retirement
distributions, social security benefits (`CanadaUS.benefit` says which),
tax-exempt interest (§86(b)(2)(B)), the IRA contributions they would deduct
(§219(a)), and the age they attained before the year closed (§63(f);
§151(d)(5)(C)(ii); §219(b)(5)(B); §414(v)). -/
structure Received where
  income : Income
  qualified : Source → ℕ
  qualified_le : ∀ s, qualified s ≤ income.amount .dividends s
  deferred : Deferring → Source → ℕ := fun _ _ => 0
  deferred_le : ∀ s, deferred .elective s + deferred .governmental s ≤ income.amount .wages s := by
    intro; simp
  sponsorWages : ℕ := 0
  distributions : List Distribution
  benefits : ℕ
  exemptInterest : ℕ
  contribution : ℕ
  age : ℕ
  /-- The member's net capital loss realized in the year, in full, if their
  gains came to less than nothing. -/
  loss : ℕ := 0
  /-- The capital losses the member carries in (§1212(b)(1)). -/
  carried : Losses := .none
  /-- What the member gave in cash in the year to an organization of
  §170(b)(1)(A) (§170(p)). -/
  cash : ℕ := 0
  /-- The member's net §988 ordinary loss or gain. -/
  currencyLoss : ℕ := 0
  currencyGain : ℕ := 0
  currencyAbroad : Bool := false
  /-- The year's short-term result, separate from the long-term record. -/
  shortGain : ℕ := 0
  shortLoss : ℕ := 0
  gainAt : Source := .us

/-- What a return reads of its members, added up. -/
structure Totals where
  /-- Wages: the compensation §219 counts. -/
  wages : ℕ
  /-- Other income at §1's rates: interest, dividends that are not qualified,
  pensions and benefits given as included, and the part of retirement
  distributions included. -/
  ordinary : ℕ
  /-- Qualified dividends (§1(h)(11)). -/
  qualified : ℕ
  /-- Capital gains and losses, those carried in among the losses. -/
  capital : Capital
  benefits : ℕ
  exempt : ℕ
  contributions : ℕ
  /-- §1411(c): interest, dividends, gains, and the part of a Canadian
  plan's distribution included, which §1411(c)(5) does not exclude (**our
  reading**); the return takes off what the losses absorb of the gains and
  what §1211(b) allows of them against other income (`niitOn`). -/
  investment : ℕ
  /-- The part of distributions §72(t) reaches. -/
  early : ℕ
  /-- Members aged 65. -/
  aged : ℕ
  /-- Gross income other than benefits, by category and source. -/
  foreign : Category → Source → ℕ
  /-- The part of it §1(h) taxes, by category and source: qualified dividends and long-term gains. -/
  preferredIn : Category → Source → ℕ
  /-- Cash given to charities (§170(p)). -/
  cash : ℕ
  /-- Net ordinary currency losses (§988), separate from capital losses. -/
  currencyLoss : ℕ := 0
  /-- The capital losses from sources outside the US, those carried in among them (Treas. Reg.
  §1.865-2(a)(3)): all in passive income arising in Canada ((a)(5); `StockSales.foreignLoss`). -/
  foreignLoss : ℕ := 0
  /-- Passive income arising in Canada besides the gains of sales, before any loss: with `ownGain`, what
  a foreign loss reduces first (Treas. Reg. §1.904(b)-1(a)(3)). -/
  ownIncome : ℕ := 0
  /-- The gains of sales sourced in Canada, before any loss. -/
  ownGain : ℕ := 0

namespace Totals

def zero : Totals := ⟨0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0⟩

def add (t u : Totals) : Totals :=
  ⟨t.wages + u.wages, t.ordinary + u.ordinary, t.qualified + u.qualified, t.capital.add u.capital,
    t.benefits + u.benefits, t.exempt + u.exempt, t.contributions + u.contributions, t.investment + u.investment,
    t.early + u.early, t.aged + u.aged, fun c s => t.foreign c s + u.foreign c s,
    fun c s => t.preferredIn c s + u.preferredIn c s, t.cash + u.cash, t.currencyLoss + u.currencyLoss,
    t.foreignLoss + u.foreignLoss, t.ownIncome + u.ownIncome, t.ownGain + u.ownGain⟩

/-- **Adjusted net capital gain** (§1(h)(3)): qualified dividends and net
capital gain. -/
def preferred (t : Totals) : ℕ := t.qualified + t.capital.netGain

end Totals

/-- The sum of a list of amounts. -/
def sumOf {α : Type} (l : List α) (f : α → ℕ) : ℕ := (l.map f).sum

namespace Received

def qualifiedTotal (m : Received) : ℕ := sumOf Source.all m.qualified

/-- **The deferrals excluded from gross income** (§402(g)(1)(A); §457(a)(1),
(b)(2)), of what was deferred into a kind of plan out of wages from a source:
all of it while the year's deferrals into that kind are within the limit
(`Limits.deferralAt`), and otherwise its share of the limit, rounded down to a
cent. §402(g)(2)(A)(i) lets the member allocate an excess among the plans;
the share is **our reading** of how it falls on wages from each source. -/
def excludedAt (l : Limits) (m : Received) (k : Deferring) (s : Source) : ℕ :=
  min (m.deferred k s) (share (l.deferralAt k m.age m.sponsorWages) (m.deferred k s) (sumOf Source.all (m.deferred k)))

/-- The deferrals excluded out of wages from a source, of both kinds. -/
def excludedFrom (l : Limits) (m : Received) (s : Source) : ℕ :=
  m.excludedAt l .elective s + m.excludedAt l .governmental s

/-- Passive (Form 1116 instructions), sourced by tax home (§988(a)(3)(A)). -/
def currencyIn (m : Received) (c : Category) (s : Source) : ℕ :=
  if c = .passive ∧ s = (if m.currencyAbroad then .canada else .us) then m.currencyGain else 0

/-- **What one member's year adds to a return**, at the year's limits: wages
less the deferrals excluded, and the IRA contribution up to the deductible
amount (§219(b)(1)(A), (5)). -/
def totals (l : Limits) (m : Received) : Totals where
  wages := (m.income.sum fun k _ => k == .wages) - sumOf Source.all (m.excludedFrom l)
  ordinary := m.income.sum (fun k _ => k == .interest || k == .dividends || k == .pensions || k == .benefits) -
    m.qualifiedTotal +
    sumOf m.distributions Distribution.taxable + m.currencyGain
  qualified := m.qualifiedTotal
  capital := {
    longGain := m.income.sum (fun k _ => k == .gains)
    shortGain := m.shortGain
    short := m.carried.short + m.shortLoss
    long := m.loss + m.carried.long }
  benefits := m.benefits
  exempt := m.exemptInterest
  contributions := min m.contribution (l.iraAt m.age)
  investment := netInvestmentIncome m.income +
    (sumOf m.distributions fun d => match d.plan with | .canadian _ => d.taxable | _ => 0) + m.currencyGain + m.shortGain
  early := sumOf m.distributions Distribution.early
  aged := if 65 ≤ m.age then 1 else 0
  foreign c s := foreignIn m.income c s - (if c = .general then m.excludedFrom l s else 0) +
    (sumOf m.distributions fun d => if d.category = c ∧ d.source = s then d.taxable else 0) + m.currencyIn c s +
    (if c = .passive ∧ s = m.gainAt then m.shortGain else 0)
  preferredIn c s := if c = .passive then m.qualified s + m.income.sum (fun k s' => k == .gains && s' == s) else 0
  cash := m.cash
  currencyLoss := m.currencyLoss
  ownIncome := foreignIn m.income .passive .canada +
    (sumOf m.distributions fun d => if d.category = .passive ∧ d.source = .canada then d.taxable else 0) +
    m.currencyIn .passive .canada + (if m.gainAt = .canada then m.shortGain else 0)

/-- What a foreign loss reduces first, besides the gains of sales, is the return's passive income arising in
Canada (`Totals.foreign`), before any loss. -/
theorem totals_ownIncome (l : Limits) (m : Received) :
    (m.totals l).ownIncome = (m.totals l).foreign .passive .canada := by
  simp [totals, eq_comm]

/-- **No deferral is excluded past the year's limit for its kind of plan**, at
the member's age and wages the year before, nor past what was deferred
before tax. -/
theorem excluded_le (l : Limits) (m : Received) (k : Deferring) :
    sumOf Source.all (m.excludedAt l k) ≤ l.deferralAt k m.age m.sponsorWages ∧ ∀ s, m.excludedAt l k s ≤ m.deferred k s := by
  refine ⟨?_, fun s => Nat.min_le_left _ _⟩
  have := sum_share_le (l.deferralAt k m.age m.sponsorWages) (sumOf Source.all (m.deferred k)) (m.deferred k) Source.all le_rfl
  have := share_le (l.deferralAt k m.age m.sponsorWages) (sumOf Source.all (m.deferred k)) (sumOf Source.all (m.deferred k))
  have := Nat.min_le_right (m.deferred k .us)
    (share (l.deferralAt k m.age m.sponsorWages) (m.deferred k .us) (sumOf Source.all (m.deferred k)))
  have := Nat.min_le_right (m.deferred k .canada)
    (share (l.deferralAt k m.age m.sponsorWages) (m.deferred k .canada) (sumOf Source.all (m.deferred k)))
  have := Nat.min_le_right (m.deferred k .resourced)
    (share (l.deferralAt k m.age m.sponsorWages) (m.deferred k .resourced) (sumOf Source.all (m.deferred k)))
  simp only [sumOf, excludedAt, Source.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  omega

end Received

/-- **What a return reads of its members**: their years added up, at the
year's limits. -/
def totals (l : Limits) (members : List Received) : Totals :=
  (members.map (Received.totals l)).foldr Totals.add Totals.zero

theorem Totals.add_assoc (t u v : Totals) : (t.add u).add v = t.add (u.add v) := by
  simp only [Totals.add, Capital.add_assoc, Nat.add_assoc]

theorem Totals.zero_add (t : Totals) : Totals.zero.add t = t := by
  simp [Totals.add, Totals.zero, Capital.zero_add]

/-! ## Taxable income -/

section
variable (y : Rates) (filing : Filing) (t : Totals)

/-- §219(b)(1)(B), (c): the IRA deduction, up to the compensation included. -/
def deducted : ℕ := min t.contributions t.wages

/-- Gross income but for benefits, before the losses §1211(b) allows against
it, less the IRA deduction: wages, other income and adjusted net capital
gain. -/
def beforeLoss : ℕ := t.wages + t.ordinary + t.preferred + t.capital.ordinaryGain - deducted t

/-- Adjusted gross income without §86 (§86(b)(2)(A)): with the losses
allowed taken off, and read as nil if they exceed the rest (**our
reading**). -/
def withoutBenefits : ℕ := beforeLoss t - t.capital.allowed filing - t.currencyLoss

/-- §86: the benefits included. -/
def benefitsIncluded : ℕ := included filing (withoutBenefits filing t + t.exempt) t.benefits

/-- **Adjusted gross income**, from §62(a): with the losses §1211(b) allows
((a)(3)) taken off the benefits included too. -/
def agi : ℕ := beforeLoss t + benefitsIncluded filing t - t.capital.allowed filing - t.currencyLoss

/-- **The standard deduction**, from §63(c) and (f). -/
def standard : ℕ := y.basicDeduction filing + t.aged * y.agedDeduction filing

/-- §151(d)(5)(C)(iii)(I): where the deduction for seniors starts to phase
out. -/
def seniorFrom : Filing → ℕ
  | .joint => 15000000
  | _ => 7500000

/-- **The deduction for seniors, from §151(d)(5)(C)**: the year's amount for
each member who has attained 65 before the close of the year ((ii)), each
reduced, not below nil, by 6 percent of modified adjusted gross income over
$75,000, or $150,000 on a joint return ((iii)), rounded down to a cent; none
on a married individual's separate return ((v)). Modified adjusted gross
income adds back what §§911, 931 and 933 exclude, none of which the spec
states: it is adjusted gross income. Each member's social security number
is taken to be on the return ((iv)). The phase-out has §55(d)'s shape
(`Exemption.allowed`). -/
def senior : ℕ :=
  if filing = .separate then 0 else t.aged * (Exemption.mk y.senior (seniorFrom filing)).allowed (pct 6) (agi filing t)

/-- §170(p): $1,000, or $2,000 on a joint return. -/
def giftCap : Filing → ℕ
  | .joint => 200000
  | _ => 100000

/-- **The deduction for charitable contributions of an individual who does
not itemize** (§170(p); §63(b)(4)): the deduction §170 would allow if the only
contributions were those made in cash during the year to an organization of
§170(b)(1)(A), not supporting organizations or donor advised funds, without
regard to carryovers or the 0.5% floor: up to 60 percent of the contribution
base ((b)(1)(G)(i)), adjusted gross income ((b)(1)(H)); never more than $1,000,
or $2,000 on a joint return. -/
def charitable : ℕ := min (giftCap filing) (min t.cash ((pct 60).of (agi filing t)))

/-- **Taxable income**, from §63(b): less the standard deduction ((b)(1)),
the deduction for personal exemptions ((b)(2)), from 2018 the senior one
alone (§151(d)(5)(A), (C)), and §170(p)'s ((b)(4)). -/
def taxableIncome : ℕ := agi filing t - standard y filing t - senior y filing t - charitable filing t

/-- **§1212(b)(2)**: what is treated as a short-term capital gain in figuring
the carryover: the lesser of the amount §1211(b) allowed ((A)(i)) and
adjusted taxable income ((A)(ii)): taxable income with that amount and the
§151 deduction added back ((B)), so adjusted gross income before the losses,
less the standard deduction and §170(p)'s; negative, read as nil (**our
reading**). -/
def deemed : ℕ :=
  min (t.capital.allowed filing) (beforeLoss t + benefitsIncluded filing t - t.currencyLoss - standard y filing t - charitable filing t)

/-- **What the return carries out** (§1212(b)(1)). -/
def lossesOut : Losses := t.capital.carriedOut (deemed y filing t)

/-- Taxable income less the gain in it: where §1(h)'s bands start. -/
def regularBase : ℕ := taxableIncome y filing t - min t.preferred (taxableIncome y filing t)

/-- **The regular tax**, from §1 and §1(h). -/
def regularTax : ℕ := gainsTax (y.ordinary filing) (y.capitalGains filing) (taxableIncome y filing t) t.preferred

/-- §55(d)(2), last sentence: a separate return's increase. -/
def increase (agi : ℕ) : ℕ := if filing = .separate then (y.exemption filing).separate y.phaseOut agi else 0

/-- **Alternative minimum taxable income**: adjusted gross income less
§170(p)'s deduction, as neither the standard deduction nor §151's is allowed
(§56(b)(1)(D)) and no adjustment reaches §170's, with a separate
return's increase. -/
def amti : ℕ := agi filing t - charitable filing t + increase y filing (agi filing t - charitable filing t)

/-- **The taxable excess**, from §55(b)(1)(B). -/
def taxableExcess : ℕ := amti y filing t - (y.exemption filing).allowed y.phaseOut (amti y filing t)

/-- **The tentative minimum tax before its credit**, from §55(b)(1)(A), (b)(3). -/
def tentativeTax : ℕ :=
  tentative (y.minimum filing) (y.capitalGains filing) (taxableExcess y filing t) t.preferred (regularBase y filing t)

/-- **The NIIT**, on adjusted gross income (§1411(d)) and net investment
income, with the "net gain (to the extent taken into account in computing
taxable income)" of §1411(c)(1)(A)(iii) as the return takes it: the Form 8960
instructions (2025), "Line 5a", enter "the amount of net gain or loss from
the disposition of property" from "Form 1040 or 1040-SR, line 7a", the
capital gain or loss of the return, and their worksheet's line 2(i)(2) reads
the loss of it as "the amount allowed as a current deduction on Schedule D
(Form 1040), line 21". So the gains count net of what the losses absorb of
them, and the loss §1211(b) allows against other income comes off the rest of
the investment income, which the form totals with it ("gross investment
income (Form 8960, line 8)", the instructions' "Part II"); never below
nothing. The regulations the instructions cite (Treas. Reg. §1.1411-4,
"Lines 5a–5d" and "Line 5b") were not supplied. -/
def niitOn : ℕ := niit filing (agi filing t) (t.investment - t.capital.absorbed - t.capital.allowed filing - t.currencyLoss)

/-- §72(t)(1): 10 percent of the part reached. -/
def additional : ℕ := earlyRate.of t.early

/-- Gross income in a category from a source: benefits, which are income from
sources within the US (§861(a)(8)), are general category income there
(**our reading**: no foreign tax falls on them, so only the whole counts
them). -/
def grossIn (c : Category) (s : Source) : ℕ :=
  t.foreign c s + if c = .general ∧ s = .us then benefitsIncluded filing t else 0

/-- Gross income. -/
def gross : ℕ := sumOf groupings fun g => grossIn filing t g.1 g.2

/-- The part of `whole` a category's income from a source bears, by gross
income. -/
def bears (whole : ℕ) (c : Category) (s : Source) : ℕ := share whole (grossIn filing t c s) (gross filing t)

/-! ## The capital gain rate differential in the regular credit's limit

IRC §904(b)(2)(B), (b)(3)(E) and Treas. Reg. §1.904(b)-1(b), (c)(1)(i), (c)(2), (e) and (f). In a year
with a capital gain rate differential, the limit counts each basket's part of the return's capital gain
and qualified dividends at its §1(h) rate's share of §1's highest rate (`counted`), and the whole the
same way. A household eligible under (b)(3) is taken to elect out of it, as the regulation presumes
("shall be presumed to have elected not to apply"), whether or not adjusting would credit more; one not
eligible makes the adjustment.

Taxable income is apportioned among the baskets by gross income before the adjustment, as Form 1116
apportions deductions ("include those amounts without regard to any adjustments", instructions, line 3d);
the adjustment then comes off each basket's share (line 1a) and off the whole (line 18's worksheet).

A foreign capital loss is adjusted too, before §904(f)(5) spreads what is left of it (`withLoss`; (d),
(h)). A basket the adjustment of its gains and its share of deductions alone take below nothing is read
as nothing, where the law treats it as a separate limitation loss (§904(f)(5)). -/

/-- **The highest rate in effect under §1(h)**: 28 percent (§1(h)(1)(F)), whether or not the return has
gain taxed at it. -/
def highestGainRate : Rate := pct 28

/-- The adjusted net capital gain §1(h) taxes on the return: its qualified dividends and net capital
gain, up to its taxable income. -/
def preferredTaxed : ℕ := min t.preferred (taxableIncome y filing t)

/-- **A capital gain rate differential** (Treas. Reg. §1.904(b)-1(b)(2)(i); for qualified dividends
without a net capital gain, (e)(1)): taxable income besides the gain, and §1(h) taxing the gain at a
reduced rate, so that the stacked tax is below §1's rates on all of the taxable income. -/
def differential : Prop :=
  0 < regularBase y filing t ∧
    stacked (y.ordinary filing) (y.capitalGains filing) (regularBase y filing t) (preferredTaxed y filing t)
        (regularBase y filing t) <
      Schedule.owed (y.ordinary filing).bands (y.ordinary filing).top (taxableIncome y filing t)

instance : Decidable (differential y filing t) := by unfold differential; infer_instance

variable (pref : Category → Source → ℕ)

/-- **A basket's part of the return's capital gain and qualified dividends**, from `pref`, the gross
income in each category from each source that §1(h) taxes: the return's gain, after its losses, falls
on the baskets in proportion to it (Treas. Reg. §1.904(b)-1(a)(1)(ii)(A), "on a pro rata basis"), and
in each among the rate groups ratably ((f)(4)(ii)), rounded down to a cent. -/
def gainPart (c : Category) (s : Source) : ℕ :=
  share (preferredTaxed y filing t) (pref c s) (sumOf groupings fun g => pref g.1 g.2)

/-- The return's net capital gain and qualified dividends from sources outside the US. -/
def foreignPreferred : ℕ := (baskets.map fun b => gainPart y filing t pref b.1 b.2).sum

/-- How much of `part` of the gain the limit counts (`counted`, at the return's highest §1 rate,
§904(b)(3)(E)(ii)). -/
def countedPart (part : ℕ) : ℕ :=
  counted (y.ordinary filing).top (y.capitalGains filing) (regularBase y filing t) (preferredTaxed y filing t) part

/-- **Eligible to elect out, and so taken to** (Treas. Reg. §1.904(b)-1(b)(3), and (e)(2) for qualified
dividends): the highest §1 rate on taxable income less the gain is at most the highest rate in effect
under §1(h); the net capital gain and qualified dividends from sources outside the US are less than
$20,000; and, if the return is subject to the minimum tax, the rate on its taxable excess less the gain
is at most 26 percent. Subject to the minimum tax is **our reading**: the tentative minimum tax above
the regular tax, both before their credits, as §55(a) imposes the tax only to the extent of that excess.
§55 is not among the supplied texts; its text, or the Form 1116 instructions' reading of the condition,
would confirm it. -/
def electsOut : Prop :=
  rateAt (y.ordinary filing).bands (y.ordinary filing).top (regularBase y filing t - 1) ≤
      highestGainRate.millionths ∧
    foreignPreferred y filing t pref < 20_000_00 ∧
    (tentativeTax y filing t ≤ regularTax y filing t ∨
      rateAt (y.minimum filing).bands (y.minimum filing).top
          (taxableExcess y filing t - min t.preferred (taxableExcess y filing t) - 1) ≤ (pct 26).millionths)

instance : Decidable (electsOut y filing t pref) := by unfold electsOut; infer_instance

/-- **The limit adjusts the gain**: a capital gain rate differential, and not eligible to elect out. -/
def adjusts : Prop := differential y filing t ∧ ¬ electsOut y filing t pref

instance : Decidable (adjusts y filing t pref) := by unfold adjusts; infer_instance

/-- **The whole the regular credit's limit divides by** (§904(b)(2)(B)(ii); Treas. Reg.
§1.904(b)-1(c)(2)): taxable income with the gain counted as `counted` counts it. -/
def limitWhole : ℕ :=
  if adjusts y filing t pref then regularBase y filing t + countedPart y filing t (preferredTaxed y filing t)
  else taxableIncome y filing t

/-! ### A foreign capital loss

Treas. Reg. §1.904(b)-1(d) and (h). A net capital loss in a separate category is reduced by the rate
differential portion of the long-term gains it offsets, and nothing for the short-term gains it offsets;
only then is what the category cannot absorb of it a separate limitation loss, which §904(f)(5)(B)
spreads over the other categories by their adjusted incomes ((h)(1)(i)). The household's foreign losses
are all in passive income arising in Canada (`Totals.foreignLoss`), and `StockSales.allocate` has spread
the unadjusted loss over the baskets of `Totals.foreign`; `withLoss` puts the adjusted one in its place.

(d) reaches only a year with a net capital gain ((b)(1), (2); (f)(2)). Its gains then absorb every loss,
so §1211(b)'s limit suspends none.

The gains a loss offsets fall in rate groups in the proportions in which §1(h) taxes the return's net
capital gain and qualified dividends, all in one group if it taxes those at one rate ((f)(4)(ii)); the loss
uses the groups up highest rate first ((d)(2)(i), (iii); (f)(4)(iii)). **Our reading:** the paragraphs name
the rates of 2004, before the 20 percent rate, and (d)(2)(vi) carries their "principles" to any other: we
take the order as 20, then 15, then 0 percent. -/

/-- **Whether a foreign capital loss is adjusted** (Treas. Reg. §1.904(b)-1(b)(1), (2), (d)(1)): there is
one, and a net capital gain. -/
def lossApplies : Prop := 0 < t.foreignLoss ∧ 0 < t.capital.netGain

instance : Decidable (lossApplies t) := by unfold lossApplies; infer_instance

/-- **The long-term gain the foreign losses offset** (Treas. Reg. §1.904(b)-1(d)(2)): of the long-term
gains, what the return's losses absorb, short-term losses only after the short-term gains (§1222), up to
the foreign losses. `pref` is the qualified dividends and long-term gains before any loss. A return with
losses of both sources gives this to the foreign ones first, as (d)(2)(iii) disregards net US losses. -/
def lossOffset : ℕ := min t.foreignLoss ((sumOf groupings fun g => pref g.1 g.2) - t.preferred)

/-- **How much of the offset loss the limit does not count** (Treas. Reg. §1.904(b)-1(d)(1), (2)), for a
return whose gain `gain` lies on `below` in the schedule `rates`, at a highest rate `top`. The long-term
gains before the loss, `netGain` and the offset, are in the rate groups in the proportions of `gain`
((f)(4)(ii)), so the groups the loss uses, highest first, are the same share of them as the top `slice` is of
`gain`; the loss counts at that slice's average rate over `top`. Dividends are not among those gains: a
capital loss offsets none. -/
def lossUncounted (top : Rate) (rates : Schedule) (below gain : ℕ) : ℕ :=
  let offset := lossOffset t pref
  let slice := share gain offset (t.capital.netGain + offset)
  let tax := Schedule.owed rates.bands rates.top (below + gain) -
    Schedule.owed rates.bands rates.top (below + (gain - slice))
  offset - offset * tax / slice / top.millionths

/-- The uncounted part of a basket's gain, from the return's gain `gain`, of which the limit does not count
`uncounted`: the basket's share of the gain before the foreign losses' offset (Treas. Reg.
§1.904(b)-1(c)(1)(i), (d)(2)(v)). -/
def basketUncounted (gain uncounted : ℕ) (c : Category) (s : Source) : ℕ :=
  share (share (gain + lossOffset t pref) (pref c s) (sumOf groupings fun g => pref g.1 g.2)) uncounted gain

/-- The part of the foreign losses, unadjusted, that passive income arising in Canada did not absorb and
§904(f)(5) spread over the other baskets, in the measure in which they bear `whole`. -/
def lossSpread (whole : ℕ) : ℕ := share (t.foreignLoss - (t.ownIncome + t.ownGain)) whole (gross filing t)

/-- Another basket's adjusted income before the spread. -/
def beforeSpread (whole gain uncounted : ℕ) (c : Category) (s : Source) : ℕ :=
  bears filing t whole c s +
      share (lossSpread filing t whole) (bears filing t whole c s)
        (bears filing t whole .passive .resourced + bears filing t whole .general .canada +
          bears filing t whole .general .resourced) -
    basketUncounted t pref gain uncounted c s

/-- **What the adjusted loss leaves to spread** (Treas. Reg. §1.904(b)-1(h)(1)(i)): the loss that passive
income arising in Canada does not absorb, once the loss and that income's gains are adjusted. -/
def adjustedSpread (whole gain uncounted back : ℕ) : ℕ :=
  min (lossSpread filing t whole)
    (lossSpread filing t whole + basketUncounted t pref gain uncounted .passive .canada -
      (bears filing t whole .passive .canada + back))

/-- **A basket's income in a limit when a foreign capital loss is adjusted** (Treas. Reg. §1.904(b)-1(c)(1),
(d), (h); §904(f)(5)(B)), of a return's income `whole`, whose gain `gain` counts all but `uncounted` and
whose offset loss counts all but `back`.
No limit reads income arising in the US. -/
def withLoss (whole gain uncounted back : ℕ) : Category → Source → ℕ
  | c, .us => bears filing t whole c .us
  | .passive, .canada =>
    bears filing t whole .passive .canada + back -
      (lossSpread filing t whole + basketUncounted t pref gain uncounted .passive .canada)
  | c, s =>
    let before := beforeSpread filing t pref whole gain uncounted
    before c s - share (adjustedSpread filing t pref whole gain uncounted back) (before c s)
      (before .passive .resourced + before .general .canada + before .general .resourced)

/-- **A basket's taxable income in the regular credit's limit** (§904(b)(2)(B)(i); Treas. Reg.
§1.904(b)-1(c)(1)(i), (d)): its share of taxable income by gross income, less the part of its gain the
limit does not count, with a foreign capital loss adjusted the same way (`withLoss`). -/
def limitIncome (c : Category) (s : Source) : ℕ :=
  if adjusts y filing t pref ∧ lossApplies t then
    withLoss filing t pref (taxableIncome y filing t) (preferredTaxed y filing t)
      (preferredTaxed y filing t - countedPart y filing t (preferredTaxed y filing t))
      (lossUncounted t pref (y.ordinary filing).top (y.capitalGains filing) (regularBase y filing t)
        (preferredTaxed y filing t)) c s
  else if adjusts y filing t pref then
    bears filing t (taxableIncome y filing t) c s -
      (gainPart y filing t pref c s - countedPart y filing t (gainPart y filing t pref c s))
  else bears filing t (taxableIncome y filing t) c s

variable (paid : Category → Source → ℕ)

/-- **The regular tax's foreign tax credit** (§901(a), §904(a), (b)(2), (d)): each basket's foreign
taxes up to its share of the regular tax in the limit, in all no more than the regular tax, as the limit's
proportion is at most the whole of it (§904(a)). -/
def regularCredit : ℕ :=
  min (regularTax y filing t)
    (creditOn (regularTax y filing t) (limitWhole y filing t pref) (limitIncome y filing t pref) paid)

/-- **The credit never exceeds the regular tax.** -/
theorem regularCredit_le : regularCredit y filing t pref paid ≤ regularTax y filing t := Nat.min_le_left _ _

/-- **The limit on a separate limitation** (§904(a), (b)(2), (d)): its share of the regular tax in the
regular credit's limit, what its foreign taxes are credited up to and a carried tax is absorbed against
(§904(c)); none on income arising in the US. -/
def basketLimit (c : Category) (s : Source) : ℕ :=
  if s = .us then 0 else
    share (regularTax y filing t) (limitIncome y filing t t.preferredIn c s) (limitWhole y filing t t.preferredIn)

/-! ## The capital gain rate differential in the minimum tax's credit

IRC §59(a)(1) and the Form 6251 instructions (2025), "Line 8—Alternative Minimum Tax Foreign Tax Credit
(AMTFTC)": the credit is figured "using the same limitation rules that apply to the foreign tax credit for
regular tax purposes, but with AMT amounts". Foreign qualified dividends and capital gains are adjusted
"if: Line 38 of Form 6251 is smaller than line 39, and Line 17 of Form 6251 is greater than zero", that is
§1(h)'s rates lower the tentative minimum tax and the taxable excess has more than the gain in it
(`amtDifferential`), by "0.5357 if [they] are taxed at a rate of 15%, and by 0.7143 if they are taxed at a
rate of 20%", those at 0% left out: each counted at its rate's share of 28 percent, the minimum tax's
highest rate (`amtCountedPart`, `counted` at `(y.minimum filing).top`). The whole, AMT Form 1116 line 18,
is the alternative minimum taxable income (Form 6251, line 4) less the same uncounted parts ("AMT
Worksheet for Line 18": 0.4643 of the 15% group, 0.2857 of the 20%). There is no adjustment if the
household qualifies "for the adjustment exception" of the regular credit and "Line 17 of Form 6251 isn't
more than $239,100", the rate on the taxable excess less the gain at most 26 percent (`amtElectsOut`).

**The simplified limitation election** (§59(a)(3); the instructions' "Simplified Limitation Election")
would take the regular credit's net foreign income ("The amount on line 17 of your AMT Form 1116 will be
the same as the amount on line 17 of your regular tax Form 1116") over the minimum tax's whole. It "must
[be made] for the first tax year after 1997 for which you claim an AMTFTC. If you don't make the election
for that year, you may not make it for a later year. Once made, the election applies to all later tax
years and may be revoked only with IRS consent." Whether it was made is a fact of the household's
returns, shown by how their Form 6251 figured the foreign tax credit; it is taken not to have been made.
Without it the minimum tax's limit is the regular limit's rule on the minimum tax's amounts, the same
three steps at the minimum tax's schedule; with it the credit would mix the regular numerator with the
minimum tax's whole, a further rule, and bind every later year. The election changes one definition,
`amtLimitIncome`, which would be `limitIncome`. -/

/-- The adjusted net capital gain in the taxable excess, which §55(b)(3) taxes at §1(h)'s rates. -/
def amtGain : ℕ := min t.preferred (taxableExcess y filing t)

/-- **A capital gain rate differential in the minimum tax** (Form 6251 instructions, "Line 8"): taxable
excess besides the gain (line 17 above zero), and §1(h)'s rates lowering the tax on it (line 38 below
line 39). -/
def amtDifferential : Prop :=
  0 < taxableExcess y filing t - amtGain y filing t ∧
    stacked (y.minimum filing) (y.capitalGains filing) (taxableExcess y filing t - amtGain y filing t)
        (amtGain y filing t) (regularBase y filing t) <
      Schedule.owed (y.minimum filing).bands (y.minimum filing).top (taxableExcess y filing t)

instance : Decidable (amtDifferential y filing t) := by unfold amtDifferential; infer_instance

/-- A basket's part of the gain in the taxable excess, as `gainPart` divides the regular one. -/
def amtGainPart (c : Category) (s : Source) : ℕ :=
  share (amtGain y filing t) (pref c s) (sumOf groupings fun g => pref g.1 g.2)

/-- The gain in the taxable excess from sources outside the US. -/
def amtForeignPreferred : ℕ := (baskets.map fun b => amtGainPart y filing t pref b.1 b.2).sum

/-- How much of `part` of the gain the minimum tax's limit counts: at its rate's share of 28 percent. -/
def amtCountedPart (part : ℕ) : ℕ :=
  counted (y.minimum filing).top (y.capitalGains filing) (regularBase y filing t) (amtGain y filing t) part

/-- **Eligible to make no adjustment, and so taken to** (Form 6251 instructions, "Line 8" and "Step 4"):
the regular credit's adjustment exception, its gains as refigured for the minimum tax, and the rate on the
taxable excess less the gain at most 26 percent ("Line 17 ... isn't more than $239,100"). -/
def amtElectsOut : Prop :=
  rateAt (y.ordinary filing).bands (y.ordinary filing).top (regularBase y filing t - 1) ≤
      highestGainRate.millionths ∧
    amtForeignPreferred y filing t pref < 20_000_00 ∧
    rateAt (y.minimum filing).bands (y.minimum filing).top (taxableExcess y filing t - amtGain y filing t - 1) ≤
      (pct 26).millionths

instance : Decidable (amtElectsOut y filing t pref) := by unfold amtElectsOut; infer_instance

/-- **The minimum tax's limit adjusts the gain.** -/
def amtAdjusts : Prop := amtDifferential y filing t ∧ ¬ amtElectsOut y filing t pref

instance : Decidable (amtAdjusts y filing t pref) := by unfold amtAdjusts; infer_instance

/-- **The whole the minimum tax's limit divides by** (AMT Form 1116, line 18): alternative minimum taxable
income with the gain counted as `amtCountedPart` counts it. -/
def amtLimitWhole : ℕ :=
  if amtAdjusts y filing t pref then amti y filing t - (amtGain y filing t - amtCountedPart y filing t (amtGain y filing t))
  else amti y filing t

/-- **A basket's income in the minimum tax's limit** (AMT Form 1116, line 17): its share of alternative
minimum taxable income by gross income, less the part of its gain the limit does not count, with a
foreign capital loss adjusted at the minimum tax's own amounts (`withLoss`). Under the simplified
limitation election it would be the regular limit's, `limitIncome`. -/
def amtLimitIncome (c : Category) (s : Source) : ℕ :=
  if amtAdjusts y filing t pref ∧ lossApplies t then
    withLoss filing t pref (amti y filing t) (amtGain y filing t)
      (amtGain y filing t - amtCountedPart y filing t (amtGain y filing t))
      (lossUncounted t pref (y.minimum filing).top (y.capitalGains filing) (regularBase y filing t)
        (amtGain y filing t)) c s
  else if amtAdjusts y filing t pref then
    bears filing t (amti y filing t) c s -
      (amtGainPart y filing t pref c s - amtCountedPart y filing t (amtGainPart y filing t pref c s))
  else bears filing t (amti y filing t) c s

/-- **The minimum tax's foreign tax credit** (§59(a)): each basket's foreign taxes up to its share of
the tentative minimum tax in the minimum tax's limit, in all no more than the tentative minimum tax, as
`regularCredit` is no more than the regular tax. -/
def amtCredit : ℕ :=
  min (tentativeTax y filing t)
    (creditOn (tentativeTax y filing t) (amtLimitWhole y filing t pref) (amtLimitIncome y filing t pref) paid)

end

/-! ## The tax -/

/-- **A return's tax, in its parts.** -/
structure Owed where
  regular : ℕ
  credit : ℕ
  minimum : ℕ
  niit : ℕ
  additional : ℕ
deriving DecidableEq, Repr

/-- The tax owed: the regular tax less the credit, plus the rest. -/
def Owed.total (o : Owed) : ℕ := o.regular - o.credit + o.minimum + o.niit + o.additional

/-- **A return's tax for the year**, for the year's amounts `y`, the return's
`filing`, its members' years and the foreign income taxes `paid` on each
category's income from each source; and the treaty's additional credit on
income arising in the US, `treaty` (`CanadaUS.usCredit`; Pub. 514, worksheet
"Additional Foreign Tax Credit on U.S. Income"), credited after §904's against
the regular tax it leaves. **Open:** whether XXIV(6)'s re-sourcing reaches the
minimum tax's own credit is not stated; here it does not. -/
def owedOn (y : Rates) (filing : Filing) (t : Totals)
    (paid : Category → Source → ℕ) (treaty : ℕ := 0) : Owed :=
  let regular := regularTax y filing t
  let foreign := regularCredit y filing t t.preferredIn paid
  let credit := foreign + min treaty (regular - foreign)
  let minimumCredit := amtCredit y filing t t.preferredIn paid
  { regular, credit, minimum := (tentativeTax y filing t - minimumCredit) - (regular - credit),
    niit := niitOn filing t, additional := additional t }

/-- **No credit exceeds the regular tax**, the treaty's with §904's. -/
theorem creditOn_le_regular (y : Rates) (filing : Filing) (t : Totals)
    (paid : Category → Source → ℕ) (treaty : ℕ) :
    (owedOn y filing t paid treaty).credit ≤ (owedOn y filing t paid treaty).regular := by
  have := regularCredit_le y filing t t.preferredIn paid
  simp only [owedOn]
  omega

end Merrillfront.Law.US

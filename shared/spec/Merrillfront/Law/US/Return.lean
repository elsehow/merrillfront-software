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
2025-32, which are in the year's rates (`Rates`, `rates2026`).

**Gross income** (§61(a)) by kind, each member's (`Received`): wages, interest,
dividends and gains, by where they arise (`Income`); of the dividends, the
qualified dividends §1(h)(11) taxes as net capital gain; retirement
distributions, of which the part §72 includes (`Retirement.lean`); and social
security benefits, of which the part §86 includes (`SocialSecurity.lean`).
Each member's gains and losses are given apart, for each holding period. A
joint return combines the members' by term, with their carryovers. After
offsetting opposite signs, the
remaining short-term gain enters ordinary income and the remaining long-term
gain enters the preferential rate schedule (§§1(h), 1222).

**Adjusted gross income** (§62(a)) is gross income less the losses §1211(b)
allows against other income ((a)(3)): the capital losses the gains do not
absorb, up to $3,000 ($1,500 separately). **Taxable income** (§63(b)) is adjusted gross
income less the standard deduction ((b)(1)): the basic standard deduction,
$32,200 on a joint return and $16,100 otherwise in 2026 ((c)(2), (7); Rev.
Proc. 2025-32 §4.14), and $1,650 for each member who has attained 65 before
the close of the year, $2,050 if unmarried ((f)(1), (3)); and less the
deduction for personal exemptions ((b)(2)), which from 2018 is §151(d)(5)(C)'s
for seniors alone: $6,000 for each member who has attained 65 before the
close of the year, on a return that is not a married individual's separate
one, each reduced by 6 percent of modified adjusted gross income over
$75,000, or $150,000 on a joint return (`senior`).

**The tax** (`owedOn`, `Owed`): the regular tax, §1(j)(2)'s schedule for the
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

What is proved, for every year's amounts, filing and income: **no credit
exceeds the regular tax** (`creditOn_le_regular`).

**Not stated, and open** (the Law README): itemized deductions (§63(d), (e)),
and with them the deduction of foreign income taxes (§164(a)(3));
§§911, 931 and 933's exclusions, which §151(d)(5)(C)(iii)(II) adds back to
adjusted gross income; and a head of household. The treaty's
additional credit on US-source income (`CanadaUS.usCredit`) is `owedOn`'s
`treaty`, and the carried tax a year absorbs (`Carryover.lean`) is in its
`paid` (`Year.lean`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-! ## A member's year -/

/-- **One member's year, as a US return reads it**: income of the credits'
kinds by where it arises; the qualified dividends among the dividends; the
retirement distributions, social security benefits (`CanadaUS.benefit` says
which), and the age they attained before the year closed (§63(f);
§151(d)(5)(C)(ii)). -/
structure Received where
  income : Income
  qualified : Source → ℕ
  qualified_le : ∀ s, qualified s ≤ income.amount .dividends s
  distributions : List Distribution
  benefits : ℕ
  age : ℕ
  /-- The member's long-term capital losses of the year, in full; the
  long-term gains are among their income. -/
  loss : ℕ := 0
  /-- The capital losses the member carries in (§1212(b)(1)). -/
  carried : Losses := .none
  /-- What the member gave in cash in the year to an organization of
  §170(b)(1)(A) (§170(p)). -/
  cash : ℕ := 0
  /-- The member's net §988 ordinary loss or gain. -/
  currencyLoss : ℕ := 0
  currencyGain : ℕ := 0
  /-- Whether their tax home is in a foreign country (§911(d)(3)). -/
  abroad : Bool := false
  /-- Their short-term gains of the year, and their short-term losses. -/
  shortGain : ℕ := 0
  shortLoss : ℕ := 0

/-- What a return reads of its members, added up. -/
structure Totals where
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

def zero : Totals := ⟨0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0⟩

def add (t u : Totals) : Totals :=
  ⟨t.wages + u.wages, t.ordinary + u.ordinary, t.qualified + u.qualified, t.capital.add u.capital,
    t.benefits + u.benefits, t.investment + u.investment,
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

/-- Passive (Form 1116 instructions), sourced by tax home (§988(a)(3)(A)). -/
def currencyIn (m : Received) (c : Category) (s : Source) : ℕ :=
  if c = .passive ∧ s = (if m.abroad then .canada else .us) then m.currencyGain else 0

/-- **What one member's year adds to a return.** -/
def totals (m : Received) : Totals where
  wages := m.income.sum fun k _ => k == .wages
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
  investment := netInvestmentIncome m.income +
    (sumOf m.distributions fun d => match d.plan with | .canadian _ => d.taxable | _ => 0) + m.currencyGain + m.shortGain
  early := sumOf m.distributions Distribution.early
  aged := if 65 ≤ m.age then 1 else 0
  foreign c s := foreignIn m.income c s +
    (sumOf m.distributions fun d => if d.category = c ∧ d.source = s then d.taxable else 0) + m.currencyIn c s +
    (if c = .passive ∧ s = .us then m.shortGain else 0)
  preferredIn c s := if c = .passive then m.qualified s + m.income.sum (fun k s' => k == .gains && s' == s) else 0
  cash := m.cash
  currencyLoss := m.currencyLoss
  ownIncome := foreignIn m.income .passive .canada +
    (sumOf m.distributions fun d => if d.category = .passive ∧ d.source = .canada then d.taxable else 0) +
    m.currencyIn .passive .canada

/-- What a foreign loss reduces first, besides the gains of sales, is the return's passive income arising in
Canada (`Totals.foreign`), before any loss. -/
theorem totals_ownIncome (m : Received) : m.totals.ownIncome = m.totals.foreign .passive .canada := by
  simp [totals, eq_comm]

end Received

/-- **What a return reads of its members**: their years added up. -/
def totals (members : List Received) : Totals :=
  (members.map Received.totals).foldr Totals.add Totals.zero

theorem Totals.add_assoc (t u v : Totals) : (t.add u).add v = t.add (u.add v) := by
  simp only [Totals.add, Capital.add_assoc, Nat.add_assoc]

theorem Totals.zero_add (t : Totals) : Totals.zero.add t = t := by
  simp [Totals.add, Totals.zero, Capital.zero_add]

/-! ## Taxable income -/

section
variable (y : Rates) (filing : Filing) (t : Totals)

/-- Gross income but for benefits, before the losses §1211(b) allows against
it: wages, other income and adjusted net capital gain. -/
def beforeLoss : ℕ := t.wages + t.ordinary + t.preferred + t.capital.ordinaryGain

/-- Adjusted gross income without §86 (§86(b)(2)(A)): with the losses
allowed taken off, and read as nil if they exceed the rest (**our
reading**). -/
def withoutBenefits : ℕ := beforeLoss t - t.capital.allowed filing - t.currencyLoss

/-- §86: the benefits included. -/
def benefitsIncluded : ℕ := included filing (withoutBenefits filing t) t.benefits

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

/-! ## The limit on a credit

**One limit, on two taxes' credits**: the regular tax's (§904) and the minimum tax's (§59(a)(1)), which the
Form 6251 instructions (2025), "Line 8—Alternative Minimum Tax Foreign Tax Credit (AMTFTC)", figure "using
the same limitation rules that apply to the foreign tax credit for regular tax purposes, but with AMT
amounts". A `Limited` is a tax with its amounts, `Limited.regular` or `Limited.minimum`; the rest of this
section reads either.

In a year with a capital gain rate differential (IRC §904(b)(2)(B), (b)(3)(E); Treas. Reg. §1.904(b)-1(b),
(c)(1)(i), (c)(2), (e) and (f)), the limit counts each basket's part of the return's capital gain and
qualified dividends at its §1(h) rate's share of the tax's highest rate (`counted`), and the whole the same
way. A household eligible under (b)(3) is taken to elect out of it, as the regulation presumes ("shall be
presumed to have elected not to apply"), whether or not adjusting would credit more; one not eligible makes
the adjustment.

Income is apportioned among the baskets by gross income before the adjustment, as Form 1116 apportions
deductions ("include those amounts without regard to any adjustments", instructions, line 3d); the
adjustment then comes off each basket's share (line 1a) and off the whole (line 18's worksheet).

A foreign capital loss is adjusted too, before §904(f)(5) spreads what is left of it (`withLoss`; (d),
(h)). A basket the adjustment of its gains and its share of deductions alone take below nothing is read
as nothing, where the law treats it as a separate limitation loss (§904(f)(5)).

**The simplified limitation election** (§59(a)(3); the Form 6251 instructions' "Simplified Limitation
Election") would take the regular credit's net foreign income ("The amount on line 17 of your AMT Form 1116
will be the same as the amount on line 17 of your regular tax Form 1116") over the minimum tax's whole. It
"must [be made] for the first tax year after 1997 for which you claim an AMTFTC. If you don't make the
election for that year, you may not make it for a later year. Once made, the election applies to all later
tax years and may be revoked only with IRS consent." Whether it was made is a fact of the household's
returns, shown by how their Form 6251 figured the foreign tax credit; it is taken not to have been made.
With it, the minimum tax's credit would read the regular tax's `limitIncome`. -/

/-- **The highest rate in effect under §1(h)**: 28 percent (§1(h)(1)(F)), whether or not the return has
gain taxed at it. -/
def highestGainRate : Rate := pct 28

/-- How much of `part` of the gain `gain` a limit counts, for a tax with the schedule `rates` (`counted`). -/
def countedPart (rates : Schedule) (gain part : ℕ) : ℕ :=
  counted rates.top (y.capitalGains filing) (regularBase y filing t) gain part

/-- **A tax whose foreign tax credit is limited**, before that credit. -/
structure Limited where
  tax : ℕ
  /-- The income the baskets share. -/
  income : ℕ
  /-- What of it the tax is on. -/
  taxed : ℕ
  /-- The qualified dividends and net capital gain in that, which §1(h)'s rates tax. -/
  gain : ℕ
  /-- The tax's own rates, on the rest. The limit counts the gain over the highest of them. -/
  rates : Schedule
  /-- The income, with the gain in it as a limit that adjusts it counts it. -/
  adjusted : ℕ
  /-- Whether electing out turns on the minimum tax's rate too. -/
  subject : Bool

/-- **The regular tax** (§904(a), (b)(2)): on taxable income, its gain counted over the highest rate of §1
(§904(b)(3)(E)(ii)), and the whole with it (§904(b)(2)(B)(ii); Treas. Reg. §1.904(b)-1(c)(2)).

Electing out turns on the minimum tax's rate if the return is subject to that tax (Treas. Reg.
§1.904(b)-1(b)(3)). Subject to it is **our reading**: the tentative minimum tax above the regular tax, both
before their credits, as §55(a) imposes the tax only to the extent of that excess. §55 is not among the
supplied texts; its text, or the Form 1116 instructions' reading of the condition, would confirm it. -/
def Limited.regular : Limited :=
  let gain := min t.preferred (taxableIncome y filing t)
  { tax := regularTax y filing t, income := taxableIncome y filing t, taxed := taxableIncome y filing t, gain
    rates := y.ordinary filing
    adjusted := regularBase y filing t + countedPart y filing t (y.ordinary filing) gain gain
    subject := regularTax y filing t < tentativeTax y filing t }

/-- **The tentative minimum tax** (§59(a)(1)): its limit divides alternative minimum taxable income (Form
6251, line 4), and the tax is on the taxable excess, the gain in it at §1(h)'s rates (§55(b)(3)).

The Form 6251 instructions, "Line 8", adjust foreign qualified dividends and capital gains by "0.5357 if
[they] are taxed at a rate of 15%, and by 0.7143 if they are taxed at a rate of 20%", those at 0% left out:
each counted at its rate's share of 28 percent, the minimum tax's highest rate. The whole, AMT Form 1116
line 18, is less the same uncounted parts ("AMT Worksheet for Line 18": 0.4643 of the 15% group, 0.2857 of
the 20%). There is no adjustment if the household qualifies "for the adjustment exception" of the regular
credit and "Line 17 of Form 6251 isn't more than $239,100", the rate on the taxable excess less the gain at
most 26 percent, whether or not the minimum tax is owed. -/
def Limited.minimum : Limited :=
  let gain := min t.preferred (taxableExcess y filing t)
  { tax := tentativeTax y filing t, income := amti y filing t, taxed := taxableExcess y filing t, gain
    rates := y.minimum filing
    adjusted := amti y filing t - (gain - countedPart y filing t (y.minimum filing) gain gain)
    subject := true }

variable (l : Limited) (pref : Category → Source → ℕ)

/-- **A capital gain rate differential** (Treas. Reg. §1.904(b)-1(b)(2)(i); for qualified dividends
without a net capital gain, (e)(1)): income taxed besides the gain, and §1(h) taxing the gain at a reduced
rate, so that the stacked tax is below the tax's own rates on all of the income. For the minimum tax, "if:
Line 38 of Form 6251 is smaller than line 39, and Line 17 of Form 6251 is greater than zero". -/
def differential : Prop :=
  0 < l.taxed - l.gain ∧
    stacked l.rates (y.capitalGains filing) (l.taxed - l.gain) l.gain (regularBase y filing t) <
      Schedule.owed l.rates.bands l.rates.top l.taxed

instance : Decidable (differential y filing t l) := by unfold differential; infer_instance

/-- **A basket's part of the return's capital gain and qualified dividends**, from `pref`, the gross
income in each category from each source that §1(h) taxes: the return's gain, after its losses, falls
on the baskets in proportion to it (Treas. Reg. §1.904(b)-1(a)(1)(ii)(A), "on a pro rata basis"), and
in each among the rate groups ratably ((f)(4)(ii)), rounded down to a cent. -/
def gainPart (c : Category) (s : Source) : ℕ := share l.gain (pref c s) (sumOf groupings fun g => pref g.1 g.2)

/-- The return's net capital gain and qualified dividends from sources outside the US. -/
def foreignPreferred : ℕ := (baskets.map fun b => gainPart l pref b.1 b.2).sum

/-- **Eligible to elect out, and so taken to** (Treas. Reg. §1.904(b)-1(b)(3), and (e)(2) for qualified
dividends; for the minimum tax, the Form 6251 instructions, "Line 8" and "Step 4"): the highest §1 rate on
taxable income less the gain is at most the highest rate in effect under §1(h); the net capital gain and
qualified dividends from sources outside the US are less than $20,000; and, where it matters
(`Limited.subject`), the minimum tax's rate on its taxable excess less the gain is at most 26 percent. -/
def electsOut : Prop :=
  rateAt (y.ordinary filing).bands (y.ordinary filing).top (regularBase y filing t - 1) ≤
      highestGainRate.millionths ∧
    foreignPreferred l pref < 20_000_00 ∧
    (l.subject → rateAt (y.minimum filing).bands (y.minimum filing).top
      (taxableExcess y filing t - min t.preferred (taxableExcess y filing t) - 1) ≤ (pct 26).millionths)

instance : Decidable (electsOut y filing t l pref) := by unfold electsOut; infer_instance

/-- **The limit adjusts the gain**: a capital gain rate differential, and not eligible to elect out. -/
def adjusts : Prop := differential y filing t l ∧ ¬ electsOut y filing t l pref

instance : Decidable (adjusts y filing t l pref) := by unfold adjusts; infer_instance

/-- **The whole a limit divides by**: the income, or, if it adjusts the gain, the income with the gain so
counted. -/
def limitWhole : ℕ := if adjusts y filing t l pref then l.adjusted else l.income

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

/-- **A basket's income in a limit** (§904(b)(2)(B)(i); Treas. Reg. §1.904(b)-1(c)(1)(i), (d); AMT Form
1116, line 17): its share of the income by gross income, less the part of its gain the limit does not count,
with a foreign capital loss adjusted the same way (`withLoss`). -/
def limitIncome (c : Category) (s : Source) : ℕ :=
  let counts := countedPart y filing t l.rates l.gain
  if adjusts y filing t l pref ∧ lossApplies t then
    withLoss filing t pref l.income l.gain (l.gain - counts l.gain)
      (lossUncounted t pref l.rates.top (y.capitalGains filing) (regularBase y filing t) l.gain) c s
  else if adjusts y filing t l pref then
    bears filing t l.income c s - (gainPart l pref c s - counts (gainPart l pref c s))
  else bears filing t l.income c s

variable (paid : Category → Source → ℕ)

/-- **A tax's foreign tax credit** (§901(a), §904(a), (b)(2), (d); §59(a) for the minimum tax): each
basket's foreign taxes up to its share of the tax in the limit, in all no more than the tax, as the limit's
proportion is at most the whole of it (§904(a)). -/
def limitedCredit : ℕ :=
  min l.tax (creditOn l.tax (limitWhole y filing t l pref) (limitIncome y filing t l pref) paid)

/-- **The credit never exceeds the tax.** -/
theorem limitedCredit_le : limitedCredit y filing t l pref paid ≤ l.tax := Nat.min_le_left _ _

/-- **The limit on a separate limitation** (§904(a), (b)(2), (d)): its share of the regular tax in the
regular credit's limit, what its foreign taxes are credited up to and a carried tax is absorbed against
(§904(c)); none on income arising in the US. -/
def basketLimit (c : Category) (s : Source) : ℕ :=
  let l := Limited.regular y filing t
  if s = .us then 0 else share l.tax (limitIncome y filing t l t.preferredIn c s) (limitWhole y filing t l t.preferredIn)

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
  let foreign := limitedCredit y filing t (.regular y filing t) t.preferredIn paid
  let credit := foreign + min treaty (regular - foreign)
  let minimumCredit := limitedCredit y filing t (.minimum y filing t) t.preferredIn paid
  { regular, credit, minimum := (tentativeTax y filing t - minimumCredit) - (regular - credit),
    niit := niitOn filing t, additional := additional t }

/-- **No credit exceeds the regular tax**, the treaty's with §904's. -/
theorem creditOn_le_regular (y : Rates) (filing : Filing) (t : Totals)
    (paid : Category → Source → ℕ) (treaty : ℕ) :
    (owedOn y filing t paid treaty).credit ≤ (owedOn y filing t paid treaty).regular := by
  have : _ ≤ regularTax y filing t := limitedCredit_le y filing t (.regular y filing t) t.preferredIn paid
  simp only [owedOn]
  omega

end Merrillfront.Law.US

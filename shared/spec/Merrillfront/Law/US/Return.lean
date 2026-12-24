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

1. **A return's income is its members' added up** (`totals_append`): whether
   two spouses file one joint return or two separate ones changes only the
   computation (the filing's amounts), never what is read of each member.
2. **The tax is the sum of its parts** (`total_eq`): the regular tax less the
   credit, plus the minimum tax, the NIIT and the additional tax; and **no
   credit exceeds the tax it is taken against** (`credit_le_regular`,
   `amtCredit_le_tentative`), so none makes the tax negative.
3. **No credit reaches the NIIT, the additional tax or the regular tax beyond
   the separate limitations' limits** (`owed_ge`).
4. **More income never lowers the tax before credits** (`beforeCredits_mono`,
   `beforeCredits_more`): adding any income of any kind, wages, interest,
   dividends, gains, a distribution or benefits, to any member raises or
   keeps the regular tax, the tentative minimum tax, the NIIT and the
   additional tax, through §86's inclusion, the senior deduction's and the
   minimum tax's exemption phase-outs. A deduction lowers it: an IRA
   contribution, a deferral, or a member turning 65. After credits it is not
   proved: the credit's limits depend on the income too.
5. **A qualified Roth distribution changes nothing** (`owed_qualifiedRoth`).
6. **No member deducts or excludes more than the year's limits**
   (`deducted_le`, `Received.excluded_le`): the IRA deduction is at most the
   members' deductible amounts, and the deferrals excluded at most each
   kind of plan's limit at the member's age and wages the year before, and at
   most what was deferred before tax.
7. **A carried loss is never used twice, and the year's deduction never
   exceeds its limit** (`losses_conserve`, `Capital.allowed_le`): what the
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
contributions not among them (§402A(a)(1), `roth_excess`); the wages the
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

/-- **A return's income is its members' added up**: a joint return of two
spouses reads what their two separate returns read, together. -/
theorem totals_append (l : Limits) (a b : List Received) : totals l (a ++ b) = (totals l a).add (totals l b) := by
  induction a with
  | nil => simp [totals, Totals.zero_add]
  | cons m rest ih =>
    simp only [totals, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, Totals.add_assoc]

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

/-- **No return claims the deduction for seniors after 2028** in a year whose
law is assumed from a US treatment whose rates lapse as the US's do
(§151(d)(5)(C)(i); `assume_ends`). -/
theorem senior_ended {year : TaxYear} {Person Wrapper Status : Type}
    (tr : TaxTreatment year Person Wrapper Status Rates) (lapses : tr.lapse = Rates.inForce)
    (later : TaxYear) (assumption : String) (past : seniorThrough < later.year) (f : Filing) (u : Totals) :
    senior (tr.assume later assumption).rates f u = 0 := by
  have ended := (assume_ends tr lapses later assumption).1 past
  unfold senior
  split_ifs
  · rfl
  · simp [ended, Exemption.allowed]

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

/-- **Tax before credits**: the larger of the regular and the tentative
minimum tax, the NIIT and the additional tax. -/
def beforeCredits : ℕ := max (regularTax y filing t) (tentativeTax y filing t) + niitOn filing t + additional t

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

/-- Tax on the unadjusted sum of the members' receipts. -/
def owed (y : Rates) (filing : Filing) (members : List Received)
    (paid : Category → Source → ℕ) (treaty : ℕ := 0) : Owed :=
  owedOn y filing (totals y.limits members) paid treaty

section
variable (y : Rates) (filing : Filing) (t : Totals)

theorem bears_fits (whole : ℕ) :
    home (bears filing t whole) + (baskets.map fun b => bears filing t whole b.1 b.2).sum ≤ whole := by
  have := sum_share_le whole (gross filing t) (fun g : Category × Source => grossIn filing t g.1 g.2) groupings
    (by simp [gross, sumOf])
  have := share_le whole (gross filing t) (gross filing t)
  have : (groupings.map fun g => share whole (grossIn filing t g.1 g.2) (gross filing t)).sum
      = home (bears filing t whole) + (baskets.map fun b => bears filing t whole b.1 b.2).sum := by
    simp only [home, bears, groupings, baskets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  simp only [gross, sumOf] at *
  omega

end

/-- **Without a differential, or eligible to elect out, the limit is the one before**: taxable income,
apportioned by gross income. -/
theorem regularCredit_of_not_adjusts (y : Rates) (filing : Filing) (t : Totals)
    (pref paid : Category → Source → ℕ) (h : ¬ adjusts y filing t pref) :
    regularCredit y filing t pref paid =
      creditOn (regularTax y filing t) (taxableIncome y filing t) (bears filing t (taxableIncome y filing t)) paid := by
  have := (creditOn_le (regularTax y filing t) (taxableIncome y filing t) _ paid
    (bears_fits filing t (taxableIncome y filing t))).2
  have hw : limitWhole y filing t pref = taxableIncome y filing t := by simp [limitWhole, h]
  have hi : limitIncome y filing t pref = bears filing t (taxableIncome y filing t) := by
    funext c s; simp [limitIncome, h]
  simp only [regularCredit, hw, hi]
  omega

/-- **No credit exceeds the regular tax**, the treaty's with §904's. -/
theorem creditOn_le_regular (y : Rates) (filing : Filing) (t : Totals)
    (paid : Category → Source → ℕ) (treaty : ℕ) :
    (owedOn y filing t paid treaty).credit ≤ (owedOn y filing t paid treaty).regular := by
  have := regularCredit_le y filing t t.preferredIn paid
  simp only [owedOn]
  omega

theorem credit_le_regular (y : Rates) (filing : Filing) (members : List Received)
    (paid : Category → Source → ℕ) (treaty : ℕ) :
    (owed y filing members paid treaty).credit ≤ (owed y filing members paid treaty).regular :=
  creditOn_le_regular y filing (totals y.limits members) paid treaty

/-- **The minimum tax's credit never exceeds the tentative minimum tax.** -/
theorem amtCredit_le_tentative (y : Rates) (filing : Filing) (t : Totals)
    (pref paid : Category → Source → ℕ) :
    amtCredit y filing t pref paid ≤ tentativeTax y filing t := Nat.min_le_left _ _

/-- **The tax is the sum of its parts**: the larger of the regular tax and
the tentative minimum tax, each less its credit, plus the NIIT and the
additional tax. -/
theorem total_eq (y : Rates) (filing : Filing) (members : List Received)
    (paid : Category → Source → ℕ) :
    (owed y filing members paid).total
      = max (regularTax y filing (totals y.limits members) -
            regularCredit y filing (totals y.limits members) (totals y.limits members).preferredIn paid)
          (tentativeTax y filing (totals y.limits members) -
            amtCredit y filing (totals y.limits members) (totals y.limits members).preferredIn paid)
        + niitOn filing (totals y.limits members) + additional (totals y.limits members) := by
  have := regularCredit_le y filing (totals y.limits members) (totals y.limits members).preferredIn paid
  simp only [owed, owedOn, Owed.total]
  omega

/-- The credit on the baskets is at most their shares of the tax. -/
theorem creditOn_le_shares (tax whole : ℕ) (foreign paid : Category → Source → ℕ) :
    creditOn tax whole foreign paid ≤ (baskets.map fun b => share tax (foreign b.1 b.2) whole).sum := by
  have := Nat.min_le_right (paid .passive .canada + paid .passive .us) (share tax (foreign .passive .canada) whole)
  have := Nat.min_le_right (paid .passive .resourced) (share tax (foreign .passive .resourced) whole)
  have := Nat.min_le_right (paid .general .canada + paid .general .us) (share tax (foreign .general .canada) whole)
  have := Nat.min_le_right (paid .general .resourced) (share tax (foreign .general .resourced) whole)
  simp only [creditOn, baskets, Merrillfront.credit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp
  omega

/-- **No credit reaches the NIIT, the additional tax, or the regular tax beyond the separate
limitations' limits**: the tax is at least the regular tax less the four baskets' limits, plus the NIIT
and the additional tax. With the rate differential adjustment the limits can together pass the share of
the regular tax the foreign income bears, so that the credit reaches some of the tax on income arising
in the US: the limit's whole counts the gain at its rate's share of the top rate, not at the rate the
ordinary income bears, while a basket of ordinary income keeps its share of taxable income. So under
graduated rates the old property, that no credit reaches the regular tax on income arising in the US,
is false. An invented example: ordinary rates of 10 percent up to 100 and 40 percent above, gains at 20
percent, and taxable income of 200 of Canadian wages and 100 of US qualified dividends. The regular tax
is 50 on the wages and 20 on the dividends, 70; the rate on the wages is above 28 percent, so the
return adjusts; the dividends count as 20 / 40 percent = 50, the whole is 250, and the wages' limit is
70 × 200 / 250 = 56, which is 6 more than the tax the wages bear. -/
theorem owed_ge (y : Rates) (filing : Filing) (members : List Received)
    (paid : Category → Source → ℕ) :
    (owed y filing members paid).regular -
        (baskets.map fun b => basketLimit y filing (totals y.limits members) b.1 b.2).sum
      + (owed y filing members paid).niit + (owed y filing members paid).additional
      ≤ (owed y filing members paid).total := by
  have := creditOn_le_shares (regularTax y filing (totals y.limits members))
    (limitWhole y filing (totals y.limits members) (totals y.limits members).preferredIn)
    (limitIncome y filing (totals y.limits members) (totals y.limits members).preferredIn) paid
  have := regularCredit_le y filing (totals y.limits members) (totals y.limits members).preferredIn paid
  have hl : (baskets.map fun b => basketLimit y filing (totals y.limits members) b.1 b.2).sum =
      (baskets.map fun b => share (regularTax y filing (totals y.limits members))
        (limitIncome y filing (totals y.limits members) (totals y.limits members).preferredIn b.1 b.2)
        (limitWhole y filing (totals y.limits members) (totals y.limits members).preferredIn)).sum := by
    simp [basketLimit, baskets]
  have hc : regularCredit y filing (totals y.limits members) (totals y.limits members).preferredIn paid ≤
      creditOn (regularTax y filing (totals y.limits members))
        (limitWhole y filing (totals y.limits members) (totals y.limits members).preferredIn)
        (limitIncome y filing (totals y.limits members) (totals y.limits members).preferredIn) paid :=
    Nat.min_le_right _ _
  simp only [owed, owedOn, Owed.total] at *
  omega

/-- **The tax never exceeds the tax before credits.** -/
theorem total_le_beforeCredits (y : Rates) (filing : Filing) (members : List Received)
    (paid : Category → Source → ℕ) :
    (owed y filing members paid).total ≤ beforeCredits y filing (totals y.limits members) := by
  rw [total_eq]
  simp only [beforeCredits]
  omega

/-! ## More income never lowers the tax before credits -/

/-- `t'` has at least the income of `t` of every kind, and no fewer members
aged 65 or more deductible contributions than its income allows: other
income after the IRA deduction, qualified dividends, gains, benefits,
tax-exempt interest, investment income and the part §72(t) reaches; and
neither has a capital or currency loss, of the year or carried in, or gives to charity. -/
structure Totals.Below (t t' : Totals) : Prop where
  net : t.wages + t.ordinary - min t.contributions t.wages ≤ t'.wages + t'.ordinary - min t'.contributions t'.wages
  qualified : t.qualified ≤ t'.qualified
  gains : t.capital.longGain ≤ t'.capital.longGain
  shortGain : t.capital.shortGain ≤ t'.capital.shortGain
  lossless : t.capital.short + t.capital.long + t'.capital.short + t'.capital.long + t.currencyLoss + t'.currencyLoss = 0
  benefits : t.benefits ≤ t'.benefits
  exempt : t.exempt ≤ t'.exempt
  investment : t.investment ≤ t'.investment
  early : t.early ≤ t'.early
  aged : t.aged = t'.aged
  noGifts : t.cash = 0 ∧ t'.cash = 0

/-- With no capital loss, the gains are all net capital gain, and no loss is
allowed against other income or absorbs any of them. -/
theorem Capital.lossless (c : Capital) (none : c.short + c.long = 0) (filing : Filing) :
    c.netGain = c.longGain ∧ c.allowed filing = 0 ∧ c.absorbed = 0 := by
  simp only [Capital.netGain, Capital.allowed, Capital.excess, Capital.absorbed]
  omega

section
variable (y : Rates) (filing : Filing) {t t' : Totals}

theorem Totals.Below.facts (below : t.Below t') :
    t.preferred = t.qualified + t.capital.longGain ∧ t'.preferred = t'.qualified + t'.capital.longGain ∧
      t.capital.allowed filing = 0 ∧ t'.capital.allowed filing = 0 ∧ t.capital.absorbed = 0 ∧
      t'.capital.absorbed = 0 := by
  have := below.lossless
  have ⟨g, a, b⟩ := t.capital.lossless (by omega) filing
  have ⟨g', a', b'⟩ := t'.capital.lossless (by omega) filing
  exact ⟨by rw [Totals.preferred, g], by rw [Totals.preferred, g'], a, a', b, b'⟩

theorem Totals.Below.giftless (below : t.Below t') : charitable filing t = 0 ∧ charitable filing t' = 0 := by
  simp [charitable, below.noGifts.1, below.noGifts.2]

theorem Totals.Below.preferred (below : t.Below t') : t.preferred ≤ t'.preferred := by
  obtain ⟨p, p', -⟩ := below.facts .joint
  have := below.qualified; have := below.gains
  omega

theorem preferred_le_agi (t : Totals) (none : t.capital.short + t.capital.long + t.currencyLoss = 0) :
    t.preferred ≤ agi filing t := by
  obtain ⟨-, a, -⟩ := t.capital.lossless (by omega) filing
  simp only [agi, beforeLoss, deducted, a]
  omega

theorem agi_mono (below : t.Below t') :
    agi filing t ≤ agi filing t' ∧ agi filing t - t.preferred ≤ agi filing t' - t'.preferred := by
  obtain ⟨-, -, a, a', -⟩ := below.facts filing
  have := below.preferred
  have := below.lossless
  have short : t.capital.ordinaryGain ≤ t'.capital.ordinaryGain := by
    have := below.shortGain
    simp only [Capital.ordinaryGain]
    omega
  have := included_mono filing (magi := withoutBenefits filing t + t.exempt)
    (magi' := withoutBenefits filing t' + t'.exempt)
    (by have := below.net; have := below.exempt
        simp only [withoutBenefits, beforeLoss, deducted, a, a']; omega) below.benefits
  have := below.net
  simp only [agi, benefitsIncluded, withoutBenefits, beforeLoss, deducted, a, a'] at *
  omega

theorem regular_mono (below : t.Below t') :
    taxableIncome y filing t ≤ taxableIncome y filing t' ∧ regularBase y filing t ≤ regularBase y filing t' ∧
      regularTax y filing t ≤ regularTax y filing t' := by
  have := agi_mono filing below
  have := below.preferred
  have same : standard y filing t = standard y filing t' := by simp [standard, below.aged]
  have : senior y filing t' ≤ senior y filing t := by
    have := (Exemption.mk y.senior (seniorFrom filing)).allowed_anti (pct 6) (agi_mono filing below).1
    simp only [senior, below.aged]
    split
    · exact le_rfl
    · exact Nat.mul_le_mul_left _ this
  have := below.giftless filing
  have ht : taxableIncome y filing t ≤ taxableIncome y filing t' := by simp only [taxableIncome]; omega
  have hb : regularBase y filing t ≤ regularBase y filing t' := by simp only [regularBase, taxableIncome]; omega
  refine ⟨ht, hb, gainsTax_mono _ (y.rising filing) ht ?_ hb⟩
  simp only [taxableIncome] at *
  omega

theorem amti_mono (below : t.Below t') :
    amti y filing t ≤ amti y filing t' ∧ amti y filing t - t.preferred ≤ amti y filing t' - t'.preferred := by
  have ⟨ha, hp⟩ := agi_mono filing below
  have := below.preferred
  have := below.lossless
  have := preferred_le_agi filing t (by omega)
  have := preferred_le_agi filing t' (by omega)
  have ⟨c, c'⟩ := below.giftless filing
  simp only [amti, c, c', Nat.sub_zero]
  have : increase y filing (agi filing t) ≤ increase y filing (agi filing t') := by
    have := (y.exemption filing).separate_mono y.phaseOut ha
    simp only [increase]
    split <;> omega
  generalize increase y filing (agi filing t) = i at *
  generalize increase y filing (agi filing t') = i' at *
  generalize agi filing t = a at *
  generalize agi filing t' = a' at *
  constructor <;> omega

theorem tentative_mono' (below : t.Below t') : tentativeTax y filing t ≤ tentativeTax y filing t' := by
  have ⟨ha, hp⟩ := amti_mono y filing below
  have := below.preferred
  have := (y.exemption filing).allowed_anti y.phaseOut ha
  have hb := (regular_mono y filing below).2.1
  refine tentative_mono _ (y.rising filing) ?_ ?_ ?_ hb <;> simp only [taxableExcess] <;> omega

/-- **More income never lowers the tax before credits.** -/
theorem beforeCredits_mono (below : t.Below t') : beforeCredits y filing t ≤ beforeCredits y filing t' := by
  obtain ⟨-, -, a, a', b, b'⟩ := below.facts filing
  have := (regular_mono y filing below).2.2
  have := tentative_mono' y filing below
  have noCurrency : t.currencyLoss = 0 := by have := below.lossless; omega
  have noCurrency' : t'.currencyLoss = 0 := by have := below.lossless; omega
  have := niit_mono filing (agi_mono filing below).1 below.investment
  have := Schedule.tax_mono (Schedule.mk [] earlyRate) below.early
  simp only [beforeCredits, niitOn, additional, Rate.of, a, a', b, b', noCurrency, noCurrency', Nat.sub_zero] at *
  omega

end

/-- Adding a member's year that deducts no contribution, is not aged 65 and
has no capital or currency loss, to a return with none, leaves its totals below the new
ones. -/
theorem below_add (l : Limits) (t : Totals) (m : Received) (none : m.contribution = 0) (young : m.age < 65)
    (lossless : t.capital.short + t.capital.long + t.currencyLoss = 0) (noLoss : m.loss + m.shortLoss + m.currencyLoss = 0) (noneCarried : m.carried = .none)
    (giftless : t.cash = 0) (noGift : m.cash = 0) :
    t.Below (t.add (m.totals l)) := by
  have old : ¬ 65 ≤ m.age := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Totals.add, Capital.add, Received.totals, none, old, noneCarried, noGift, giftless, Losses.none,
      Nat.zero_min] <;>
    try omega
  all_goals simp

/-- **Adding income of any kind to a return never lowers its tax before
credits**: wages, interest, dividends, gains, a distribution or benefits, in
the year of a member who deducts no further contribution, is not aged 65 and
has no capital or currency loss, to a return with none. -/
theorem beforeCredits_more (y : Rates) (filing : Filing) (members : List Received) (m : Received)
    (none : m.contribution = 0) (young : m.age < 65)
    (lossless : (totals y.limits members).capital.short + (totals y.limits members).capital.long +
      (totals y.limits members).currencyLoss = 0)
    (noLoss : m.loss + m.shortLoss + m.currencyLoss = 0) (noneCarried : m.carried = .none) (giftless : (totals y.limits members).cash = 0)
    (noGift : m.cash = 0) :
    beforeCredits y filing (totals y.limits members) ≤ beforeCredits y filing (totals y.limits (members ++ [m])) := by
  have : totals y.limits [m] = m.totals y.limits := by simp [totals, Totals.add, Totals.zero, Capital.add]
  rw [totals_append, this]
  exact beforeCredits_mono y filing (below_add _ _ m none young lossless noLoss noneCarried giftless noGift)

/-! ## Gifts -/

/-- **A gift's deduction never exceeds its limits**: $1,000, $2,000 on a
joint return; the cash given; and 60 percent of adjusted gross income. -/
theorem charitable_le (filing : Filing) (t : Totals) :
    charitable filing t ≤ giftCap filing ∧ charitable filing t ≤ t.cash ∧
      charitable filing t ≤ (pct 60).of (agi filing t) := by
  simp only [charitable]
  omega

/-! ## Capital losses carried -/

/-- **A carried loss is never used twice, and the year's deduction never
exceeds its limit.** What a return's members carry in and lose in the year
is what the year's gains absorb, what §1212(b)(2)(A) counts as deducted, and
what the return carries out; and what is allowed against other income is at
most $3,000 ($1,500 separately) and the losses' excess over the gains. -/
theorem losses_conserve (y : Rates) (filing : Filing) (t : Totals) :
    t.capital.short + t.capital.long = t.capital.absorbed + deemed y filing t + (lossesOut y filing t).total ∧
      deemed y filing t ≤ t.capital.allowed filing ∧ t.capital.allowed filing ≤ lossLimit filing := by
  have := t.capital.allowed_le filing
  have : deemed y filing t ≤ t.capital.allowed filing := Nat.min_le_left _ _
  exact ⟨t.capital.conserves _ (by omega), this, (t.capital.allowed_le filing).1⟩

/-! ## The year's limits -/

theorem contributions_le (l : Limits) : ∀ members : List Received,
    (totals l members).contributions ≤ sumOf members fun m => l.iraAt m.age
  | [] => by simp [totals, Totals.zero, sumOf]
  | m :: rest => by
    have := contributions_le l rest
    have := Nat.min_le_right m.contribution (l.iraAt m.age)
    simp only [totals, sumOf, List.map_cons, List.foldr_cons, List.sum_cons, Totals.add, Received.totals] at *
    omega

/-- **A return never deducts more than its members' deductible amounts**
(§219(b)(1)(A), (5)), nor more than the compensation it includes ((b)(1)(B),
(c)). -/
theorem deducted_le (l : Limits) (members : List Received) :
    deducted (totals l members) ≤ sumOf members (fun m => l.iraAt m.age) ∧
      deducted (totals l members) ≤ (totals l members).wages :=
  ⟨Nat.le_trans (Nat.min_le_left _ _) (contributions_le l members), Nat.min_le_right _ _⟩

/-! ## A qualified Roth distribution -/

/-- **A qualified Roth distribution changes nothing**: a member's year with one
more is taxed exactly as before. -/
theorem owed_qualifiedRoth (y : Rates) (filing : Filing) (before after : List Received)
    (m : Received) (d : Distribution) (roth : d.plan = .roth true) (paid : Category → Source → ℕ) :
    owed y filing (before ++ { m with distributions := d :: m.distributions } :: after) paid
      = owed y filing (before ++ m :: after) paid := by
  have taxable := Distribution.taxable_qualifiedRoth d roth
  have early := Distribution.early_qualifiedRoth d roth
  have same : Received.excludedFrom y.limits { m with distributions := d :: m.distributions } =
      Received.excludedFrom y.limits m := rfl
  have : Received.totals y.limits { m with distributions := d :: m.distributions } = m.totals y.limits := by
    simp only [Received.totals, Received.currencyIn, Received.qualifiedTotal, sumOf, List.map_cons, List.sum_cons, taxable, early, roth,
      Nat.zero_add, same]
    simp
  simp only [owed, totals, List.map_append, List.map_cons, this]

/-! ## Examples -/

/-- An invented member's year with only income of the credits' kinds. -/
def earning (income : Income) : Received :=
  { income, qualified := fun _ => 0, qualified_le := fun _ => Nat.zero_le _, distributions := [], benefits := 0,
    exemptInterest := 0, contribution := 0, age := 0 }

/-- Rev. Proc. 2025-32, §4.14: the 2026 standard deduction, $32,200 joint and
$16,100 single or separate, and §4.14(3): $1,650 more for each spouse aged 65,
$2,050 if unmarried. -/
example : standard rates2026 .joint (totals rates2026.limits []) = 3220000 ∧
    standard rates2026 .other (totals rates2026.limits [{ earning ⟨fun _ _ => 0⟩ with age := 65 }]) =
      1610000 + 205000 ∧
    standard rates2026 .joint (totals rates2026.limits [{ earning ⟨fun _ _ => 0⟩ with age := 65 },
      { earning ⟨fun _ _ => 0⟩ with age := 70 }]) = 3220000 + 2 * 165000 := by decide

/-- Pub. 915 (2026), Example 2, as a return: Casey's $15,500 pension, fully
taxable, Pat's $14,000 of wages and $1,000 deductible IRA payment, $250 of
interest, and Casey's $5,600 of benefits. Adjusted gross income $28,750, and
no benefits are taxable. Below the 2026 standard deduction, no tax is owed. -/
example :
    let casey : Received := { earning ⟨fun | .interest, .us => 25000 | _, _ => 0⟩ with
      distributions := [paid (.employer (.ratably 0)) 1550000 0 (some .aged)], benefits := 560000 }
    let pat : Received := { earning ⟨fun | .wages, .us => 1400000 | _, _ => 0⟩ with contribution := 100000 }
    let t := totals rates2026.limits [casey, pat]
    benefitsIncluded .joint t = 0 ∧ agi .joint t = 2875000 ∧ (owed rates2026 .joint [casey, pat] fun _ _ => 0).total = 0 := by
  decide

/-- Pub. 915 (2026), Example 1, as a single return: an $18,600 pension, $9,400 of
wages and $990 of interest, and $5,980 of benefits: $2,990 of them taxable,
adjusted gross income $31,980, and in 2026 taxable income $15,880, taxed
$1,240 plus 12% of $3,480: $1,657.60. -/
example :
    let you : Received := { earning ⟨fun | .wages, .us => 940000 | .interest, .us => 99000 | _, _ => 0⟩ with
      distributions := [paid (.employer (.ratably 0)) 1860000 0 (some .aged)], benefits := 598000 }
    benefitsIncluded .other (totals rates2026.limits [you]) = 299000 ∧
      agi .other (totals rates2026.limits [you]) = 3198000 ∧
      taxableIncome rates2026 .other (totals rates2026.limits [you]) = 1588000 ∧
      (owed rates2026 .other [you] fun _ _ => 0).total = 165760 := by
  decide

/-- Treas. Reg. §1.1411-1(e), on an invented 2026 joint return of $220,000 of
Canadian wages and $80,000 of Canadian interest: a foreign tax large enough
to credit all of the regular tax, $49,468, and of the minimum tax, leaves the
NIIT of $1,900 owed, and a cent: each basket's limit is rounded down. -/
example :
    let both := earning ⟨fun | .wages, .canada => 22000000 | .interest, .canada => 8000000 | _, _ => 0⟩
    let o := owed rates2026 .joint [both] fun _ s => if s = .canada then 10000000 else 0
    o.regular = 4946800 ∧ o.regular - o.credit = 1 ∧ o.minimum = 0 ∧ o.niit = 190000 ∧ o.total = 190001 := by
  decide

/-- **When the minimum tax binds**, on invented figures: a 2026 joint return
with $150,000 of wages and a $2,000,000 gain. The regular tax is $15,340 on the
$117,800 of taxable wages and $375,205 on the gain; with the exemption phased
out, the tentative minimum tax is 26% of the $150,000, $39,000, and the same
$375,205: the minimum tax is $23,660. With a $200,000 gain the exemption is
whole and none is owed. -/
example :
    let big := earning ⟨fun | .wages, .us => 15000000 | .gains, .us => 200000000 | _, _ => 0⟩
    let small := earning ⟨fun | .wages, .us => 15000000 | .gains, .us => 20000000 | _, _ => 0⟩
    (owed rates2026 .joint [big] fun _ _ => 0).regular = 1534000 + 37520500 ∧
      (owed rates2026 .joint [big] fun _ _ => 0).minimum = 2366000 ∧
      (owed rates2026 .joint [small] fun _ _ => 0).minimum = 0 := by
  decide

/-- §72(t), on invented figures: a single member under 59½ takes $20,000 from a
traditional IRA with no basis: it is taxed with their $60,000 of wages, and
adds $2,000, which no credit reaches. -/
example :
    let you : Received := { earning ⟨fun | .wages, .us => 6000000 | _, _ => 0⟩ with
      distributions := [paid (.ira 0) 2000000 0] }
    (owed rates2026 .other [you] fun _ _ => 0).additional = 200000 := by
  decide

/-- **The deduction for seniors**, §151(d)(5)(C), on invented 2026 returns.
Two spouses aged 65 and 70 filing jointly, with $170,000 of wages: each
$6,000 is reduced by 6% of the $20,000 over $150,000, $1,200, so they deduct
$9,600, and taxable income is $170,000 less $35,500 of standard deduction and
the $9,600: $124,900. At $250,000 nothing is left. An unmarried member of 66
with $50,000 deducts all $6,000; filing separately from a spouse, nothing. -/
example :
    let old (age wages : ℕ) := { earning ⟨fun | .wages, .us => wages | _, _ => 0⟩ with age }
    senior rates2026 .joint (totals rates2026.limits [old 65 10000000, old 70 7000000]) = 960000 ∧
      taxableIncome rates2026 .joint (totals rates2026.limits [old 65 10000000, old 70 7000000]) = 12490000 ∧
      senior rates2026 .joint (totals rates2026.limits [old 65 15000000, old 70 10000000]) = 0 ∧
      senior rates2026 .other (totals rates2026.limits [old 66 5000000]) = 600000 ∧
      senior rates2026 .separate (totals rates2026.limits [old 66 5000000]) = 0 := by
  decide

/-- **Deferrals and IRA contributions past the limit**, on invented 2026
figures. A member of 61 paid $200,000 of wages, $150,000 for work in the US and
$50,000 for work in Canada, defers $30,000 and $10,000 of them into a 401(k):
$35,750 is excluded (Notice 2025-67's $24,500 and $11,250), $26,812.50 from
the US wages and $8,937.50 from the Canadian, and $164,250 of wages is
included. A $9,000 IRA contribution deducts $8,600, the $7,500 and the
$1,100 at 50. -/
example :
    let m : Received :=
      { earning ⟨fun | .wages, .us => 15000000 | .wages, .canada => 5000000 | _, _ => 0⟩ with
        age := 61, contribution := 900000,
        deferred := fun | .elective, .us => 3000000 | .elective, .canada => 1000000 | _, _ => 0,
        deferred_le := by intro s; cases s <;> decide }
    m.excludedAt rates2026.limits .elective .us = 2681250 ∧ m.excludedAt rates2026.limits .elective .canada = 893750 ∧
      (totals rates2026.limits [m]).wages = 16425000 ∧ deducted (totals rates2026.limits [m]) = 860000 := by
  decide

/-- **§170(p)**, on invented 2026 returns: a joint return of $100,000 of wages
that gives $3,000 in cash deducts $2,000, and its taxable income is $65,800;
an unmarried member who gives $800 deducts all of it; one with $1,000 of
interest who gives $900, 60% of it, $600. -/
example :
    let w := earning ⟨fun | .wages, .us => 10000000 | _, _ => 0⟩
    charitable .joint (totals rates2026.limits [{ w with cash := 300000 }]) = 200000 ∧
      taxableIncome rates2026 .joint (totals rates2026.limits [{ w with cash := 300000 }]) = 6580000 ∧
      charitable .other (totals rates2026.limits [{ w with cash := 80000 }]) = 80000 ∧
      charitable .other (totals rates2026.limits [{ earning ⟨fun | .interest, .us => 100000 | _, _ => 0⟩ with
        cash := 90000 }]) = 60000 := by
  decide

/-- **Capital losses on a joint return**, on invented 2026 figures: one spouse
has $100,000 of wages and a $20,000 gain, the other a $30,000 loss and $5,000
of long-term loss carried in. The loss absorbs the gain, $3,000 is allowed
against the wages, and adjusted gross income is $97,000; with adjusted taxable
income far above it, all $3,000 counts as deducted, and $12,000 is carried,
long-term, all the second spouse's, whose losses they are. The tax is on
$64,800: $7,280. -/
example :
    let a := earning ⟨fun | .wages, .us => 10000000 | .gains, .us => 2000000 | _, _ => 0⟩
    let b : Received := { earning ⟨fun _ _ => 0⟩ with loss := 3000000, carried := ⟨0, 500000⟩ }
    let t := totals rates2026.limits [a, b]
    agi .joint t = 9700000 ∧ deemed rates2026 .joint t = 300000 ∧ lossesOut rates2026 .joint t = ⟨0, 1200000⟩ ∧
      (lossesOut rates2026 .joint t).split (a.totals rates2026.limits).capital (b.totals rates2026.limits).capital =
        (⟨0, 0⟩, ⟨0, 1200000⟩) ∧
      (owed rates2026 .joint [a, b] fun _ _ => 0).regular = 728000 := by
  decide

/-- **The capital loss allowed is net investment income's too** (Form 8960
instructions (2025), "Line 5a"), on an invented 2026 joint return of $300,000
of wages, $5,000 of dividends and a $7,000 net capital loss: $3,000 is
allowed, adjusted gross income is $302,000, and the regular tax on $269,800
is $49,948. Net investment income is the $5,000 less the $3,000, so the NIIT
is 3.8% of $2,000, $76, not $190. -/
example :
    let m := { earning ⟨fun | .wages, .us => 30000000 | .dividends, .us => 500000 | _, _ => 0⟩ with loss := 700000 }
    let o := owed rates2026 .joint [m] fun _ _ => 0
    agi .joint (totals rates2026.limits [m]) = 30200000 ∧ o.regular = 4994800 ∧ o.niit = 7600 ∧ o.total = 5002400 := by
  decide

end Merrillfront.Law.US

module

public import Merrillfront.Law.US.ForeignTaxCredit
public import Merrillfront.Law.US.Nonresident
public import Merrillfront.Law.US.Retirement
public import Merrillfront.Law.Canada.ForeignTaxCredit

/-!
# The treaty's ordering of the credits, for a US citizen resident in Canada

Articles XXIV and XXIX of the Canada–US convention, encoded from the text
(Finance Canada's consolidation through the 2007 Protocol), with the Treasury's
Technical Explanation of the 1980 Convention (the TE) and the IRS's worksheet
in Pub. 514.

**The saving clause.** XXIX(2)(a): the convention "shall not affect the
taxation by a Contracting State of its residents ... and, in the case of the
United States, its citizens", except as XXIX(3) provides, and XXIX(3)(a) lists
Article XXIV. So the US taxes its citizen resident in Canada as if there were
no treaty (Pub. 597: "you still have to file a Form 1040 and report your
worldwide income"), and the treaty's relief is the ordering of the credits
below. The US's tax on a return is figured with no treaty relief.

**Where income arises.** XXIV(3): income of a resident of Canada that the US
may tax under the convention (without regard to XXIX(2)) arises in the US, and
income the US may not tax arises in Canada. Articles X, XI, XIII(4) and XV say
which: a dividend from a US company arises in the US, and interest, a gain on
shares and wages for work in Canada arise in Canada (`usMayTax`). Where the US's
own rules source in the US what the treaty deems to arise in Canada, such as a
citizen's gain on which Canada charges less than 10% (§865(g)(2);
`US.Member.gainsArise`) or interest from a US payer (`atHome`), the income is
re-sourced. `source` gives the
`Source` a return's income is given with.

**The ordering.** XXIV(4), where a US citizen is a resident of Canada: (a)
Canada deducts from its tax the US tax on income arising in the US, "except
that such deduction need not exceed the amount of the tax that would be paid to
the United States if the resident were not a United States citizen"; (b) the US
credits "the income tax paid or accrued to Canada after the deduction referred
to in subparagraph (a)", and that credit "shall not reduce that portion of the
United States tax that is deductible from Canadian tax". XXIV(5) does the same
for dividends, interest and royalties arising in the US, as long as Canada
allows the deduction of foreign tax over 15% of them in computing income
(s. 20(11) does): the US credit reduces "only that portion of the United States
tax on such items which exceeds" the non-citizen tax (5(c)). XXIV(6) deems
income to arise in Canada "to the extent necessary to avoid the double
taxation", so §904's limit does not stop the US credit.

* `nonCitizenTax`: what the US would tax a person on their items if they were
  not a citizen, from IRC §871 and Articles X, XI, XIII(4) and XV: nothing on
  interest or a gain; on a dividend from a US company, §871(a)(1)(A)'s 30% up
  to 15% of the gross (X(2)(b)); on wages for work in the US, unless XV(2)
  exempts them, §1's rates on all of them together (§871(b)), at a separate
  return's schedule if married and an unmarried individual's if not
  (`US.nonresidentFiling`): they are effectively connected (§864(b), (c)).
* `benefit`: how a US return includes a social security benefit, from Art.
  XVIII(5), which the saving clause does not reach (XXIX(3)(a)).
* `usCredit`: XXIV(4)(b), (5)(c) and (6), as Pub. 514 (2025), "Worksheet.
  Additional Foreign Tax Credit on U.S. Income", figures them (lines 19 to
  21): the lesser of the US tax on the income and Canada's tax on it before
  its credit, each less the greater of the non-citizen tax and Canada's
  credit.
* `leftover`: what is left of Canada's tax on the income after both credits,
  a foreign tax of its category for §904 all the same.

The amounts are for one person's income of one kind arising in the US: `us`, the
US tax it bears (`US.homeTax`); `canada`, the Canadian tax it bears before
Canada's credit, apportioned by Canada's taxable income, after the s. 20(11)
deduction on dividends and interest (`US.Foreign`; Treas. Reg. §1.861-20(e),
(f)); `atSource`, what the US would tax a resident of Canada who is not a
citizen on it (`nonCitizenTax`); and `credited`, what Canada credits for the US
tax on it, which comes off Canada's tax on the income alone (§1.861-20(f), last
sentence).
Income arising in Canada is income the US may not tax a non-citizen on, so
`atSource` and `credited` are nil, and the
worksheet's credit is §904's.

**The US tax an item bears** (`US.homeTax`). Canada credits "such part of any
non-business-income tax paid by the taxpayer for the year to the government
of a country other than Canada" (ITA s. 126(1)(a)), which leaves out the tax
"that would not have been payable had the taxpayer not been a citizen of that
country and that cannot reasonably be regarded as attributable to income from
a source outside Canada" (s. 126(7), "non-business-income tax", (d)): the US
tax is split by the income it is attributable to. The section measures a
country's income net of losses: its limit reads "the amount, if any, by which
the total of the taxpayer's qualifying incomes exceeds the total of the
taxpayer's qualifying losses ... from sources in that country" (s.
126(1)(b)(i); "qualifying incomes", "qualifying losses", s. 126(7), (9)), and
the Folio nets each source's income and loss (S5-F2-C1 ¶1.83: "amounts of net
income or net loss from each applicable source in that country are added
together or netted") and takes capital losses off the gains "to the extent
that such losses are deductible" (¶1.89). So an item bears the return's
regular tax in the proportion its income is of the return's gross income with
the gains net of the capital losses that absorb them, those carried in among
them (§1211(b), "only to the extent of the gains"; §1212(b)(1)): a gain the
losses absorb bears none. The loss allowed beyond the gains against other
income arises nowhere, and is apportioned as the standard deduction is, by
gross income. That the split is in proportion is **our reading**: neither text
gives a formula.
-/

@[expose] public section

namespace Merrillfront.Law.CanadaUS

/-! ## Where an item arises, and what a non-citizen would owe on it -/

/-- Under whose social security legislation a benefit is paid (Art. XVIII(5):
including tier 1 railroad retirement benefits, not unemployment benefits). -/
inductive Benefit where
  | us
  | canadian
deriving DecidableEq, Repr

/-- An item of a US citizen's income while resident in Canada, with what the
convention's articles and the US's source rules read of it. -/
inductive Item where
  /-- Art. XV: remuneration for an employment exercised in the US or not
  (`inUS`). `brief` says XV(2)(b)'s conditions hold: present in the US no
  more than 183 days in any twelve-month period starting or ending in the
  year, and paid by no US resident employer and borne by no permanent
  establishment in the US. -/
  | wages (inUS brief : Bool)
  /-- Art. XI: interest, paid by a resident of the US or not (XI(4)). -/
  | interest (usPayer : Bool)
  /-- Art. X: a dividend from a company resident in the US or not. -/
  | dividends (usPayer : Bool)
  /-- Art. XVIII(1), (2)(a): a pension, which includes a payment from an IRA,
  an RRSP or a RRIF (XVIII(3)(a); TE (2007), Article 13), from a plan in the
  US or not (`usPlan`), and whether it is a periodic payment, which
  XVIII(2)(a) caps. -/
  | pensions (usPlan periodic : Bool)
  /-- Art. XVIII(5): a social security benefit, and under whose legislation. -/
  | benefits (b : Benefit)
deriving DecidableEq, Repr

/-- The kind of income an item is. -/
def Item.kind : Item → Kind
  | .wages .. => .wages
  | .interest _ => .interest
  | .dividends _ => .dividends
  | .pensions .. => .pensions
  | .benefits _ => .benefits

/-- **Whether the US may tax a resident of Canada who is not a citizen on an
item**, under the convention read without the saving clause, as XXIV(3) reads
it. A dividend from a US company it may (X(1), (2)), and one from a Canadian
company it may not (X(5)). Interest it may not, wherever it arises (XI(1),
(7)). Wages for an employment exercised in the US it may (XV(1)), unless they are
no more than $10,000 (XV(2)(a)) or XV(2)(b)'s conditions hold. A pension it may if it
arises in the US (XVIII(2)(a)), **our reading** being that it arises where
its plan is, as Pub. 514's Table 2 sources a pension's earnings "Location of
pension trust" (its contributions where the services that earned it were
performed, read as where the plan is too). A social security benefit it may
not: a US one paid to a resident of Canada is taxable only in Canada
(XVIII(5)(a)), and a Canadian one paid to a resident of Canada is paid to no
resident of the US. `gross` is in US dollars, as the US return's amounts
are. -/
def usMayTax (gross : ℕ) : Item → Bool
  | .wages inUS brief => inUS && !(gross ≤ 1000000 || brief)
  | .interest _ => false
  | .dividends usPayer => usPayer
  | .pensions usPlan _ => usPlan
  | .benefits _ => false

/-- **Whether the US's own rules source an item at home**: wages where the
services are performed (§861(a)(3): "Compensation for labor or personal
services performed in the United States", whose exceptions are for a
nonresident alien alone); interest by its payer's residence, and a dividend
by its company's (Pub. 514 (2025), Table 2; §861(a)(1), (2) were not
supplied); a pension where its plan is (Table 2); and a US social security
benefit at home (§861(a)(8)), though the US does not tax a resident of Canada
on it (XVIII(5)(a)). -/
def atHome : Item → Bool
  | .wages inUS _ => inUS
  | .interest usPayer => usPayer
  | .dividends usPayer => usPayer
  | .pensions usPlan _ => usPlan
  | .benefits b => b == .us

/-- **Where an item arises**, from XXIV(3): in the US if the US may tax a
non-citizen on it, and otherwise in Canada, re-sourced if the US's own rules
source it at home. -/
def source (gross : ℕ) (item : Item) : Source :=
  if usMayTax gross item then .us else if atHome item then .resourced else .canada

/-- 15%, X(2)(b)'s cap on the US's tax on a dividend paid to a resident of
Canada, and XVIII(2)(a)'s on a periodic pension payment. -/
def dividendCap : Rate := ⟨150000, by decide⟩

/-- §871(a)(1)(A): 30 percent of the amount received. -/
def fixedRate : Rate := ⟨300000, by decide⟩

/-- **What the US would tax a resident of Canada on their items if they were
not a citizen**, the amount XXIV(4)(a) and (5)(b) refer to, from IRC §871: on a
dividend from a US company, 30% of the amount received (§871(a)(1)(A)), up to
15% of the gross (X(2)(b), which X(7)(b) and (c)(i) apply to a regulated
investment company's dividends and to a REIT's held at no more than 10%); on
a pension from a US plan, 30% of it, an annuity of §871(a)(1)(A), up to 15%
of the gross of a periodic payment (XVIII(2)(a)); and
on wages for work in the US, the year's §1 rates `rates` on all of them
together (§871(b)(1), (2)), as income effectively connected with a trade or
business in the US, which Article XV does not cap: a
separate return's if `married`, as a nonresident alien files no joint return
(§6013(a)(1)), and an unmarried individual's if not (`US.nonresidentFiling`),
with no standard deduction (§63(c)(6)(B)). `items` are those of one person's
year that arise in the US, which are those the treaty lets it tax
(`Returns.source`): each one's gross amount, in US dollars, and what it is.

§871 alone would not tax the rest either: portfolio interest and interest on
deposits are exempt (§871(h), (i)(2)(A)), and a gain is taxed only if they
were in the US 183 days or more in the year (§871(a)(2)). -/
def nonCitizenTax (rates : US.Rates) (married : Bool) (items : List (ℕ × Item)) : ℕ :=
  (items.map fun
    | (gross, .dividends _) | (gross, .pensions _ true) => min (fixedRate.of gross) (dividendCap.of gross)
    | (gross, .pensions _ false) => fixedRate.of gross
    | _ => 0).sum +
    (rates.ordinary (US.nonresidentFiling married)).tax (items.map fun | (gross, .wages ..) => gross | _ => 0).sum

/-! ## Social security benefits -/

/-- How a US return includes a social security benefit. -/
inductive Included where
  /-- Not at all. -/
  | exempt
  /-- As a US social security benefit, under §86 (`Received.benefits`). -/
  | socialSecurity
  /-- As an annuity (`US.Plan.benefit`). -/
  | annuity
deriving DecidableEq, Repr

/-- **How a US return includes a social security benefit paid to a resident of
Canada or of the US, from Art. XVIII(5).** A benefit of one country paid to a
resident of the other "shall be taxable only in that other State": a US
benefit paid to a resident of Canada is taxed only by Canada ((a)), and a
Canadian benefit paid to a resident of the US is taxed by the US "as though it
were a benefit under the Social Security Act" ((b)). The saving clause
(XXIX(2)(a)) does not reach paragraph 5 (XXIX(3)(a)), so this holds for a US
citizen as for anyone: citizenship is not an argument. A Canadian benefit paid
to a resident of Canada is paid to no resident of the other State, so a US
citizen includes it as US law does without the treaty: as an annuity (Pub.
915). A US benefit paid to a resident of the US is §86's. -/
def benefit (residentInCanada : Bool) : Benefit → Included
  | .us => if residentInCanada then .exempt else .socialSecurity
  | .canadian => if residentInCanada then .annuity else .socialSecurity

/-- **What Canada may not tax of `gross` paid to its resident, from Art.
XVIII(5)(a)**: a US social security benefit is taxed there "as though it were a
benefit under the Canada Pension Plan, except that 15 per cent ... shall be
exempt". -/
def exemptInCanada (gross : ℕ) : Item → ℕ
  | .benefits .us => (⟨150000, by decide⟩ : Rate).of gross
  | _ => 0

/-! ## The ordering of the credits -/

/-- **What the US credits, from Art. XXIV(4)(b), (5)(c) and (6)**, as Pub.
514's worksheet "Additional Foreign Tax Credit on U.S. Income" figures it:
line 19, the US tax on the income less the greater of the non-citizen tax
(line 16) and Canada's credit (line 18); line 20c, Canada's tax on it before
its credit (line 17) less the same; line 21, the lesser. -/
def usCredit (us atSource canada credited : ℕ) : ℕ :=
  min (us - max atSource credited) (canada - max atSource credited)

/-- **What is left of Canada's tax on income arising in the US once the treaty
has credited it**: Canada's tax on it before its credit, less Canada's credit
and the US's treaty credit. It is a foreign tax of the income's category all
the same (Treas. Reg. §1.904-6(a)), which the US credits under §904 with the
category's other taxes (`US.credit`): the worksheet's credit comes off the
category's taxes first (Pub. 514, worksheet line 21; Form 1116, line 12). -/
def leftover (us atSource canada credited : ℕ) : ℕ := canada - credited - usCredit us atSource canada credited

/-! ## Examples, from official guidance -/

/-- Example A, continued: "To use a credit of $15 requires Canadian source
taxable income of $37.50 ($37.50/$100 x $40 = $15)", where without the treaty
it "would be only $25", allowing $10. XXIV(6) re-sources the other $12.50. -/
example : share 4000 3750 10000 = 1500 ∧ share 4000 2500 10000 = 1000 := by decide

/-- Example B, continued: "To be able to use a credit of $20 requires Canadian
source taxable income of $50". -/
example : share 4000 5000 10000 = 2000 := by decide

/-- Where Canada credits less than the treaty says, say $10 of Example A's $25,
the $15 it kept is taxed twice: $90 in all. Claiming it is still $75 fails. -/
example : (7500 - 1000) + (4000 - usCredit 4000 2500 7500 1000) = 9000 ∧
    (7500 - 1000) + (4000 - usCredit 4000 2500 7500 1000) ≠ max 4000 7500 := by decide

end Merrillfront.Law.CanadaUS

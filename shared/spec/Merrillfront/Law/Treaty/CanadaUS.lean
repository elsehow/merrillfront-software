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
citizen's gain on which Canada charges less than 10% (§865(g)(2)) or interest
from a US payer, the income is re-sourced (`atHome`). `source` gives the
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
  (`US.nonresidentFiling`): they are effectively connected (§864(b), (c);
  `wages_connected`).
* `benefit`: how a US return includes a social security benefit, from Art.
  XVIII(5), which the saving clause does not reach (XXIX(3)(a)).
* `canadaCredit`: what XXIV(4)(a) and (5)(b) have Canada deduct: the US tax,
  up to the non-citizen tax, and up to Canada's own tax on the income.
* `usCredit`: XXIV(4)(b), (5)(c) and (6), as Pub. 514 (2025), "Worksheet.
  Additional Foreign Tax Credit on U.S. Income", figures them (lines 19 to
  21): the lesser of the US tax on the income and Canada's tax on it before
  its credit, each less the greater of the non-citizen tax and Canada's
  credit.
* `leftover`: what is left of Canada's tax on the income after both credits,
  a foreign tax of its category for §904 all the same.

The amounts are for one basket of income, of one category and one source, as
the worksheet is completed for each category: `us`, the US tax the basket
bears (its share of the return's regular tax, which is its §904 limit);
`canada`, the Canadian tax it bears before Canada's credit, apportioned by
Canada's taxable income, after the s. 20(11) deduction on dividends and
interest (`US.taxOn`; Treas. Reg. §1.861-20(e), (f)); `atSource`, what the US
would tax a resident of Canada who is not a citizen on it, its owner's
`nonCitizenTax` (on a joint return, each spouse's, added); and `credited`, what
Canada credits for the US tax on it, which comes off Canada's tax on the
income alone (§1.861-20(f), last sentence).
Income arising in Canada is income the US may not tax a non-citizen on, so
`atSource` and `credited` are nil (`nonCitizenTax_canada`), and the
worksheet's credit is §904's (`usCredit_canada`).

What is proved, for every basket:

1. **The US credit never exceeds Canada's tax after Canada's credit, nor
   reduces the US tax below the non-citizen tax** (`usCredit_le`).
2. **The two countries together collect the larger of their two taxes on the
   income, plus whatever Canada left uncredited of what the treaty has it
   credit** (`combined`). So where Canada credits what the treaty says, exactly
   the larger of the two (`combined_max`): on income arising in Canada,
   Canada's tax and the US's excess over it; on income arising in the US, the
   non-citizen tax to the US, Canada's excess over it, and the US's excess over
   Canada's. The NIIT is on top, in full (`US.owed_ge`).
3. **On income arising in Canada, the worksheet's credit is §904's**
   (`usCredit_canada`), and **it bears no non-citizen tax**
   (`nonCitizenTax_canada`).
4. **None of Canada's tax is credited twice** (`leftover_add`): its credit,
   the US's treaty credit and what is left for §904 add up to its tax.
5. **What the treaty lets the US tax a non-citizen on, the US's own rules
   source at home** (`atHome_of_usMayTax`): income arising in the US is never
   re-sourced.
6. **A gain arises in Canada for both countries exactly when Canada charges at
   least 10% of it** (`source_gains`), for a citizen whose tax home is abroad;
   otherwise it is re-sourced.
7. **Every wage the treaty lets the US tax a non-citizen on is effectively
   connected income** (`wages_connected`): XV(2)(a) exempts $10,000 or less,
   so §864(b)(1)'s $3,000 never applies to it, and §871(b) taxes it at §1's
   rates, not §871(a)'s 30%.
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
  /-- Art. XIII(4): a gain on property other than real property, with the
  income tax Canada actually charges on it, for §865(g)(2). -/
  | gains (canadaTax : ℕ)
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
  | .gains _ => .gains
  | .pensions .. => .pensions
  | .benefits _ => .benefits

/-- **Whether the US may tax a resident of Canada who is not a citizen on an
item**, under the convention read without the saving clause, as XXIV(3) reads
it. A dividend from a US company it may (X(1), (2)), and one from a Canadian
company it may not (X(5)). Interest it may not, wherever it arises (XI(1),
(7)), nor a gain on property other than real property (XIII(4)). Wages for an
employment exercised in the US it may (XV(1)), unless they are no more than
$10,000 (XV(2)(a)) or XV(2)(b)'s conditions hold. A pension it may if it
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
  | .gains _ => false
  | .pensions usPlan _ => usPlan
  | .benefits _ => false

/-- **Whether the US's own rules source an item at home**: wages where the
services are performed (§861(a)(3): "Compensation for labor or personal
services performed in the United States", whose exceptions are for a
nonresident alien alone); interest by its payer's residence, and a dividend
by its company's (Pub. 514 (2025), Table 2; §861(a)(1), (2) were not
supplied); a gain under §865 (`US.saleAtHome`), for a citizen whose tax home
is in a foreign country or not (`homeAbroad`); and a pension where its plan
is (Table 2); and a US social security benefit at home (§861(a)(8)), though
the US does not tax a resident of Canada on it (XVIII(5)(a)). -/
def atHome (homeAbroad : Bool) (gross : ℕ) : Item → Bool
  | .wages inUS _ => inUS
  | .interest usPayer => usPayer
  | .dividends usPayer => usPayer
  | .gains canadaTax => US.saleAtHome true homeAbroad gross canadaTax
  | .pensions usPlan _ => usPlan
  | .benefits b => b == .us

/-- **Where an item arises**, from XXIV(3): in the US if the US may tax a
non-citizen on it, and otherwise in Canada, re-sourced if the US's own rules
source it at home. -/
def source (homeAbroad : Bool) (gross : ℕ) (item : Item) : Source :=
  if usMayTax gross item then .us else if atHome homeAbroad gross item then .resourced else .canada

/-- 15%, X(2)(b)'s cap on the US's tax on a dividend paid to a resident of
Canada, and XVIII(2)(a)'s on a periodic pension payment. -/
def dividendCap : Rate := ⟨150000, by decide⟩

/-- §871(a)(1)(A): 30 percent of the amount received. -/
def fixedRate : Rate := ⟨300000, by decide⟩

/-- **What the US would tax a resident of Canada on their items if they were
not a citizen**, the amount XXIV(4)(a) and (5)(b) refer to, from IRC §871:
nothing on an item the treaty does not let it tax them on (`usMayTax`); on a
dividend from a US company, 30% of the amount received (§871(a)(1)(A)), up to
15% of the gross (X(2)(b), which X(7)(b) and (c)(i) apply to a regulated
investment company's dividends and to a REIT's held at no more than 10%); on
a pension from a US plan, 30% of it, an annuity of §871(a)(1)(A), up to 15%
of the gross of a periodic payment (XVIII(2)(a)); and
on wages for work in the US, the year's §1 rates `rates` on all of them
together (§871(b)(1), (2)), as income effectively connected with a trade or
business in the US (`wages_connected`), which Article XV does not cap: a
separate return's if `married`, as a nonresident alien files no joint return
(§6013(a)(1)), and an unmarried individual's if not (`US.nonresidentFiling`),
with no standard deduction (§63(c)(6)(B)). `items` are one person's: each
one's gross amount, in US dollars, and what it is.

§871 alone would not tax the rest either: portfolio interest and interest on
deposits are exempt (§871(h), (i)(2)(A)), and a gain is taxed only if they
were in the US 183 days or more in the year (§871(a)(2)). -/
def nonCitizenTax (rates : US.Rates) (married : Bool) (items : List (ℕ × Item)) : ℕ :=
  let taxable := items.filter fun x => usMayTax x.1 x.2
  (taxable.map fun
    | (gross, .dividends _) | (gross, .pensions _ true) => min (fixedRate.of gross) (dividendCap.of gross)
    | (gross, .pensions _ false) => fixedRate.of gross
    | _ => 0).sum +
    (rates.ordinary (US.nonresidentFiling married)).tax (taxable.map fun | (gross, .wages ..) => gross | _ => 0).sum

/-- **Every wage the treaty lets the US tax a non-citizen on is effectively
connected**: it is over XV(2)(a)'s $10,000, so over §864(b)(1)'s $3,000, and
the work is a trade or business in the US whoever the employer and however
short the stay. -/
theorem wages_connected (gross : ℕ) (inUS brief foreignEmployer : Bool) (days : ℕ)
    (may : usMayTax gross (.wages inUS brief)) : US.tradeOrBusiness foreignEmployer days gross := by
  cases inUS <;> cases brief <;> simp_all [usMayTax, US.tradeOrBusiness]; omega

/-- **What the treaty lets the US tax a non-citizen on, the US's own rules
source at home**, so income arising in the US is never re-sourced. -/
theorem atHome_of_usMayTax (homeAbroad : Bool) (gross : ℕ) (item : Item) (may : usMayTax gross item) :
    atHome homeAbroad gross item := by
  cases item <;> simp_all [usMayTax, atHome]

/-- **Income arising in Canada bears no non-citizen tax**, so the worksheet's
credit on it is §904's (`usCredit_canada`). -/
theorem nonCitizenTax_canada (homeAbroad : Bool) (rates : US.Rates) (married : Bool)
    (items : List (ℕ × Item)) (abroad : ∀ x ∈ items, source homeAbroad x.1 x.2 ≠ .us) :
    nonCitizenTax rates married items = 0 := by
  have : items.filter (fun x => usMayTax x.1 x.2) = [] :=
    List.filter_eq_nil_iff.2 fun x mem may => abroad x mem (by simp [source, may])
  simp [nonCitizenTax, this, Schedule.tax_zero]

/-- **A gain arises in Canada for both countries exactly when Canada charges at
least 10% of it**, and the citizen's tax home is abroad (§865(g)(2)); otherwise
the US's own rules source it at home, and the treaty re-sources it. -/
theorem source_gains (homeAbroad : Bool) (gain canadaTax : ℕ) :
    source homeAbroad gain (.gains canadaTax) = .canada ↔ homeAbroad ∧ gain ≤ 10 * canadaTax := by
  cases homeAbroad <;> simp [source, usMayTax, atHome, US.saleAtHome]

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

/-! ## The ordering of the credits -/

/-- **What Canada deducts, from Art. XXIV(4)(a) and (5)(b)**: the US tax `us`
on income arising in the US, up to what the US would tax a non-citizen on it
(`atSource`), and up to Canada's own tax on it (`canada`). -/
def canadaCredit (us atSource canada : ℕ) : ℕ := min (min us atSource) canada

/-- **What the US credits, from Art. XXIV(4)(b), (5)(c) and (6)**, as Pub.
514's worksheet "Additional Foreign Tax Credit on U.S. Income" figures it:
line 19, the US tax on the income less the greater of the non-citizen tax
(line 16) and Canada's credit (line 18); line 20c, Canada's tax on it before
its credit (line 17) less the same; line 21, the lesser. -/
def usCredit (us atSource canada credited : ℕ) : ℕ :=
  min (us - max atSource credited) (canada - max atSource credited)

/-- **The US credit never exceeds Canada's tax after Canada's credit, nor
reduces the US tax below the non-citizen tax.** -/
theorem usCredit_le (us atSource canada credited : ℕ) :
    usCredit us atSource canada credited ≤ canada - credited ∧
      usCredit us atSource canada credited ≤ us - atSource := by
  unfold usCredit
  omega

/-- **The two countries together collect the larger of their taxes, plus what
Canada left uncredited.** For any credit Canada gives up to what the treaty has
it give, Canada's tax after its credit and the US's after its own add up to
the larger of the two countries' taxes on the income, plus the part of
`canadaCredit` Canada did not give. -/
theorem combined (us atSource canada credited : ℕ) (within : credited ≤ canadaCredit us atSource canada) :
    (canada - credited) + (us - usCredit us atSource canada credited)
      = max us canada + (canadaCredit us atSource canada - credited) := by
  unfold usCredit canadaCredit at *
  omega

/-- **Where Canada credits what the treaty says, the two countries together
collect exactly the larger of their taxes on the income.** -/
theorem combined_max (us atSource canada : ℕ) :
    (canada - canadaCredit us atSource canada)
      + (us - usCredit us atSource canada (canadaCredit us atSource canada)) = max us canada := by
  have := combined us atSource canada _ (Nat.le_refl _)
  omega

/-- **What is left of Canada's tax on income arising in the US once the treaty
has credited it**: Canada's tax on it before its credit, less Canada's credit
and the US's treaty credit. It is a foreign tax of the income's category all
the same (Treas. Reg. §1.904-6(a)), which the US credits under §904 with the
category's other taxes (`US.credit`): the worksheet's credit comes off the
category's taxes first (Pub. 514, worksheet line 21; Form 1116, line 12). -/
def leftover (us atSource canada credited : ℕ) : ℕ := canada - credited - usCredit us atSource canada credited

/-- **None of Canada's tax is credited twice**: of Canada's tax on income
arising in the US, what Canada credits, what the US credits under the treaty
and what is left for §904 add up to the whole. -/
theorem leftover_add (us atSource canada credited : ℕ) (within : credited ≤ canada) :
    credited + usCredit us atSource canada credited + leftover us atSource canada credited = canada := by
  have := (usCredit_le us atSource canada credited).1
  unfold leftover
  omega

/-- **On income arising in Canada, the worksheet's credit is §904's**: with no
non-citizen tax and no Canadian credit, the US credits the Canadian tax paid
up to the share of its tax the income bears (`Merrillfront.credit`). -/
theorem usCredit_canada (tax whole part paid : ℕ) :
    usCredit (share tax part whole) 0 paid 0 = credit tax whole part paid := by
  simp [usCredit, credit, Nat.min_comm]

/-! ## Examples, from official guidance -/

/-- TE (1980), Article XXIV, Example A. A US citizen resident in Canada earns
$175 for services, $75 of it for services in the US, which the US could tax a
non-citizen on (it arises in the US, XXIV(3)(a)) at $25. The TE does not say
the services are an employment; as wages, XV(2)(a) would exempt $75, so the
example is run on its own figures, the $25 given. The US taxes $100,
after the §911 exclusion, at $40; Canada taxes the $175 at $75. Canada credits
the $25, "leaving a net Canadian tax of $50". The US credits "$40 - $25 =
$15". Together, $75, Canada's tax. -/
example : canadaCredit 4000 2500 7500 = 2500 ∧ 7500 - canadaCredit 4000 2500 7500 = 5000 ∧
    usCredit 4000 2500 7500 2500 = 1500 ∧ (7500 - 2500) + (4000 - 1500) = max 4000 7500 := by decide

/-- Example A, continued: "To use a credit of $15 requires Canadian source
taxable income of $37.50 ($37.50/$100 x $40 = $15)", where without the treaty
it "would be only $25", allowing $10. XXIV(6) re-sources the other $12.50. -/
example : share 4000 3750 10000 = 1500 ∧ share 4000 2500 10000 = 1000 := by decide

/-- TE (1980), Article XXIV, Example B. $100 of royalty income arising in the
US; US tax before credits $40, of which a non-citizen would owe 15%, $15.
Canada deducts the US tax over 15% in computing income, $25 (s. 20(11));
taxes the $75 left at $35; and credits $15, "the maximum credit allowed",
collecting $20. The US's "maximum credit is $25 ($40 - $15). But since the
net Canadian tax paid was $20, the usable credit is $20." "The combined tax
paid to both countries is $40". The spec has no royalties; s. 20(11) and
XXIV(5) treat a dividend the same, so it is run as one; a dividend's $15 is
X(2)(b)'s 15% of the gross, below §871(a)(1)(A)'s 30%. Nothing is left of
Canada's tax for §904. -/
example : nonCitizenTax US.rates2026 true [(10000, .dividends true)] = 1500 ∧
    leftover 4000 1500 3500 1500 = 0 ∧
    Canada.overFifteen .dividends 10000 4000 = 2500 ∧ Canada.nonBusinessIncomeTax .dividends 10000 4000 0 = 1500 ∧
    canadaCredit 4000 1500 3500 = 1500 ∧ usCredit 4000 1500 3500 1500 = 2000 ∧
    (3500 - 1500) + (4000 - 2000) = 4000 ∧ max 4000 3500 = 4000 := by decide

/-- Example B, continued: "To be able to use a credit of $20 requires Canadian
source taxable income of $50". -/
example : share 4000 5000 10000 = 2000 := by decide

/-- TE (1980), Article XXIV, Example C. A US citizen resident in Canada has
$200 for services in Canada and a $100 royalty arising in the US; US taxable
income $220, US tax $92. The royalty bears $100/$220 of it: the TE's $41.82 is
$41.818… to the nearest cent, and the spec's share, rounded down, $41.81; the
rest of the example runs on the TE's own figures. The services' §904 limit is
$50.18. Canada deducts $41.82 − $15 = $26.82 under s. 20(11), taxes $273.18
at $130 (given), and credits $15, leaving $115. The US credit on the royalty
is at most $41.82 − $15 = $26.82. -/
example : share 9200 10000 22000 = 4181 ∧ share 9200 12000 22000 = 5018 ∧
    Canada.overFifteen .dividends 10000 4182 = 2682 ∧ canadaCredit 4182 1500 3482 = 1500 ∧
    13000 - canadaCredit 4182 1500 3482 = 11500 ∧ usCredit 4182 1500 3482 1500 ≤ 4182 - 1500 := by
  decide

/-- **Example C's credit, from Treas. Reg. §1.861-20(f).** The TE takes the
royalty's part of Canada's tax after its credit pro rata, $73.18/$273.18 of
$115, $30.80, and credits $26.82 of it. §1.861-20(f) apportions Canada's tax
by Canada's taxable income, the royalty's $73.18 after its s. 20(11)
deduction ((e)(1)) and the services' $200: $34.82 before Canada's credit;
and as Canada allows its credit only against its tax on the royalty, the
credit comes off that tax alone ((f), last sentence): $19.82, which is what
the US credits. So does Pub. 514's worksheet (lines 17, 18 and 20c). The TE
predates the regulation, and its $26.82 is not the law's. -/
example :
    let base : Income := ⟨fun | .dividends, .us => 7318 | .wages, .canada => 20000 | _, _ => 0⟩
    share 11500 7318 27318 = 3080 ∧ min 3080 2682 = 2682 ∧
      US.taxOn 13000 base .passive .us = 3482 ∧ usCredit 4182 1500 (US.taxOn 13000 base .passive .us) 1500 = 1982 ∧
      leftover 4182 1500 3482 1500 = 0 := by
  decide

/-- Pub. 597 (Rev. October 2015), "Special foreign tax credit rules for U.S.
citizens residing in Canada", Example, in words: on a US citizen's US
dividends Canada deducts the US tax at the treaty's 15%, and the US collects
"any residual tax ... to the extent it exceeds the U.S. tax withheld and the
Canadian tax paid". On invented numbers: a $1,000 dividend from a US company,
which arises in the US; §871(a)(1)(A) would tax a nonresident $300 on it, and
the non-citizen tax is the treaty's 15%, $150; US tax $240, Canadian tax $400
after its s. 20(11) deduction. Canada credits $150 and collects $250; the US
credits $90 and collects $150; together $400. The $160 left of Canada's tax is
a passive category tax for §904. -/
example : source true 100000 (.dividends true) = .us ∧ fixedRate.of 100000 = 30000 ∧
    nonCitizenTax US.rates2026 true [(100000, .dividends true)] = 15000 ∧
    canadaCredit 24000 15000 40000 = 15000 ∧ usCredit 24000 15000 40000 15000 = 9000 ∧
    (40000 - 15000) + (24000 - 9000) = max 24000 40000 ∧ leftover 24000 15000 40000 15000 = 16000 := by decide

/-- On invented Canadian interest, which arises in Canada: Canada taxes it at
$450 and credits nothing; the US credits its $240 in full (§904's credit,
`usCredit_canada`); together $450. -/
example : source true 100000 (.interest false) = .canada ∧
    nonCitizenTax US.rates2026 true [(100000, .interest false)] = 0 ∧
    canadaCredit 24000 0 45000 = 0 ∧ usCredit 24000 0 45000 0 = 24000 ∧
    usCredit 24000 0 45000 0 = credit 24000 100000 100000 45000 := by decide

/-- Interest from a US payer the US may not tax a non-citizen resident in Canada
on (XI(1)), so it arises in Canada, but the US's own rules source it at home:
it is re-sourced, and bears no non-citizen tax. So is a dividend from a
Canadian company, which arises in Canada for both (X(5)). -/
example : source true 100000 (.interest true) = .resourced ∧
    nonCitizenTax US.rates2026 true [(100000, .interest true)] = 0 ∧
    source true 100000 (.dividends false) = .canada := by decide

/-- Article XV and §871(b), on invented wages for work in the US: $50,000 for a
long stay arise in the US, and a married non-citizen would owe the 2026 tax of
a separate return on them, $1,240 plus 12% of the $37,600 over $12,400:
$5,752. $9,000 of them are no more than $10,000 and arise in Canada
(XV(2)(a)), re-sourced as the US's own rules source them where the work was
done; so are $50,000 for a brief stay (XV(2)(b)). Wages for work in Canada
arise in Canada for both. -/
example :
    let eci := US.rates2026
    source true 5000000 (.wages true false) = .us ∧ nonCitizenTax eci true [(5000000, .wages true false)] = 575200 ∧
      source true 900000 (.wages true false) = .resourced ∧ source true 5000000 (.wages true true) = .resourced ∧
      nonCitizenTax eci true [(5000000, .wages true true)] = 0 ∧ source true 5000000 (.wages false false) = .canada := by
  decide

/-- §871(b) taxes a nonresident's effectively connected income together: the
same $50,000 from two employers, $30,000 and $20,000, bears the same $5,752,
not the $3,352 and $2,152 each would bear alone. A $1,000 dividend from a US
company adds 15% of it. -/
example :
    let eci := US.rates2026
    nonCitizenTax eci true [(3000000, .wages true false), (2000000, .wages true false)] = 575200 ∧
      (eci.ordinary .separate).tax 3000000 + (eci.ordinary .separate).tax 2000000 = 335200 + 215200 ∧
      nonCitizenTax eci true [(3000000, .wages true false), (100000, .dividends true), (2000000, .wages true false)] =
        575200 + 15000 := by
  decide

/-- A $10,000 gain on shares, on invented figures. Canada includes half
(s. 38(a)), $5,000, and charging it 40% collects $2,000, 20% of the gain: the
gain arises in Canada for both countries (§865(g)(2)). The US taxes it at an
invented $1,500 and credits Canada's tax up to that; together $2,000. Charging
16% of the half, $800, 8% of the gain, Canada leaves it sourced in the US by
the US's own rules, so it is re-sourced: a limit of its own, and the US credits
the $800; together $1,500. -/
example : Canada.taxableCapitalGain 1000000 = 500000 ∧
    source true 1000000 (.gains 200000) = .canada ∧ usCredit 150000 0 200000 0 = 150000 ∧
    (200000 - 0) + (150000 - usCredit 150000 0 200000 0) = max 150000 200000 ∧
    source true 1000000 (.gains 80000) = .resourced ∧ usCredit 150000 0 80000 0 = 80000 ∧
    (80000 - 0) + (150000 - usCredit 150000 0 80000 0) = max 150000 80000 := by decide

/-- Where Canada credits less than the treaty says, say $10 of Example A's $25,
the $15 it kept is taxed twice: $90 in all. Claiming it is still $75 fails. -/
example : (7500 - 1000) + (4000 - usCredit 4000 2500 7500 1000) = 9000 ∧
    (7500 - 1000) + (4000 - usCredit 4000 2500 7500 1000) ≠ max 4000 7500 := by decide

/-- Pub. 915 (2026), "U.S. citizens residing abroad": "U.S. citizens who are
residents of the following countries are exempt from U.S. tax on their
benefits. Canada. ..."; "Canadian or German social security benefits paid to
U.S. residents": "treated for U.S. income tax purposes as if they were paid
under the social security legislation of the United States". A Canadian
benefit of $10,000 paid to a US citizen resident in Canada is all included,
with no §72(t) tax (Pub. 915, "taxable as annuities"). -/
example : benefit true .us = .exempt ∧ benefit false .canadian = .socialSecurity ∧ benefit true .canadian = .annuity ∧
    (US.paid .benefit 1000000 0).taxable = 1000000 ∧ (US.paid .benefit 1000000 0).early = 0 := by decide

end Merrillfront.Law.CanadaUS

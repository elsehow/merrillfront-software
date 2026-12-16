# Law: tax treatments and schedules

A country's tax rules, written down for each tax year, and the bracket
schedules. The law layer may import Core. Each statute area is a module of
its own, with the section it encodes cited at each definition and worked
examples of its own, each marked with where it comes from.

| File | What it is |
| --- | --- |
| `Treatment.lean` | The shape of a country's treatment for one tax year, rates included (`TaxYear`, `TaxTreatment`, `Legal`, `Moment`, `Passing`), when its tax is paid and each instalment due (`Payday`, `Paying`, `Paying.owing`), each country's for a year (`Laws`), and what a death's rule does on the books (`Passing.counted`, `TaxTreatment.atDeathOn`, `TaxTreatment.valued`). |
| `Life.lean` | A person's facts (`Facts`: whether a member, whom they married, and their status) and the life events that change them (`LifeEvent`, including a dated change of status). |
| `Residence.lean` | How a move, US naturalization or residence election affects the two countries' views of a person. |
| `WashSale.lean` | How a loss is matched to the shares that replace it, the same for every treatment: a country's rule (`Replacing`), a loss, a candidate and a match, the order of matching (`matchAll`), From Treas. Reg. §1.1091-1. |
| `TaxYear.lean` | The tax year of a date and of a month: its calendar year. Pinned by official examples. |
| `Taxed.lean` | What a country taxes, for a tax year, of the gains realized: those realized on dates in that year in the accounts it does not shelter (`Realized`, `TaxTreatment.taxed`); and what a person is paid (`Payment`, `Flow`), a gift to charity among it (`Flow.given`, `Gift`: cash, or securities in kind with Canada's gain on them). |
| `Facts.lean` | What the US and Canadian encodings read about an account (`Wrapper`), a person's status (`Status`) and a payment into the household (`Item`), and invented statuses for the examples. |
| `US/Taxpayers.lean`, `Canada/Taxpayers.lean` | What each country reads of a person (`view`): whether it taxes them (with §6013(g), (h)) and their spouse for its purposes; and its legal moment of a death (`moment`). From Pub. 54, Folio S5-F2-C1 and the treaty. |
| `US/Death.lean` | What a death does in the US: IRC §1014 and §2040, with §2056(d). From the statute text, checked on the IRS's worked examples. |
| `US/Shelters.lean` | Which accounts the US shelters. Our reading, but for a 401(k) or 403(b) and a governmental §457(b) plan, from §402(a) and §457(a)(1)(A), (g)(2). |
| `US/Basis.lean` | That the US keeps a basis for each lot, pooling nothing. From Pub. 550. |
| `US/WashSale.lean` | How the US matches a loss: IRC §1091(a), and the holding period of §1223(3). From the statute text. |
| `US/HoldingPeriod.lean` | Short- and long-term character for a dated sale, including an eligible inheritance and wash-sale replacement. IRC §§1222 and 1223, Treas. Reg. §1.1223-1(d), and Pub. 550. |
| `US.lean` | The US for 2026 (`US.y2026`), put together from its statute modules. |
| `Canada/Death.lean` | What a death does in Canada: ITA s. 70(5), 70(6) and 70(6.2). From the statute text, checked on the CRA folio's worked examples. |
| `Canada/SpouseTrust.lean` | Canadian testamentary spouse-trust eligibility, basis and gain for each non-depreciable capital property, including the s. 70(6.2) election. |
| `Canada/Shelters.lean` | Which accounts Canada shelters. Our reading, with a CRA passage that agrees; a US 401(k), 403(b) or governmental §457(b) plan by the election of treaty Art. XVIII(7), each a qualifying retirement plan by the General Note's ¶10(b). |
| `Canada/SuperficialLoss.lean` | How Canada matches a loss: ITA s. 54 "superficial loss", with s. 40(2)(g)(i) and 53(1)(f). From the statute text. |
| `Canada/IdenticalProperties.lean` | A taxpayer's identical properties as one pool, in every account Canada does not shelter: ITA s. 47(1). From the statute text, checked on T4037's examples. Which lot a sale takes does not change Canada's gain. |
| `Canada.lean` | Canada for 2026 (`Canada.y2026`), put together from its statute modules. |
| `Schedule.lean` | A bracket schedule, what is proved about every one, and an invented one. |
| `ForeignTax.lean` | A return's income by kind and by where it arises (`Income`, `Source`), with what the treaty re-sources apart, and the arithmetic of a credit for foreign tax, the same for every country (`share`, `credit`). |
| `US/Rates.lean` | The US's rates for a tax year, its figures (`US.Figures`) with §1(h)'s schedules rising: §1's schedule for each filing and §1(h)'s on capital gains, and the year's limits on deferrals and IRA contributions (`US.Limits`); 2026's, enacted, from Rev. Proc. 2025-32 and Notice 2025-67 (`US.rates2026`); what a later year keeps of them, the deduction for seniors ending after 2028 (`US.Rates.inForce`, `US.assume_ends`). |
| `US/StockSales.lean` | Separate payment and loss tests, the capital gain limitation and the three examples from §1.904(b)-1(a)(4). |
| `US/ForeignTaxCredit.lean` | The US's credit: IRC §901 and §904(a), (d), by category and re-sourced income apart, with each foreign tax allocated among the categories (Treas. Reg. §1.904-6(a), §1.861-20); the source of a sale (§865); a capital gain in the limit, in each basket's part (§904(b)(2); Treas. Reg. §1.904(b)-1); and the credit or a deduction instead (§164(a)(3), §275(a)(4)). From the statute text. |
| `US/NetInvestmentIncome.lean` | The US's NIIT, IRC §1411, on modified adjusted gross income and net investment income. From the statute text. |
| `US/CapitalGains.lean` | §1(h)'s and §55(b)(3)'s shape: adjusted net capital gain stacked on other income at rates that rise, and the regular tax (`US.gainsTax`). From the statute text. |
| `US/SocialSecurity.lean` | The social security benefits a US return includes, IRC §86. From the statute text, checked on Pub. 915's examples. |
| `US/Retirement.lean` | The part of a retirement distribution a US return includes: §72, §402(a), §408(d), §408A(d), §457(a), and an RRSP or RRIF under Rev. Proc. 2014-55; §72(t)'s additional tax on a qualified retirement plan's (§4974(c)) and the exceptions a household of retirees meets; the most of a year's deferrals excluded (§402(g), §402A, §414(v), §457(b), (c)). From the statute text and Treas. Reg. §§1.414(v)-1 and -2, checked on Pubs. 575 and 590-B and the regulations' examples. |
| `US/MinimumTax.lean` | The alternative minimum tax, IRC §55(b), (d), as amended in 2025, with 2026's amounts. From the statute text, checked on the Form 6251 instructions. |
| `US/Return.lean` | A US return's tax from all of its members' income: §61 with the deferrals excluded, §62 with §219, §63 with the 2026 standard deduction and §151(d)(5)(C)'s for seniors, §1 with §1(h), the credit, the minimum tax with its credit (§59(a)), the NIIT and §72(t) (`US.owed`). From the statute text. |
| `US/Paying.lean`, `Canada/Paying.lean` | When each country's tax for a year is paid: instalments on account, each a quarter of a base from the year before, the US's tax, 110% above §6654(d)(1)(C)'s adjusted gross income, and Canada's net tax owing, nothing below s. 156.1(2)(b)'s threshold; what tax withheld at source counts toward (§6654(g); s. 156.1(4)); and the balance on the due day. From IRC §6654 and ITA ss. 156, 156.1, checked on Pub. 505's and the CRA's examples; the due days from Pub. 54 and the CRA's 5000-G. |
| `US/Nonresident.lean` | Which personal services are a US trade or business (§864(b)), and the §1 schedule a nonresident alien is taxed at (§2(d), §871(b), §6013(a)(1)). From the statute text. |
| `Carryover.lean` | An amount carried to later years and absorbed by each year's room, the earliest first (`absorb`): what §904(c) and s. 120.2 share; two lists absorbed year by year by two rooms (`absorbPair`, `absorbBoth`), as two spouses' foreign tax is; and amounts carried forward a fixed number of years, the year's own used after the earlier ones (`Forward`), as s. 120.2's minimum tax and s. 118.1's gifts are, and two people's used by one room (`Forward.both`), as a return claiming a spouse's gifts uses them. |
| `US/Carryover.lean` | Unused foreign tax carried back a year and forward ten, per member and separate limitation: IRC §904(c), with Treas. Reg. §1.904-2 and, for spouses, §1.904-3. From the text. |
| `US/CapitalLoss.lean` | Capital losses: what §1211(b) allows against other income, $3,000 or $1,500 separately, and what §1212(b) carries to the next year, short-term and long-term, with no end; a joint return's carryover split between the spouses by whose losses. From the statute text. |
| `Canada/ForeignTaxCredit.lean` | Canada's credit and deductions: ITA s. 126(1), (7), 20(11) and 20(12), with s. 9(3) and 38(a) for a gain. From the statute text. |
| `Treaty/CanadaUS.lean` | The treaty's ordering of the two credits for a US citizen resident in Canada: Art. XXIV(3) to (6), with the saving clause, XXIX(2) and (3); where an item arises and what a non-citizen would owe on it, from Arts. X, XI, XIII(4) and XV and IRC §§864(b), 871; and which country taxes a social security benefit, Art. XVIII(5). From the text. |
| `Canada/Payroll.lean` | CPP, CPP2 and EI on wages, each a schedule with no top rate that stops at its maximum; the CPP split into the base, credited by s. 118.7, and the enhancement, deducted; 2026's figures from the CRA's pages. |
| `Canada/Registered.lean` | The RRSP deduction (s. 146(5)) and the room a year adds (T4040, Chart 3). From the statute text, checked on T4040's examples. |
| `Canada/IncomeTax.lean` | One person's Canadian return: income by kind (ss. 3, 5, 56(1)(a), 82(1), 146(8), 146.3(5); treaty Art. XVIII(5)), its deductions (ss. 60(e.1), (w), 110(1)(f)), the OAS recovery tax (s. 180.2), the federal and BC parts as one shape (`Part`: ss. 117, 118, 118.7, 121, 126; BC ITA ss. 4.1 to 4.71), the minimum tax and what it carries forward (ss. 120.2, 127.5 to 127.54; BC ITA ss. 4.68, 4.8), and a part year (ss. 114, 115, 118.91; BC ITA s. 4.76). From the statute text. |
| `Canada/Carryover.lean` | The minimum tax carried forward seven years (s. 120.2), net capital losses carried forward with no end (s. 111(1)(b), (8)), and gifts carried forward five years (s. 118.1(1), (2.1)), per person. From the statute text. |
| `Canada/RRSPDeath.lean` | RRSP benefit immediately before death and the later refund-of-premiums deduction, applied to the annuitant's return. |
| `Canada/TerminalLoss.lean` | Loss claims on the deceased's final and immediately preceding returns, including deductions against other income under s. 111(2). |
| `Canada/Rates.lean` | Canada's and BC's amounts for 2026 (`Canada.rates2026`, which `Canada.y2026` carries), from the CRA's indexation table and the BC government's pages, with the dollar amounts the Act fixes and does not index (s. 118.1(3)'s $200, s. 156.1(1)'s $3,000 instalment threshold), each in the year's unit of account; the minimum tax in 2026; invented returns where the text makes the tax fall as income rises. |
| `Returns.lean` | A year's returns in both countries for a household of US citizens resident in Canada, read from what was reported: who files and how, what each member deferred out of wages into an employer's plan, each return's tax from the pieces above, the credits in the treaty's order, and the US's unused foreign tax carried per person (`Returns.of`). |
| `Withholding.lean` | The least each country requires the payer of a withdrawal from a plan to withhold: §3405(b)(1), (c)(1)(B) for an IRA, a 401(k) or 403(b) and a governmental §457(b) plan; s. 153(1)(j) with Regs. 100(4)(b), 103(4) and 103(6)(c) for an RRSP. From the text. |
| `Canada/Departure.lean` | Leaving Canada: the deemed disposition of s. 128.1(4)(b), (c) on the books, as a death's deemed sale, the security of s. 220(4.5) to (4.52), and the part-year return of the year of departure (s. 114). From the statute text, with the CRA's emigrant pages. |
| `Currency.lean` | Each country's functional currency, the US dollar (IRC §985) and the Canadian dollar (ITA s. 261(2)(a)); which rate translates an amount (`US.quote`: its day's, and a foreign tax accrued at its year's average, §986(a); `Canada.quote`: the spot rate for the day it arose, s. 261(2)(b)); the US's currency gains (§988, with §988(e)'s $200 for a personal transaction) and Canada's (s. 39(1.1), the year's net beyond $200). From the statute text. |
| `CurrencyReturns.lean` | Read a year’s payments, gains and tax credits in the currency of each return (`CurrencyReturns.assess`). |
| `Engine/Spec.lean` | The tax engine as one function of a year (`Engine.Input.assess`): what it is given, with people and accounts numbered (`Engine.Input`), when that describes a household and the year's law (`Input.Describes`), and what it returns: the returns, what they refund, the next year's instalment bases (`usBase`, `canadaBase`) and what each person carries out (`carriedOut`). |
| `Engine/Contract.lean` | What a Rust tax engine must supply and prove (`TaxImpl`), and the inputs small enough for it (`Input.Small`). |
| `Extracted/Taxes.lean`, `Extracted/Taxes.sha256.toml` | `../taxes/src` translated to Lean by Charon and Aeneas from its entry point `taxes::returns::assess`, and the SHA-256 of the sources and of the translation. Generated. |
| `Engine/Proof/Basic.lean`, `Engine/Proof/Reading.lean` | What each Rust value of the tax engine means here, field for field (`RustTaxes.input`, `RustTaxes.assessed`), and the proof that its arithmetic, its schedules (`Schedule.tax`), `share`, `credit` and `absorb` are the specification's. |
| `Engine/Proof/Stages.lean`, `Engine/Proof/US.lean`, `Canada.lean`, `Treaty.lean`, `Carryover.lean`, `Readers.lean`, `Tables.lean` | `Returns.assemble` step by step, and the proof that each Rust function of the tax engine computes the specification's definition of the same name: the US return, the Canadian return, the treaty's credits, the carryovers, the reading of a year's payments and gains, and the per-person steps of the treaty's order. |
| `Engine/Proof.lean`, `Engine/Proof/Pieces.lean`, `Wide.lean`, `Year.lean` | The rest of each US return, the Canadian returns, the carry-out, the refund and the instalment bases, and the proof that the translated Rust is a `TaxImpl` (`Engine.taxImpl`). |

## A tax treatment

`Treatment.lean` is where a country's rules live. A tax treatment
(`TaxTreatment`) is one country's rules for one tax year, as far as the
theorems use them, and nothing else:

* what it reads of a person from their facts (`view`, a `Legal`): whether it
  taxes them, and their spouse for its purposes; and when its rule at a death
  applies relative to the death (`moment`): immediately before it, or at it.
* which wrappers it shelters (`shelters`). A wrapper is what kind of account
  an account is: an ordinary account, an RRSP, a TFSA. A country taxes
  nothing in an account it shelters as it happens. A wrapper is only how an
  account is registered for tax, not how its owners hold it.
* in which wrappers it pools identical properties (`pools`): keeps one cost
  for each taxpayer's shares of a security in every such account, rather
  than one for each lot. So its records are keyed by pool or by lot
  (`Key.of`, `../Core/README.md`, "The books"). The US pools nowhere
  (`US/Basis.lean`); Canada pools in every account it does not shelter
  (`Canada/IdenticalProperties.lean`).
* how it counts a block of an account at a death (`counts`), from how the
  account is held (`Holding`: who owns it and whether jointly with right of
  survivorship), each owner's shares of the block, who died, and the spouse
  who survives them with the facts about them, if one does. The count is an
  `Ownership` of the block's shares, and only the dead person's part of it is
  used.
* what a death does to the share of a lot that passes, told the facts about
  the person who died and about the spouse who survives them, if one does
  (`atDeath`). The share is given its value as its basis or keeps its basis,
  and if it is given its value a gain is realized or not (`Passing`). A
  carryover that realizes a gain cannot be written down.
* how it matches a loss to the shares that replace it (`replacing`): the days
  before and after a sale in which an acquisition replaces it, and whether
  the replacement must still be held when that period ends. The order of
  matching, and what a match does to the books, are the same for every
  treatment ("Wash sales and superficial losses", below).
* when the year's tax is paid (`paying`, a `Paying`): instalments on account,
  each on a day of the year or of the next (`Payday`, a day every year has,
  so a later year's law assumed from this one pays on the same days of its
  own year) and a share of a base the year before's returns make; whether
  tax withheld at source counts toward them; and the balance on its due day
  ("When tax is paid", below).

The spec takes a treatment as a parameter. Each country keeps its own records
of each member beside the household's holdings (`../Core/README.md`, "The
books"), under its own treatment, and every theorem about a death or a loss
holds for every treatment. A death's rule, matching a loss to its
replacements, and what a country taxes all run on the books, member by
member (`../Simulator/README.md`). What wrappers there are, and what is known about a
person, are whatever the treatments need; the spec looks inside neither. A
household gives each account a wrapper and a holding, and each member their
facts, as a receipt's basis is given (`../Household/README.md`). A treatment
is the same for every household: how a country counts a joint account at a
death is its rule, applied to the household's data, not a number given at each
death.

**At a death, on the books.** A country gives the shares its count makes the
dead owner's (`Passing.counted`), in every account it does not shelter, their
value as their cost, by a step-up or a deemed sale, and a carryover does
nothing. The dead owner's own are given it as each block passes to whoever
takes it (`TaxTreatment.valued`, `Books.pass`): they leave the dead owner's
record at their cost, a pool's average where the country pools, which taking
them does not change, and go at their value, or at that cost where the rule
carries them over. So where a rule reaches a pool only in part, as when one
account rolls over to a spouse and another passing to a child is deemed
sold, the child takes the shares it reached at their value (ITA s.
70(5)(b): "at a cost equal to its fair market value immediately before the
death") and the spouse the others at their cost to the dead owner (s.
70(6)(d)(ii): "its adjusted cost base to the taxpayer immediately before the
death"), not at the pool's average of the two. A survivor's shares the count
makes the dead owner's stay theirs and are given their value first
(`TaxTreatment.atDeathOn`), a member's counted shares under one key at once,
so a pool's deemed sale realizes its value less its whole average cost:
block by block within the pool, one block's value would join the pool's cost
before the next block's shares took theirs. No owner is counted more shares
than they hold, so the rule is never refused (`Passing.counted_le`,
`TaxTreatment.atDeathOn_setsCost`). The dead owner's
counted shares are their own first. Where the count makes more of the block
theirs than they hold, as §2040(b) counts one-half of a spouse's joint
interest whatever each furnished, the rest are drawn from the other owners
in proportion to what each holds, and given their value in those owners'
records; their own shares beyond the count pass at their cost. So the
survivor of a qualified joint interest ends with one-half of the cost plus
one-half of the value, whoever furnished it, as Pub. 559's Gilberts do.

A loss a sale realized, matched to a replacement, goes into the acquirer's
cost unless the country shelters the replacement's account; then it is
denied outright. That is the treatment's shelter again, not a rule of its own.
Which sale is matched to which replacement, and for how much, is the matching
below; a match carries whether its loss is denied, from the shelter of the
country of its sale's tax year, and runs on the books as a deferral or a
denial (`Books.matchOp`, `../Simulator/README.md`, "Matching losses on the
books").

**Which year's law.** A treatment is one tax year's law, and its type says
which: `TaxTreatment year Person Wrapper Status Rates`. A tax year (`TaxYear`) is a label
for a year's law. An event takes the law of the tax year it falls in, and a
date's tax year is its calendar year (below). Only 2026 is written down. A
later year's law, enacted or assumed, is another treatment of the same
family, built from the same statute modules where the law has not changed,
and every theorem holds for every year.

**Enacted or assumed.** Every treatment says which it is (`standing`). 2026's
are enacted. Law for a year not yet enacted, such as every year a simulation
runs past today, is assumed, and states its assumption:
`US.y2026.assume 2027 "2026 rules continue unchanged"` keeps 2026's rules and is
marked assumed (`assume_rules`). So a result that relies on future law shows
which years' law it assumes. What it assumes never reaches past what was
enacted: a provision the law enacts only through some year applies in no
later year, its own end being part of the enacted law. Each treatment says
what of its rates a later year keeps (`lapse`), and `assume` applies it. Of
the US's 2026 figures only §151(d)(5)(C)'s deduction for seniors has an end:
"In the case of a taxable year beginning before January 1, 2029", so the
last year it applies to is 2028 (`US.seniorThrough`), and law assumed for
2029 or later has none (`US.Rates.inForce`; `US.assume_ends`; on any return,
`US.senior_ended`). §1(j)'s tables (Pub. L. 119-21, §70101 struck their end
after 2025), §63(c)(7)'s standard deduction and §55(d)(4)'s exemption ("In
the case of any taxable year beginning after December 31, 2017") name no
end. Canada's 2026 amounts have none either; s. 118(11)'s top-up tax credit,
"for a taxation year that is after 2024 and before 2031", is not in the
spec. Indexing a later year's amounts for inflation is not a lapse. A treatment carries the year's rates too
(`rates`), so one value per country and year carries its standing: the US's
2026 treatment has §1's 2026 schedules (`US.rates2026`), and Canada's its
federal and BC schedules and credit amounts (`Canada.rates2026`). A run starts from today's law for
every year, later years assumed, and law enacted along the way comes from
outside, a month at a time (`../Simulator/README.md`, "Time"): the law in force
for a year is the latest enactment for it announced before the month, or else
the opening's.

**Open: retroactive enactments.** An enactment for a tax year announced after
that year began is in force only from the month after its announcement. The
months already run keep what they did under the law then in force; a loss
keeps the rules of its sale's year as they stood at the sale (`Loss.replacing`,
`Loss.shelters`); and what a country taxes of a year, read afterwards with the
law then in force (`taxedOf`), takes the new law's shelters and rates. Redoing
earlier months' events under the new law, such as a death's rule or a match,
is not stated.

**The tax year of a date.** `TaxYear.lean` gives a date its tax year, its
calendar year (`Date.taxYear`), and a month its own (`Month.taxYear`). A
trade's date is its trade date, not the date it settles. Both are pinned by
official examples, as the provisions that say what a taxable year is (IRC
§441, ITA s. 249) were not supplied: Pub. 550's "calendar year taxpayer" who
sells on December 31, 2025, to settle in January 2026, reports the sale "on
your 2025 return", and Treas. Reg. §1.1091-1(h)'s examples are of a taxpayer
"whose taxable year is the calendar year". **Open**: a taxpayer whose year is
not the calendar year, such as an estate (roadmap item 15), needs a tax year
of its own; and no supplied Canadian text says outright that an individual's
taxation year is the calendar year.

| Claim | Where |
| --- | --- |
| A month lies in one tax year: every date in it is in the month's tax year. So the simulator, which steps a month at a time, runs each step under one year's law, and every event in it takes the law of the year it falls in. | `Date.taxYear_toMonth` |
| A later date is never in an earlier tax year. | `Date.taxYear_mono` |

Its examples: Pub. 550's sale on December 31, 2025 is in 2025, and claiming
it is in 2026, when it settles, fails. In Treas. Reg. §1.1091-1(h), Examples 1
and 2, the purchases on December 15, 21 and 27, 1954 are within 30 days of the
sale on January 3, 1955, which is in the next tax year, and the purchase on
September 21, 1954 is not; in Example 3, those on February 15 and 18, 1956
are within 30 days of the sale on February 1, 1956. So a window can run
across two tax years. A loss whose window does is decided under the law of
its sale's tax year, which it carries ("Wash sales and superficial losses",
below); the examples themselves run on the books in
`../Simulator/Register/Examples.lean`.

## The US and Canada

**Encoded from the statutes.** The US for 2026 is `US.y2026`, and Canada's
is `Canada.y2026`, each put together from one module per statute area (the
table above). What each does at a death, and how each matches a loss, is
encoded from the statute text, and each definition cites the paragraph it
encodes. Which wrappers each shelters is still our reading, not the law. Each
module carries its own
examples, and each example says where it comes from: the statute text, with
the paragraph it applies; our reading; or official guidance (an IRS
publication, a CRA folio or web page), with its section and revision, beside
the statute's in the same module. "Official examples" below lists which
official examples pin which rule.

| | US | Canada |
| --- | --- | --- |
| Whom it taxes (`view`) | A citizen (Pub. 54; treaty Art. XXIX(2)(a)), and a married person who elects with a citizen or resident spouse to be treated as a resident (§6013(g), (h)) | A resident (Folio S5-F2-C1 ¶1.1; treaty Art. XXIX(2)(a)) |
| A person's spouse for its purposes (`view`) | The person they married (§2040(b); Pub. 550), "an individual lawfully married to another individual", so not a common-law partner (Treas. Reg. §301.7701-18(a), (b)(2)) | Their spouse or common-law partner (70(6), 251.1(1)(a), 248(1)): the person the facts say they married, whether they did or are partners (`Status.commonLaw`) |
| When its rule at a death applies (`moment`) | At the death (§1014(a)(1), "at the date of the decedent's death"): the facts as the death leaves them | Immediately before it (70(5)(a)): the facts as they stood then |
| Which part of an account a death changes (`counts`) | The decedent's own share of an account held alone or in common, acquired by inheritance (IRC §1014(b)(1)). Of a joint interest, the part in the gross estate (§1014(b)(9)): one-half of a qualified joint interest, held by the decedent and the spouse as tenants by the entirety or as the only two joint tenants with right of survivorship (§2040(b)), and otherwise the part the decedent furnished (§2040(a)). §2040(b) does not apply if the surviving spouse is not a US citizen (§2056(d)). | The dead person's own share: each capital property of the taxpayer (ITA s. 70(5)(a)). |
| What the death does to it (`atDeath`) | Its basis is its value (§1014(a)), and nothing is realized, whoever died. | It rolls over at its cost (70(6)(c), (d)(ii)) if the person who died was resident in Canada immediately before the death, the spouse or common-law partner it passes to was too (70(6)(a)), and their legal representative does not elect out (70(6.2)). Otherwise it is deemed sold for its value, which becomes its cost (70(5)(a), (b)), whoever died. |
| How a loss is matched (`replacing`) | Acquired within 30 days before or after the sale (§1091(a)); decided as soon as both trades are past | Acquired within 30 days before or after the disposition, and owned at the end of that period (s. 54(a), (b)); decided once it has ended |
| Shelters, our reading | an IRA, a 529 plan, an HSA, and an RRSP under the treaty | an RRSP, a TFSA, a US IRA |
| Shelters, from the text | a 401(k) or 403(b) (§402(a)), a governmental §457(b) plan (§457(a)(1)(A), (g)(2)) | a US 401(k), 403(b) or governmental §457(b) plan, by the member's election (Art. XVIII(7)), each a qualifying retirement plan (General Note ¶10(b)) |
| Does not shelter, our reading | an ordinary account, a TFSA | an ordinary account, a 529 plan, an HSA |

Our reading of what each shelters rests on, for the US, IRC §408 and §408A
(IRAs), §529, §223 (HSAs), and the treaty's Article XVIII(7) with Rev. Proc.
2014-55 (an RRSP); for Canada, ITA s. 146 (RRSPs), s. 146.2 (TFSAs), and a US
IRA as a foreign retirement arrangement (s. 248(1)). None of it is encoded
from the text yet. An employer's plan is: what a 401(k)'s trust, exempt
under §501(a), distributes is taxable "in the taxable year of the
distributee in which distributed" (§402(a)); what a governmental §457(b) plan
defers, and the income on it, is includible "only for the taxable year in
which" it is paid (§457(a)(1)(A)), its trust treated as exempt
(§457(g)(2)(A)); and a resident of Canada who is a beneficiary of a US trust
"generally exempt from income taxation" there "and operated exclusively to
provide pension or employee benefits may elect to defer taxation" in Canada
on its undistributed income (Art. XVIII(7)). The General Note of 2007, ¶10(b)
(Annex B), names among the US's "qualifying retirement plans" "qualified
plans under section 401(a) ... (including section 401(k) arrangements)",
"section 403(b) plans" and "section 457(g) trusts providing benefits under
section 457(b) plans", with SEPs, SIMPLE accounts, §403(a) annuities, the
Thrift Savings Fund and IRAs "funded exclusively by rollover contributions"
from them. It leaves out a §457(b) plan of a tax-exempt employer, which has
no §457(g) trust (the spec's `governmental` wrapper is a government's plan),
and every other IRA, a Roth IRA among them, which Canada shelters by our
reading of s. 248(1) instead. ¶10 defines the term "for purposes of paragraph
15 of Article XVIII", for paragraphs 8 to 13; that the plans it names are the
trusts paragraph 7 describes, and that the member elects, Canada's competent
authority having prescribed no rules (Treasury's Technical Explanation
(2007), Article 13), are **our reading**. Each is also a "superannuation or
pension fund or plan" excluded from a departure's deemed disposition
(s. 128.1(10), (a)(viii)).

What the encodings are told, and do not work out:

* About each person, at the country's legal moment of the death (their
  `Status`, in their `Facts`, `Life.lean`): US citizenship, read of a surviving spouse for §2056(d); residence in Canada,
  read of the person who died and of the spouse for 70(6); and whether the
  dead person's legal representative elects out of 70(6) under 70(6.2), for
  all of their property.
* About each account: its holding, jointly with right of survivorship or by
  the entirety (`Holding.joint`, which takes at least two owners) or alone or
  in common (`Holding.inCommon`); and its owners' weights, which the US reads
  as what each furnished from their own means (§2040(a)) and Canada as each
  owner's own part.
* About each death: who died; the spouse who survives them, if one does: the
  person the facts say they married, if still a member, who is the decedent's
  spouse for §2040(b) and the spouse or common-law partner for 70(6); the
  heirs, from the household, those of them who are members; and each lot's
  value. A share
  passes to the spouse, for 70(6), only if it passes to them alone: by
  survivorship as the only other joint owner, or as the successor to a share
  held alone or in common. For the US
  that is the value §1014(a)(1) to (4) uses: fair market value at the death,
  or another value under an election. For Canada it is fair market value
  immediately before the death (70(5)(a)).

Open points, where the text is unclear or turns on material not supplied.
Those that bear on a definition are marked **Open** in it:

* **Every country applies its rule at every death**, whether or not it taxes
  the person who died. Whoever acquires the property takes the cost the rule
  gives: 70(5)(b) gives "any person who as a consequence of the taxpayer's
  death acquires any property" its value, and §1014(a) sets the basis "of
  property in the hands of a person acquiring the property from a decedent",
  whoever the decedent. A country taxes nothing of the record of someone it
  does not tax (`TaxTreatment.taxedOf`), so the rule's gain in that record is
  never taxed. Which is why each country keeps a record of everyone, not only
  of whom it taxes: an heir it taxes takes the cost from it, and someone it
  starts to tax keeps their cost (§1012: "the basis of property shall be the
  cost of such property"); arriving in Canada (s. 128.1) was not supplied.
* **Whom each country taxes** is read from the status, for the whole person:
  the US's resident aliens (Pub. 54: the green card and substantial presence
  tests) need a fact of US residence the spec does not have, and are left
  out; a nonresident alien's US-source income (§871), s. 2(1)'s residence "at
  any time in the year", and s. 2(3) and 115 on a non-resident's taxable
  Canadian property were not supplied.
* **The legal moment of a death.** With whole days, and a day's events in
  the order the scenario lists them, the two moments differ only in whether
  the facts read include the death itself. Neither country's rule reads
  whether the dead person is a member, so on every household here they give
  the same result.
* **A common-law partner** ("spouse or common-law partner", s. 70(6) and
  251.1(1)(a)) is defined in s. 248(1): one who has cohabited with the
  person in a conjugal relationship for the past 12 months, or is the parent
  of a child of theirs. The facts give one as the person they married, with
  their status saying so (`Status.commonLaw`); Canada reads them as it reads
  a spouse, and the US as no spouse: for it a spouse is "an individual
  lawfully married to another individual", and a marriage under a foreign
  law one "denominated as marriage" there (Treas. Reg. §301.7701-18(a),
  (b)(2)), which a common-law partnership is not.
* §2056(d) was not supplied. It is encoded as the sources describe it: it
  makes §2040(b) not apply when the surviving spouse is not a US citizen. Any
  exception it makes is not encoded.
* s. 70(6.2) makes 70(6) not apply to "any property" for which the legal
  representative elects, and Folio S6-F4-C1 ¶1.5 and the CRA's page on
  capital gains at a death both say the election is made property by
  property, never on a fraction of one. The encoding takes it for all of the
  dead person's property at once (`Facts.electsOutOfRollover`), so it can
  elect for all or none, and an election for some property and not other
  cannot be written down. Encoding it needs an election for each account or
  lot, which the household would give and the rule at a death would be told.
* s. 248(8)(a) makes a transfer under a will or on an intestacy one "as a
  consequence of the death"; it does not name survivorship. A share that
  passes to the spouse by survivorship is taken as so transferred too, and
  every share that passes to the spouse as vested indefeasibly in them within
  the time 70(6) allows. The folio's paragraphs on what is a transfer as a
  consequence of a death (¶1.11 to 1.34) were not collected.
* Community property cannot be written down: a holding is joint or in common.
  Pub. 551's example gives the survivor's own half of community property its
  value too (§1014(b)(6), not encoded), $50,000 of a $100,000 value on a
  basis of $80,000. Stated as held in common, the spec would leave the
  survivor's half at its cost, $40,000, and the whole at $90,000.
* An owner's weight is read as what they furnished, by the US (§2040(a)), and
  as their own part, by Canada, and it divides the account's income. The
  IRS's examples of joint tenants who furnished unequal parts (Pub. 551, Pub.
  559) give each a half interest in the income under local law. So what each
  furnished and what each owns can differ, and an account where they do
  cannot be written down. In those examples only the split of depreciation
  turns on it, which the spec does not model; it would also bear on dividing
  income and on how Canada counts a joint account.
* §2040(a) includes all of a joint interest except what is shown to have been
  furnished by the other owners, and counts what they received from the
  decedent for less than full consideration as the decedent's. The weights
  are taken as shown, net of such gifts. Its proviso for a joint interest
  acquired by gift, bequest or inheritance is not encoded; equal weights give
  its result.
* §2040(a) also names a deposit in joint names payable to either or the
  survivor, which §2040(b)(2) does not. A household states such a deposit as
  `joint` only if it is held as joint tenants.
* Whose a joint account is in Canada, and in what part, is property law that
  was not supplied. The weights are taken as each owner's own.
* 70(5) applies to every taxpayer who dies, so Canada's books realize the
  gain at the death of someone not resident in Canada too. Whether Canada
  taxes that gain (s. 2(3), 115) was not supplied and is not encoded, nor was
  the definition of a taxpayer (s. 248(1)), which is read to include anyone
  who dies. Our earlier reading realized nothing then.
* §1014(b)(9) gives a joint interest a new basis only as far as it is in the
  gross estate. What is in the gross estate of a decedent who was neither a
  US citizen nor resident (§2103 and following) was not supplied; the
  encoding counts by §2040 whoever died.
* The death's spouse is read both as the decedent's spouse (§2040(b)) and as
  the spouse or common-law partner (70(6)), except a common-law partner,
  whom the US reads as no spouse (`US.view`).
* A share of a joint account that passes by survivorship partly to the
  spouse and partly to other joint owners does not pass to the spouse alone,
  so no spouse is named to a country's rule for it: Canada deems all of it
  sold, though 70(6) would roll over the spouse's part. Rolling that part over
  needs the share divided among those who take it, each part under its own
  rule; the lot's one basis can hold the result, so it needs no split.
* Every official example of a joint interest is one property, whose
  survivor has one basis made of two parts (Pub. 559, "Joint interest": "the
  surviving tenant's original basis in the property" plus "the value of the
  part of the property included in the decedent's estate"). A lot of shares
  is read share by share: each share's basis is made of the same two parts,
  so a death splits no lot (`../Simulator/README.md`, "A death").

**Who takes a share at a death** is property law, not tax law, and is not
encoded from a statute: survivorship takes a joint owner's share, and the
successors take one held alone or in common; wills and beneficiary
designations govern only what does not pass by survivorship. The simulator
states the rule (`../Simulator/README.md`, "A death"), and each country's rule
at the death is told the spouse only when the share passes to them.

Not encoded, because the spec has nothing they apply to: §1014(b)(2) to (6)
and (10) (trusts, powers of appointment, community property, property for
which a marital deduction was allowed), §1014(c) (income in respect of a
decedent), (d) (DISC stock), (e) (appreciated property given to the decedent
within a year, which needs gifts and dates; the archived Lexifina model
encodes it with dates), and (f) (the cap at the value finally determined for
estate tax: the value is given); the depreciation sentences of §1014(b)(9);
70(5)(c) and (d),
and 70(6)(d)(i), (d.1) and (e) (depreciable property, land, partnership
interests); 70(7) (untainting a spouse trust). The treaty's
rules at a death (Art. XXIX B) are not encoded. Pub. 551, 559 and 550 state §1014(e), §1014(f)
and §1223(9) in words, with no numbers.

`SpouseTrustEvidence.passing` reads the transfer to a Canadian testamentary
spouse or common-law partner trust under s. 70(6)(b). It uses the will,
residence immediately after vesting, the spouse or partner's income and
exclusive-use rights, and timely proof of indefeasible vesting. A qualifying
property carries at adjusted cost base under s. 70(6)(d)(ii), unless the
legal representative makes the s. 70(6.2) election for that property.
`basis_and_gain` proves that the book valuation carries either cost with
zero gain or fair market value with the decedent's gain or loss. The
invented example elects on one of two properties and books each to the
trust's own record. [Income Tax Act s. 70, consolidation of November 13, 2026](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html).
[CRA Folio S6-F4-C1, effective March 17, 2023, ¶¶1.3–1.5](https://www.canada.ca/en/revenue-agency/services/tax/technical-information/income-tax/income-tax-folios-index/series-6-trusts/folio-4-testamentary-trusts/income-tax-folio-s6-f4-c1-testamentary-spouse-common-law-partner-trusts.html).

Nothing was adapted from the archived Lexifina model; its §1014 encoding
(`USTax/Hunt/Basis.lean`) was read for comparison, and it has no §2040.

The statute modules' own examples check each rule on invented facts. The US
steps up whoever died and whoever survives (§1014(a)). Canada rolls a share
over only to a spouse resident in Canada, when the person who died was too and
no election is made, and otherwise deems it sold (70(5), 70(6), 70(6.2)). A
joint account the surviving spouse furnished all of is half the decedent's in
the US (§2040(b)(1)) and none of it hers in Canada (70(5)(a)), and one held
with a child too is counted by what each furnished (§2040(b)(2)(B), (a)).
Claiming that the US shelters a TFSA, or that Canada rolls a share over to a
spouse resident in the US, fails. The official examples check the rules on
the IRS's and the CRA's own numbers.

## Official examples

The IRS and the CRA publish worked examples of some of these rules. They were
collected from the official sites on 2026-12-11 and are kept outside the
repository. Each that reaches a rule encoded here is an `example` citing its
source, section and revision, with the official numbers. The death rules'
are in each rule's module, under "Examples, from official guidance", run on
the books: the property bought as a few shares divided among its owners by
what each paid, the country's rule at the death on the shares it counts,
and the shares passed, with the basis the survivor's record is left with, or,
for Canada, the gain the deemed sale realizes and the cost to whoever
acquires the property. The wash-sale examples need lots beside the books, so they run
in `../Simulator/Register/Examples.lean`, on the books themselves: the loss
matched, the loss realized and denied, and each lot's basis. What an example needs
that the spec does not model is left out, and its comment says what; a date
or a price an example does not give is taken, and its comment says so. Some copies of the sources carry a third party's restatement after
the official text; the examples follow the official text, and where a
restatement adds to it (one calls Pub. 551's John and Jim "not spouses",
which Pub. 551 does not say) the addition was not used.

No official example contradicts an encoded rule: every number the encodings
can compute is the official one, except where T4037 rounds an average to a
cent before a sale, which s. 47 does not say ("ACB averaging", below). Where
an example reaches past them, or official guidance shows the encoding cannot
say something the statute allows, it is an open point above: the election out of 70(6) made property by
property, community property, and what each joint owner furnished as against
what each owns. Of the wash-sale examples, one reaches past the spec: Pub.
550's same-day example matches 100 of a lot of 250 shares, and the spec adds
the loss to the whole lot (`../Simulator/README.md`).

| Rule | Official examples that pin it | Left out of them |
| --- | --- | --- |
| US: a joint interest counted by what each furnished (§2040(a); §1014(b)(9)) | Pub. 551 (Rev. December 2025), "Property Held by Surviving Tenant", Example: John and Jim, Jim's basis $10,000 + $40,000 = $50,000, and $60,000 had Jim furnished nothing. Pub. 559 (2025), "Joint interest", Example: the Maples, $15,000 + $75,000 = $90,000 | Depreciation allowed before the death (§1014(b)(9), second sentence), and its split by each owner's interest in the income under local law |
| US: one-half of a qualified joint interest, whatever each paid and whoever dies first (§2040(b)) | Pub. 559 (2025), "Qualified joint interest", Example: the Gilberts, $30,000 + $50,000 = $80,000, with either spouse dying, as Pub. 551's "Qualified Joint Interest" says does not matter | Depreciation. The examples do not say the spouses are US citizens, which §2056(d) needs; they are taken to be |
| US: the part counted takes its value as its basis (§1014(a)(1)) | All of the above. Pub. 551 (Rev. December 2025), "Community Property", for the dead spouse's half: $50,000 | The survivor's half of community property (§1014(b)(6)): open, above |
| Canada: each capital property deemed disposed of at its fair market value, which is its cost to whoever acquires it (70(5)(a), (b)) | Income Tax Folio S6-F4-C1 (effective March 17, 2023), Examples 1 and 2: the vacant land's gain of $410,000 − $300,000 = $110,000 and its cost of $410,000, and the share's gain of $30,000, or loss of $70,000, before 70(7)(b)(iii) | Why the property is deemed disposed of: it is listed under 70(7) to untaint a spouse trust. The trust; 70(7)(b)(iii)'s reduction and the share's cost to the trust; the apartment building's rollover to the trust (70(6)(b), (d)(i)) |
| Canada: which accounts it shelters, at a death | No numbers. CRA, "Taxable capital gains on property, investments, and belongings" (modified 2026-01-20), "Investments": gains at a death are reported on investments outside a registered plan or a TFSA | A US IRA, a 529 plan and an HSA. RRSP benefit and claim under ss. 146(8.8) and (8.9) in `Canada/RRSPDeath.lean`. The monthly step still needs the death valuation and claim evidence |
| US: a loss is disallowed when substantially identical stock is acquired within 30 days before or after the sale (§1091(a)) | Treas. Reg. §1.1091-1(h), Example 1: all of the $1,000 loss, the replacement bought 19 days before. Pub. 550 (2025), "Wash Sales", Example 1: the $250 loss | Pub. 550's example gives no dates; they are taken |
| US: the shares acquired are matched in the order of acquisition, earliest first, to an equal number of the shares sold (Treas. Reg. §1.1091-1(c), (d)) | §1.1091-1(h), Example 2, and Pub. 550, "More or less stock bought than sold", Example 1: 75 of 100 shares, $750 disallowed and $250 allowed. §1.1091-1(h), Example 3, and Pub. 550's Example 2: the first 100 of 200 shares bought, $500 to each of the first two lots | Pub. 550's Example 2 gives no prices; they are taken |
| US: the replacement's basis is the sold shares' basis plus the difference in price (§1091(d)) | §1.1091-2(a), Examples 1 and 2: $110 and $90. §1.1091-1(h), Example 2: $3,250 and $1,375, which Pub. 550 figures as $2,750 + $500 and $1,125 + $250. Pub. 550, "Wash Sales", Example 1: $800 + $250 = $1,050 | The day in 1935 the old share was bought |
| US: the replacement's holding period includes the sold shares' (§1223(3)) | §1.1091-1(h), Example 3: the shares bought on February 15, 1956 include the period from September 15, 1954 to February 1, 1956, 504 days. | The example gives no subsequent sale date. |
| US: only a loss is matched, and it reduces no gain (§1091(a)) | Pub. 550, "Loss and gain on same day": the $3,300 loss on the first block is disallowed, and the gains of $2,500 and $3,000 on the others are realized | The dates in 2019 and the price of the 250 shares, taken. The spec adds the loss to all 250 shares, not 100 |
| US: an acquisition other than a purchase counts | Pub. 550, "Wash Sales", Example 2: a bonus award received as pay | No numbers; invented |
| US: a short sale's date is the day it is entered into (Treas. Reg. §1.1091-1(g)) | Pub. 550, "Short sales", Example: the $250 loss | The short sale itself, run as the sale (g) deems it; the year |
| US: a replacement in the taxpayer's IRA disallows the loss and adds no basis; so the US shelters an IRA (`US.shelters`) | Rev. Rul. 2008-5: the $400 loss ($1,000 − $600) denied | When A bought the shares and the IRA's price, taken |
| US: the required annual payment, the lesser of 90% of the year's tax and 100%, or 110% above $150,000 of adjusted gross income, of the year before's (§6654(d)(1)(B), (C); `US.requiredAnnual`) | Pub. 505 (2026), "Required Annual Payment—Line 12c", Example: $64,128 and $46,839, the required annual payment $46,839 | The cents: the spec keeps $64,127.70 and $46,839.10 |
| US: each installment is the required installments to its day less what was paid by then (§6654(b)(3); `Paying.owing`) | Pub. 505 (2026), "Regular Installment Method", Example: $1,800 refigured at $4,100, the third payment $2,175 and the fourth $1,025 (Worksheet 2-12). "Estimated Tax Payments Not Required": withholding of a quarter by each due date leaves nothing to pay | The base is a current-year estimate there; the step pays on the year before's |
| Canada: instalments required only if net tax owing is over $3,000 for the year and for one of the two before (s. 156.1(1), (2)(b); `Canada.required`) | The CRA, "Options to calculate" (2026-01-20), Hugh: $3,500 for several years, then $500 with $250 a month more withheld, and no instalments for 2026. "Who has to pay": over $3,000 for 2026 "and in either 2025 or 2024". The 2026 calculation chart: net tax owing, line 21, the base divided by 4 | The year's own net tax owing, which the step cannot know; the chart's CPP and EI on self-employment |
| Canada: identical properties averaged, an acquisition adding to the pool's number and cost and a disposition taking its proportion (s. 47(1)) | T4037 (Rev. 25), "Identical properties", Example 1: $4,500 for 250, $3,600 for the 200 sold, $900 for 50, $8,250 for 400. Example 2: $16,170.00 for 893.1799 units and $17,625.30 for 963.7228 | Example 2's sale: the guide takes $7,316.00 at the average rounded to a cent; the pool's proportion is $7,315.50 (below) |

These rules have no official worked example, so the statute text is their
only check, or for the shelters our reading:

* Tax withheld at source: §6654(g)(1)'s days on which it counts, s. 156.1(4)'s
  credit of it toward the balance, and its counting toward neither country's
  instalments but the US's. The step's worked years in
  `../Simulator/Tax/Examples.lean` are invented.

* US: §2056(d), which takes §2040(b) away from a spouse who is not a US
  citizen; §2040(b)(2)(B)'s "only joint tenants", for a joint account held
  with a third owner; property held alone by the person who died (§1014(b)(1)),
  whose basis at the death the publications give in words only; a decedent
  who was neither a US citizen nor resident; and which accounts the US
  shelters.
* Canada: how a joint account is counted (70(5)(a)): every example's property
  is held alone. The rollover to a spouse (70(6)(a), (c), (d)(ii)), which
  Folio S6-F4-C1 (¶1.1, ¶1.4) and the CRA's page state in words. The
  requirement that the person who died was resident in Canada (70(6), opening
  words), which neither states. The election out (70(6.2)), which ¶1.5 and
  the CRA's page state in words, property by property. 70(5) at the death of
  someone not resident in Canada. And which accounts Canada shelters, beyond
  the CRA's words on registered plans and TFSAs.
* US wash sales: losses taken in the order of their sales (Treas. Reg.
  §1.1091-1(b)) and an acquisition disregarded for any other loss once it has
  made one nondeductible ((e)): no example has two losses. A spouse's
  acquisition, which Pub. 550 states in words. The rest of the shares' own
  purchase as their replacement.
* Canada's superficial loss, all of it: s. 54(a) and (b), 40(2)(g)(i) and
  53(1)(f). T4037 (Rev. 25), Chapter 5, "Superficial loss", states in words
  the two conditions, that a spouse is an affiliated person, that whoever
  acquires the substituted property usually adds the loss to its cost, and
  that a disposition deemed by a death is not a superficial loss. No folio
  covers it; the archived bulletins IT-387R2 and IT-456R were not collected.
  `../Simulator/Register/Examples.lean` checks the rule on invented trades against
  the statute and T4037's words.

## Holding periods for US sales

`US.classifyHoldingPeriod` implements IRC §1222(1)–(4) for gains and losses
on securities. The holding period runs from the day after the acquisition
trade date through the disposition trade date. The acquisition anniversary is short-term.
The first long-term day is the following day. The production convention
uses February 28 as the anniversary of February 29 in a non-leap year.
The classification and the simulator's year-gap shortcut are proved for
all dates in the Core calendar. [26 USC §1222](https://www.govinfo.gov/link/uscode/26/1222?link-type=html).
[IRS Publication 550, Holding Period](https://www.irs.gov/publications/p550).

For an interest eligible for §1014 basis under §1223(9),
`US.HoldingPeriod.inherit` keeps the earlier of the original holding start
and the day before the prior year's anniversary of death, matching
production's whole-lot step-up. A theorem makes a sale on the date of death
or any later date long-term. A replacement's adjusted start counts back
from its own purchase by the sold shares' duration under §1223(3).
`replacementHoldingStart_tacks` proves that this includes both holding
periods without counting any gap after the loss sale. Production adds the
sold duration in full for an admitted pre-sale replacement. Eligibility and
the allocation of matched shares come from the matching rules.
[26 USC §1223](https://www.govinfo.gov/link/uscode/26/1223?link-type=html).
[26 CFR §1.1223-1(d)](https://www.ecfr.gov/current/title-26/section-1.1223-1).

`US.CapitalRealization` pairs an existing realized gain or loss with its
actual purchase and adjusted start. The short- and long-term signed totals
sum to the original realized amount. `US.CapitalRealization.taxed_record`
proves the same equality after applying the year's shelter rules.
`Books.makeWithHolding` attaches
supplied holding evidence to the record of a dated sale. The register
still applies settlement without assigning adjusted dates to replacement
shares.

## Wash sales and superficial losses

`WashSale.lean` matches a loss to the shares that replace it, the same way
for every treatment; each country's treatment says only what differs
(`replacing`). The US's is in `US/WashSale.lean`, encoded from IRC §1091 and
§1223(3); Canada's in `Canada/SuperficialLoss.lean`, from ITA s. 54
"superficial loss", s. 40(2)(g)(i) and s. 53(1)(f). The order of matching is
Treas. Reg. §1.1091-1's. The register beside the books that records each lot
and each loss, and runs the matching on the books, is the simulator's
(`../Simulator/README.md`, "Matching losses on the books").

| | US: IRC §1091 | Canada: ITA |
| --- | --- | --- |
| The period (`Replacing.days`) | (a): 30 days before and after the date of the sale | s. 54(a): from 30 days before to 30 days after the disposition |
| Held at its end (`Replacing.heldAtEnd`) | Nothing asked: a match is decided as soon as both trades are past | s. 54(b): owned at the end of the period; a match is decided once it has ended, from what is held then |
| What replaces | (a): substantially identical stock or securities, acquired by purchase or a fully taxable exchange; which are substantially identical is given (`Matching.identical`) | s. 54(a): property that is, or is identical to, the property disposed of; which are identical is given |
| Who acquires | (a): the taxpayer; Rev. Rul. 2008-5: also the taxpayer's IRA or Roth IRA; Pub. 550: also a spouse | s. 54(a), (b): the taxpayer or an affiliated person: a spouse or common-law partner (s. 251.1(1)(a)), and oneself (251.1(4)(a)) |
| Which shares, in what order (`matchAll`) | Treas. Reg. §1.1091-1(b): losses in the order of their sales; (c), (d): the shares acquired matched in the order of acquisition, earliest first, to an equal number of the shares sold; (e): a share that replaced one loss replaces no other | Our reading: the same (open, below) |
| How much (`Loss.lossOn`) | (b), (c): the loss on the matched shares | 40(2)(g): nil "to the extent that it is" superficial: the loss on the matched shares (our reading) |
| Where it goes (`Books.matchOp`) | (d): the replacement's basis is the sold shares' basis plus the difference in price: its cost plus the loss | 53(1)(f): added to the adjusted cost base of the substituted property of whoever acquired it ("because of the acquisition by the taxpayer of the property, a superficial loss of any taxpayer"), so a spouse's too |
| A replacement the country shelters | Rev. Rul. 2008-5: disallowed, and the IRA's basis not increased: denied | No cost base to take it: denied |
| Holding period | §1223(3): the replacement's includes the sold shares' (`US.heldDays`) | Not asked: Canada taxes a gain the same however long it was held |
| Which year's law | The law of the sale's tax year, which the loss carries | The same |

An earlier reading here gave 53(1)(f)'s add-back only to the taxpayer's own
substituted property, so a spouse's purchase would add it to nothing. Its
"a superficial loss of any taxpayer", read from the side of whoever acquired
the property, and T4037's "if you are the person who acquires the substituted
property", give it to the spouse.

| Claim | Where |
| --- | --- |
| The period runs both ways: shares replace a sale exactly when each date is within the period of the other, and, where the country needs the replacement held at the end, once the period has ended. So a purchase is matched to a sale from either side of it, by the same test. | `Replacing.replaces_iff` |
| Each loss's matched shares grow by exactly the shares matched to it, and never pass the shares sold. The loss matched is the loss on those shares, rounded down to a cent with the rounding carried, so all a sale's matches add up to its loss on its matched shares, never more than its loss. Each acquisition gives no more shares than it had free. Each match names its sale and its acquisition, may replace that sale, and is denied exactly when the sale's country shelters the replacement's account. And each loss is matched in full, or nothing that may replace it has a share left free. | `matchAll_spec` |

The last sentence gives the rest their meaning: matching nothing would keep
every other claim. Over a whole history, the simulator proves the same of
every match ever made (`Books.runTrades_accountedFor`).

Some choices, each a reading where the text is silent:

* **Rounding a match.** The loss on matched shares is the sale's loss up to
  their end, rounded down to a cent, less its loss up to their start, rounded
  down, as income is divided (`Shares.parts`). Treas. Reg. §1.1091-1(h)
  Example 2's $500 and $250 come out exactly.
* **Shares still held.** A match is made with shares still held when it is
  decided. Canada's needs it (s. 54(b)); the US's is decided as soon as both
  trades are past, so an acquisition after the sale is held then, and one
  before it counts only as far as its shares are still held at the sale.
* **The sold shares' own purchase.** The shares sold are no longer held, so
  they never replace themselves; the rest of their purchase, if it was within
  the period and is still held, does.
* **A lot that has replaced a loss and then sold shares.** Its sales are
  taken to be of the shares that replaced nothing, so it has free only what it
  holds less what it has used: no share replaces two losses, whichever were
  sold.

**Open points**, where the text is unclear or turns on material not
supplied:

* §1091(a) asks only that the taxpayer "has acquired" substantially identical
  stock within the period, not that it still be held. An acquisition before
  the sale that was sold before it is not matched: §1091(d) would adjust the
  basis of shares already sold, which the books cannot. In one tax year the
  total realized is the same either way.
* Whether shares bought in the same purchase as the shares sold replace them
  is not in the supplied text. The spec counts the rest of the purchase, as
  production does.
* Canada's extent and order. 40(2)(g) makes the loss nil "to the extent that
  it is" superficial, and neither s. 54 nor T4037 says how the extent is
  measured when fewer identical shares are acquired, or owned at the end,
  than were sold; in what order several losses and acquisitions are matched;
  whether one acquisition can make two losses superficial; or whether
  identical shares owned at the end but acquired before the period count. The
  spec matches as the US regulation does, each acquired share once, and
  counts an acquisition as far as its own shares are owned at the end, and
  production now does the same. Production used to compute the loss times
  the least of the shares sold, the identical shares acquired in the period
  and those owned at its end, over the shares sold, with older shares counted
  at the end and acquisitions not used up by earlier losses; it cited CRA
  letters 2004-0073011E5 and 2023-0972451E5, the latter counting identical
  shares acquired before the period, and the formula is said to come from the
  archived bulletin IT-387R2. None of the three was collected. Canada pools
  identical shares (s. 47), so which shares are owned at the end may not be a
  question there. Production, with a pooled cost book, takes an acquisition's
  own shares to be those in the lot it made and lots cut from it, so a lot
  merged with other shares holds none of its own; and a purchase a broker
  reported before the book opened is bound to its security's opening lot,
  whose shares at the end go to its reported purchases first, in the order
  made, before any older shares in it. The reading is to be settled with
  pooling (roadmap item 14).
* A loss in an account with several owners is each owner's, in their share.
  Shares acquired in another account count when every owner of the sold
  account owns it too or is affiliated with an owner of it
  (`Matching.ofSpouses`). Where only some are, part of the loss is
  superficial and part is not; the spec matches none of it.
* Who is affiliated with whom is read from the facts: a taxpayer and the
  person they married (s. 251.1(1)(a); Pub. 550, "your spouse"), as the facts
  stand when the loss is matched. A marriage or a death inside a loss's period
  counts from the next settling; neither s. 251.1 nor Pub. 550 says at what
  moment in the period the relation is read. A corporation, partnership or
  trust affiliated with a member is outside the household, and its
  acquisitions are not seen.
* The holding period carried over is counted in days (`US.heldDays`): the
  replacement's own days plus the sold shares'. The adjusted start counts
  back from the replacement purchase by the days the sold shares were held,
  as production does. The supplied texts give the inclusion rule. The
  adjusted start is the production convention for combining the periods.

**Not encoded:** a dealer in stock or securities (§1091(a); Treas. Reg.
§1.1091-1(a)), as a household is not one; contracts and options to acquire
(§1091(a), (f); §1.1091-1(f)); short sales and securities futures contracts
(§1091(e); §1.1091-1(g)), though Pub. 550's short-sale example runs as the
sale (g) deems it; straddles (Pub. 550, "Coordination of Loss Deferral Rules
and Wash Sale Rules"), beyond anything planned; §1.1091-2(b), for a regulated
investment company's average basis; s. 54(c) to (j), except that a deemed
disposition at a death is not a sale in the spec, so never makes a
superficial loss (54(c)); 53(1)(f)(ii), which needs dividends on shares
(s. 112(3)); and 40(2)(g)(iv), a loss on property moved into an RRSP or a
TFSA, as lots do not move between accounts.

**ACB averaging** (ITA s. 47). Canada's records key a taxpayer's shares of a
security by its pool in every account Canada does not shelter
(`Canada.pools`), so a taxpayer's identical properties are one entry of their
record: their number and total cost. An acquisition adds to both
(47(1)(b), `Record.put`), and a disposition takes its proportion of the cost
rounded down to a cent, the rest staying, as a sale out of a lot does
(`Record.take`). T4037's Example 1 comes out exactly; Example 2 up to its sale.
Which lot a sale takes does not change Canada's gain (`Canada.sell_pooled`,
from `Books.sell_pooled`), and a split the US makes leaves Canada's pools as
they were (`Books.split_pooled`).

Readings, and what the text leaves open:

* **Whose pool.** A pool is a taxpayer's, of one property, across every
  account Canada does not shelter: s. 47(1) speaks of "a taxpayer who owns"
  identical properties, whatever holds them. A jointly held lot is read as
  each owner's own part of it, in their weights, entering that owner's pool,
  its shares and cost divided as income is; that is how 70(5)(a) is read for
  the same account. So spouses' pools are each their own, and a spousal
  rollover adds the dead spouse's shares to the survivor's pool at their
  cost. Two securities taken as identical are pooled apart; the household
  names identical properties by one security.
* **Whose record a holding enters.** Each owner's part enters their own
  record. Canada's attribution rules (ITA s. 74.1 to 74.2, not supplied),
  which tax the gain on property one spouse gave the other to the giver,
  would make another member's record the one that realizes it; whose record
  a holding enters is the country's call, and nothing here encodes it.
* **Arriving in or leaving a country** (ITA s. 128.1, not supplied), which
  deems property acquired or disposed of at its value, is not encoded. Every
  member has a record in every country, so the cost is there when it
  starts to matter. **Open:** whether an undivided interest in a share is a
  property identical to a whole share, and how such interests count in
  47(1)(b)(ii)'s "number of the identical properties owned", is not in the
  text; and whose a joint account is, and in what part, is property law not
  supplied (above).
* **Rounding.** 47(1)(b) gives each property's cost as a quotient and says
  nothing of cents. T4037's Example 2 rounds the average to a cent and takes
  400 units at $18.29, $7,316.00; the pool's exact proportion rounded down once
  is $7,315.50, which leaves 50 cents more and ends at $18.39 a unit, not
  $18.38. The spec takes the exact proportion, as a record does; the
  guide's rounding is **open**. Its other figures, and all of Example 1's, do
  not depend on it.
* **A superficial loss's own shares.** s. 54(b) asks whether the taxpayer
  "owns" the substituted property at the end of the period. Under pooling an
  acquisition's own shares cannot be told from the other identical shares, so
  whether its shares count as owned at the end only as far as its own lot
  still holds them, as the spec counts them now, or as far as the taxpayer
  still owns any identical shares, is **open**. CRA letters 2004-0073011E5
  and 2023-0972451E5 and the archived bulletin IT-387R2 are said to bear on
  it and have not been collected. 53(1)(f)'s addition is read as going to
  the pool that holds the substituted property, as production does.

## What a country taxes as it arises

`Taxed.lean` says what a country taxes, for a tax year, of the gains a
household's books realize. A gain realized (`Realized`) has the date it is
realized on, the account it is realized in and its amount, negative for a
loss. Each country keeps a record of each member's beside the books
(`../Simulator/README.md`, "Matching losses on the books"). A country's law for a year taxes the gains realized on dates in that
year in the accounts it does not shelter (`TaxTreatment.taxed`). Each country
reads its own books' record: the US's gains are measured from US basis,
Canada's from Canadian cost.

| Our reading | US | Canada |
| --- | --- | --- |
| Taxes a gain as it is realized in | an ordinary account, a TFSA | an ordinary account, a 529 plan, an HSA |
| Taxes nothing as it arises in | an RRSP, an IRA, a 529 plan, an HSA, a 401(k) or 403(b), a governmental §457(b) plan | an RRSP, a TFSA, an IRA, a US 401(k), 403(b) or governmental §457(b) plan |

That is each treatment's `shelters` again, not a rule of its own, and so our
reading too (above).

| Claim | Where |
| --- | --- |
| Each gain counts once, in the tax year of its date, where the country does not shelter its account. One more gain adds its amount to what a country taxes for a year if it is realized on a date in that year in an account the country does not shelter, and nothing otherwise. So a sale on December 31 counts in that year, and one on January 1 in the next. | `TaxTreatment.taxed_append` |
| What a country taxes in a year is exactly the gain realized that year in the accounts it does not shelter, account by account. | `TaxTreatment.taxed_eq_sum` |
| Nothing realized in an account it shelters changes it: two records that realize the same in a year in each account it does not shelter are taxed the same that year, whatever else they realize. | `TaxTreatment.taxed_frame` |
| Two countries differ exactly on the accounts one shelters and the other does not. On the same record, what one taxes less what the other taxes is the gain in the accounts only the second shelters, less the gain in those only the first shelters. | `TaxTreatment.taxed_sub` |

These are claims about a record. What ties them to the books is the record:
each member's adds up to exactly the gain the books report for them, and
each gain in it is in the account and on the date it was realized
(`Books.runTrades_recorded`, `Books.make_recorded`, `Books.settle_recorded`),
a death's deemed sales among them (`Household.die_spec`). Over a run of the
simulator's step, each member's record is every month's reported gains, so a
year's tax is read from what each month reported (`Run.recorded`,
`Run.taxed`, `../Simulator/README.md`, "The step"). A record that left a gain out would be taxed less and keep every
claim here.

The third claim is about what is realized, not what is traded. A trade in an
account a country shelters can still change what it taxes, through a loss of
an account it does not shelter: a purchase inside the loss's period makes it a
wash sale or a superficial loss, and a sale before the period ends can undo
one in Canada (s. 54(b)). The loss is then realized back in the account it was
sold from, never in the sheltered one. Rev. Rul. 2008-5's $400 loss, replaced
in the taxpayer's IRA, is denied, so the US taxes nothing of it for 2007; with
no replacement it would take $400 off.

Some choices:

* **A matched loss in its sale's account.** A match takes its loss back where
  the loss was realized. A denied loss's replacement is in an account the
  country shelters; taken back there, the denied loss would stand. The
  books' report cannot say this, as a deferral names the replacement's
  key and a denial names no account, so the record beside it does.
* **A matched loss on its sale's date.** The loss is the sale's, so it is
  realized back in the sale's tax year, though the match can be made in the
  next: a loss of December 21 replaced on January 4. So what a country taxes
  for a year is final only once every loss of the year is decided, at the
  first settling after January 30 of the next year at the latest: the US's as
  soon as both trades are past, Canada's once the period has ended. Production
  dates Canada's at the sale too, and the legacy matcher at the match; its
  default settlement reads a year once the year's losses are decided
  (`../Simulator/README.md`).
* **The amount, not its character.** A gain is counted at its amount. Whether
  it is a capital gain, how long it was held and at what rate it is taxed are
  a return's, not stated here.

**Payments.** Beside the gains, what a person is paid (`Payment`): the date,
the account, the amount, and what it is (`Flow`): income from outside, such
as wages or a benefit, wherever it is deposited; what an account earns on
their shares, interest or a dividend, which a country reads where it does not
shelter the account, as it reads a gain; or a withdrawal, which the account's
wrapper says what pays. What a payment from outside or from a security is
(`Item`, `Facts.lean`) is given with it, as a quote is: wages for work in the
US or not, interest and dividends from a US payer or not, a dividend eligible
for Canada's gross-up and qualified for §1(h)(11), and which program pays a
benefit. The step reports each (`../Simulator/README.md`, "The step"). A
dividend reinvested is a purchase the household makes, which the register
already takes.

Open points, where the text was not supplied:

* Which accounts each country shelters is our reading, above. None of the
  provisions it rests on, nor the treaty, was supplied.
* A US citizen's Canadian mutual fund or exchange-traded fund, in a TFSA or
  an ordinary account, may be stock of a passive foreign investment company,
  which the PFIC rules (IRC §1291 and following) tax otherwise. The spec does
  not encode them: a household says which securities it never holds
  (`Plan.forbidden`), whether a fund is a PFIC being data about the
  fund, and the step never acquires one (`../Simulator/README.md`, "The
  step"). The spec realizes a gain only on a sale, at its basis.
* Whether a TFSA's gain is a capital gain on the US return, as an ordinary
  account's is. Production reports it so, on Schedule D by holding period;
  its `TfsaGrowth` facet (Form 1040, line 8z, other income) is not emitted.
  The spec counts the amount only.
* How Canada taxes what a 529 plan or an HSA earns for its resident holder:
  as the holder's, as it arises, or under the rules for a non-resident trust
  (s. 94, not supplied). The spec reads it as the holder's, as it arises.
  Read so, the plan's shares are identical properties the holder owns, and
  production, with a pooled cost book, pools them with the holder's other
  shares of the property (s. 47), measuring a sale's gain from the pool's
  average cost; were the plan a trust, its shares would not be the holder's
  to pool. The spec's books do too: Canada pools a 529 plan and an HSA,
  which it does not shelter (ACB averaging, above), and so does the
  simulator's step, which runs on them.
* Whom each country taxes at all, by citizenship or residence, is not
  encoded: the record is the household's, and the examples' taxpayer is a US
  citizen resident in Canada.
* What a country taxes when money leaves an account it shelters, such as an
  RRSP's withdrawal or a 529 plan's distribution not spent on education, and
  what a contribution deducts, are not stated.
* The US measures a gain in US dollars and Canada in Canadian dollars
  ("Currencies"). The records of shares are still in one currency (roadmap
  item 10).

## Foreign tax credits and the treaty

How much of two countries' tax on the same income stacks, for a household
both tax: US citizens resident in Canada, among others. Tax is figured per
return. Each country partitions the members it taxes into returns (the US: a
married couple files one joint return or two separate ones, as the household
elects; Canada: one return per person), and a return's income is the sum of
its members'. The schedule, the §904 limit, and the NIIT's threshold apply to
a return.

**What is stated.** A return's income (`Income`, `ForeignTax.lean`): cents of
each kind (wages, interest, dividends, gains, pensions, benefits) by where it
arises (`Source`). A pension includes a payment from an IRA, an RRSP or a RRIF
(Art. XVIII(3)(a); the TE of the 2007 Protocol, Article 13); the US may tax a
resident of Canada on one from a US plan, up to 15% of a periodic payment
(XVIII(2)(a)), and on no social security benefit (XVIII(5)(a)). Both are
passive category income, as annuities (Pub. 514, "Passive income generally
includes ... Annuities"; the Form 1116 instructions).
Treaty Art. XXIV(3) deems income the other country may tax under the treaty to
arise there, the rest at home; Articles X, XI, XIII(4) and XV say which, for an
item of a US citizen resident in Canada (`CanadaUS.source`): a US company's
dividend arises in the US; interest, a gain on shares, a Canadian company's
dividend and wages for work in Canada arise in Canada, and so do wages for
work in the US that XV(2) exempts. Where the US's own rules source at home
what the treaty puts in Canada, the income is `resourced`: interest from a US
payer (Pub. 514, Table 2), wages XV(2) exempts, and a citizen's gain on which
Canada charges less than 10% (§865(a), (g)(2)). Each country reads its own
books, so each return measures its income from its own basis. A credit for
foreign tax (`credit`) is the tax paid, up to the share of the return's tax
that the income it is paid on bears (`share`): §904(a) and s. 126(1)(b) both
have this shape, and so does the US's allocation of one foreign tax among its
categories (Treas. Reg. §1.861-20(f)). The US's rates for 2026 are Rev. Proc.
2025-32's: §1's schedules for a joint, separate or unmarried return, §1(h)'s
breakpoints, and a highest rate of 37% (`US.rates2026`).

| | US | Canada |
| --- | --- | --- |
| The credit | §901(a), (b)(1); §904(a): per category, passive (interest, dividends, gains) or general (wages) (§904(d); Treas. Reg. §1.904-4(b); Pub. 514), and the category's re-sourced income apart (§904(d)(6); Treas. Reg. §1.904-4(k)) (`US.credit`) | s. 126(1): per foreign country, up to CTOP × FNBI / WI(1) (Folio S5-F2-C1 ¶1.74) |
| Each category's tax | Each foreign tax apportioned by the foreign taxable income in each category and source: each item at the foreign country's amount, in the category of the US item from the same sale or payment (Treas. Reg. §1.904-6(a); §1.861-20(d), (e), (f)) (`US.taxOn`). A category's taxes include those on its income arising in the US, less what the treaty credits (`US.credit`) | |
| What is creditable | The tax legally owed | Non-business-income tax (s. 126(7)): not the part over 15% of income from property, deductible under 20(11) whether deducted or not (Folio ¶1.22), nor what is deducted under 20(12) (`Canada.nonBusinessIncomeTax`). A gain is not income from a property (s. 9(3)) |
| The deduction instead | All of the year's foreign income taxes, or none if any is credited (§164(a)(3), §275(a)(4)), as the household elects for each return (`US.Relief`) | s. 20(12), up to the non-business-income tax, as the household claims (`Canada.deducts`) |
| A capital gain | Counted in the limit at its §1(h) rate's share of §1's highest rate (§904(b)(2)(B), (b)(3)(E)), each basket's part of the return's gain at the rates of the whole, ratably (Treas. Reg. §1.904(b)-1(c), (f)(4)(ii)) (`US.counted`) | Half included in income (s. 38(a)) (`Canada.taxableCapitalGain`) |
| Unused tax | Carried back a year and forward ten, per member and separate limitation; a joint year carries the joint return's, its spouses' taxes and limits set against each other first (§904(c); Treas. Reg. §1.904-2(c), §1.904-3(b), (e)) (`US/Carryover.lean`) | Not carried (Folio ¶1.24) |
| Tax a citizen pays the other country only for being one | | Not creditable on income from a source in Canada (s. 126(7), (d)) |
| Outside every credit | The NIIT: 3.8% of the lesser of net investment income and income over $250,000 (joint), $125,000 (separate) or $200,000 (§1411; Treas. Reg. §1.1411-1(e)) (`US.niit`, `US.owed`, `US/Return.lean`) | |

For a US citizen resident in Canada the treaty orders the two credits
(`Treaty/CanadaUS.lean`). The saving clause (XXIX(2)(a)) leaves the US taxing
its citizen as if there were no treaty, except for Article XXIV (XXIX(3)(a)).
On income arising in Canada, Canada credits nothing (s. 126(7)(d)) and the US
credits Canada's tax up to its own (§904). On income arising in the US,
Canada credits the US tax only up to what a non-citizen would owe (XXIV(4)(a),
(5)(b): `CanadaUS.canadaCredit`): on a dividend, §871(a)(1)(A)'s 30% up to
X(2)(b)'s 15% of the gross; on wages, §1's rates on all of a person's together
(§871(b)), at a separate return's schedule if married and an unmarried
individual's if not (§2(d), §6013(a)(1)), as effectively connected income
(§864(b), (c)) (`CanadaUS.nonCitizenTax`, `CanadaUS.wages_connected`). The US credits Canada's tax after that,
reducing only its tax above that amount, with income re-sourced to Canada as
far as needed (XXIV(4)(b), (5)(c), (6)), as Pub. 514's worksheet "Additional
Foreign Tax Credit on U.S. Income" figures it (`CanadaUS.usCredit`): Canada's
tax on the income is its share of Canada's tax before its credit, less the
credit (Treas. Reg. §1.861-20(f)). What is left of it is a tax of the income's
category, credited under §904 with the category's others (`CanadaUS.leftover`).
The treaty's amounts are for a basket of one category and one source.

| Claim | Where |
| --- | --- |
| A share is never more than the whole, and the shares of parts that make up no more than the whole add up to no more than it. | `share_le`, `sum_share_le` |
| A credit never exceeds the foreign tax paid, nor the share of the tax its income bears, nor the tax. Splitting a basket in two never raises its credit. | `credit_le`, `credit_split_le` |
| No foreign tax is allocated twice: a tax's parts on every category's income from every source add up to no more than it. | `US.sum_taxOn_le` |
| Credits on separate parts of the income never make the tax negative, and leave the tax the rest of the income bears. | `sum_credit_le` |
| The US's credit never exceeds the foreign tax paid, never makes its tax negative, and never reaches the tax its US-source income bears. | `US.credit_le` |
| The US's limit never counts more of a capital gain than the gain, and its baskets never count more of the return's gain than the return does. | `US.counted_le`, `US.counted_capitalGain_le`, `US.sum_counted_le` |
| A US return credits nothing or deducts nothing of its foreign income taxes, and the two add up to no more than the taxes paid. | `US.Relief.split` |
| Carried tax is never used twice: what a member carries into a year, with the year's unused tax, is what the year absorbs, carries back, lets expire and carries on. | `US.Carried.year_conserves`, `US.Carried.couple_conserves` |
| On a joint return the spouses' carried tax adds up, year of origin by year of origin, to the joint return's, and a joint year absorbs, carries back and lets expire as much of it as the joint return would. The spouses' parts of the limit add up to it. | `US.Carried.couple_joint`, `US.limitShares_sum` |
| No US credit reaches the NIIT: a return's US tax is at least the regular tax its US-source taxable income bears, plus the NIIT and §72(t)'s tax. Nothing is owed at or below the threshold, and never more than 3.8% of net investment income. | `US.owed_ge`, `US.niit_zero`, `US.niit_le` |
| Of Canada's foreign tax paid, the creditable part, the 20(11) deduction and the 20(12) deduction add up to the tax paid: none is both credited and deducted, and none is lost. On income from property at most 15% of it is creditable. | `Canada.split`, `Canada.nonBusinessIncomeTax_le` |
| What the treaty lets the US tax a non-citizen on, the US's own rules source at home: income arising in the US is never re-sourced. A gain arises in Canada for both countries exactly when Canada charges at least 10% of it. | `CanadaUS.atHome_of_usMayTax`, `CanadaUS.source_gains` |
| The US's treaty credit never exceeds Canada's tax after Canada's credit, nor reduces the US tax below what a non-citizen would owe. None of Canada's tax is credited twice: its credit, the US's treaty credit and what is left for §904 add up to it. | `CanadaUS.usCredit_le`, `CanadaUS.leftover_add` |
| On a basket both tax, the two countries together collect the larger of their taxes on it, plus whatever Canada left uncredited of what the treaty has it credit; so, where Canada credits that, exactly the larger. The NIIT is on top. | `CanadaUS.combined`, `CanadaUS.combined_max` |
| On income arising in Canada, the worksheet's credit is §904's, and no non-citizen tax is borne. | `CanadaUS.usCredit_canada`, `CanadaUS.nonCitizenTax_canada` |
| Every wage the treaty lets the US tax a non-citizen on is effectively connected, so taxed at §1's rates, not §871(a)'s 30%. | `CanadaUS.wages_connected` |

So the treaty leaves double tax in two places the text allows: what Canada's
own limit (s. 126(1)(b), per country) keeps it from crediting, and the NIIT.
Across baskets a return pays the sum of each basket's larger tax, which can be
more than the larger of the two countries' whole taxes, as each basket's limit
is its own; what the treaty leaves of Canada's tax on US-source income can use
the room in its category's limit.

**Official examples.** Pub. 514 (2025), "Why Choose the Credit?", Example 2:
the $410 credit and $1,090 unused, with the deductions apportioned by gross
income, which the example does not show but its $410 needs, and the deduction
instead, $3,650 of taxable income and $260 more tax; Example 1: $88,000 of
taxable income deducting, $8,414 of tax crediting, and $1,672 between them.
Pub. 514, "Allocation of Foreign Taxes": $4,241, $159, $3,084 and $116, to the
dollar. Pub. 514, "Carryback and Carryover", Examples 1 and 2: $100 carried
back and $100 forward; the 2021 tax absorbed, $150 in 2024 and $50 in 2025.
"Unused taxes carried to deduction year": the $700 credit, or the $600
deduction with $100 absorbed all the same, and $100 carried either way.
"Allocations Between Spouses", Table 5: every amount absorbed, and the $59 and
$54 carried to 2026. Pub. 514, "Capital gain rate differential adjustment",
Examples 4 to 6, and the Form 1116 instructions: the factors 0.4054, 0.5405,
0.6757 and 0.7568 are rate/37% to four places; Mary's $90.54 and Dennis's
$92.97. Form 1116 instructions (2025): dividends passive and wages general
(lines 1a and 1b), the $800 and $1,200 of interest apportioned (line 4b), and
line 19's proportion of 1 and 0. Folio S5-F2-C1, ¶1.74: the $6,000 credit and
$4,000 tax; ¶1.22 to 1.24 in words, on invented numbers. The TE of the 1980
Convention, Art. XXIV, Example A: Canada's $25 credit and $50 tax, the US's
$15 credit, $75 together, and the $37.50 re-sourced; Example B: the $25
deduction, the $15 credit (X(2)(b)'s 15%), $20 each way and $40 together, and
the $50 re-sourced, with the royalty run as a dividend; Example C: the
$34.82 of Canada's tax on the royalty before its credit. Treas. Reg.
§1.861-20(g), Examples 1 and 3: all of a tax in the category of the US item,
though the amounts differ; Example 6: $100x passive and $50x general, with the
royalties run as wages; Example 9: $35x and $45x, whose general part is a
corporation's, run on `share`. Treas. Reg. §1.904(b)-1(g), Examples 1 to 3:
AA's and BB's limit fractions, $128.58/$1,225.72 and $542.86/$2,222.86, and
CC's $2,571.42, with the gains and losses netted as the examples give them.
Rev. Proc. 2025-32, Tables 1, 3 and 4: the tax at every threshold of a joint,
an unmarried and a separate return. Every number is the official one, except
as follows. Pub. 514 multiplies by four-place factors and the spec counts
rate/top exactly, rounding down: where 0.7568 rounds 28/37 up, Beth's $151.36
is $151.35 in the spec, Mary's $251.36 is $251.35 and Dennis's $104.15 is
$104.14. §1.904(b)-1's examples round 15/35 and 25/35 up to four places the
same way: the spec's fractions are $128.57/$1,225.71 and $542.85/$2,222.85.
In Example C the royalty bears $41.82 of US tax to the nearest cent and $41.81
rounded down, as the spec rounds; and the TE credits $26.82 on the royalty,
spreading Canada's credit over all its income, where §1.861-20(f) takes the
credit off Canada's tax on the royalty alone, as Pub. 514's worksheet does,
and the spec credits $19.82. The TE predates the regulation. Pub. 597's
example has no numbers, and runs on invented ones. Form 8960's instructions
give the thresholds; their only worked example is a trust's, and the NIIT is
run on invented returns. The other texts added for this (treaty Arts. X, XI
and XV; IRC §§1, 164, 275, 865 and 871; Treas. Reg. §§1.904-2, 1.904-3 and
1.904-6; ITA s. 9(3) and 38) have no worked examples, and are checked on
invented figures.

**Open points**, where the text is silent, ambiguous or not supplied:

* **Canada's one credit across two categories.** Canada credits US tax per
  country (s. 126(1)) and the treaty caps it item by item (XXIV(4)(a),
  (5)(b)); where a person's US-source income is of two categories, neither
  says, nor the worksheet's line 18, which part of the credit is each
  basket's. Treas. Reg. §1.861-20(f) would apportion Canada's tax after it by
  Canada's taxable income. The treaty's arithmetic takes each basket's credit
  as given.
* **The cap on Canada's credit.** XXIV(4)(a) says Canada's deduction "need
  not exceed" the non-citizen tax; s. 126 itself does not cap it, as
  126(7)(d) excludes only a citizen's tax on income not from a source outside
  Canada. The spec caps it, as the TE's Example A does. On dividends and
  interest the TE caps it at 15% of the gross and says it "may ... exceed" the
  non-citizen tax; 5(b)'s text caps it at the non-citizen tax, which the spec
  follows, with s. 20(11)'s 15% beside it.
* **The US's own tax on a nonresident** (§871). Settled now: wages for work
  in the US are effectively connected income (§864(b), (c)), and a nonresident
  alien is taxed at a separate return's schedule if married and an unmarried
  individual's if not (§2(d), §6013(a)(1); `US/Nonresident.lean`). Still open:
  the §55 tax §2(d) also reaches. A spouse who elects to be treated as a
  resident (§6013(g), (h)) is taxed as a citizen is (`US.view`); how the
  treaty's residence article reads them is not stated. XV(2)(a)'s $10,000 is read per tax year; the text names no period. A
  regulated investment company's interest-related and short-term capital gain
  dividends, which §871(k) exempts, contingent interest (XI(6)), a REIT's
  dividends held over 10% (X(7)(c)) and royalties (Art. XII) are not stated.
* **Re-sourced income.** §904(d)(6) and Treas. Reg. §1.904-4(k) limit
  separately income a treaty re-sources, except under a rule "solely
  applicable to U.S. citizens who are residents" ((k)(1)(iv)(A)). XXIV(3)
  applies to every resident; XXIV(6), applying only to citizens, is the
  exception, and Pub. 514's worksheet figures it on income the US's own rules
  source at home (Step I, Part C). Read either way, each basket of re-sourced
  income is credited up to the US tax it bears (`usCredit_canada`) and kept
  out of the limit on income arising in Canada; read as XXIV(6), the
  worksheet would pool it with the category's income arising in the US. A
  gain on a foreign company's shares could be limited under §865(h) instead,
  apart again, which never credits more (`credit_split_le`). The treaty's
  re-sourcing is the household's choice ((d)(6)(A)(iii)); the spec takes it as
  made. Not choosing it leaves the income sourced in the US and Canada's tax
  on it in the category's taxes (§1.904-6(a)), which can credit more when the
  category has room to spare.
* **Capital gains.** A US return now taxes qualified dividends and net capital
  gain at §1(h)'s rates (`US/Return.lean`). It nets short- and long-term
  results separately before offsetting opposite signs.
  Given taxable amounts by group, `US/CreditLimit.lean` checks whether
  §1(h) lowers tax on a return with ordinary taxable income and adjusts
  both sides of §904(b)'s fraction using `US.counted`. The filer supplies
  any valid election out under Treas. Reg. §1.904(b)-1(b)(3). Special
  25% and 28% rates and the allocation of losses between groups remain open.
* **High-taxed income** (§904(d)(2)(F), Treas. Reg. §1.904-4(c)).
  A passive group above the highest §1 rate moves with its tax into the
  general category in the two-category model. Equality leaves it passive.
  `US.CreditLimit.credit_le` proves that when groups fit the return, the
  regular credit stays within taxes paid and protects tax on domestic
  income. The caller must form these groups after allocating expenses,
  losses and tax. The [regular credit calculation](#us-elections-with-explicit-evidence)
  accepts these groups. The household engine still allocates taxable income
  in proportion to gross income.
* **Elections.** `US/Elections.lean` covers the regular and minimum tax
  before credits for a worker excluding qualifying foreign wages under
  §911. The 2026 ceiling is $132,900 prorated by qualifying days (Rev.
  Proc. 2025-32 §3.39). The excluded amount occupies the lower bands and
  remains in modified income for the NIIT. This assumes no associated
  disallowed deductions. The annual engine still needs the eligibility,
  election and the allocation of uncreditable tax under §911(d)(6).
  The election to claim up to $300 ($600 joint) without the limit (Pub.
  514) remains open. Canada's 20(11) deduction is taken as claimed,
  as the tax over 15% is never creditable. Which elections serve a household
  best is for an optimizer, not the spec.
* **Other countries.** `Canada/ByCountry.lean` applies ITA s. 126(1)
  and BC ITA s. 4.71 to separate net qualifying amounts and non-business
  taxes for each country. The federal credit reduces the tax available in
  that same country for BC. Pooling can overstate the credit. The annual
  engine still needs the source breakdown, including attribution of a
  fund’s foreign taxes, and US treatment of additional countries.
* **Currencies.** The US measures in US dollars and Canada in Canadian dollars,
  each translating a foreign tax at the rate its law names. The dated
  payments and foreign tax translations use `CurrencyReturns.assess`
  ("Currencies").
* **Deductions.** A US return takes the standard deduction and the §219
  deduction, and apportions them to each category by gross income (Form 1116,
  lines 3a to 3g; `US.bears`), as Pub. 514's Example 2 apportions its
  itemized deductions. The separate §63 calculation in `US/Elections.lean`
  accepts allowed regular and minimum tax deductions and removes the
  nonitemizer gift allowance. The caller supplies both amounts. The
  annual engine has no deduction of foreign income taxes (`US.Relief.deducted`), which needs the
  return to itemize (§63(e)); `Relief` stands beside the return.

**PFIC** (IRC §1291 and following) is not encoded, and is not planned: a
household names the securities it never holds, such as a Canadian fund the
US would tax as a PFIC, and the step refuses any basket that would acquire
one, so no month holds one if the opening does not (`Plan.forbidden`,
`Run.forbidden`, `../Simulator/README.md`). Whether a fund is a PFIC is data
about the fund, not §1297's tests worked out.

## A Canadian return

One person's Canadian income tax for a year, federal and British Columbian,
from all of their income (`Canada/IncomeTax.lean`, with the year's amounts in
`Canada/Rates.lean`). Canada taxes each person on a return of their own.

**Income.** By kind, as s. 3 reads it: employment income (s. 5(1), with s.
6's benefits given within it); pension benefits (s. 56(1)(a)(i)), a foreign
retirement arrangement's payments ((C.1)), CPP ((B)) and OAS ((A)); US social
security, taxed "as though it were a benefit under the Canada Pension Plan",
15% exempt (treaty Art. XVIII(5)(a)); RRSP withdrawals (s. 146(8)) and RRIF
payments (s. 146.3(5)); interest and other property income not grossed up;
Canadian dividends, grossed up 15% or, if eligible, 38% (s. 82(1)(b)); and
half of the capital gains less half of the losses, never below nil (s. 3(b),
38): what is below nil is the year's net capital loss (s. 111(8)), carried
forward. Less the RRSP deduction (s. 146(5)) and the CPP enhancement, the first
and second additional contributions up to their maximum (s. 60(e.1)), that is
s. 180.2's adjusted income; less the OAS recovery tax, the lesser of the OAS
and 15% of adjusted income over the threshold (s. 180.2(2)), "tax payable
under Part I.2" and so deducted (s. 60(w)), it is net income; less the
treaty's 15%, "an amount exempt ... because of a provision contained in a
tax convention", to the extent included (s. 110(1)(f)(i)), and less the net
capital losses of earlier years, up to the year's taxable capital gains net of
its allowable capital losses (s. 111(1)(b)), taxable income. The minimum tax
deducts the same amount (s. 127.52(1)(i)(ii); a loss of a year after 2023 is
not grossed up).

**Two parts of one shape.** BC taxes the federal taxable income (BC ITA s.
4(1), 4.1(1)) on the same return, with the same kinds of credit at its own
amounts, so the federal level and BC's are two values of one `Part`, and
every claim about a part holds for both. A second `TaxTreatment` would repeat
shelters, pools, a death and a loss, none of which BC has of its own. A part's
tax is its schedule on taxable income; less its lowest rate (the appropriate
percentage) times its credit amounts: the basic personal amount (s.
118(1)(c), with the federal taper of s. 118(1.1)), the age amount at 65 (s.
118(2); BC ITA s. 4.31), the pension amount (s. 118(3), (7); BC ITA s. 4.32),
the Canada employment amount (s. 118(10), federal only) and the base CPP
contribution and EI premium (s. 118.7; BC ITA s. 4.64); less the dividend
credit, 9/13 and 6/11 of the gross-up federally (s. 121), 15% and 43 11/19%
in BC (BC ITA s. 4.69); rounded down to a cent once; less the foreign tax
credit, up to the share of the tax after personal credits that US-source
income is of taxable income (s. 126(1), (7)), BC's only on what the federal
credit leaves (BC ITA s. 4.71(2)); and, in BC, less the tax reduction (BC ITA
s. 4.301). The minimum tax (s. 127.5) replaces the federal regular tax when
20.5% of adjusted taxable income over $181,440, with gains in full, dividends
not grossed up and half the enhancement (s. 127.52(1)(d), (f), (j)), less half
the personal credits (s. 127.531), less the special foreign tax credit (s.
127.54), exceeds it; BC then adds 40% of s. 120.2(3)'s additional tax (BC ITA
s. 4.8). That additional tax, the minimum amount over the regular tax before
the foreign tax credit and two-thirds of the special credit's excess over the
regular one, is carried forward seven years, per person, and deducted in a
later year up to that year's regular tax before the foreign tax credit over
its minimum amount (s. 120.2(1)), the earliest year's first
(`Canada/Carryover.lean`); BC deducts 40% of what is (BC ITA s. 4.68). In
the year of departure the return is part-year (s. 114): the income while
resident, with the deemed gains, and of the rest of the year what s.
115(1)(a) to (c) tax a non-resident on, for this household pay for work done
in Canada or while resident ((a)(i)); and the basic personal amount, the age
amount and BC's tax reduction in proportion to the days resident (s.
118.91(b)(ii); BC ITA s. 4.76), the other credits on the income while
resident (s. 118.91(b)(i)). Contributions on wages are reported apart: CPP,
CPP2 and EI (`Canada/Payroll.lean`). CPP Schedule 1 reduces the base
employee rate from 4.95% through 2026 to 4.75% from 2027. Both the assumed
law and the projected engine figures apply the change. Schedule 2 leaves
the additional rates alone. The projected employee EI premium outside
Quebec uses the published 2027 rate of 1.64% and ceiling of $70,800, held
at those values in later table years before applying the table index.

The ledger reports Canadian maternity and parental EI separately from
qualifying employer supplements. Both enter taxable income. Only the
supplement enters CPP earnings. Neither enters insurable earnings. The
qualification input assumes the combined weekly payment fits normal pay
and consumes no accumulated credits (EI Regulations s. 38 and Insurable
Earnings and Collection of Premiums Regulations s. 2). Special benefits
are excluded from the EI Act s. 145 repayment base. The US projection
assumes Canadian-source general income for the credit and uses the same
source and category mapping as Canadian wages. This mapping makes no
claim about eligibility for an earned income exclusion. Treaty Article
XVIII(5) excludes unemployment benefits from its social security rule.

A decedent's Canadian final return is exempt from minimum tax under
ITA s. 127.55(c). The ordinary assessment and the final estate quote
use different survival facts. The quote leaves the living bill alone.

For a full year of self-employment with no wages,
`Canada/SelfEmployed.lean` applies CPP s. 10. Under ITA s. 60(e) the
deduction includes half the original base and all additional contributions.
Only the rest is eligible for the s. 118.7(c) credit. At 2026's maximum
the $9,292.90 contribution gives a $5,773.45 deduction and $3,519.45 of
credit base. The 2026 annual assessment for BC residents with only domestic
self-employment uses the same split. The caller establishes full CPP
coverage. Mixed wages, US self-employment and routing from household events
remain open.

| Claim | Where |
| --- | --- |
| Tax is never negative: every amount is a natural number, and a credit larger than the tax leaves it nil. | by construction |
| More income never lowers the tax, for every kind no credit reads (interest, gains and fewer losses, OAS, CPP, RRSP withdrawals, RRIF payments under 65, a foreign arrangement's payments), where neither return pays foreign tax, the minimum binds on neither, and neither carries minimum tax in. Net income and the OAS recovery tax never fall as income rises: the recovery takes less than the income added. | `Return.tax_mono`, `Return.net_le` |
| Canada's two foreign tax credits together never exceed the foreign tax creditable. | `Return.credits_le` |
| A dividend is taxed no more than the same interest on a part whose every rate is at most its credit's fraction of the gross-up. In 2026 every federal rate is, for both kinds, and every BC rate for eligible dividends; BC's 15% on other dividends covers its rates only up to 14.7%. | `dividend_le_interest`; `Canada/Rates.lean` |
| The minimum tax is nil while adjusted taxable income is at most the exemption; in 2026 it never binds on a return with no capital gains and no dividends. | `Return.minimumAmount_zero`, `minimum_without_gains` |
| No contribution exceeds its maximum; wages less the enhancement never fall as wages rise. | `contribution_le`, `Payroll.sub_enhanced_mono` |
| An RRSP deduction never exceeds the claim, the premiums or the limit, and the rest of the limit carries; a year adds no more room than the dollar limit. | `deduction_le`, `newRoom_le` |
| The minimum tax carried forward is never deducted twice: what a person carries into a year, with the year's additional tax, is what the year deducts, lets expire and carries on; a return deducts what the year absorbs. Deducting it never takes the federal tax below the minimum tax, and a year adds to it or has room to deduct it, not both. | `Forward.year_conserves`, `Return.carryover_used`, `Return.minimum_le_federal`, `Return.additional_or_room` |
| A net capital loss is never deducted twice: what a person carries in, with the year's net capital loss, is what the year deducts and what it carries out; the year deducts at most what was carried and its taxable capital gains net of allowable capital losses; and a year has taxable capital gains or a net capital loss, not both. | `Return.losses_conserve`, `Return.capital_or_loss` |
| A part-year return credits no more than a whole year's. | `Return.applicable_le` |
| A departure is never refused, only deems shares sold, and each deemed sale realizes exactly the shares' value less their cost. The security for its tax never exceeds the tax it adds. | `departure_setsCost`, `departure_deemSale`, `deemSale_gain`, `security_le` |

**Net capital losses at death.** ITA s. 111(2) permits claims from
unclaimed net capital losses on the deceased person's final return and
the immediately preceding return. Under s. 111(1.1)(a) and (2)(b), each
claim first deducts up to that return's net taxable capital gains. The
excess is deductible against other income after the total capital gains
deductions under ss. 110.6, 110.61 and 110.62. The preceding return's
excess before that reduction lowers the amount subtracted on the final
return. `DeathLossClaims.deductions_conserve` proves that the two returns
together apply the reduction once and account for the entire loss pool.
`TerminalLoss.lean` takes the elected claims and an available pool at the
common one-half inclusion rate. The explicit 2026 death-year assessment
applies both deductions, computes final federal and BC tax, and reports
the preceding return's revised taxable income. Computing the prior tax
reassessment and routing the claims from household events remain open.
[Income Tax Act s. 111, consolidation of November 13, 2026](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-111.html).
[CRA, Taxable capital gains on property, investments, and belongings, modified January 20, 2026](https://www.canada.ca/en/revenue-agency/services/tax/individuals/life-events/doing-taxes-someone-died/prepare-returns/report-income/capital-gains.html).

**Where the text makes tax fall as income rises**, shown on invented 2026
returns in `Canada/Rates.lean`: wages, while under the employment amount's
cap of $1,501, earn a credit at the lowest rate on each dollar and the EI
credit besides, so $1,000 of wages on a $24,000 pension lowers the tax from
$776.72 to $774.43; eligible dividends at low incomes, whose credit exceeds
the tax the gross-up adds ($103.49 to $89.42 on a $20,000 salary);
and BC's minimum tax, 40% of the federal minimum less the federal regular
tax, which falls as the regular tax rises. Production's pin of about $102 on
the same salary ("How production tax compares") is a two-member household's
year; the two have not been compared. Not claimed either way: pension
income (the pension amount grows at the lowest rate) and US social security,
where rounding each 15% down to a cent can lower taxable income by a cent.
With foreign tax the regular tax less its credit is expected to rise with
income, but is not proved; with the minimum binding and foreign income, the
special credit can rise faster than the minimum.

**Dividends against interest.** At a part's bracket of rate r, a dollar of
dividends instead of interest adds the gross-up g at r and takes off the
credit c × g, so it is taxed less wherever r ≤ c. Federally c is 6/11
(54.5%) and 9/13 (69.2%), above the 33% top rate. In BC c is 43.6% for
eligible dividends, above its 20.5%, and 15% for other dividends, below its
16.8% and 20.5% above $190,405: BC alone taxes $10,000 of them $82.50 more
than interest there. Federal and BC together still tax them less (the two
credits are 84% of the gross-up and the two top rates 53.5%), but that is
shown on a return, not proved: each part rounds on its own. The credits that
read income (the age amount's taper, the federal basic amount's taper, the
OAS recovery tax) read the grossed-up amount, so a dividend costs more of them
than the same interest; the claim holds the personal credits fixed.

**The minimum tax and the departure year.** s. 127.55 spares the year of
death, not the year of departure, and the departure's deemed gains count in
full (s. 127.52(1)(d)). Without capital gains or dividends the 2026 minimum
cannot bind: adjusted taxable income exceeds taxable income by at most half
the enhancement, the schedule has taken $36,932.93 by $181,440, and every rate
above it exceeds 20.5% (`minimum_without_gains`). On a gain alone it binds
from roughly $300,000 to $400,000 of gain: on $600,000 the regular federal tax
is $70,899.99 and the minimum $84,766.77, and BC adds $5,546.71; on $300,000 it
does not; nor on $600,000 with $120,000 of wages. What the minimum adds,
$13,866.78 there, is deducted from later years' regular tax for seven years,
down to their minimum tax (s. 120.2): a later year of $200,000 of pension
deducts all of it, and BC 40% of it. A departing person may have no Canadian
tax to use it against.

**Leaving Canada.** s. 128.1(4)(b) deems each property owned disposed of at
its value, (c) reacquired at it, except real property in Canada, a business's
property, the excluded rights of s. 128.1(10), and a short-term resident's
property. The excluded rights include an RRSP, a RRIF, a TFSA and a foreign
retirement arrangement, such as a US IRA: exactly the accounts Canada
shelters, so on the books a departure is what a death does when it deems a
share sold, at every key of the person's Canadian record, the shares staying
theirs (`departure`, by `TaxTreatment.atDeathOn`). The tax it adds can be secured instead of paid (s.
220(4.5)): the security is A − B less its share of what was paid on account,
$16,500 of it deemed (s. 220(4.51); the CRA's page).

**Gifts** (s. 118.1; BC ITA s. 4.4). The total charitable gifts of a year
are the eligible amounts of the gifts of the individual and their spouse, of
the year and the 5 preceding years, not yet claimed by anyone, the earliest
first ((2.1); `Forward`). Each person's gifts are claimed on one return of
the year: their own, or, as the household chooses (`GiftClaim.claimedBy`),
their spouse's, if each is the other's for Canada and both are members Canada
taxes (`Returns.claimant`). A return claims all of the gifts it may claim, or
what the household names (`GiftClaim.upTo`; "such amount as the individual
claims", s. 118.1(3)), and the rest is carried; its total gifts are the
least of those it claims and 75% of income (s. 118.1(1), "total gifts", B nil, as a
gift of securities has no taxable capital gain, s. 38(a.1)). Each part
credits its lowest rate on the first $200 (`Part.giftFirst`, a figure each
Act fixes, which s. 117.1(2) does not index, in the year's unit of account),
its highest rate on the rest up to the taxable income its highest rate falls
on, and its gift rate on what is left: 29% federally, 16.8% in BC (s.
118.1(3); BC ITA s. 4.4(2)); in
millionths of a cent, before the dividend and foreign tax credits (s.
126(7)). The minimum tax counts three-tenths of the gain on securities given
(s. 127.52(1)(d.1)) and credits four-fifths of the federal gift credit (s.
127.531(c)). A loss on securities given is an allowable capital loss (s.
38(b)).

| Claim | Where |
| --- | --- |
| A gift is never claimed twice: what each person carries in and gives is what the year claims of it, on whichever return claims it, lets expire and carries on; a return uses of its person's and its spouse's gifts exactly its total gifts, its person's first within a year, at most the gifts it claims and 75% of income; and no part credits more than them. | `Forward.both_conserves`, `Returns.giftsOut_conserves`, `Return.gifts_claimed`, `Return.totalGifts_le`, `Return.giftCredit_le` |

Invented examples (`Canada/Carryover.lean`): $1,000 given on $100,000 of
pension, credited $260 federally and $145.60 in BC; $90,000 given claims
$75,000 and carries $15,000. s. 118.1 gives no worked figures.

**Official examples.** T4040 (Rev. 26): Michel's $9,500 deduction and $500
carried, Benoît's $5,000, and Chart 3's 18% and $33,810. The CRA's indexation
table for 2026: the basic personal amount, $16,452 to $181,440 and $14,829
from $258,482. The CRA's payroll pages: CPP's $4,230.45, CPP2's $416 and EI's
$1,123.07; the BC page's base CPP of $3,519.45. The BC government's 2026
pages: the first two bands ($2,820.328 and $3,878.105), the tax reduction's
$690 and $44,952, and BC's minimum tax at 40% of the federal. The emigrant
pages: the exclusions, and the $16,500. Every number is the official one,
except the tax reduction at exactly $44,952: 3.56% of $19,382 is $689.9992,
and rounding it down to a cent leaves a cent of reduction where the page says
none. 5000-G (2025) and 5010-PC (2025) give no worked figures for 2026, only
their lines and the 2025 thresholds; they were read for what is credited (the
pension amount's lesser of line 31400 and $1,000, RRIF income as pension
income at 65). The emigrant pages have no worked example with numbers. The
second update's text, ss. 114, 120.2, 110(1)(f), 60(e.1) and (w), 248(1) and
252(3), has none either, nor the third's, ss. 115 and 118.91 and the Canada
Pension Plan's s. 8(1) to (1.2); the examples are invented: the $13,866.78 carried
and deducted, and a departure on July 1, 2026, after 181 of 365 days, whose
federal basic personal amount is $8,158.38.

**Open points.** Where the text is silent, ambiguous or not supplied:

* **Not supplied.** s. 248(1)'s "appropriate percentage", read as the lowest
  rate, which BC ITA s. 4(1) and s. 118(11) also say; the Canada Pension
  Plan's rates (ss. 11.1, 11.2) and its earnings' definitions, so its base
  and first additional rates are taken from the BC government's page and the
  maximums from the CRA's (s. 8(1) to (1.2), supplied, say which
  contribution is on which earnings, and so that s. 60(e.1) deducts the first
  and second additional ones and s. 118.7 credits the base); s. 118.94,
  a non-resident's credits, and s. 248(1)'s "taxable Canadian property" and
  "treaty-protected property", read below; Part XIII and s. 217, the tax on
  what a non-resident is paid after leaving, and its election; s. 122(1), a
  trust's rate, for the $16,500; s. 146(1)'s "RRSP
  deduction limit" and "earned income", so the limit is given; s. 90, a
  foreign company's dividends, read as not grossed up.
* **The minimum tax carried forward** (s. 120.2). Which year's portion a
  deduction uses is not in the text, which reads the 7 years' total: the
  earliest first is our reading, the order in which none expires that need
  not. The amount "the individual claims" is read as the most it may be. (3)
  is read as written: it is not limited to a year in which s. 127.5 applies,
  so where the special foreign tax credit exceeds the regular one by more
  than half the minimum tax's excess, a year adds some without binding. BC
  ITA s. 4.68's formula lost its layout in the extract; it is read as s.
  4.8's, A × B/C, as its (2) says. (4)'s separate returns are not filed here.
* **A part-year return** (s. 114). "Reasonably ... applicable to the period"
  (s. 118.91(b)(ii); BC ITA s. 4.76(1)(b)(ii)) is read as in proportion to
  the days resident, the days before the departure; the person is read as
  non-resident from the day they leave, as the CRA's page says. s.
  118.91(a) computes the credits of the non-resident part as though it were
  the whole year, and s. 118.94, not supplied, allows a non-resident's
  personal credits only if all or substantially all of their income is taxed
  in Canada (BC ITA s. 4.77 says so of BC's): so the part adds none, read as
  that test failing, and s. 114(c)(ii)'s deductions for it likewise. Of s.
  115(1)(a) to (c), the household has no business or real property in Canada
  (`Canada/Departure.lean`), and its other property is read as no taxable
  Canadian property, or as treaty-protected once its owner is resident in
  the US (Art. XIII(4)); a departure to elsewhere is not read. The pay for
  work in Canada or while resident that comes after the departure is given
  with the income. The departure's date is given with the return; nothing
  yet runs a departure as an event.
* **Spouses and common-law partners** (s. 248(1), 252(3)). A common-law
  partner is given with the facts' spouse (`Status.commonLaw`): whether the 12
  months have run or a child makes them partners, and when 90 days apart end
  it, are the household's to give, and no life event changes it during a
  run. The US reads such a partner as no spouse (Treas. Reg.
  §301.7701-18(a), (b)(2)); a common-law marriage a state recognizes is a
  marriage ((b)(1)), which the facts give as one.
* **BC's "tax otherwise payable"** in s. 4.71(2)(b) is not defined in the
  text supplied; it is read as the federal one, after personal credits and
  before the dividend credit.
* **BC ITA s. 4.1(2)** rounds the tax at each threshold to the nearest dollar;
  the schedule does not, so BC's tax can differ by under a dollar.
* **Gifts.** "Such amount as the individual claims" (s. 118.1(3)) is read
  as an amount of the gifts the return may claim, the credit figured on it,
  as the CRA's Schedule 9 reads it (**our reading**). A return claiming its
  spouse's gifts uses each year's of its own person first (**our reading**:
  (2.1) orders only by year). Part of one person's gifts claimed on each
  spouse's return in one year is not stated, nor the year of death's 100%
  of income ((1)(ii)). A
  part-year return's share of the gift credit (s. 118.91) is not stated.
  More income lowering no tax is claimed only on returns without gifts, as
  the 75% limit grows with income; and the minimum tax can bind on large gifts
  (it credits four-fifths of the gift credit), so `minimum_without_gains`
  supposes none.
* **The top-up tax credit** (s. 118(11), 2025 to 2030) restores 15% on credit
  amounts above the first threshold, $58,523; a household's amounts are far
  below it, so it is nil and not stated.
* **Credits across returns** are not stated: the spouse amount (s. 118(1)(a))
  and transfers of unused credits read the other spouse's return, and pension
  income splitting is an election; a year's returns assembled together would
  carry them.
* **The minimum tax** is stated as far as the household's income reaches:
  the rest of s. 127.52 (rentals, resource and flow-through deductions,
  partnerships, employee options) is of property it does not hold. The
  special foreign tax credit's foreign income is taken as the regular one;
  under s. 127.54(1) a foreign gain would count in full.
* **Leaving Canada.** The short-term resident's exclusion (s.
  128.1(4)(b)(iv)) needs to know which shares were owned on arrival, which a
  pooled record cannot tell; the elections of (4)(d) and (6) are not stated;
  whether BC's tax can be secured the same way is not in the text supplied.
* **Rounding.** A reduction of a credit amount is rounded down to a cent
  before the credit is taken, which can leave a credit larger by under a
  cent's worth of the rate.

**A year's Canadian returns** are assembled from what was reported ("A
year's returns", below), with the minimum tax each person carries
(`Forward`, seven years). Not yet read: a departure's part year. In the
year of a departure the income is the months while resident. A departure would
be an event of the month it happens in: the step runs `departure` on the books
and the year's return reads the gains it reports.
A dated change of status can now change residence (`LifeEvent.apply_status`).
`after_move` describes whom each country taxes at that moment. The annual
assessment still reads year-end facts. A part-year return needs the income
earned while resident and the departure disposition.

### A registered plan at death

For an RRSP the annuitant's deemed benefit immediately before death
starts at fair market value. A matured plan excludes the surviving
partner's qualifying portion. A later deduction depends on the qualifying
payments, intervening payouts and remaining value at the statutory
valuation time. The formula, bounds and two invented examples are in
`Canada/RRSPDeath.lean`. The explicit death-year assessment includes the
benefit net of the supported claim as RRSP income, once per plan identifier.
The caller supplies valuation and claim evidence. Recipient income,
recipient rollovers and the timing of any reassessment remain outside the
monthly step.

Source is [ITA s. 146](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-146.html),
subsections (1), (8), (8.1), (8.8) and (8.9), in the
[November 13, 2026 consolidation](https://github.com/justicecanada/laws-lois-xml/blob/main/eng/acts/I-3.3.xml).

## A US return

One tax engine for a US return: its tax for a year from all of its members'
income, not only gains (`US/Return.lean`, `US.owed`). A return is a grouping of
members, the household's election (§6013(a)); each member's year
(`US.Received`) is read as it is whatever the grouping.

**What is stated.** Gross income by kind (§61): wages, less the deferrals
before tax into a 401(k) or 403(b) excluded up to §402(g)(1)'s limit with the
catch-up at the member's age (§414(v)(2), (5)), none of which is excluded if
the employer sponsoring the plan paid them more than the threshold the year
before, as the catch-up must then be Roth (§414(v)(7); §1.414(v)-2(a)(2)),
and into a governmental §457(b) plan up to its own (§402(e)(3), (g)(1);
§457(a)(1), (b)(2), (c), (e)(15), (18)); designated Roth contributions count
toward the limit but stay in wages, and the excess falls on them first, so
they never change what is excluded (§402(g)(1)(A); §402A(a)(1)); interest; dividends, with
the qualified ones apart (§1(h)(11)); capital gains and losses, each member's
net gain or loss for the year with the losses they carry in, netted on the
return as one taxpayer's (`US/CapitalLoss.lean`): net capital gain (§1222(11))
taxed with the qualified dividends, and of a net loss what §1211(b) allows
against other income, $3,000 or $1,500 on a separate return (§62(a)(3)); retirement
distributions, of which the part §72 includes (`US/Retirement.lean`): a
§401(a), 403(a) or 403(b) plan's (§402(a)), ratably before the annuity
starting date (§72(e)(8)) and by the simplified method after it (§72(d)); a
governmental §457(b) plan's, all of it when paid (§457(a)(1)(A)); a traditional
IRA's, all of a member's IRAs as one contract (§408(d)(2)); a Roth IRA's,
nothing if qualified (§408A(d)(1)) and otherwise contributions first
((d)(4)(B)); an RRSP's or RRIF's under Art. XVIII(7), income first (§72(e)(3);
Rev. Proc. 2014-55 §6); and social security benefits, of which the part §86
includes (`US/SocialSecurity.lean`), as Art. XVIII(5) says which
(`CanadaUS.benefit`). Adjusted gross income (§62) less the §219 deduction,
each member's up to their deductible amount (§219(b)(5)) and all of it up to
the compensation (§219(b)(1)(B), (c)); taxable income (§63(b)) less the 2026
standard deduction, with $1,650 or $2,050 for each member aged 65 (§63(f); Rev.
Proc. 2025-32 §4.14), and less the deduction for seniors: $6,000 for each
member aged 65, each less 6% of modified adjusted gross income over $75,000
($150,000 joint), on any return but a married person's separate one
(§151(d)(5)(C); §63(b)(2)). The regular tax is §1's schedule with §1(h)'s 0, 15 and
20 percent on the qualified dividends and net capital gain stacked on the rest,
never more than §1's rates on all of it (`US.gainsTax`). The foreign tax credit
is §904's, each basket's taxable income its share of the return's by gross
income (`US.creditOn`, `US.bears`); social security benefits arise in the US
(§861(a)(8)), and wages where the work is done (§861(a)(3)). The minimum tax
is §55's: alternative minimum taxable income is adjusted gross income, neither
the standard deduction nor §151's being allowed (§56(b)(1)(D)), with a
separate return's increase; the exemption phases out at 50% from 2026
(§55(d)(4)(A)(ii)(IV)); 26 and 28 percent, with §1(h)'s rates on the gain in
§1(h)'s bands (§55(b)(3)); its own credit on alternative minimum taxable income
(§59(a)); the regular tax it is compared with leaves out §55's tax and
§72(t)'s (§55(c)(1); §26(b)(2)(A), (C)). The NIIT is on adjusted gross income.
§72(t) adds 10 percent of the part included of an early distribution from a
qualified retirement plan (§4974(c)), not from a §457(b) or Canadian plan,
with the exceptions of age 59½, death, separation at 55 (not from an IRA),
and a Roth conversion (§408A(d)(3)(A)(ii)). A nonresident alien's effectively
connected wages are taxed at a separate return's schedule if married
(`US/Nonresident.lean`), unless they elect with a citizen or resident spouse
to be treated as a resident (§6013(g), (h)): then the US taxes them as it
does a citizen (`US.view`).

| A return's income is its members' added up: a joint return reads what its spouses' separate returns read, together, so the grouping changes only the computation. | `US.totals_append` |
| The tax is the sum of its parts: the regular tax less the credit, plus the minimum tax (the larger of the two taxes, each less its credit), the NIIT and §72(t)'s tax. No credit exceeds the tax it is taken against. | `US.total_eq`, `US.credit_le_regular`, `US.amtCredit_le_tentative` |
| No credit reaches the NIIT, §72(t)'s tax or the regular tax on US-source taxable income. | `US.owed_ge` |
| More income of any kind, for any member, never lowers the tax before credits, on a return with no capital loss: the regular tax, the tentative minimum tax, the NIIT and §72(t)'s tax each rise or stay, through §86's inclusion and the phase-outs of the senior deduction and the exemption. The tax after credits never exceeds it. | `US.beforeCredits_more`, `US.beforeCredits_mono`, `US.total_le_beforeCredits` |
| A carried capital loss is never used twice: what a return's members carry in and lose in the year is what the year's gains absorb, what §1212(b)(2)(A) counts as deducted, and what is carried out, short-term and long-term, and a joint return's members' parts are its own. The year's deduction never exceeds $3,000 ($1,500 separately) or the losses' excess over the gains, and a year has a net capital gain or a loss to deduct, not both. | `US.losses_conserve`, `US.Capital.conserves`, `US.Capital.allowed_le`, `US.Capital.netGain_or_excess`, `US.Losses.split_short`, `US.Losses.split_long` |
| A gain stacked on other income costs no less stacked higher, on rates that rise, so the regular tax and the tentative minimum tax rise with the gain, the rest, and the base of the gain's bands. | `US.owed_add_le`, `US.stacked_mono`, `US.gainsTax_mono`, `US.tentative_mono` |
| A qualified Roth distribution changes nothing on the return. | `US.owed_qualifiedRoth` |
| A distribution never includes more than it pays, never recovers more of the investment than remains, and bears §72(t)'s tax only on what it includes. A governmental §457(b) plan's is included whole and bears none. | `US.Distribution.taxable_le`, `excluded_le`, `early_le`, `governmental_taxable`, `governmental_early` |
| No return deducts more than its members' deductible amounts or its compensation, and no member excludes more of their deferrals into either kind of plan than the year's limit at their age and wages the year before, nor more than they deferred before tax. Designated Roth contributions never change what is excluded. | `US.deducted_le`, `US.Received.excluded_le`, `US.roth_excess` |
| §86 never includes more than 85% of the benefits, nothing at or below the base amount, and never less for more income or benefits. | `US.included_le`, `US.included_zero`, `US.included_mono` |
| The minimum tax's exemption never rises with income. | `US.Exemption.allowed_anti`, `US.Exemption.separate_mono` |
| No nonresident alien is taxed at a joint return's rates. | `US.nonresidentFiling_ne_joint` |

Where the text does not make the tax monotone: a deduction lowers it (an IRA
contribution, a deferral, a member turning 65), as it should; and after credits it is not
proved, since a basket's limit is the tax its income bears and so moves with
all the income. §86 can make an extra dollar of other income add $1.85 to
taxable income, and the exemption's phase-out raise the minimum tax's rate to
39% or 42%; and the senior deduction's phase-out adds 6 cents of taxable
income for each dollar for each member aged 65 (12 on a joint return of two).
None makes a dollar cost more than a dollar. Between $98,900 and
$100,800 of a 2026 joint return's taxable income §1(h)'s 15% is above §1's
12%, and there the tax is §1's on all of it.

**Official examples**, each giving the official number: Pub. 915 (2026),
Examples 1 to 3: $2,990, none, and $6,275 of benefits taxable, the first two
also as whole returns, with Example 2's IRA deduction. Pub. 575 (2025),
Worksheet A, Bill Smith: $100 a month and $1,200 recovered, $13,200 taxable;
"Exclusion limited to cost", Example 1: the recovery ends at the cost; the
nonqualified plan's Example: $6,000 included and $1,000 tax free. Pub. 590-B
(2025), Worksheet 1-1, Rose Green: $460 not taxable, $4,540 taxable, and $340
of basis left. Rev. Proc. 2014-55 §7: an RRSP's distribution all included. Form
6251 instructions (2025), Exemption Worksheet: the exemption nil at $978,750,
$1,800,700 and $900,350 at 25%, and a separate return's $920,350 entered as
$925,350; Rev. Proc. 2025-32 §4.10: nil at $1,280,400, $680,200 and $640,200 at
50% in 2026; §4.14: the standard deductions. Notice 2025-67: $24,500 under
§402(g)(1) and §457(e)(15), the $8,000 and $11,250 catch-ups and the ages they
apply at, the $150,000 Roth catch-up wage threshold, $7,500 under
§219(b)(5)(A) and $1,100 more at 50. §1.414(v)-1(h), Example 1: of $18,000
deferred at 55, "the $3,000 is a catch-up contribution". §1.414(v)-2(d), on
its assumed 2027 figures: Example 4, $35,000 from the employer whose pay is
deferred, so no catch-up need be Roth; Example 5, the $5,000 over the limit
that had to be Roth; Example 6, the $1,250 left after $3,750 designated Roth.
Examples 2, 3 and 7 to 8 of §1.414(v)-1 and 1 to 3 of §1.414(v)-2 test a
plan (its deferral percentages, plan years, partners' earnings), not a
return, and are not pinned. The rest of the statute text has no worked
examples: §§151(d)(5), 402A, 414(v), 457, 4974(c), 26(b), 861(a)(3), (8) and
6013(g), (h) give none, nor does the notice. The rest are invented:
the minimum tax binding on a $2,000,000 gain ($23,660), §72(t)'s $2,000, the
NIIT left owed by a credit as large as the tax (a cent more, as each basket's
limit is rounded down), the NIIT of $76 on $5,000 of dividends less the
$3,000 of a net capital loss §1211(b) allows, the schedule a nonresident is taxed at, the senior
deduction at $170,000 of a joint return's income ($9,600), and $40,000
deferred at 61, of which $35,750 is excluded.

**Open points:**

* **Not supplied.** §402(g)(1)(C) and §1.402(g)-2, which exclude a
  catch-up from gross income (the §402 extract stops at (g)(1)(B)): read
  through §1.414(v)-1(a)(1), which points to §1.402(g)-2, and
  §1.414(v)-2(c)(3)(iii)(A) and its Example 5, under which a catch-up made
  before tax that had to be Roth is an excess deferral. §1.402(g)-1(e), on
  excess deferrals: one is read as included in the year deferred, and its
  distribution is not stated. The §457 regulations §1.414(v)-1(a)(3) points
  to.
  §904(a)'s "tax against which such credit is taken": §26(b)'s definition is
  for Part IV and §55(c), so leaving §72(t)'s tax out of the regular tax the
  credit is limited by is still **our reading**. Pub. L. 119-21's effective
  date for the senior deduction (2025), in the notes the extract omits; the
  year's rates carry its $6,000, nil from 2029. In the §911 calculation
  §151(d)(5)(C)(iii)(II) adds the exclusion back for this phase-out.
* **As written.** §414(v)(3)(A)(i) lifts §457(b)(2)'s limit from a
  governmental §457(b) plan's catch-up, but not §457(c)'s, on what "may be
  deferred under subsection (a)", and §457(e)(18)(A)(ii) raises that only by
  "the lesser of any designated Roth contributions made by the participant
  to the plan" and the catch-up; so a catch-up into such a plan is never
  excluded. §1.414(v)-2(c)(3)(i)(D) supposes catch-ups before tax in such
  plans for those not bound by §414(v)(7), but says nothing of §457(c).
* **Our readings.** The share of an excess deferral falling on wages from
  each source (§402(g)(2)(A)(i) lets the member allocate it among plans). The
  year's deferrals are read as totals: §1.414(v)-2(b)(1) counts only Roth
  contributions made before the limit is reached, so their timing within the
  year is not read. One employer sponsors a member's 401(k) or 403(b) plans:
  with several, each has its own wages (§1.414(v)-2(b)(5)) and catch-ups
  (§1.414(v)-1(f)), while §402(g)'s limit is the member's.
* **Gifts** (§170). A return that takes the standard deduction deducts
  §170(p)'s: its members' cash given in the year to an organization of
  §170(b)(1)(A), up to 60% of adjusted gross income ((b)(1)(G)(i), (H)) and
  $1,000, $2,000 on a joint return, below adjusted gross income (§63(b)(4)),
  and in alternative minimum taxable income (no §56 adjustment reaches it)
  (`US.charitable`, `US.charitable_le`). A gift of securities realizes
  nothing and deducts nothing on such a return. Every gift is read as to a
  charity both countries recognize; the treaty's Art. XXI, on gifts across
  the border, was not supplied. **What itemizing would add**, not stated: the
  deduction of securities at their value (§170(e)(1)(A) reduces short-term
  property to its basis), limited to 30% of adjusted gross income
  ((b)(1)(C)), cash to 60%, both after the 0.5% floor ((b)(1)(I)); and the
  carryover of the excess five years ((b)(1)(G)(ii), (C)(ii), (d)(1)), which
  §170(p) disregards, so a household that takes the standard deduction can
  use none of it: it is not carried here. More income lowering no tax is
  claimed only on returns without gifts.
* **Not stated:** individual itemization limits and a deduction of foreign
  income taxes; a head of household; a married
  person filing separately who lived apart from their spouse all year, whose
  §86 bases are $25,000 and $34,000 and not nil; the minimum tax's adjustments
  and preferences beyond the standard deduction, and §59(a)(3)'s election;
  disability and substantially equal payments as §72(t) exceptions; §72(b)'s
  general rule for annuities outside a plan; qualified charitable
  distributions; the distribution of excess deferrals (§402(g)(2)); the
  phase-out of the IRA deduction for an active participant in an employer
  plan (§219(g)), whose 2026 ranges Notice 2025-67 gives but which needs to
  know who is one; a §457(b) plan's distribution of what was rolled into it
  from a qualified plan (§72(t)(9)), and its last-three-years catch-up
  (§457(b)(3)); §6013(g)'s duration and termination, and whether the electing
  member's spouse is a citizen or resident, which the household gives.
* **Capital losses** (§§1211(b), 1212(b)). The annual adapter accepts
  separate short- and long-term results. It relies on the caller for
  holding periods. §1212(b)(2)(B)'s adjusted taxable income, when
  negative, is read as nil: (2)(A) then treats nothing as a gain, and the
  whole loss is carried (Pub. 550's worksheet, not supplied, does the same).
  The losses allowed against other income may exceed the rest of it; §86's
  modified adjusted gross income is then read as nil. A joint return's
  carryover is split between the spouses in proportion to each one's losses of
  each character (Treas. Reg. §1.1212-1(c), not supplied: **our reading**).
  The NIIT reads the gains as the return takes them into account (Form 8960
  instructions, "Line 5a": Form 1040's line 7a): net of what the losses
  absorb, and the loss §1211(b) allows against other income, up to $3,000,
  taken off the rest of net investment income, never below nil (the
  regulations the instructions cite, Treas. Reg. §1.1411-4, were not
  supplied). With a capital loss on the
  return, more income lowering the tax before credits is not proved: a gain
  the losses absorb moves less than it adds.
* **Our readings.** A Canadian plan's distribution is net
  investment income, as §1411(c)(5) excludes only US plans. A Canadian social
  security benefit a US citizen resident in Canada receives is included whole,
  as an annuity with no investment (Pub. 915). Benefits are general category
  income arising in the US, so no basket counts them.
* **What a distribution is for the credit.** Its category and source are given
  with it, and a year's returns derive them from the plan's facts: passive,
  as an annuity, arising where the plan is ("A year's returns", below).
  §861(a)(3) sources the part of a pension that is compensation for services
  where they were performed, but not the part that is the plan's earnings
  (Pub. 514's Table 2: where the plan is), which the household's plans are
  read to share; and no supplied text settles whether a pension is passive or
  general category income. Social security benefits arise in the US
  (§861(a)(8)); that they are general category income is our reading.
* **What the return is told.** The foreign taxes it credits, after the treaty,
  with the carried tax a year absorbs; the treaty's own credit
  (`CanadaUS.usCredit`), credited after §904's against the regular tax it
  leaves (`owed`'s `treaty`); not yet §904(b)'s rate differential
  (`US.counted`).

**A year's US returns** are assembled from what was reported ("A year's
returns", below), deferrals before tax into a 401(k), 403(b) or governmental
§457(b) plan among it, with what the sponsoring employer paid the year
before.

**Where production computes it today** (`shared/crates`), for the swap:

* Gross income by kind, and a return's assembly: `tax-optimize/src/settle.rs`
  (`us_tax_owed_at_index`), from Form 1040 lines filled by `tax/src/facet.rs`.
* §1 and §1(h): `tax/src/income.rs` (`us_return`, `us_income`), with
  `tax/src/brackets.rs`, `tax/src/us/federal.rs` and `tax/src/us/cap_gains.rs`.
* The standard deduction: `tax/src/us/federal.rs` (`standard_deduction`),
  applied in `settle.rs`; no §63(f) amount for age 65.
* §219, §86, §55 to 59, §72(t), §151(d)(5)(C) and the deferral limits: not
  computed anywhere found.
* Retirement distributions: `tax/src/facet.rs` puts each whole on a 1040 line
  (a Roth IRA's on a tax-free line); no basis is recovered.
* RRSP deferral and Roth treatment under the treaty:
  `tax/src/treaty/article_xviii.rs`; XVIII(5) is not computed.
* The NIIT: `tax/src/us/niit.rs` and `tax/src/income.rs` (`niit`), on income
  before any adjustment.
* The credit: `tax/src/treaty/article_xxiv.rs` (`compute_ftc`) and
  `settle.rs`.
* A nonresident's tax: not computed.

## A year's returns

The one tax engine for a household both countries tax, US citizens resident
in Canada (`Returns.lean`, `Returns.of`): a year's returns in both countries,
read from what was reported and nothing else, each return's tax from the
pieces above, the credits between the two in the treaty's order, and what
each person carries into the next year. A return holds no state.

**Gifts.** A gift is a payment the person makes out of an account
(`Flow.given`): cash, or securities in kind with Canada's capital gain on
them. The US return deducts the cash under §170(p). In Canada each person's
gifts are claimed on their own return or, as the household chooses
(`Given.claims`, `Canada.GiftClaim`), their spouse's, all of them or what it
names; the rest is carried five years. A loss on securities given counts
with the person's other losses and a gain for nothing
(`Returns.gifts_within`). The [monthly step](../Simulator/Step/Gifts.lean)
records cash gifts up to the flexible spending actually paid. A gift of
securities still needs a books operation to remove shares at cost without
realizing a US gain.

**What it reads.** For each person, the payments to and from them dated in the
year (`Payment`), as each country reads them (`Payment.read`): income from
outside, wherever it was deposited; what an account the country does not
shelter earned, as it reads a gain; and a withdrawal from a pension, an RRSP
or an IRA (`Wrapper.pension`), which both tax (the US under §408(d) and Rev.
Proc. 2014-55, Canada under s. 146(8) and 56(1)(a)(i)(C.1)). Each country's
own record of each person's gains, what it taxes of them in the year
(`TaxTreatment.taxed`). Of each payment of wages from outside, what the
person deferred out of it before tax into a plan of the employer that paid
it (`Deferral`, `Payment.deferred`): into a 401(k) or 403(b), or a
governmental §457(b) plan, as the plan's wrapper says (`Wrapper.deferring`),
which the US return excludes within the year's limits; Canada reads the
wages whole. Beside them the household gives each person's facts
as the year ends, their date of birth (65 for §63(f) and s. 118(2), 59½ on a
distribution's date for §72(t)), each account's wrapper and the election to
file jointly, for each year (`Given`); and each person carries the US's unused
foreign tax in each separate limitation, their investment in each
contract, the wages the employer sponsoring their 401(k) or 403(b) paid
them the year before, and their net tax owing to Canada for it, which the
tax engine sets from what was withheld (`Carry`), all of each pay out of which they deferred
into such a plan (§414(v)(7)(A); `sponsoredWages`).

**Who files, and how.** A country files for each person it taxes who had a
payment or a gain reported in the year, and for each married member, who may
join their spouse's return (`filers`). Canada: one return each. The US: two
spouses, each the other's spouse for the US and both filing, file one joint
return if the household so elects for the year (§6013(a)), and otherwise each
a separate one; an unmarried person their own (`usGroups`).

**In the treaty's order** (XXIV(4) to (6)), for each person and each kind of
their income arising in the US (wages, dividends, pensions): the US tax it
bears, its share of their return's regular tax by its income, of the
return's gross income with the gains net of the capital losses that absorb
them, as s. 126(1)(b)(i) and (7) measure a country's income, qualifying
incomes less qualifying losses (`Returns.lean`, "The US tax an item bears");
the non-citizen tax on it (`CanadaUS.nonCitizenTax`);
Canada's s. 20(11) deduction of the tax over 15% of income from property, and
the non-business-income tax it credits, up to the non-citizen tax; Canada's
return and its tax before and after its credit; Canada's tax on each kind and
source of income, by Canada's taxable income (Treas. Reg. §1.861-20); the
US's treaty credit (`CanadaUS.usCredit`) and what is left of Canada's tax for
§904 (`CanadaUS.leftover`). Then where each person's gain arises, by Canada's
tax on it (§865(g)(2)); and the US return, crediting Canada's tax on its
income arising in Canada, what the treaty leaves, and the carried tax each
member's room absorbs, as one taxpayer's or as two spouses' on a joint
return (`US.Carried.year`, `US.Carried.couple`, `US.limitShares`), then the
treaty's credit. Each Canadian return owes its federal and BC tax, the OAS
recovery tax, and CPP, CPP2 and EI on wages.

| Claim | Where |
| --- | --- |
| The year's returns are read from what was reported in the year alone: the payments dated in it, and the gains each country's records realized in it. | `Returns.returns_year` |
| Each return's tax is the sum of its parts, and no credit exceeds the tax it is taken against: a US return's regular tax less its credits, §904's and the treaty's, plus the minimum tax, the NIIT and §72(t)'s tax; a Canadian return's federal and BC tax, the OAS recovery tax and the contributions, each the Canadian return's own, its two foreign tax credits together no more than the US tax it credits. | `Returns.due_parts` |
| Carried tax is never used twice: for each member of each US return and each separate limitation, what they carried in and the year's unused tax are what the year absorbs, carries back, lets expire and carries on. | `Returns.carried_conserves` |
| The RRSP claim is read from what the run did, within the limit: each Canadian return deducts what its person contributed to an RRSP in the year, up to their RRSP deduction limit, which each person carries, less what is deducted and plus 18% of the year's earned income up to the dollar limit (s. 146(5); T4040, Chart 3). An IRA contribution is deducted within the year's limits (§219(b), `US.Limits`). | `Returns.rrsp_within` |
| Canada's minimum tax carried forward is never deducted twice: what each person carried in and the year's additional tax are what the year deducts, lets expire and carries on, and their return deducts exactly that (s. 120.2). | `Returns.minimum_conserves` |
| A carried capital loss is never used twice, and the year's deduction never exceeds its limit: in the US, per return, as one taxpayer's on a joint return, its members carrying out their parts by their own losses (§§1211(b), 1212(b)); in Canada, per person (s. 111(1)(b)). | `Returns.losses_conserve` |
| A gift is never claimed twice, and its credit or deduction never exceeds its limits: each Canadian return claims exactly its total gifts, at most 75% of income, carrying the rest five years; each US return deducts at most $1,000 ($2,000 joint) and the cash given. | `Returns.gifts_within` |
| The election to file jointly changes only the computation: each person carries the same investment in each contract out of the year whatever the household elects, and on a joint return the members' years are added (`US.totals_append`). | `Returns.investment_election` |
| No return excludes more of a member's deferrals than they deferred, or than the year's limit: each member's year, as their US return reads it, excludes of their deferrals into each kind of plan, out of wages from each source, at most what the run deferred there, and in all at most that kind of plan's limit at their age and at the wages their 401(k)'s sponsor paid them the year before, which they carry (§402(g)(1), §414(v), §457(b)(2), (c); `US.Received.excluded_le`). No one defers more than their wages. | `Returns.deferrals_within`, `Returns.deferredInto_le` |

Every claim holds for every pair of treatments of a year, every household and
every report. The returns read nothing withheld at source: it is tax paid
on account, which the step counts toward the balance, and the engine reads
for the next year's instalments ("When tax is paid", below). The step
assesses the year once every loss of it is decided, and pays each country's
tax by what was withheld, its instalments and its balance, on the days its
law says (`../Simulator/README.md`, "The step"), and
`../Simulator/Tax/Examples.lean` runs an invented household through 2026
with every figure checked by hand.

**Open points**, beside each piece's own:

* A joint return after the year of a spouse's death (§2(a), a surviving
  spouse) is not stated, and a spouse who died in the year with nothing
  reported is not counted as married.
* Each withdrawal is a distribution of its own, and a traditional IRA's is
  figured on the account's value after it, where §408(d)(2) reads all of a
  member's IRAs at the close of the year. Withdrawals from a 529 plan or an
  HSA are not read.
* A person's tax home is read as being abroad exactly when they are resident
  in Canada (§911(d)(3) was not supplied).
* A pension arises where its plan is: Pub. 514's Table 2 sources its earnings
  "Location of pension trust", and its contributions where the services were
  performed, which is taken to be the same place.
* Canada's one credit for US tax (s. 126(1), per country) is divided among the
  kinds of US income by the creditable tax on each; neither text says how
  ("Foreign tax credits and the treaty").
* For §904, Treas. Reg. §1.861-20(e)–(f) allocates tax by foreign taxable
  income after the relevant deductions. `Returns.netCapital` takes the
  Canadian inclusion less the s. 111(1)(b) deduction from the filed return.
  The numerator and denominator both use that remainder. A fully offset
  inclusion receives zero weight (`Returns.sheltered_gain`). Credits for
  US tax on other items stay with those items. This model combines federal
  and provincial tax and uses the regular income base even when minimum tax
  binds. A Canadian minimum-tax calculation can still include a gain that
  regular losses offset. Separate allocation by levy remains open.
* [Stock sales](US/StockSales.lean) treats an ordinary portfolio disposition
  by a US citizen with a Canadian tax home separately. IRC §865(g)(2)
  requires foreign income tax actually paid on that gain of at least 10%.
  On US gains of $150 and $450 with $15.75 and $44.25 paid, only the first
  qualifies. The other gain enters the separate treaty category under
  Articles XIII and XXIV and §904(d)(6). The projection uses Canadian
  residence as a proxy for the foreign tax home.
* Treas. Reg. §1.865-2(a)(3)(i) instead asks whether a hypothetical gain
  would be taxable abroad and the highest marginal rate on it at least 10%.
  Paragraph (a)(5) controls the category. The projection assumes ordinary
  taxable BC stock, a 26.75% top effective rate and ordinary passive losses.
  Foreign offices, affiliates, special property and paragraph (b) exceptions
  need separate facts. The model also assumes past loss balances have the
  same source as ordinary stock losses for the current residence.
* `tax::engine::native::assess_with_sale_evidence` links both dispositions
  by ID, owner and date. It translates CAD payments at the credit quote.
  A payment determines source only. The credit still uses the allocated
  Canadian return tax. `assess_with_sale_taxes` accepts payments alone and
  weights unlinked Canadian stock gains by positive US gains.
* Forecasts have no payment evidence. The model allocates the Canadian
  annual tax on net inclusion by each positive Canadian gain, then tests
  each US gain. For example, $60 on $900 and $100 of Canadian gains gives
  $54 and $6. We found no §865(g)(2) rule prescribing this estimate for
  offsetting sales. Canadian-only income is assigned to ordinary passive.
  Unlinked annual balances, including opening balances and rounding
  differences, enter as one estimated residual per owner. The Canadian
  credit split uses positive Canadian amounts in the respective categories.
  This omits the asset method for excess foreign basis differences.
* The projection limits currently used losses under §1211(b), dividing use
  ratably between sources. Apply losses in the same category first. Under
  §1.904(b)-1(a), net domestic loss limits positive categories to the extent
  net foreign gain exceeds worldwide gain. A remaining foreign loss reduces
  other income in its category, then positive foreign categories ratably
  under §904(f)(5), then domestic income. Regular and minimum tax each use
  these weights with their respective taxable bases. The model omits future
  recapture accounts, high-tax reclassification and preferential rate
  adjustments to these weights. The separate `US.counted` rule is not
  applied by the annual assembler.
* [Loss accounts](US/LossAccounts.lean) treats the subsequent ordering in
  isolation. For one current foreign loss category and three foreign
  baskets, it allocates current losses before recapturing overall foreign,
  separate limitation and overall domestic losses in order. The examples
  include offsetting accounts. The proofs cover conservation and both
  ordinary recapture caps. A filing calculation would still need the
  opening accounts, adjusted income by category and any elections.
* The translated Rust proofs in [Treaty](Engine/Proof/Treaty.lean) cover
  both source tests, the domestic-loss reduction and the proportional share.
  [Sales](Engine/Proof/Sales.lean) connects the reported and estimated
  per-sale payment decisions and the capital weight split to
  [StockSales](US/StockSales.lean). A domestic US sale receives no
  treaty weight. The annual assembly theorem takes aggregate inputs.
  Evidence matching, owner attribution and distribution of the residual
  cents across owners are tested separately. The annual gain tag
  on a member's income record is provisional. Use the per-owner source
  report for a mixed year.
* The US's unused tax carried back to the year before (`US.Moved.back`) is
  refunded at the settlement that assesses the year (`Returns.refund`), as
  the year before's credit grows by it; the minimum tax's own credit takes no
  carried tax and no treaty credit.
* Contributions to an RRSP or an IRA, and withdrawals from the household's
  plans with what is withheld from them, are actions, read by the year's
  returns;
  earned income is read as the year's wages, and no pension adjustment is
  given. Deferrals out of wages into a 401(k), 403(b) or governmental
  §457(b) plan come from outside with the wages (`Pay.deferral`), as the
  employer makes them.
* **Deferrals, our readings.** The wages from the employer sponsoring a
  member's 401(k) or 403(b) are all of each pay that carries a deferral into
  it, of nothing or something; a pay from that employer that carries none is
  not counted (§1.414(v)-2(b)(4), (5): one employer). §3121(a)'s wages are
  read as the pay whole, deferrals included (§3121(v)(1)(A) was not
  supplied). Designated Roth contributions are not stated: no account is a
  designated Roth account (§402A), and they never change what is excluded
  (`US.roth_excess`). A distribution from a 401(k) recovers the investment
  the member carries, which deferrals before tax add nothing to, ratably on
  the balance after it (§72(e)(8)); after its annuity starting date, by the
  simplified method, it is not stated.
* **Canada's view of the plans.** Canada reads the wages whole: the treaty's
  deduction for a resident of Canada whose plan is in the country where they
  work (Art. XVIII(10), limited by the RRSP deduction limit, (11)), and for
  one on a short assignment ((8)), are not stated, nor a US citizen's
  exclusion of a Canadian plan's ((13), (14)). What is withdrawn is a
  superannuation or pension benefit (s. 56(1)(a)(i)), included whole and,
  no life annuity, not pension income (s. 118(7)), as an IRA's is; what
  Art. XVIII(1) exempts, as the US would exclude it for a resident, such as a
  return of after-tax contributions, is not stated.

## When tax is paid

Each treatment says when its year's tax is paid (`Paying`): instalments on
account, each on its day and a share of a base from the year before, whether
tax withheld at source counts toward them, and the balance on its due day.
The step pays them (`../Simulator/README.md`, "The step"). Each instalment is
the shares of the base scheduled up to its day, less what was paid on account
of the year by then, never below nothing (`Paying.owing`): the instalments
paid before its month and, where the law counts it, what was withheld by its
day. So a shortfall is made up at the next instalment, and withholding that
counts lowers the instalments. The balance, once the year is assessed, is the
year's tax less what it refunds and less what was paid on account of it, the
instalments and every amount withheld toward it (`paidOnAccount`), negative
if they paid too much, which the country refunds. So a year's withholding,
its instalments and its balance make its tax, less what it refunds
(`step_balance`).

**Withholding.** A payment from outside, wages, a pension or a benefit, may
carry amounts its payer withholds toward each country (`Pay.withheld`), and
so may a withdrawal the household orders from one of its own plans, an RRSP,
an IRA, a 401(k) or a governmental §457(b) plan (`Withdrawal.withheld`): of
the gross the payer withholds those amounts and deposits the rest. They are
given, as the payment is: payers figure them by tables and the payee's
elections (Forms W-4, W-4P and W-4R, TD1), which the spec does not encode.
Each is paid on account of the person's tax for the year of the payment's
date (s. 156.1(4)(a): "deducted or withheld under section 153 from
remuneration or other payments received by the individual in the year";
§6654(g)(1)), a withdrawal's from each of the plan's owners their part, and
counts as a pay's does: toward the US's instalments on the day withheld and
its balance, toward Canada's balance and, through net tax owing, the next
year's base. The year's returns read the withdrawal whole, gross, as they
read any withdrawal from a plan.

### Withholding from plans

What a payer withholds from a withdrawal stays the household's to give, but
the step refuses and reports one that withholds less than each country
requires (`Plans.minimum`, `step_minimum`; `Withholding.lean`):

| Plan | US | Canada |
| --- | --- | --- |
| 401(k), 403(b), governmental §457(b) | 20% (§3405(c)(1)(B)) | nothing |
| IRA | 10% (§3405(b)(1)) | nothing |
| RRSP | nothing | Reg. 103(4): up to $5,000, $15,000 and above, 7%, 13% and 20% in a province other than Quebec, 5%, 10% and 15% in Quebec, 10%, 20% and 30% outside any province, by where the payee resides (Reg. 100(4)(b)) |

Each is rounded down to a cent, and both together never exceed the
withdrawal (`minimumWithheld_le`), so one that meets them can always be
written down. The rates are constants: the regulation's dollar brackets are
not indexed, and no `TaxTreatment` carries them, so an enactment cannot yet
change them.

What the text leaves open, or the spec does not yet read:

* **Elections to withhold less.** An IRA's payee may elect no withholding
  (§3405(b)(2), Form W-4R), but not on a distribution delivered outside the
  United States to a US citizen or resident (§3405(e)(13)), which is this
  household's case if paid into a Canadian account. Where a payment is
  delivered is not in the spec, so no election is read and 10% is the
  minimum. A direct rollover takes a 401(k)'s distribution out of the 20%
  (§3405(c)(2)); the spec has no rollover. Canada's reduced withholding on
  the CRA's authorization (s. 153(1.1)) was not supplied.
* **What is an eligible rollover distribution.** §3405(c)(3) defers to
  §402(f)(2)(A), not supplied: a required minimum distribution, a hardship
  distribution or one of a series of substantially equal payments is not
  one, and would take (b)'s 10%. The step reads every withdrawal from an
  employer's plan as one; an IRA's as not (**our reading**).
* **The part not included in income** (§3405(e)(1)(B)(ii)), such as a Roth
  account's basis, is no designated distribution; the minimum reads the whole
  gross. Nor is employer securities' exception ((e)(8)) read.
* **Canada's exceptions.** A payment the issuer believes deductible under
  s. 146(8.2), or a periodic annuity payment, is not a lump sum
  (Reg. 103(6)(c)); neither is an action the step has. Reg. 103(4) is for a
  payee resident in Canada: a non-resident's withholding under Part XIII
  (s. 212(1)(l)) was not supplied, and where the payee resides is given for
  the run, not read from the facts, so a move does not change it. Quebec's own
  withholding beside the federal 15% is Quebec's law, not encoded.
* **Each country's plans of the other.** The spec requires nothing withheld
  toward Canada from a US plan, or toward the US from an RRSP: neither text
  binds the other country's payer.
* **Several withdrawals.** Reg. 103(4)'s brackets are read of each
  withdrawal's own gross; whether several in a year are read together is not
  in the text.

**The base** is what the tax engine reads of the year before's returns
(`Assessment.base`; `../Simulator/Tax/Spec.lean`), return by return:

| Country | Instalments | Base | Withholding counts toward | Balance | From |
| --- | --- | --- | --- | --- | --- |
| US (`US/Paying.lean`) | A quarter of the base on April 15, June 15, September 15 and January 15 after (§6654(c), (d)(1)(A)) | Each return's tax, 110% of it if its adjusted gross income was over $150,000, $75,000 on a married person's separate return (§6654(d)(1)(B)(ii), (C), (f)) | The instalments, on the day withheld (§6654(g)(1)), and the balance | April 15 after | §6654; Pub. 505 (2026); Pub. 54 (12/2025) for the balance |
| Canada (`Canada/Paying.lean`) | A quarter of the base on March 15, June 15, September 15 and December 15 (s. 156(1)(a)(ii)) | Each person's net tax owing, their federal, OAS recovery and BC tax less what was withheld from them (s. 156.1(1)); nothing if it and the year before's were each at most $3,000 (s. 156.1(2)(b); `Rates.instalmentThreshold`) | The balance only (s. 156.1(4)); the year before's withholding lowers the base | April 30 after | ss. 156, 156.1; the CRA's instalment pages and 2026 chart; the 5000-G (2025) for the balance |

Every instalment of 2026 falls before its country's balance, the four
quarters make the whole base, and Pub. 505's and the CRA's examples are
pinned (the modules' examples; "Official examples", above).

**Open points:**

* **The year's own tax.** Both countries let a year's instalments rest on the
  year's own tax: the US's required annual payment is the lesser of 90% of it
  and the year before's part (§6654(d)(1)(B)(i)), and its $1,000 floor reads
  the year's tax less what was withheld ((e)(1)); Canada's s. 156(1)(a)(i)
  takes an estimate of it, and s. 156.1(2)(b) requires none if it is at most
  $3,000. The household cannot know it before the year is over, so the step
  pays on the year before's alone, which never asks less than the lesser of
  the two. The annualized installment (§6654(d)(2)) and Canada's
  second-preceding-year option (s. 156(1)(b)) are not stated.
* **Our readings.** §6654(g)(1) deems withholding paid in equal parts on the
  due dates unless the taxpayer establishes when it was withheld; the step
  counts it on its dates, which the household reports, as the equal parts
  would read the whole year's withholding at its first instalment. Canada's
  instalment base is "determined in prescribed manner" (s. 156(3)), and the
  regulation was not supplied: it is read as the year's net tax owing, the
  CRA's chart's line 21, with CPP and EI added only on self-employment, which
  the spec does not have. F in net tax owing (s. 120(2.2)) is read as nil.
  Canada's instalments are not lowered by the year's own withholding; no
  text counts it toward them. An amount withheld toward Canada counts against
  the whole of the year's Canadian tax, contributions included; contributions
  deducted at source by an employer are not told apart.
* **One household, its returns together.** Instalments and balances are paid
  per country for the household, as the returns' tax is assessed; each
  return's base, threshold and 110% are read return by return and added up.
  A married person's separate return reads its own year's filing for
  §6654(d)(1)(C)(ii)'s $75,000, where the statute reads the year the
  instalment is for; Pub. 505's share of a joint return's tax for a spouse
  who then files separately is not stated.
* **Not supplied.** §§6072 and 6151 on the return's due date and payment,
  §6621's rate, ITA ss. 161 and 163.1 on interest and the penalty, and
  s. 248(1)'s "balance-due day": the due days are the Pub. 54 and 5000-G
  dates. Interest and penalties are left out, so an instalment left unpaid
  is made up at the next and otherwise moves to the balance.
* **Withholding on withdrawals, our readings.** What is withheld from a
  withdrawal is an input, and nothing checks it against what a payer must
  withhold: Pub. 505 (2026) withholds 10% of a nonperiodic payment unless the
  payee chooses another rate on Form W-4R, from 0% to 100%, but generally not
  under 10% if it is delivered outside the US, and 20% at least of an
  eligible rollover distribution from a 401(k) or a governmental §457(b)
  plan; T4040 says tax will be withheld from an RRSP withdrawal (Chapter 5).
  Neither §3405 nor ITA s. 153 and its rates was supplied. A withdrawal the
  funding order makes from a plan, to pay spending or tax, still has nothing
  withheld. §6654(g)(2)'s separate
  application of (g)(1) to wage withholding and to other withholding is
  moot: the step counts every amount on its own day. A withdrawal its plan
  cannot pay in full, in cash, is not made: payers pay a gross or nothing;
  no text was read on it. The step does not check that the account withdrawn
  from is a plan, as it is generic in its wrappers; a withdrawal from any
  other is read by neither return, and what it withholds still counts.
* **Not stated:** the US's two-month extension of the time to pay for those
  abroad, which does not stop interest; due days that fall on a weekend or holiday; a deceased
  person's instalments (s. 156.1(3)) and due days; farmers and fishers;
  Quebec.
* A month's tax payments are made after its income and its settling, each
  dated its own day, as the step pays everything of a month in one order.

## The tax engine in Rust

`shared/spec/taxes` is the tax engine in Rust: `taxes::returns::assess` is
`Engine.Input.assess` (`Engine/Spec.lean`), a year's returns and what follows
from them, and each function under it follows the specification's definition
of the same name, definition for definition: `schedule` is `Schedule.lean`,
`ForeignTax.lean`'s `share` and `credit`, and `Carryover.lean`; `us` the US
return (`US/*`), `canada` the Canadian one (`Canada/*`), `treaty`
`Treaty/CanadaUS.lean`, and `returns` `Returns.lean`. Amounts are whole cents
in `u128`, rates millionths, gains `i128`; people and accounts are numbered,
and a function of a person, a kind or a source is a list or a field per
value. It is a crate of its own, beside the books, because it reads none of
them and is translated from its own entry point. The Canadian return holds no
year of departure, which `Returns.of` never files.

`Extracted/Taxes.lean` is its translation by Charon and Aeneas, regenerated
with the books' by `sh rust/extract.sh` from `shared/spec`, which records the
SHA-256 of every source file and of the translation in
`Extracted/Taxes.sha256.toml`; `the_proof_is_about_this_tax_engine` in
`shared/crates/tax/tests/spec_engine_translation.rs` fails if any has changed
since. `taxes/tests/examples.rs` runs the worked year
(`../Simulator/Tax/Examples.lean`) and the official examples above on the
Rust, with the same figures. Run it from `shared/spec/taxes` with
`cargo test`.

`Engine/Contract.lean` says what the Rust must prove (`TaxImpl`): for an
input that means something (`input`, field for field) and is small enough
(`Input.Small`), and every household and law of the year it describes, the
Rust finishes without panicking, and its result means exactly the year the
specification assesses (`output`).

`Engine/Proof.lean` proves the translation is one (`Engine.taxImpl`). An input
means something when every rate is at most 100% and every fraction over more
than nothing, every date is a day, every person a payment, a spouse or a gift claim names is
one of the people, each carryover is ten years long, the gifts carried five and the minimum tax's
seven, and every gain is more than `i128`'s least (`RustTaxes.InputValid`);
its result is then read with nothing clamped (`RustTaxes.OutputValid`). The
proof goes function by function under `Engine/Proof/`: each Rust function
computes the specification's definition of the same name, under bounds on
what it is given (`RustTaxes.big`, 2⁵⁶ cents, for most), and
`Engine/Proof/Tables.lean` derives every bound from `Input.Small`. Canada's
tax of one person is bounded only by 2⁷⁵ cents, since BC's minimum tax scales
the federal one by the ratio of the two lowest rates, which `Input.Small`
leaves free; `Engine/Proof/Wide.lean` restates the pieces that carry it. It
relies on no axiom beyond Lean's standard three, and on Charon and Aeneas
translating faithfully. `Returns.of` is used as it stands: `Engine/Proof/Stages.lean`
names its steps, each the same `let` word for word (`assemble_eq`, by `rfl`).

### Canadian assessments with explicit evidence

`finplan-tax` reads each request as JSON. These operations use nominal CAD
cents and the vendored 2026 tables. Each individual assessment uses the
engine's personal and applicable age amounts and BC tax reduction, plus
the claims in its stated scope. Income must fit within the minimum-tax
exemption. The caller supplies established coverage, eligibility and amounts
for the relevant country and year.

| Operation | Scope |
| --- | --- |
| `canada_self_employed_year` | Full-year BC resident with only domestic self-employment, with supplied CPP coverage and net contributory earnings. Reports the income deduction and applies the separate CPP credit base to federal and BC tax. |
| `canada_foreign_interest_year` | Full-year BC resident with worldwide interest as their sole income. One row per foreign country supplies qualifying net income and creditable tax after withholding recovery, deductions and relief. The BC limit uses what is left of that country's tax after its federal credit. |
| `canada_death_year` | Final BC return with domestic interest, ordinary securities gains and losses and evidenced RRSP inclusions. The elected terminal loss claims share one available pool. Calculates the prior return's revised taxable income from the supplied prior return amounts. |
| `canada_estate_year` | Separate Canadian estate with retained ordinary interest and securities gains. Uses the established rate regime and accounting period ending in 2026 and returns federal tax before credits and the statutory filing date. |

`Engine/Proof/CanadaClaims.lean` relates the extracted arithmetic for
the estate's federal tax, CPP, the RRSP and terminal loss claims, regular
tax and the country limits to their Lean definitions. Evidence parsing,
period selection and output composition have invented command-line
comparison tests. Routing these inputs from monthly household events, the preceding
return's tax reassessment, the estate's provincial return and treaty
settlement on the new claims remain open.
[Command-line examples](../../../crates/cli/tests/canadian_annual_evidence.rs).

The existing `year` operation also takes optional household `evidence` to
apply these Canadian personal assessments or the US elections and credit
below to the household's annual tallies. The member facts, in the order of
the trial's people, establish whether each adult is a US citizen and a BC
resident. A Canadian claim requires a BC-only filer. The US claim applies
to one US-only filing unit. Any other member's annual return still uses
the year engine. The caller establishes the relevant coverage, claim
eligibility, foreign tax amounts and source allocations. The assessment
refuses combinations requiring a treaty interaction, a spousal gift
allocation with a Canadian claim, or an AMT credit limit with the regular
US credit. The Canadian final return uses its explicit loss pool and
reports the preceding year's revised taxable income.
[Household examples](../../../crates/cli/tests/household_tax_evidence.rs).

### US elections with explicit evidence

The `us_elected_year` JSON operation in `finplan-tax` uses 2026 figures and nominal
USD cents. An effective §911 election gives one qualified worker's eligible
wages and qualifying days. An optional §63 election supplies the allowed
itemized deductions separately for regular and minimum tax. The supported
income is wages, taxable interest, qualified dividends and standard-rate
long-term securities gains. The assessment prorates the exclusion, applies
regular and minimum-tax stacking and uses original AGI for the NIIT
calculation. It reports tax before foreign credits. Eligibility, housing
exclusions, §911(d)(6) allocations and routing from monthly household events remain open.
[Command-line examples](../../../crates/cli/tests/us_elected_year.rs).

`us_regular_credit_limit` uses supplied 2026 worldwide ordinary and preferred
taxable amounts and vetted limitation groups. It reassigns high-taxed groups
with their tax, applies §904(b) to the numerator and denominator unless an
eligible election out is supplied, and applies the regular current-year
credit limit. It supports the model's passive and general categories and
its US, Canadian and treaty-resourced sources. Group formation, loss and
expense allocation, disallowed tax, §911 interactions, AMT credits and
carryovers remain outside this assessment.
[Proof of the extracted election and credit calculations](Engine/Proof/USElections.lean).
[Command-line examples](../../../crates/cli/tests/us_elected_year.rs).

## Schedules

`Schedule.lean` is a tax schedule. A schedule taxes income in bands, each at
its own rate, and everything above the last band at a top rate. A band is
given by its width, so thresholds can only rise. A rate is counted in
millionths, which holds every rate production ships exactly, and carries a
proof that it is from 0 to 100%. So a schedule with thresholds out of order,
or a rate below zero or over 100%, cannot be written down.

| Claim | Where |
| --- | --- |
| Tax on no income is zero. | `tax_zero` |
| More income never means less tax. | `tax_mono` |
| A raise never adds more tax than the raise: an extra dollar never costs more than a dollar, nor an extra cent more than a cent. | `tax_raise` |

* **Rounding tax.** Tax is worked out exactly, in millionths of a cent, and
  rounded down to a cent once. That keeps all three claims about a schedule.
  Rounding to whole dollars would break the third: a cent more income could
  cost a dollar more tax.

`Schedule.lean` also taxes invented incomes under an invented schedule, which
is no country's law, and shows false claims failing.

## Currencies

`Currency.lean` is what each country measures in, which rate translates an
amount into it, and how it taxes a gain on disposing of the other currency.
The amounts and each country's records of the currencies other than its own
are the core's cash books (`../Core/README.md`, "Cash in each currency"),
which take the rates and each country's currency as told.

| | US | Canada |
| --- | --- | --- |
| Measures in | US dollars: "all determinations ... in the taxpayer's functional currency", "the dollar" (§985(a), (b)(1)(A)); Pub. 514, Pub. 54 | Canadian dollars (s. 261(2)(a)); another currency is a corporation's election (s. 261(3)) |
| An amount received, paid or realized | at its day's rate: "immediately translate" (Pub. 514) | at the Bank of Canada's rate for the day it arose (s. 261(1) "relevant spot rate", (2)(b)) |
| A foreign income tax | accrued, at its year's average (§986(a)(1)(A)), unless paid before the year or more than two years after it ((B)) or the household elects the day paid ((D), (a)(2)(A)) | at the day it is paid (s. 261(2)(b), with s. 126(1)'s "tax paid"), **our reading** of when a tax arises |
| A gain on the other currency | a §988 transaction, ordinary ((a)(1)(A), (c)(1)(C)), but a personal one recognizes a gain only over $200, all of it ((e)(2)); its loss not, **our reading** (§165(c) not supplied) | the year's net of gains and losses, beyond $200 either way, a capital gain or loss (s. 39(1.1)) |

| Claim | Where |
| --- | --- |
| An amount in a country's own currency is read as it is, whatever the rates. | `translate_home` |
| The US recognizes a personal transaction's gain only above $200, and then all of it. | `US.recognized_personal` |
| Canada counts no more than a year's net currency gain or loss, nothing of the first $200 either way, and the rest in full. | `Canada.currencyNet_le`, `_small`, `_large` |

No official example gives numbers for any of these: Pub. 54's currency
sections, Pub. 514's translation rules and the Form 1116 instructions'
conversion paragraphs have none. The examples are the statutes' arithmetic on
invented amounts, with a claim that Canada's $200 is per disposition failing.

* **Personal or invested.** Cash spent is a personal transaction; cash
  exchanged in an account held to invest is one under §212, whose expenses
  take it out of "personal transaction" (§988(e)(3)), so its gain or loss is
  ordinary. Which a disposition is, is **our reading** of the household's
  purpose; production treats its custody of Canadian dollars as investment.
* **How the US keeps a basis for Canadian dollars.** The core keeps one per
  account, as the US keeps one per lot of shares, which is production's
  consistently applied pro-rata method for each bank account. Its source,
  Treas. Reg. §1.988-2(a)(2)(iii), was not supplied.

`CurrencyReturns.assess` reads each payment at spot on its own day, and
each country's realized gains in the currency in which its books recorded
them. The US excludes small personal gains one disposition at a time
(`usNet_append`) and treats the net investment result as ordinary. Canada
takes the exclusion once per person, after netting across accounts
(`canadaNet_eq`). `Returns.assembleAt` uses each country's amounts to
compute its return. It applies the treaty's wage threshold in US dollars
to both countries' allocations. Foreign taxes are translated when the
other country reads them (`TaxDates.average`, `TaxDates.spot`). Each bill,
refund and instalment base retains its currency.

`CurrencyReturns.common_unit` proves that when both returns read the
same payment amounts and credit tax at parity, giving the engine each
country’s recognized gains and each member’s ordinary currency result
recovers both returns, the refund, the instalment bases and all carries.
It makes no claim of equivalence for different payment and credit rates.

The invented year in `CurrencyReturns.Example` gives one person Canadian
wages, two Canadian-dollar gains on US cash across two accounts and a US
ordinary currency loss greater than the personal exclusion. The US reads
the wages in US dollars and deducts the loss. Canada reads the wages in
Canadian dollars and counts the combined currency gain less C$200.

`Engine/Proof/NativeTreaty.lean` proves the extracted Rust credit stages
against `Returns.assembleAt`. Canada translates the US regular tax and
non-citizen ceiling before applying its deduction and credit limits. The US
stage allocates Canadian tax and Canada's actual credit in CAD before
translating the shares. Both stages agree with the common-unit formulas at
parity, and the same proofs connect the prepared quotes to `TaxDates`. The
stages accept 64-bit cent inputs and positive 32-bit quote terms. The
Canadian proof uses the annual engine's bound on the income base.

**Limits.** One payment date for each person's tax in each country. The
year-end residence stands for tax home throughout the year (§988(a)(3)(A)).
Our reading counts non-excluded personal gains as capital gains and investment
currency gains as passive (Form 1116 instructions) and in net investment
income. The Rust engine proof covers the common-unit `Returns.assemble`
specialization, including each member's ordinary US investment currency
result. `Input.Describes` requires the gain and loss fields to be the
positive and negative parts of that year's net. Either suffices to file
for a person the US taxes. The Rust `assemble_native` entry point accepts
paired payment amounts and resolved per-person credit quotes. It uses the
same return and carry calculations as the common-unit assembler. The Lean
proof relates both returns and all carries to `Returns.assembleAt` under the
bounded input contract. `RustTaxes.assemble_native_dated` connects this to
`CurrencyReturns.assess`. Given the prepared rows, recognized gains,
carry and dated credit quotes, reading the two returns with the report’s
withholding gives the same bills, refund, instalment bases and carry.
That last reading is Lean’s `Report.bills`. The adapter must ensure that
selecting a member’s rows and reading their sources keep the two views
aligned. Length alone is insufficient. The conversion bounds cover, for
example, CAD 4/3 per USD and USD 3/4 per CAD.

Nominal scoring prefers separate USD and CAD assessments. Its forecast
uses the forecast observations and its realized settlement uses the
observed ones. For foreign credits it models a single cash payment at
the payment spot, rounded to nine decimal places for the credit kernel.
USD funding uses the full spot. The initial paycheck estimate uses the
opening spot. Withholding is a household set-aside. It supplies no
evidence of a remittance to a particular country.

The score's `annual_tax_policy` counts paired path-years and common-unit
path-years by reason. For example, an unsourced interest payment can
require the common unit. The annual audit identifies the chosen calculation
and either the native bills or the reason. Malformed inputs still fail.
Non-nominal scoring retains its common-unit model.

For an assessment based on supplied payment evidence, use
`TaxSettlementRewriter::with_native_tax_evidence`. Supply a
`TaxEvidence` for every settled year with each member's payment dates,
payment-rate election, spot quotes and the annual average when the US
uses it. The adapter materializes dated nominal cashflow observations,
rounds them to source cents and translates each receipt at its recorded
rate. Gains keep their original book currency. The simulator requires
both bills to be funded on the same recorded day. It values the CAD bill
in USD at the payment quote. Replay with `nominal_report::replay_native`
and the same evidence to reconcile the USD and CAD bills against their
dated cash receipts.

The local `finplan-tax` operation `native_year` accepts the
[dated annual input](../../../crates/cli/src/bin/finplan_tax/native_year.rs)
on standard input. It reports both native bills and their USD funding value
for the supplied payment date. Years outside the 2026 base require explicit
table indices. The optional opening US loss balance goes to the first
household member and, for two taxpayers, requires joint returns in both
years. The dated adapter refuses
unsupported income or gain classifications, opening income aggregates,
instalments and additional payments or refunds without separate dated
evidence. It also refuses US FICA wages for a Canadian resident because
the Canadian payroll calculation would otherwise assess CPP and EI.
A January opening does not require evidence for a year before the horizon. Completing the Rust share-trade proof remains open.

## How production tax compares

Production's settlement of a year is the engine (`tax::engine`,
`tax_optimize::settle`). `shared/crates/tax-optimize/tests/engine_comparison.rs`
pins, on five invented households, what production's own settlement gave
before the switch, what the engine gives, and why they differ: production let
Canada credit all of the US tax where the treaty has the US credit Canada's
tax on income arising in Canada (Art. XXIV(4) to (6)); it lacked the aged and
senior deductions, §72(t)'s additional tax, the Canada employment and age
amounts, BC's credit for CPP and EI and its tax reduction, and Canada's
minimum tax, and taxed a Canadian corporation's dividends as ordinary in the
US. The engine reads the US gain split by holding period. It has no
self-employment tax, no credit for a third country's tax, no itemized
deduction and no terminal-return loss rule (s. 111(2)); production's
records of these are read as the nearest thing the engine has (`tax::engine`
says which).

**What prices a trade.** Every tax figure an optimizer, a sequencer or the
rebalancer reports, stores or acts on is the engine's dry run of the year
with the candidate's trades (`tax::engine::trial`, `finplan-tax`'s `year`
operation): what each country reads of the year, person by person and facet
by facet, tallied on returns as a run tallies them and assessed as a run's
year is (`tax::engine::assess`). The broker's rebalance planning reprices
each emitted plan by it (`assess_joint_plan`: each country's increment before
credits, the losses each carries out, and the household's tax once each
country has credited the other, which the rebalancer could not report
before), and the solver's reported tax alpha, net benefit and tax change are
the same valuation of the engine's figures. The Roth-conversion sequencer
fills headroom under the engine's own §1 schedule (`tax::engine::figures`).
Production's floating-point return programs are gone.

One thing keeps production's old kernels (`tax::income`): the
piecewise-linear graph of a year the broker's mixed-integer optimizer
searches over (`tax::bridge::compile`), which needs the year's kinks as
positive parts. It is an approximation used only for search and never for a
reported figure. `shared/crates/tax/tests/search_graph_against_engine.rs`
checks it against the engine on invented households: before credits, the US
tax of wages, dividends and long-term gains and losses, the NIIT and the
losses carried out, and Canada's tax and net capital loss on interest and
gains, agree to a dollar. The short-term gain examples agree to a cent
at ordinary rates. Canadian wages, whose CPP and EI credit, employment amount and
enhanced CPP deduction the graph leaves out, put its tax about C$1,400 above
the engine's on C$100,000 and a C$40,000 gain's increment about C$114 above.
The broker uses the same trial returns for its annual tax estimate
(`estimate_annual_tax`) and for departure and expatriation scenarios
(`compute_exit_scenarios`). The departure and expatriation scenarios supply
deemed gains to the engine. The proof covers the assessment given those gains.
Eligibility and the §877A exclusion allocation remain outside that proof.

The rest of this section compares those kernels with the specification:

`shared/crates/tax/tests/spec_tax_agreement.rs` converts every bracket
schedule production ships to the specification's form, exactly: US ordinary
income for married filing jointly, a qualifying surviving spouse and a single
filer, US long-term gains for married and single filers, Canada federal, and
British Columbia. On invented incomes, including some within a few cents of a
threshold, production's tax rounded down to a cent is the specification's, and
production's exact tax keeps all three claims. So does British Columbia's
schedule once the simulation restates its thresholds in federal indexed
units, which the specification cannot write down exactly. The specification's
tax is not extracted to Rust; the test transcribes it.

Production's schedule type, `BracketTable`, is well formed by construction,
as the specification's is: thresholds from zero up, each above the one
before, and every rate from 0 to 100% (`brackets::check_brackets`). Brackets
that are not are refused when a table is built, read from YAML or read from
JSON, and `bridge::compile` runs the same check on the brackets it is sent.
Thresholds out of order, a negative rate, a rate over 100% and a negative
threshold each have a test. Production also refuses two brackets at one
threshold, which the specification can write down as a band of no width, as
the bridge always has.

For a whole return, deductions, credits and the source of a gain can change
as income rises. The schedule theorems alone cannot bound the resulting
change in household tax. The [settlement tests](../../../crates/tax-optimize/tests/spec_tax_claims.rs)
try 18 income types on invented two-member households. They check each
country's pre-credit amounts and check household totals while existing
gains stay in the same foreign tax credit baskets.

| Effect | Example |
| --- | --- |
| The Canadian dividend credit can exceed tax on the grossed-up income. | On a $20,000 salary, $1,000 in eligible dividends lowers modeled Canadian tax by about $53 after BC's low-income tax reduction. |
| A gift deduction limited by income can grow faster than the tax on additional income. | A qualified dividend at the 0% rate can increase the deduction for appreciated property against ordinary income. |
| A carried loss leaves six cents of Canadian taxable gain. | A cent more interest raises combined tax from $51,657.75 to $51,657.76. Using the full inclusion before deducting losses had produced a $4,791.07 fall. |
| With less loss to deduct, a gain can still cross the 10% sourcing threshold. | A cent more interest increases the credit by $1,761.52. Combined tax falls from $27,111.08 to $25,349.57. |

Both regressions read the actual source on both US returns. The native
currency example in `taxes/tests/examples.rs` checks the threshold at equality
and a cent above, with independent US and Canadian gains and a payment quote.

**Where production computes a Canadian return today**, for the engine swap
(roadmap item 13): the federal schedule and basic personal amount in
`shared/crates/tax/src/ca/federal.rs` and the kernel `ca_income` in
`shared/crates/tax/src/income.rs`; BC in `ca/bc.rs`; the gross-up and
dividend credits in `ca/dividends.rs`; CPP, CPP2 and EI in `ca/cpp_ei.rs`;
the minimum tax in `income.rs` (`ca_minimum_tax`); Canada's foreign tax credit
in `tax/src/treaty/article_xxiv.rs`; a RRIF's minimum in
`shared/crates/tax-optimize/src/rmd_rrif.rs` (`ca_rrif_minimum`, with factors
of its own); the deemed disposition at a death in `tax/src/projection.rs`.
No code was found for the OAS recovery tax, the age, pension and employment
amounts, BC's tax reduction, the RRSP deduction limit, the treaty's 15% of US
social security, or the deemed disposition on leaving Canada.

Run them from `shared/` with `cargo test -p tax --test spec_tax_agreement`
and `cargo test -p tax-optimize --test spec_tax_claims`.

## What is left out, on purpose

* **The legal tests.** A person's citizenship and residence, whom they
  married (a life event), an election out of the rollover, which wrapper an account has, whether it is held jointly,
  what each owner furnished, and each lot's value at a death are given, by
  the household and with each death; which securities are identical, or
  substantially identical, and who is affiliated with whom, are given to the
  matching of a loss. Nothing checks them against the law.
  What each country does with them at a death is encoded from the statutes;
  which wrappers it shelters is our reading. See "The US and Canada" for what
  is encoded and the open points.
* **A sale in a sheltered account.** A sale realizes its gain on the books,
  and in the record beside them, whatever its account; a country taxes none of
  it in an account it shelters (`taxed`). The matching of a loss reads the
  shelter too: a loss inside an account the country shelters is none it
  allows or disallows, so it is not matched.
* **Taxing a registered account at a death.** The basis rule applies only to
  accounts a country taxes. The monthly step passes ownership of sheltered
  accounts. The evidence-based final return applies the RRSP deemed benefit
  and deduction separately. Recipient and spouse rollover treatment remain
  open (roadmap item 6).
* **Eligibility and allocation.** The [US](#a-us-return) and
  [Canadian](#a-canadian-return) returns apply the deductions, credits
  and minimum taxes defined for their inputs. The separate 2026 assessments
  take eligible claims and allocated amounts from the caller. For example,
  the US foreign credit limit takes taxable income and tax by group.
  The household engine cannot infer those groups from a broker statement.
* **Which schedule applies.** The schedule theorems hold for any schedule
  with the stated rate bounds. The caller supplies filing and residence
  facts. The Canadian provincial calculation covers BC. Table indices can
  change future amounts, but an index cannot describe a change in the law's
  treatment of income.

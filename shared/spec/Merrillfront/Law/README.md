# Law: what the US and Canada tax, and when it is paid

The household is US citizens resident in British Columbia. Each statute area
is a file under `US/`, `Canada/` or `Treaty/`, which cites the section it
encodes, quotes the words it turns on, and marks its own open readings.

**Output.** [`Returns.of`](Returns.lean): from the year's payments, each
country's record of gains, everyone's facts and what each carries in, the
year's returns in both countries, what is owed, and what each carries out. The
returns are the treaty's to order ([`CanadaUS.year`](Treaty/Year.lean)): it asks
each country for its own ([`US.assess`](US/Year.lean),
[`Canada.assess`](Canada/Year.lean)), and neither country's files read the
other's.
[`TaxTreatment`](Treatment.lean) is a country's law for one year, as a return
reads it: whom it taxes, which accounts it shelters, and its rates. When its tax
is due, and what it does at a death, are beside it (`US/`, `Canada/`).

Rates are for 2025, 2026 and 2027. A later year assumes an earlier year's law,
indexed.

A new year's figures are its `Rates` and nothing else. The dollar amounts beside
the rules are ones their text gives as a number for every year, with no
indexing: the capital loss allowed (§1211(b)), the social security bases
(§86(c)), the net investment income thresholds (§1411(b)), where the seniors'
deduction starts to phase out (§151(d)(5)(C)(iii)), the cap on gifts (§170(p)),
the instalment thresholds (§6654(d)(1)(C)), the $20,000 of Treas. Reg.
§1.904(b)-1(b)(3) and the treaty's $10,000 of wages (Art. XV(2)(a)).

## What is proved

Whatever the [Rust tax engine](../../taxes/src) returns is `Returns.of` to the
cent, with the refund, the next instalments' bases and what is carried
(`RustTaxes.Returned.assess_`), whatever it is given: an amount too large, a
date that is no day or a rate over 100% is refused. So are Canada's figures in
US dollars, and what each country has enacted for a year (`US.enacted`,
`Canada.enacted`): for another year, state it on those pages and in
[`enacted.rs`](../../taxes/src/enacted.rs), and the proof fails if they differ.
Each has a row in [Coverage](../../Coverage.lean).

Not proved: that these readings are right. Official worked examples are checked
beside the law they test.

## Given, not checked

Citizenship, residence, marriage, an account's one owner, its wrapper and the
treaty elections on it, which securities are identical, and a lot's value at a
death.

## Our readings

Where the text is silent, ambiguous or was not supplied:

* **Shelters.** The US shelters an RRSP but not a TFSA. Canada shelters a US
  IRA but not a 529 plan or an HSA. An owner's Roth IRA is sheltered under the
  treaty election only while nothing is contributed as a resident of Canada.
* **Barred losses.** The law bars a loss on shares acquired from 30 days before
  the sale to 30 days after (§1091(a); s. 54, "superficial loss", (a)), share
  for share, and by whoever is affiliated with the seller; we count whoever in
  the household acquired. The forecast bars a loss on as many shares as were
  bought within a month, does not ask whether Canada finds them still owned at
  the end of the period ((b)), and does not add the loss to the cost of what
  replaced them. A lot arrives with any past adjustment already in its cost.
* **Canada's pools.** The exact proportion of the cost is taken, rounded down
  once; the CRA's guide rounds the average first.
* **A gain's source.** The 10% of tax paid abroad (§865(g)(2)) is asked once of
  a person's gains of the year together, not of each sale: US tax can come out
  too low when gains Canada taxes and gains it does not are realized in one
  year. Canadian residence stands for a foreign tax home. A loss is tested by
  the rate a gain would have borne.
* **Foreign tax credits.** The treaty's re-sourcing is taken as chosen. Canada's
  one credit is divided among the kinds of US income by the tax on each. An
  eligible household elects out of the rate differential adjustment. On a joint
  return a foreign loss offsets long-term gain first. High-taxed passive income
  is not moved to the general category.
* **Pensions.** A pension arises where its plan is, and is passive income. A
  Canadian plan's distribution is net investment income. US Social Security
  is general category income. A US employer's pension for life is taken to
  hold nothing its owner paid tax on: if it does (§72(d)), both countries' tax
  comes out too high.
* **Gifts.** Every charity is one both countries recognize. The US deduction
  for those who do not itemize (§170(p)) is for a gift known to be of cash. It
  began with 2026, but a 2025 return is allowed it here too.
* **Instalments.** The household pays the lesser of the year before's share and
  its estimate of the tax so far. This can be under the US safe harbour. The
  addition to tax and interest are not counted. Withholding counts on its date.
* **Rounding.** The forms round each line to the cent; here each part of a
  return is rounded once. Below $100,000 of taxable income the IRS's Tax Table,
  in $50 steps, is a few dollars from the schedule applied here.
* **BC.** The s. 4.301 reduction has no end in the statute.
* **RRSP room** carried out of a year is capped by that year's dollar limit, not
  the next year's: up to $1,580 too little on high earnings.
* **A retroactive enactment** changes nothing already run.

## Not encoded

* Money paid into a US plan: pay deferred into one, and a contribution to an
  IRA. The household's program refuses both.
* Itemized deductions, head of household, a surviving spouse's joint return,
  qualified charitable distributions, and §72(t)'s disability and equal-payment
  exceptions.
* A spouse claiming the other's gifts in Canada, or a claim of less than all (s.
  118.1): Canada's tax comes out too high if one return would use them better.
* The gain or loss on securities given. Canada taxes no such gain but counts
  three-tenths of it in the minimum tax (s. 127.52(1)(d.1)), and allows the
  loss: Canada's tax comes out too low where the minimum tax binds, and too high
  on a loss.
* Interest the US exempts, such as a state's bonds pay (§103). There is no
  word for it: reported as interest, US tax comes out too high.
* A year's foreign tax deducted (§164(a)(3); ITA s. 20(12)) instead of
  credited: each country's tax comes out too high in a year in which the
  deduction would save more.
* Canada's spouse amount, transfers of credits between spouses, pension income
  splitting, and the treaty's deduction for contributions to a US plan.
* A joint return in some years and separate ones in others (§6013(a)): US tax
  comes out too high in a year in which the other would cost less.
* The sale Canada deems at a death when no spouse in Canada inherits (s. 70(5)):
  a spouse abroad is refused, and with none living the gain is not taxed, so
  Canada's tax comes out too low.
* An election out of the rollover to a spouse (s. 70(6.2)): Canada's tax comes
  out too high where a gain at the death would have been taxed at less.
* An election to be a US resident for a nonresident alien married to a citizen
  (§6013(g), (h)): US tax comes out too high where the couple would do better
  with it.
* Common-law partners, whom Canada reads as spouses and the US does not. Given as
  married, US tax may come out too low, on a joint return they may not file.
* Leaving or arriving in Canada, and a part-year return (ITA ss. 114, 118.91;
  BC ITA s. 4.76).
* What Canada taxes of an RRSP, a RRIF or a US plan at its owner's death; a Roth
  IRA at its owner's death; income in respect of a decedent; an estate's own
  return; US estate tax.
* What a nonqualified Roth IRA payout withholds.
* The frozen pension part of a Roth IRA contributed to while resident in Canada:
  the whole account is taken as not sheltered there.
* A joint account, and how much of one is in an estate (§2040).
* What a plan's payer must withhold (§3405; ITA s. 153(1)).
* PFICs, options, short sales, straddles, and property other than shares and
  cash.
* Attribution of gains between spouses, and third countries' taxes.
* An RRSP premium above the year's room is not deducted in a later year (ITA
  s. 146(5)(a)): Canada's tax comes out too high.

The next are from memory, and their statutes have not been read here:

* The net capital losses of someone who died, which s. 111(2) sets against any
  income of the year of death and the year before: Canada's tax comes out too
  high.
* CPP contributions stop at 70. Here they go on.
* A US employer's wages carry US social security tax, and not CPP and EI. Here
  all wages carry CPP and EI.
* A US credit for Canada's recovery of Old Age Security: US tax may come out too
  high.
* The US deduction for what is paid into an HSA (§223): US tax comes out too
  high.

# Law: what the US and Canada tax, and when it is paid

The household is US citizens resident in British Columbia. Each statute area
is a file under `US/`, `Canada/` or `Treaty/`, which cites the section it
encodes, quotes the words it turns on, and marks its own open readings.

**Output.** [`Returns.of`](Returns.lean): from the year's payments, each
country's record of gains, everyone's facts and what each carries in, the
year's returns in both countries, what is owed, and what each carries out.
[`TaxTreatment`](Treatment.lean) is a country's law for one year: whom it
taxes, which accounts it shelters, its rule at a death, how it matches a loss
to its replacement, its rates, and the days its tax is due.
[`Withholding.lean`](Withholding.lean) is the least a payer must withhold.
[`Canada/Deductions.lean`](Canada/Deductions.lean) is what an employer deducts
from a payment.

Rates are for 2025, 2026 and 2027. A later year assumes an earlier year's law,
indexed.

## What is proved

The [Rust tax engine](../../taxes/src) computes `Returns.of` to the cent, with
the refund, the next instalments' bases and what is carried
(`RustTaxes.assess_spec`), for any valid input that is small enough
(`Input.Small`: amounts adding to at most 2⁵⁰ cents). So do the holding period,
a dollar gain on currency, payroll deductions and the conversion of Canada's
figures. Each has a row in [Coverage](../../Coverage.lean). The schedules in
`Rates.lean` are generated from the program's data and a test compares them.

Not proved: that these readings are right. Official worked examples are checked
beside the law they test.

## Given, not checked

Citizenship, residence, marriage and common-law partnership, who inherits, how
an account is held and what each owner furnished, an account's wrapper and the
treaty elections on it, which securities are identical, a lot's value at a
death, and an election out of the spousal rollover.

## Our readings

Where the text is silent, ambiguous or was not supplied:

* **Shelters.** The US shelters an RRSP but not a TFSA. Canada shelters a US
  IRA but not a 529 plan or an HSA. An owner's Roth IRA is sheltered under the
  treaty election only while nothing is contributed as a resident of Canada.
* **Barred losses.** The law bars a loss share for share, and by whoever is
  affiliated with the seller. We bar the whole loss, whoever in the household
  acquired: more than either law does, never less. Such a sale is refused, so
  no loss is deferred or denied, and a lot arrives with any past adjustment
  already in its cost.
* **Canada's pools.** A joint lot enters each owner's own pool in their part.
  The exact proportion of the cost is taken, rounded down once; the CRA's guide
  rounds the average first.
* **A death.** Canada's deemed sale applies whoever died. An election out of the
  rollover is for all of the property. A share passing partly to the spouse is
  deemed sold whole.
* **A gain's source.** The Canadian tax paid on one gain (§865(g)(2)) is its
  share, by positive Canadian gain, of the tax on the net inclusion. Canadian
  residence stands for a foreign tax home. A loss is tested by the rate a gain
  would have borne.
* **Foreign tax credits.** The treaty's re-sourcing is taken as chosen. Canada's
  one credit is divided among the kinds of US income by the tax on each. An
  eligible household elects out of the rate differential adjustment. On a joint
  return a foreign loss offsets long-term gain first. High-taxed passive income
  is not moved to the general category.
* **Pensions.** A pension arises where its plan is, and is passive income. A
  Canadian plan's distribution is net investment income. US Social Security
  is general category income.
* **Deferrals.** One employer sponsors a member's 401(k). Which wages an excess
  deferral falls on is our choice, where the law lets the member allocate it.
* **Gifts.** Every charity is one both countries recognize. A return claiming a
  spouse's gifts uses its own person's first.
* **Instalments.** The household pays the lesser of the year before's share and
  its estimate of the tax so far. This can be under the US safe harbour. The
  addition to tax and interest are not counted. Withholding counts on its date.
* **BC.** Its amounts are frozen by statute for 2027 to 2030, but the simulator
  indexes them. The s. 4.301 reduction has no end in the statute.
* **RRSP room** carried out of a year is capped by that year's dollar limit, not
  the next year's: up to $1,580 too little on high earnings.
* **A retroactive enactment** changes nothing already run.

## Not encoded

* Itemized deductions, head of household, a surviving spouse's joint return,
  the §219(g) phase-out, qualified charitable distributions, and §72(t)'s
  disability and equal-payment exceptions.
* Canada's spouse amount, transfers of credits between spouses, pension income
  splitting, and the treaty's deduction for contributions to a US plan.
* Leaving or arriving in Canada, and a part-year return.
* What Canada taxes of an RRSP, a RRIF or a US plan at its owner's death; a Roth
  IRA at its owner's death; income in respect of a decedent; an estate's own
  return; US estate tax.
* What a nonqualified Roth IRA payout withholds, and Canada's exemption of the
  contributions it returns: Canada's tax on one is overstated.
* The frozen pension part of a Roth IRA contributed to while resident in Canada:
  the whole account is taken as not sheltered there.
* The dead spouse's share of a joint lot keeps its own date (§1223(9) would make
  it long-term at once). It matters only for a sale within a year of buying.
* PFICs: a household names the funds it never holds. Options, short sales,
  straddles, and property other than shares and cash.
* Attribution of gains between spouses, and third countries' taxes.

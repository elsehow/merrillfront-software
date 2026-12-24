# Household: what the spec knows about a household

A household (`Spec.lean`) is everything the spec knows about one at a
moment: each person's facts (whether they are a member, whom they married,
and what the law reads of them), whom each person's share passes to, its
books (`../Core/README.md`, "The books": the holdings once, with each
account's wrapper and holding, and each country's record of each member), and
what each country keeps beside them (`Register.lean`). The facts and the heirs
are given at the opening, as a receipt's cost is, and only life events change
the facts (`../Law/Life.lean`); nothing here works them out from families,
wills or estates, or checks them against the law. The household layer may
import Core and the law's types. It takes the types of an account's wrapper
and a person's status as parameters, so it looks inside neither; the US's and
Canada's are in `../Law/Facts.lean`.

| File | What it is |
| --- | --- |
| `Spec.lean` | `Household`: each person's facts and heirs, the books, and the register. |
| `Register.lean` | What each country keeps beside the books for matching and taxing: each taxpayer's acquisitions and losses still to be matched, and each member's gains realized (`Books.Register`); and whose acquisitions count, said of taxpayers and their spouses (`Matching.ofSpouses`). |
| `Examples.lean` | An invented household, described once, with books kept by the US and by Canada under their 2026 law. |
| `BrokerCashProof.lean` | Reconciles rounded broker cash at marks and limits using the shared books and the translated Rust cash check. |
| [BrokerOrders.lean](BrokerOrders.lean) | Derives the cash effects of rounded sales and purchases for both price views. |
| [BrokerPostingProof.lean](BrokerPostingProof.lean) | Proves the translated Rust loops emit the specified book calls and totals for every successful plan. |
| [BrokerSaleRows.lean](BrokerSaleRows.lean) | Checks a symbol order's lot indices, quantities, rounded proceeds and allocated commissions. |
| [BrokerRounding.lean](BrokerRounding.lean) | Proves nearest rounding with even ties and the cumulative division of a symbol commission. |
| [BrokerPurchases.lean](BrokerPurchases.lean) | Proves that the rule's purchases, sized in whole shares and cents, leave the protected cash. |
| [BrokerBasketCheck.lean](BrokerBasketCheck.lean) | Proves that when the order review's sale check or purchase check accepts, the property holds: each sale names a lot once and sells no more than it holds, part of a share is sold only from a position sold in every lot, and no purchase is barred, follows a recent loss, or repeats a security. |
| [BrokerLossCheck.lean](BrokerLossCheck.lean) | Proves that when the order review's loss check accepts, no sale at a loss stands beside a purchase of its security (or, for a Canadian loss, its pool), or beside a lot acquired within the window of today that is of its security, of a related security or (for a Canadian loss) of its pool. |
| [BrokerBandMeasure.lean](BrokerBandMeasure.lean) | Proves the exact distance stock ends outside its band: zero exactly inside, and otherwise the least amount to add or remove to be inside. |
| [OneBasket.lean](OneBasket.lean) | States the rows of the rule's sales, the order in which the rule reaches a sleeve's lots, and that what it sells is the start of that order; proves that a walk stopped at the first point that is enough has one answer, and that the translated Rust walk gives it. |
| [OneBasketBand.lean](OneBasketBand.lean) | States when a review trades and how far, what is then asked of the taxable account, and what a sleeve sold down to the first point that is enough sells, with the parts of a share a full exit brings along; proves that each has one answer, and that the translated Rust functions give it. |
| [OneBasketBandExample.lean](OneBasketBandExample.lean) | Works an invented household outside its band through the theorems of `OneBasketBand.lean`: it meets the hypotheses of each. |
| [OneBasketBuys.lean](OneBasketBuys.lean) | States how spare cash is split between the two funds, and what a run then buys: bonds first, each fund the most whole shares its budget covers at the mark and the buying power with every charge; proves that each has one answer, and that the translated Rust functions give it. |
| [OneBasketBuysExample.lean](OneBasketBuysExample.lean) | Works an invented household's purchases through the theorems of `OneBasketBuys.lean`: its budget settles one and its buying power the other. |
| [OneBasketCash.lean](OneBasketCash.lean) | States what an order brings and costs in whole cents, what the sheltered accounts give toward the cash to keep, what a review's orders set aside for the purchase of stock, and what a sleeve sells for the cash to keep: the first point of its walk, share by share, whose booked cents cover it with every charge; proves that each has one answer, and that the translated Rust functions give it. |
| [OneBasketCashExample.lean](OneBasketCashExample.lean) | Works an invented household's cash to keep through the theorems of `OneBasketCash.lean`; in its sleeve one share more leaves less cash. |
| [OneBasketCompanies.lean](OneBasketCompanies.lean) | States what a review sells of stock of several companies, each with a target: for the band and for excess the cheapest lot for what it moves; the small orders left out once, and what the band sells instead of the securities that stay and of one other; and for a company past its cap the fewest shares of the cheapest lot that bring it back, naming one that no lot moves; proves that the conditions have one answer, that before the cap one security at most is sold for less than an order, and that the translated Rust function gives it. |
| [OneBasketCompaniesExample.lean](OneBasketCompaniesExample.lean) | Works an invented household of two companies through the theorems of `OneBasketCompanies.lean`: each step sells one lot. |
| [OneBasketExample.lean](OneBasketExample.lean) | Works an invented book through the theorems of `OneBasket.lean`: it meets the hypotheses of each. |
| [OneBasketHoldBack.lean](OneBasketHoldBack.lean) | States when some sale of a lot could be at a loss, read off its smallest sale and that sale's part of its order's minimum commission; proves that the translated Rust functions answer so, that in an order of lots none of which could lose none does, however its cents fall, and that the loss check then never refuses the finished basket, so a second choice is always the last. |
| [OneBasketHoldBackExample.lean](OneBasketHoldBackExample.lean) | Works an invented basket of three sales, one at a loss in both countries, through the theorems of `OneBasketHoldBack.lean`. |
| [OneBasketSheltered.lean](OneBasketSheltered.lean) | States what the sheltered accounts do before the taxable account trades: what their cash buys, account by account, toward the household's target, and what those a review's order names exchange toward the band's shift, buying no fund a recent loss bars; proves that each has one answer, and that the translated Rust functions give it. |
| [OneBasketShelteredExample.lean](OneBasketShelteredExample.lean) | Works three invented accounts, one with a barred fund, through the theorems of `OneBasketSheltered.lean`. |
| [BrokerExecution.lean](BrokerExecution.lean) | Checks pool capacity and proves that a successful Rust posting loop reaches the same book as the specified calls. |

`Basket.both_checks` begins with the opening books, individual rounded orders
and a successful sequence of translated book calls. The calls must post the
specified rows, and each view must report the totals of those rows. The
theorem derives the changes to cash and shows that both Rust checks accept.

For example, suppose a sale brings in 80 cents and its commission is 100
cents. The sale credits zero. The verifier collects the other 20 cents
after all sales. A second sale with proceeds of 150 cents and a commission
of 100 cents leaves 30 cents in total from the two sales. This ordering
allows the second sale to fund the shortfall in the first.

`Native.plan_spec` proves the call order, accounts, amounts, purchase
basis vectors and totals from the rounded rows. Overflow can return no
plan. For a returned plan, `Native.plan_cash` composes that result with
successful book calls under the book bounds and opening cash assumptions.
`Native.executed_cash` discharges the execution assumption using the
translated Rust interpreter. Its proof starts from a represented opening
book. It needs the account, quantity and capacity bounds of each primitive.

`Native.reports_agree` replays each sale in sequence. Exactly one
receipt must give the proceeds and released basis consistent with that
sale's gain changes for every member and country. Other operations consume
no receipt. No receipts remain after the final posting.

`Rounding.units_spec` starts with a decimal magnitude and its scale.
An exact conversion must preserve the amount. An inexact price may round
once, with ties to even. For example, 1.005 rounds to 100 cents, but a
lot requiring exactly hundredths would refuse that quantity.
`Rounding.split_spec` checks the cumulative shares rule for integer
weights. `Native.price_group_spec` shows that every returned group keeps
the offered lot order and gross proceeds, sells positive quantities
within holdings and distributes the whole commission. After grouping,
`Native.assemble_sales_spec` checks that all returned rows preserve each
offer's slot, quantity and proceeds in their original order, along with
the assigned commission. The adapter supplies the decimal fields and
groups by source symbol. Evidence, settlement and the other portfolio
constraints still have separate checks.

`Native.purchases_funded` takes the funds sized in a chain, each on the
power the earlier ones left (`Native.size_spec`),
from the buying power after the sales and the protected cash
(`Native.buying_power_spec`). It shows that the limit amounts, the marked
amounts, all commissions, all spreads and the protected cash come to no more
than the opening cash plus the gross sales; `Native.reserve_kept` then shows
that the reserve check accepts, and `Native.plan_returns` that no total
overflows. `Native.limit_price_spec` and `Native.price_spec` give each limit
price and each priced row as one rounding to the nearest cent, ties to even,
of the stated product. The caller supplies the conversion of decimal prices
and fees to integers, the share counts wanted, the Canadian basis, and the
sizing of the funds in a chain as the theorem supposes. It must post the rows
that sizing returned, which the theorem takes as given, and a plan's
slice lengths must leave room for its calls.

`Native.check_sales_spec` and `Native.sold_le_held` are about the order review's
sale check. The check never fails. When it accepts, every sale names a lot and
sells more than nothing and no more than the lot holds, no two sales name the
same lot, so the units sold from each lot add up to no more than it holds, and a
sale of part of a share is of a security all of whose lots are sold in full.
`Native.check_buys_spec` is about the purchase check, which also never fails.
When it accepts, no security bought is barred, no loss on a security bought was
realized on a day no later than today and no more than the window before it, and
no security is bought twice. The caller supplies the conversion of shares to
units, which securities are barred, the loss days (as day numbers), and the
window.

`Native.replacement_days_spec` and `Native.screening_days_spec` say the review's window is the 30 days
of both laws, and the loss check's one more; `Native.near_spec` is the test of a day against a window.

`Native.check_losses_spec` is about the loss check, which also never fails. A
sale is given in cents: the lot, the gross proceeds, the commission and the cost
released, and, when it has a Canadian result, the proceeds after commission (with
a flag for proceeds below zero) and the three Canadian costs. It is at a loss in
US dollars when the gross proceeds are below commission plus cost, and in
Canadian dollars when the proceeds are below zero or below one of the three
costs. When the check accepts, for every sale at a loss no purchase is of the
security of its lot or of one the pair list relates to it, no lot acquired within the window of today (before or after)
is of that security or of a security the pair list relates to it, and, for a
Canadian loss only, no purchase and no such lot is of the lot's Canadian pool.
The caller supplies the amounts in cents, a security index and a pool index for
each lot and purchase (a lot with no pool gets an index no other has), the
related pairs, today as a day number and the window in days.

`Native.outside_spec` and `Native.band_shortfall_spec` are about the band
measure. For `lower ≤ upper ≤ 1_000_000` millionths of the household, the
distance is zero exactly when stock is inside the band, both bounds included;
below the band, adding the distance reaches the lower bound and adding one unit
less does not; above it, the distance is at most the stock, removing it reaches
the upper bound and removing one unit less does not. `Native.outside_total` says
the function never fails: an upper bound over one million is read as one million,
and a lower bound over the upper bound as the upper bound. The shortfall is that
distance for the closing stock against the destinations when the opening stock
was below the lower trigger or above the upper trigger, and against the triggers
otherwise. The caller supplies the household and stock rounded to one unit and the
four bounds in millionths.

Regenerate the book, rounding, posting, basket-check, loss-check and band-measure translations together with
`sh spec/rust/extract.sh` from the shared root.

## The household

| Field | What it is |
| --- | --- |
| `facts` | Each person's facts (`Facts`): whether they are a member of the household (there at the opening or born since, and not dead), whom they married, and their status, what the law reads of them besides: for the US and Canada, US citizenship, residence in Canada, and whether their legal representative elects out of the rollover. Only a life event changes them. |
| `heirs` | Whom each person's share of an account held alone or in common passes to, and in what shares, when no spouse survives them: those of them who are members. A share held jointly passes to the surviving joint owners instead, whatever the heirs. |
| `books` | The holdings (each account's wrapper, holding and cash, and its blocks of shares, each owner's part of each) and each country's record of each member, agreeing with the holdings by construction. |
| `register` | Each country's acquisitions and losses still to be matched, per taxpayer, and each person's gains realized, where and when. |
| `plan` | What the household has set for itself, which no step changes (`Plan`): the essentials due each month, which the step pays first and no policy can change; and the securities it never holds, such as a Canadian fund the US would tax as a passive foreign investment company. Whether a fund is one is data about the fund. The step refuses any basket that would acquire one. |
| `paid` | Every payment to or from each person, in the order made, kept as the register keeps each gain realized: income from outside, what each account earned, and each withdrawal (`Payment`). A year's returns read it. |
| `carried` | What each person carries from one year's returns to the next, of whatever type the tax engine carries: for the US and Canada, the US's unused foreign tax in each separate limitation and the investment in each contract (`Law.Carry`). Only the year's tax changes it. |
| `assessed` | Each country's tax for each year it has assessed, the tax of the year before it refunds, and the base of the next year's instalments, as the law reads the year's returns (`Assessment`); the opening gives the years before it. The next year's instalments are shares of the base, and the year's balance is what is left of its tax after what was paid on account. Only a year's assessment changes it. |
| `demanded` | Every due demanded toward each country's tax, in the order demanded (`TaxDue`): an instalment or a year's balance, paid or still owed. What was paid on account of a year by instalments is read from it (`TaxDue.onAccount`). |
| `owed` | What the household's tax payments left unpaid, carried as one amount into the next month's tax. |
| `withheld` | Every amount withheld at source toward each country's tax, in the order withheld (`Withheld`): from whom, toward which country, on what day, how much. It is paid on account of the tax of the year of its day (`Withheld.toward`, `paidOnAccount`). |

An account's wrapper is how it is registered for tax: an ordinary account, an
RRSP, a TFSA, an IRA, a 529 plan, an HSA, a 401(k) or 403(b), a governmental
§457(b) plan. Each country's shelter reads it: at
a death, for a replaced loss, and for what it taxes as it arises. Its holding
is its owners, what each furnished, and whether jointly with right of
survivorship.

A household is well formed by construction, so a household that breaks any of
these cannot be written down, and no theorem is needed to say it does not:

* Everyone a run can involve, and its accounts, are types (`Person`,
  `Account`). Owners, members and heirs are all persons of that one type. So
  every owner a holding names, and every heir, is a person of the run, and
  each person and each account is there once.
* An account's ownership names each owner once, and its weights are not all
  zero; a joint holding has at least two owners (`Ownership`, `Holding`, in
  `../Core/Ownership/Spec.lean`).
* No one is their own heir (`heirs_alive`), nor their own spouse
  (`spouse_other`), and no life event makes anyone so.
* Each country's record of each member agrees with the holdings
  (`Books.agrees`), and no acquisition has used more shares than it acquired,
  nor any loss more matched than it sold (`Acquisition`, `Loss`).

The simulator's step changes a household a month at a time
(`../Simulator/README.md`): every event is a history on its books, a death
passes each account's holding, only a life event changes the facts, and
nothing changes the heirs or the wrappers.

`Examples.lean` describes the invented household, of the invented cast every
example uses (`../Core/Cast.lean`): two spouses, Ada and Ben, US citizens
resident in Canada, who hold checking and the brokerage jointly with right of
survivorship, the brokerage a quarter and three quarters by what each
furnished, the RRSP hers and the TFSA his, and two children, Cy and Di. Ada's
and Ben's heirs are their children; Cy's is Di, and Di's and Eve's are Cy. Its
books are kept by the US, a basis per lot, and by Canada, a cost per pool. It
shows what cannot be written down: ownership that names someone twice or no
one, or gives everyone no weight, a joint holding with one owner, and a
household in which a member is their own heir.

## How production compares

The account ledger's owners are two US-citizen spouses resident in
Canada (`account_ledger/owners.rs`).

## What is left out, on purpose

* **A joint registered account.** A household does not tie an account's
  holding to its wrapper, so a joint RRSP can be written down. No treatment
  needs it excluded: a sheltered account's count is never used.
* **Legal title.** Production records who holds an account separately from
  who reports its income. The spec has one ownership, the weights income is
  divided by, and passes that.
* **Moves and naturalizations.** A person's status (citizenship, residence)
  is as given at the opening; no life event changes it, as no theorem reads a
  change yet (`../Simulator/README.md`, "Time"). A move would be a life event
  of its own kind, changing the status.
* **A divorce.** A marriage lasts until a death; a remarriage after a spouse's
  death replaces the spouse. Nothing ends a marriage between living spouses.
* **Estates, wills and families.** Each person's heirs, and their shares, are
  given by the household, as are the facts at the opening. The heirs inherit
  at once: no estate holds the accounts, earns income or pays tax in between.
  An heir who has died takes nothing, nor one not yet born; if no heir is a
  member, the heirs as named take the share, which their estates would hold
  (roadmap item 15). Two deaths are two life events, one after the other, in
  the order the scenario lists them.

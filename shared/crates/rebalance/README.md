# Rebalance rule and order review

The broker passes policy, lots, quotes and reference data to
`finplan-rebalance` over standard input. Each request contains an
`operation` (`propose` or `review`) and a
`request` object.

## Rule

`propose` decides one basket by rule, with no search, then books it and checks
it. The request states every figure once and the reply is `{basket, receipt}`.
The rule's view and the books' view are both derived from the request, so the
basket shown is the basket booked. Every company has one
target: its weight in the benchmark fund times the household's stock, read
through the same fund look-through as the company review. Holdings above a
target are that company's excess. The rule sells in three steps: the stock
band (above the band it sells stock and buys the bond fund, below it sells
bonds and buys the benchmark fund), the company limit (a company further from its
policy target than the limit, above or below, is brought back to it whatever the
gain, on the company review's own measure) and the excess
(more is sold, and the benchmark fund bought, only while a sale carries no
more gain or loss per dollar of excess removed than the stated price). Sales
are ordered by gain or loss per dollar of excess removed, lowest first. A fund
is sold lot by lot; a directly held stock as one piece, its cheapest lots up to
its company's excess, and only when the piece is worth an order. A directly
held stock waits for the long-term rate. Purchases are the benchmark fund and
the bond fund only, in whole shares. They are sized in whole cents from the rows
the books post, so that at their limit prices, with every order's fees, the cash
that closes is no less than the reserve (or the opening cash, if that is lower).

The request carries `schema_version`, `as_of`, the account's USD cash
(`cash_usd`), its valued cash (`valued_cash_usd`) and the settled USD cash (or
null); every lot of the account, in the
caller's order (`lots`); `offered`, rows of `{lot, bond}` naming the lots the
rule may sell by their index in `lots` (the caller has left out lots that may
not be sold; an index out of range or repeated is refused); the policy's
`rebalancing_rule` section (the target, the band, the review months, the
reserve, the two funds' symbols, the fees, the sale prices, `invest_cash`,
`sheltered` and `replacements`; every field is required and an unknown one is
refused); the two purchase funds as `{mark, asset_class, exposure}`;
`recent_losses` and `non_tradable`; the company evidence (`composition`, whose projection is the
rule's household and whose limit is the rule's company limit); and the tax
context or null. The basket lists sales with their reason, purchases, stocks
held back for the long-term rate, companies still outside the limit and symbols
below the minimum order, and measures before and after. The receipt is the
review below, of the sales and purchases the basket lists, at the funds' marks.
A rejected receipt is returned with the basket; the caller decides what to do
with it. The basket carries `rebalancing_rule_sha256`, the digest of the section it
ran under. The operation `rebalancing_rule` takes a section alone and replies with
the validated section and its digest. `invest_cash: true` and any `sheltered` account
are refused until the rule supports them; the mandate's target and benchmark fund
must equal the section's `target` and `stock_fund`. The broker's settings are
described in `broker/docs/rebalance-cli.md`.

## Review

`propose` ends with the review of the rule's basket, which gives the marked
allocation and transaction cost of the rounded plan. The request carries no
reported cost or allocation. The review checks quantities, available cash, fees, order limits, replacement-window
screens, blocked and non-tradable symbols, issuer limits and tax evidence from
the original book and final orders.

The marked allocation includes the value of all currencies. Only the USD
account can fund purchases. At the order limits it must retain at least
the smaller of opening USD cash and the requested reserve. The
[reserve proof](../../spec/Merrillfront/Household/BrokerCashProof.lean)
relates that test to the sum of purchases, fees and protected cash after
the ledger reconciles. The adapter supplies the thresholds rounded up to
whole cents.

The [posting proof](../../spec/Merrillfront/Household/BrokerPostingProof.lean)
checks the translated loops that construct book calls and totals from
rounded rows. The [execution proof](../../spec/Merrillfront/Household/BrokerExecution.lean)
connects the interpreter to the same book calls on success. The
[rounding proof](../../spec/Merrillfront/Household/BrokerRounding.lean)
covers scaled magnitudes and proportional division of commissions.
Grouping lots, scaling decimal inputs and reading the sale reports still
require separate checks.

The review's sale check and purchase check are proved functions
([basket check proof](../../spec/Merrillfront/Household/BrokerBasketCheck.lean)).
The review gives them the lots and sales in share units, a number for each
symbol, the barred symbols, the days of recent losses and the statutory window,
and reports their first refusal. When the sale check accepts, every sale names
a lot once, sells more than nothing and no more than the lot holds, and a sale
of part of a share is of a position whose lots are all sold. When the purchase
check accepts, no purchase is of a barred symbol, of a symbol with a loss in
the window, or of a symbol already bought. A loss counts on its own symbol and
on every symbol `replacements` lists under it, one way only.

The loss check is a proved function too
([loss check proof](../../spec/Merrillfront/Household/BrokerLossCheck.lean)).
After booking, the review gives it each booked sale in cents (gross proceeds,
commission, released cost, and the Canadian proceeds and three Canadian costs),
a number for each lot's symbol and Canadian pool, the lot acquisition days, the
purchases' symbols and pools, the replacement groups as pairs and the 31-day
screening window, and reports its first refusal as `wash_sale`. When it accepts,
no sale at a loss in US or Canadian dollars stands beside a purchase of its
symbol or of a symbol the groups relate to it, or of its pool for a
Canadian loss, or beside a lot acquired within the
window of the order, before or after, that is of its symbol, of a related symbol
or, for a Canadian loss, of its pool.

The rule runs the same checks itself, through one set of conversions
([`gate.rs`](src/gate.rs)) that the review uses too, so no caller has a basket
without them:

1. A fund the rule buys that the purchase check refuses stops the rule:
   `<symbol> cannot be bought: it is not tradable` for one in `non_tradable`, and
   `<symbol> cannot be bought before <day>: ...` for one with a loss, on it or on
   a security that lists it under `replacements`, realized in the last 30 days.
   The day is the first on which the check accepts it.
2. An offered lot is held back when the loss check refuses a sale of it alone at
   the marks beside both funds: it is at a loss in US dollars at the marks, or
   in Canadian dollars at the marks against any of its three Canadian costs, and
   its symbol, a symbol `replacements` lists under it or (for a Canadian loss)
   its Canadian pool is a fund the rule buys or was acquired by any lot of the
   account within the 31-day screening window of the order (tested by the proved
   `near`).
3. The finished basket is checked on the rule's own cents (each sale's gross
   and commission as the books post them and its share of the lot's cost)
   beside what it buys. A basket the checks refuse is not returned: the
   proposal stops with `no basket: the sale of <symbol> lot <n> is at a loss
   after its commission, and ...`.

Both windows come from
[`books::basket`](../../spec/rust/src/basket.rs), proved equal to the 30 days of
IRC section 1091 and ITA section 54 (and one more day).

The band is tested in one place, `Band::trade`, by the proved `outside` of
[`books::basket`](../../spec/rust/src/basket.rs), on the household and its stock
rounded to whole cents. Stock above the upper trigger sells the least whole cents
that bring it to the upper destination or below; stock below the lower trigger
buys the least that bring it to the lower destination or above; stock at a
trigger trades nothing. `measures.band_usd` is that amount.

`measures.band_shortfall_usd` is a proved measure
([band measure proof](../../spec/Merrillfront/Household/BrokerBandMeasure.lean)):
how far stock ends outside the band that applies after trading, in dollars. The
band is the destinations when stock opened below the lower trigger or above the
upper one, and the triggers otherwise. It is zero when stock ends inside, and
otherwise the least amount to add or remove to be inside. The household and
stock before and after (at the marks, after the whole-share purchases) are
rounded to whole cents, and each band bound must be a whole number of
millionths.

The broker replays retained orders against current inputs. The native receipt
supplies the opening and closing allocations. Changes to the bound software or
inputs require fresh preparation.

The shared integral books use cents and, for this isolated
broker ledger, billionths of a share. A broker order or transaction
can originate several adjusted lots. A partial sale needs an unambiguous
reference. An annual assessment uses the shared Rust tax engine on
the opening and closing facts, including released basis and fees.

`rejected` identifies violations. `limited` means the modeled checks
passed with explicit missing evidence or assumptions. `verified` means
all checks passed without those limitations. The result
never grants trading authority.

[Lean review](../../spec/Merrillfront/Simulator/Step/Review.lean)
characterizes acceptance after executing the basket on the opening
household. The Rust adapter and its units remain outside that proof. The
gate exercises them with invented cases.

## Household policy review

For `operation: "review"`, the request's `kind` selects a calculation.

* `check_in` compares observed income and spending through the last closed
  month (below).
* `income` projects the year's dividend and interest income from the
  payments so far, the holdings and the declared distribution rates.
* `residual` computes the managed mix after accounting for outside equity
  and rejects an unreachable target.

## Monthly check-in

The `check_in` review compares observed income and spending through the last
closed month. A nonzero difference at the materiality threshold counts.
The forecast includes opening cash after today's settlements, the rest of
the current month and twelve full months. Only balances strictly below the
floor count as shortfalls. Both ends of the allocation band are in bounds.
Stale data can support a dated preview only. The caller supplies the budget,
cash floor and review schedule and handles storage and presentation.

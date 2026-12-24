# Rebalance rule and order review

The caller passes policy, lots, quotes and reference data to
`finplan-rebalance` over standard input. Each request contains an
`operation` (`propose`, `review`, `rebalancing_rule`, or one of the composition
operations `composition_project`, `composition_optimizer`, `composition_review`,
`rebalance_warnings`, `classify_securities`) and a `request` object.

## Rule

`propose` decides one basket by rule, with no search, then books it and checks
it. The reply is `{basket, realized, receipt}`.

What is sold, bought, exchanged and withdrawn is decided by one proved function,
`books::answer::answer`. A request has one right basket:
[the rule](../../spec/Merrillfront/Simulator/Funding/HouseholdRule.lean) states it
in words and as conditions, and
[the answer](../../spec/Merrillfront/Simulator/Funding/HouseholdAnswer.lean) adds
the lots held back because they could only be sold at a barred loss. The code here
turns the request into cents, share units and offered lots, asks, and turns the
answer back. Outside the proof are this conversion with the fund look-through,
which lots wait for the long-term rate, which funds are barred, and what each lot's
cost asks of its smallest sale.

In short:

- Every company has one target: its weight in the benchmark fund times the
  household's stock, read through the same look-through as the company review.
  Holdings above a target are that company's excess.
- A review first invests the sheltered accounts' cash. When stock is then outside
  its band it moves to the destination, by exchanges in the sheltered accounts first
  and then in the taxable account. More stock is sold for its excess while that is
  cheap (`max_gain_per_excess`), orders under `min_order_usd` are left out, and a
  company outside its limit is brought back to it whatever the gain. The purchases
  are the benchmark fund and the bond fund, in whole shares.
- Every run keeps `min_cash_reserve` plus the request's `cash_needed_usd`. An
  account that opens with less raises the difference, in the order of `cash_order`,
  from the lots closest to their cost, bonds first. One that opens with more invests
  the rest when `invest_cash` is true: in the benchmark fund up to the target, then
  in the bond fund.
- With `review` false nothing is sold but to raise cash, and nothing is exchanged.
- Sales are whole shares, but for a full exit of a security. A security with a lot
  that is not offered, held back or waiting is never exited.
- A directly held stock waits for the long-term rate.

### Request

- `schema_version`, `as_of`; the account's USD cash (`cash_usd`), its valued cash
  (`valued_cash_usd`) and the settled USD cash or null; `cash_needed_usd`, the cash
  needed on hand beyond the reserve; and `review`, whether the run reviews the mix.
- `lots`: every lot of the account. The rule may sell every lot but one of a
  non-tradable symbol, one whose price is not above zero, one whose symbol the
  instruments do not class as stock, REIT or bond, and one with an identical twin
  (same symbol, reference, dates, quantity and cost). The lots of one security have
  one price.
- `rebalancing_rule`: the policy's section. Every field is required and an unknown
  one is refused. The operation `rebalancing_rule` takes a section alone and replies
  with it and its digest, which the basket carries as `rebalancing_rule_sha256`. The
  mandate's target and benchmark fund must equal its `target` and `stock_fund`.
- `stock_buy` and `bond_buy`, the two funds as `{mark, asset_class, exposure}`;
  `realized_trades`, each `{symbol, date, result_usd}`; and `non_tradable`.
- `sheltered`: every sheltered account of the household as `{account, name, stock:
  {symbol, value_usd}, bond: {symbol, value_usd}, cash_usd, last_bought: {stock,
  bond}, withholding_rate}`. `account` is returned unchanged. `last_bought` is a day
  or null for each fund. The rate is the share of a withdrawal that is withheld, from
  0 to 0.99 in whole trillionths. The holdings must be among the projection's.
- `composition`, the company evidence, whose projection is the rule's household and
  whose limit is the rule's company limit; and `tax`, the tax context or null.

The section's `sheltered` orders name the accounts that may be exchanged:
`sell_stock_order` above the band and `buy_stock_order` below it. An account in
neither is never exchanged. `cash_order` names `taxable` once, and the sheltered
accounts that give cash before and after it. A sheltered account's turn uses its
cash, then its bond fund, then its stock fund, and withdraws the smallest gross whose
net covers what is still needed. A sheltered account not named gives nothing.

### Basket

- `sells`, each with the first step that sold of the lot as its `reason`, and `buys`.
- `exchanges`, `{account, name, stock_usd, bond_usd, cash_usd}`, signed, and
  `withdrawals`, `{account, name, gross_usd, withheld_usd, net_usd}`. The household
  carries them out; the broker cannot.
- `held_back`, the stocks that wait for the long-term rate; `barred`, the funds a
  recent loss bars, with `buyable_on`; `below_minimum`; `outside_company_limit`; and
  `exhausted`, whether the lots of stock or of bonds ran out while more was to be sold.
- `measures`. `band_usd` is what the band asked to move, read after the sheltered
  accounts' cash is invested, and `sheltered_usd` what their purchases and exchanges
  moved. `band_shortfall_usd` is how far stock ends outside the band that applies
  after trading ([proof](../../spec/Merrillfront/Household/BrokerBandMeasure.lean)).
  `cash_raised_usd` is how far the cash rises from the opening to the close at the
  limit prices, and `cash_short_usd` what no account could give.

`realized` totals the basket's sales: the gains they realize and the losses they
harvest.

### Wash sales

`replacements` lists, under a symbol, the securities that replace it, one way only: a
loss on the symbol refuses a purchase of what it lists, and an acquisition of what it
lists refuses a loss on the symbol. It must relate each sheltered fund to the taxable
securities it replaces.

1. A fund the run would buy that is in `non_tradable` stops the rule. One with a loss
   realized in the last 30 days, on it or on a security that lists it, is barred: the
   basket is chosen as if it could not be bought, and money meant for it stays cash
   ([proof](../../spec/Merrillfront/Household/BrokerBasketCheck.lean)).
2. A lot is held back when some sale of it could be booked at a loss, in US dollars or
   at any of the three Canadian costs of its pool, and that loss is refused beside a
   fund the run can buy or a lot acquired within 31 days of the order, a sheltered
   account's last purchase included
   ([proof](../../spec/Merrillfront/Household/BrokerLossCheck.lean)). A run that can
   buy nothing is held to past acquisitions alone.

## Review

`propose` ends with the review of the rule's basket. It posts the cent rows the rule
counted on the source lots, through the proved calls
([posting](../../spec/Merrillfront/Household/BrokerPostingProof.lean),
[execution](../../spec/Merrillfront/Household/BrokerExecution.lean),
[rounding](../../spec/Merrillfront/Household/BrokerRounding.lean)), and gives the
marked allocation, the released costs and the transaction cost. It checks what the
rule cannot know or does not prove:

- the request's amounts and dates are in range, the lots that are not offered
  included, and no two lots carry one broker reference unless split from one order;
- at the limit prices the USD cash keeps the smaller of the opening cash and the cash
  to keep, each rounded up to the cent
  ([proof](../../spec/Merrillfront/Household/BrokerCashProof.lean));
- no loss the books record, in either country, is refused beside the rule's own list
  of lots and purchases. That list is not checked again;
- the companies at the booked cost, sheltered exchanges included. One still outside
  its limit is named in `notes` and does not reject the basket; more unidentified
  stock than its budget does.

With a tax context, the shared Rust tax engine prices the year with the basket and
without it. The marked allocation includes the value of all currencies, but only the
USD account funds purchases. The books use cents and billionths of a share.

`rejected` identifies violations; the basket is returned with the receipt, and the
caller decides. `limited` means the modeled checks passed with the missing evidence
or assumptions listed in `unsupported`. The result never grants trading authority.

## Income summary

For `operation: "review"` with `kind: "income"`, the program projects the
year's dividend and interest income from the payments so far, the holdings
and the declared distribution rates.

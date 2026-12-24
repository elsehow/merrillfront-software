# Rebalance rule and order review

The caller passes policy, lots, quotes and reference data to
`finplan-rebalance` over standard input. Each request contains an
`operation` (`propose`, `review`, `rebalancing_rule`, or one of the composition
operations `composition_project`, `composition_optimizer`, `composition_review`,
`rebalance_warnings`, `classify_securities`) and a
`request` object.

## Rule

`propose` decides one basket by rule, with no search, then books it and checks
it. The request states every figure once and the reply is `{basket, receipt}`.
The rule's view and the books' view are both derived from the request, so the
basket shown is the basket booked. Every company has one
target: its weight in the benchmark fund times the household's stock, read
through the same fund look-through as the company review. Holdings above a
target are that company's excess. The rule sells in four steps: the stock
band (above the band it sells stock and buys the bond fund, below it sells
bonds and buys the benchmark fund), the excess (more is sold, and the benchmark
fund bought, only while a sale carries no more gain or loss per dollar of excess
removed than the stated price), the small orders (a security sold for less than
the minimum order is left out, once, and the band sells more of those that stay,
or when they run out of one more) and the company limit (a company further from its
policy target than the limit, above or below, is brought back to it whatever the
gain, on the company review's own measure, and one no offered lot can move is
named). Each stock sale is of the lot with the least gain or loss per dollar it
moves. A directly held stock waits for the long-term rate. Sales are whole shares, but for a full
exit: a sale that leaves a security only parts of a share sells every lot of it
in full, parts of a share and lots under one share included; a walk closest to
cost reaches the lots under one share last, so a security held only in them is
exited when the walk reaches it; a security with a lot not offered, held back
by the gate or waiting for the long-term rate is never exited. Purchases are the
benchmark fund and the bond fund only, in whole shares. They are sized in whole cents from the rows
the books post, so that at their limit prices, with every order's fees, the cash
that closes is no less than the cash to keep (or the opening cash, if that is lower).

The cash to keep is the section's `min_cash_reserve` plus the request's
`cash_needed_usd`, the cash the household must have on hand beyond the reserve.
The request's `review` says whether the run reviews the mix. Both are required.

- Spare cash (more than the cash to keep) is left alone unless `invest_cash` is
  true. Then every run invests it: below the band, in a review, it buys the
  benchmark fund before any bond lot is sold; what is left buys the benchmark fund while stock, at the marks after the
  three steps, is under the target (the proved `outside`), and the rest buys the
  bond fund. Each fund still has one purchase, sized by the same proved cent
  arithmetic, so about `limit_buffer` of the spare cash stays uninvested.
  `measures.cash_to_stock_usd` and `measures.cash_to_bond_usd` are the spare
  cash set out for each fund.
- An account that opens with less than the cash to keep raises the difference
  and does not reinvest it: the purchases are sized on what the sales bring
  beyond the cash to keep. This holds with nothing needed too: cash below
  `min_cash_reserve` is raised to the reserve. Above the band the stock the
  band sells for bonds counts first, so only the bond purchase is smaller and
  stock still ends at its destination. Nothing else the three steps sell counts
  toward the raise. Below the band the raise is added to the band's bond sale,
  and stock that the company limit or the excess sells is still exchanged for
  the benchmark fund: what those sales bring after the steps' own fees stays for
  the purchase of stock, which is not made smaller, so the mix is left where
  the band put it. While the cash is still short, the rule sells bond lots,
  closest to their cost first, a share at a time, and stops at the first share
  after which the cash, in the whole cents the books post, covers it with every
  commission and spread. When the bond lots run out the cash comes before the
  purchase of stock, and stock lots, closest to their cost first, are sold only
  for the cash to keep itself; `measures.band_shortfall_usd` says how far stock ends from its
  destination. Sales made only for cash have the reason `cash`; a lot also sold
  by a step keeps that step's reason. A lot the wash-sale gate holds back, or
  that waits for the long-term rate, is not sold. If the offered lots cannot
  raise it all, the basket sells what it can and buys nothing; the cash order
  (below, under sheltered accounts) may name sheltered accounts that give the
  rest. `measures.cash_raised_usd` is how far the cash rises from the opening
  to the close at the limit prices, with the net of every withdrawal, and
  `measures.cash_short_usd` how far that close is below the cash to keep, what
  no account could give; both are zero for an account that does not open
  short. The opening cash is in
  whole cents as the books hold it, and the cash to keep is rounded up to the
  cent. A basket whose sales leave less cash than the account opened with is
  still refused.
- With `review` false the band, the company limit, the excess and the
  exchanges do not run. The only sales are those that raise cash, and the only
  purchases those of cash under `invest_cash`.
- A run that can buy nothing (`review` false, and no cash that `invest_cash`
  would spend) has no purchases for the wash-sale gate below to protect. No
  fund refuses it, and a lot at a loss is held back only for an acquisition
  already made near the order. A run whose taxable account can buy is held to
  both funds.

The review below holds the basket to the same cash to keep.

## Library entry

A Rust caller whose household holds its stock as one pooled sleeve, such as
the lifetime simulator, states typed facts instead of JSON.
`rule::Request::single_company` takes a `rule::PooledHousehold`: the policy's
section as stated, the month's price level and target, the taxable account's
stock and bonds at the marks and the lots it offers (`rule::Lot`), its other
acquisitions and recent losses, the sheltered accounts, the two funds' marks,
the cash, the cash needed and `review`. It builds the request the JSON would
state, and `rule::propose` decides on it as on any other.

Such a household sells each sleeve's lots closest to their cost first. The
basket says, for stock and for bonds, whether a walk over the offered lots
reached their end while it still looked for a lot to sell (`exhausted`); a lot
under one share of a security the walk does not exit there, or a lot held back
by the gate, is passed over. A walk also runs out when the securities that stay
once small orders are left out do not reach the band, even if one more security
then does. A caller that offers only the lots nearest their
cost learns from that and the sales when lots it did not offer could have been
sold. With each sleeve, `exhausted` carries the most dollars of
sales a walk over it still wanted when it ran out (`stock_usd`, `bonds_usd`), so
such a caller can offer enough more at once; the basket's JSON does not state
them.

- The section's settings in dollars (`min_cash_reserve`, `min_order_usd`,
  `fees.min_commission` and `fees.commission_per_share`) are multiplied by the
  price level, 1 being the section's own dollars, by
  `RebalancingRule::at_price_level`; shares and rates are as stated. A level
  that is not positive is refused.
- The section's band is moved to the month's target with `Band::around`, and
  that target becomes the section's. At the policy's target and a level of 1
  the section is unchanged, so the basket's digest is the policy file's. With
  `invest_cash` the month's target must be a whole number of millionths, as
  for any section. A target of 0 (all bonds) or 1 (all stock) is answered like
  any other.
- Every stock symbol is a fund holding one synthetic company, so nothing is
  excess, and there is no company limit.
- The projection's holdings are the taxable account's stock and bonds, as
  holdings of the section's two funds, and its cash, then each sheltered
  account's funds and cash: with one company only the totals matter. No
  symbol is stated non-tradable.

`rule::idle(section, cash_usd, cash_needed_usd, sheltered_cash_usd, review)` is
true only when such a run has nothing to pay and no cash to invest: it is not a
review, its cash is at least the cash to keep, and under `invest_cash` its cash
is no more than that and no sheltered account holds cash (`sheltered_cash_usd`
is theirs in all).
`propose` on the same facts then sells, buys and exchanges nothing, so a caller
can skip the call. It reads no lot and runs no look-through. It does not check
the request: `propose` still refuses a malformed one.

Sheltered accounts. The request's `sheltered` lists every sheltered account of
the household as `{account, name, stock: {symbol, value_usd}, bond: {symbol,
value_usd}, cash_usd, last_bought: {stock, bond}, withholding_rate}`: one
stock fund, one bond fund and cash, at the marks, the day the account last
bought each fund (or null when it bought none; both are required, so an
omission is stated), and the share of a withdrawal from it that is withheld
(0 for an account whose withdrawals are not taxed, at most 0.99, in whole
trillionths, the proved postings' rate unit).
`account` is the caller's reference and is returned unchanged. The section's
`sheltered` orders name the accounts the rule may exchange:
`sell_stock_order` is used above the band and `buy_stock_order` below it; an
account may be in both, and the taxable account is always last and not listed.
An account in neither order is never sold or exchanged and takes no part in
the band's shift. With both orders empty, the default, nothing is exchanged.

- A review, and under `invest_cash` every run, first invests the cash of every
  sheltered account, named or not, in the order the request lists them, as spare taxable cash is invested: its
  stock fund while the household's stock, with what these purchases have
  bought so far, is under the target (the proved `outside`), up to the target,
  and the rest its bond fund, in cents as the step trades. The purchases meet
  the wash-sale gate as every sheltered purchase does: a fund a recent loss
  bars leaves its part in cash, which counts toward nothing, and one that is
  not tradable stops the rule. Without `invest_cash` a run that is not a
  review invests none of it.
- The band then reads the household as it stands after those purchases, and
  the review exchanges, before any taxable trade, by the proved
  `choice::exchange` of the [specification](../../spec/rust/src/choice.rs) on
  the exchangeable accounts as the purchases left them, in whole cents, for
  the band's whole shift. The shift is filled account by account in the order's
  sequence, each as far as its stock (above the band) or its bonds (below)
  reach. Proved of that plan: no exchange passes what the account holds, every
  exchange has the shift's sign, an account gets any only when every one
  before it is filled, and what is left is no larger than the shift. An
  account whose exchange would buy a barred fund takes no part in it.
- The taxable band then acts only on what is left of the shift. Each company
  moves by its weight in the exchanging account's stock fund, and the
  household's stock by the stock exchanged, for the company limit, the excess,
  spare cash and the measures.
- `basket.exchanges` lists each account the step changes as `{account, name,
  stock_usd, bond_usd, cash_usd}`, signed: the stock fund and bond fund bought
  (negative: sold) and the change in cash. The household carries them out; the
  broker cannot. `measures.sheltered_usd` is the stock they move, negative when
  out of stock, the purchases with cash included. `measures.band_usd` is still
  the band's whole shift, read after those purchases.
- A run with `review` false exchanges nothing; under `invest_cash` it makes the
  purchases with cash alone.
- The section's `cash_order` lists, in turn, the accounts that give the cash to
  keep when the taxable account opens short of it: the reserved name `taxable`
  exactly once, and sheltered accounts by name. A sheltered account it does not
  name gives nothing; `[taxable]` is the taxable account alone. The accounts
  before `taxable` give first, for all that is short; the taxable account's
  turn is the cash step above, gate and all, on what they leave; the accounts
  after it give what is still short. The sheltered step invests and, in a
  review, exchanges first, and each turn acts on what it left. A sheltered account's
  turn uses its cash, then sells its bond fund, then its stock fund, and
  withdraws the smallest gross whose net, after withholding at its rate, covers
  what is still needed (by the proved `postings::gross_for`), or all it holds
  when that is less. Nothing is exchanged again after a withdrawal.
- A withdrawal counts only toward the cash to keep: it pays for no purchase,
  and spare cash is the taxable account's own before any withdrawal. A
  sheltered sale for cash is in dollars, not a lot, so it is no wash-sale loss,
  buys nothing and leaves `last_bought` as stated.
- `basket.withdrawals` lists each as `{account, name, gross_usd, withheld_usd,
  net_usd}` in the order's turn; an account's sales for it are in its
  `exchanges` row, with its cash change. `measures.stock_after_usd` and the
  company figures after leave out the stock sheltered accounts sell for cash;
  `measures.sheltered_usd` is still the exchange step's alone. The receipt
  lists the withdrawals as stated; the taxable account's books hold only its
  own trades, and the review refuses a withdrawal whose gross is not its
  withheld and net.
- The request is refused when a sheltered fund is not among the projection's
  holdings at least at the value the accounts state (as stock for the stock
  fund, not as stock for the bond fund), when the accounts' cash is more than
  the projection's cash, when an order names an account the request does not
  state or names one twice, when an account's name or reference is given twice
  or its name is `taxable`, when a withholding rate is outside 0 to 0.99 or not
  in whole trillionths, when the cash order does not name `taxable` exactly once,
  names an account twice or names one the request does not state, and when a
  last purchase is dated after the order.

The request carries `schema_version`, `as_of`, the account's USD cash
(`cash_usd`), its valued cash (`valued_cash_usd`) and the settled USD cash (or
null); the cash needed beyond the reserve (`cash_needed_usd`) and whether the
run is a review (`review`); every lot of the account, in the
caller's order (`lots`); the policy's
`rebalancing_rule` section (the target, the band, the review months, the
reserve, the two funds' symbols, the fees, the sale prices, `invest_cash`,
`sheltered`, `cash_order` and `replacements`; every field is required and an unknown one is
refused); the two purchase funds as `{mark, asset_class, exposure}`;
`realized_trades`, the trades the broker reports as realized, each
`{symbol, date, result_usd}` (one whose result is below zero is a loss realized
on its date); `non_tradable`; the sheltered accounts (`sheltered`, above);
the company evidence (`composition`, whose projection is the
rule's household, whose instruments class every symbol and whose limit is the
rule's company limit); and the tax context or null. The rule may sell every lot
but one of a non-tradable symbol, one whose price is not above
zero, one whose symbol the instruments do not class as stock, REIT or bond, and
one that has an identical twin (same symbol, reference, dates, quantity
and cost). A bond lot is one classed as a bond. The lots it may not sell are
other acquisitions, so their securities are never exited. The basket lists sales with their reason, purchases, stocks
held back for the long-term rate, companies still outside the limit and symbols
below the minimum order, and measures before and after. The reply's `realized`
totals the basket's sales: `gains_usd`, the gains they realize, and
`losses_usd`, the losses they harvest. The receipt is the
review below, of the sales and purchases the basket lists, at the funds' marks.
A company still outside the limit that no lot the rule may sell can bring back
(`outside_company_limit`) is named in the receipt's `notes` and does not reject the
basket, for no sale brings it back. Nor does one held less of than the limit allows.
Any other company outside it does. A run that is not a review does not look
at companies: `notes` say so and name those outside, and none rejects the basket.
A rejected receipt is returned with the basket; the caller decides what to do
with it. The basket carries `rebalancing_rule_sha256`, the digest of the section it
ran under. The operation `rebalancing_rule` takes a section alone and replies with
the validated section and its digest. `invest_cash: true` needs a `target` that is a
whole number of millionths; the mandate's target and benchmark fund
must equal the section's `target` and `stock_fund`.

## Review

`propose` ends with the review of the rule's basket, which gives the marked
allocation and transaction cost of the rounded plan. The request carries no
reported cost or allocation. The review books
the basket on the source lots and checks what the rule cannot know or does not
prove: the available cash with the fees, the replacement-window screen on the
cents the books record, the issuer limits, the tax evidence, and that no two
lots carry one broker reference. It does not compare the basket with itself.

The marked allocation includes the value of all currencies. Only the USD
account can fund purchases. At the order limits it must retain at least
the smaller of opening USD cash and the requested reserve (for `propose`, the
cash to keep). The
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

The rule asks the proved purchase check
([basket check proof](../../spec/Merrillfront/Household/BrokerBasketCheck.lean))
of each fund before it chooses, so it buys no barred symbol and none with a loss
in the statutory window. A loss counts on its own symbol and on every symbol
`replacements` lists under it, one way only. That no more is sold of a lot than
it holds, and part of a share only when every lot of its position is offered and
sold in full, is proved of every right basket
([exits](../../spec/Merrillfront/Simulator/Funding/HouseholdExits.lean)). The
proof takes every offered lot to have a price above zero; the rule offers no
other.

What is sold, bought, exchanged and withdrawn is decided by one proved function,
`books::answer::answer`. A request has one right basket
([the rule](../../spec/Merrillfront/Simulator/Funding/HouseholdRule.lean) in
words and as conditions); the function holds back the lots that could only be
sold at a barred loss, gives the basket of the rest, and asks a second time when
a sale of that one could be at such a loss
([the answer](../../spec/Merrillfront/Simulator/Funding/HouseholdAnswer.lean)). The code here turns the request into cents, share units and offered lots,
asks, and turns the answer back. Outside that proof are this conversion with the
fund look-through, the order in which the lots are listed (the function refuses
a list out of order), which lots wait for the long-term rate, which funds are
barred, and what each lot's cost asks of its smallest sale.

The loss check is a proved function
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
without them. The purchases are the two funds and every fund the sheltered step
buys (a positive entry of its plan), each security once and none in a Canadian
pool; the acquisitions include each sheltered account's `last_bought`. So
`replacements` must relate each sheltered fund to the taxable securities it
replaces.

1. A fund the rule can buy in this run, or that the sheltered step buys, that
   is in `non_tradable` stops the rule:
   `<symbol> cannot be bought: it is not tradable` (a sheltered purchase is
   named `<symbol> in <account>`). One with a loss, on it or on a security that
   lists it under `replacements`, realized in the last 30 days, is barred: the
   basket lists it under `barred` with `buyable_on`, the first day on which the
   check accepts it, and is chosen as if it could not be bought. A step that
   would buy it leaves that money in cash and a sale made only to pay for it
   is not made: below the band no bond is sold for a barred benchmark fund,
   the band sells above it only what it needs, the company limit and the excess
   sell nothing, and spare cash meant for a barred fund stays cash, as does a
   sheltered account's cash meant for it. A sheltered account whose exchange
   would buy it takes no part in the exchanges, so the next account in the
   order takes the shift.
2. An offered lot is held back, before anything is chosen, when some sale of it
   could be booked at a loss and the loss check refuses that loss beside the
   purchases the run can make, both funds and the sheltered purchases less any
   that are barred (beside the sheltered purchases alone, in a run that can buy
   nothing). One could unless the smallest sale, one share (or the whole lot
   when it holds less), brings what the lot needs after its charges: its cost,
   seven cents (when a Canadian dollar is worth more than a US one, seven of
   its cents), and a cent for each binary digit of the number of lots that
   share the cost (one more for each doubling), one lot for a US cost, the
   pool's lots for a Canadian one, which is the average over the pool (the
   proved `books::choice::needs` and `could_lose`). The rule works out what the lot needs for its US cost; the
   caller states it for the Canadian cost (`canadian_needs`, in US cents;
   `propose` takes the most of the three, each of the whole pool's shares and
   cost, as the books release it) and, when two people own the lot, for
   each one's US cost (`us_needs`). The loss check refuses the loss when the
   lot's symbol, a symbol `replacements` lists under it or (for a Canadian loss)
   its Canadian pool is a fund the run can buy or was acquired by any lot of the
   account, or last bought by a sheltered account, within the 31-day screening
   window of the order (tested by the proved `near`).
3. The rule chooses first with no part of an order's minimum commission in those
   charges, since many shares share it. Then the same is asked of the
   finished basket beside what it buys, each lot's share bearing its part of the minimum of the
   order it is in. If no sale could be at a barred loss, that is the basket. If
   one could, the rule chooses once more with the whole minimum on each lot's one
   share, and no sale of that basket could be, however the cents of an order fall
   among its lots (proved, `one_answer` and `order_clears` in the
   specification). There is no third choice. A request that gives the lots of
   one security two prices is refused.

The review is given the same sheltered facts: `propose` passes each exchange as
signed dollars of each fund, and each sheltered account's last purchases, so its
loss check counts them as the rule did, and its company review
takes the exchanges in as trades.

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
otherwise the least amount to add or remove to be inside. The household, the
stock as the band read it (after the purchases with the sheltered accounts'
cash) and the stock after trading (at the marks, after
the whole-share purchases) are rounded to whole cents, and each band bound must be a whole number of
millionths.

The broker replays retained orders against current inputs. The native receipt
supplies the opening and closing allocations. Changes to the bound software or
inputs require fresh preparation.

The shared integral books use cents and, for this isolated
broker ledger, billionths of a share. A broker order or transaction
can originate several adjusted lots. The rule sells only a lot told
apart by its reference, dates, quantity and cost, and part of a share only when
it exits the position. The receipt refuses a reference that two lots carry which
were not split from one order. An annual assessment uses the shared Rust tax engine on
the opening and closing facts, including released basis and fees.

`rejected` identifies violations. `limited` means the modeled checks
passed with explicit missing evidence or assumptions. `verified` means
all checks passed without those limitations. The result
never grants trading authority.

The gate exercises the Rust adapter and its units with invented cases.

## Income summary

For `operation: "review"` with `kind: "income"`, the program projects the
year's dividend and interest income from the payments so far, the holdings
and the declared distribution rates.

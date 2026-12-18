# Rebalance search and order review

The broker passes policy, lots, quotes and reference data to
`finplan-rebalance` over standard input. Each request contains an
`operation` and a `request` object.

## Rule

`propose` decides one basket by rule, with no search. Every company has one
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
the bond fund only, in whole shares, priced at their limits with every order's
fees inside the proceeds and the spare cash.

The request carries the projection, the lots the caller offers (it has left out
lots that may not be sold), the band, the sale prices (`max_gain_per_excess`,
`min_excess_share`, `trading_cost`, `min_order_usd`), the company limit, the two
purchase quotes, the fees and the spare cash. The basket lists sales with their
reason, purchases, stocks held back for the long-term rate, companies still outside
the limit and symbols below the minimum order, and measures before and after.
The caller books the basket and prices its tax with the tax engine. The broker's
`rule:` settings are described in `broker/docs/rebalance-cli.md`.

## Search

`search` constructs a mixed-integer model in Rust. Each source row has a
single capacity across harvests, trims and consolidation. A fractional
sale requires exiting every lot of that symbol. Cash, replacement bans,
class limits and company exposures constrain purchases. The optimizer
applies a margin to the issuer bands to leave room for rounding.

When supplied with a joint tax request, the model lowers the shared
`tax::bridge` annual and valuation graphs to affine expressions and exact
positive parts. It uses the two countries' taxes before credits and a
declared value for future use of losses. A rates-only planning case uses
the supplied capital gain and loss prices. Neither price is an annual
assessment of the resulting trades.

### One economic objective

Every proposal minimizes the same sum in USD. The six terms in
`diagnostics.components_usd` add up to `economic_cost_usd`.

| Component | Meaning in the search |
| --- | --- |
| Tax and deferral | Current modeled tax plus the change in discounted future tax on gains and remaining loss balances |
| Fees | Estimated commissions and spreads |
| Company risk | Piecewise linear cost of deviations from issuer weights |
| Allocation risk | Quadratic cost of class exposures away from the target |
| Positions | Declared value of opening or closing a position |
| Idle cash | Cost of leaving more cash uninvested when purchases are available |

Turnover is descriptive. Alternative proposals can constrain the same
model with an equity range in USD, restricted source lots, a purchase
menu or an allocation anchor. The fitter and verifier recheck the equity
range. The verifier checks blocked sales even on a complete liquidation.
The broker's sale universe includes fund trims, partial direct losses,
eligible complete exits and every eligible long-term gain trim on a
direct position. Ordinary sale restrictions still apply. The optional
`realization_range_usd` constrains the sum of short and long US gains
before commissions for a trial proposal. Search bounds apply only to the
admitted trades. A fund's presence in the dated fund inputs does not
grant a replacement purchase.

Class risk uses lower tangents to a quadratic. The receipt adds the
difference between these tangents and the quadratic at the incumbent
to the numerical gap. The company price uses its own fixed grid.
The search estimates sale fees per lot and buy fees from a nominal
order size. Final review charges commissions on the grouped orders.

The [Lean specification](../../spec/Merrillfront/Simulator/Step/Review.lean)
defines the same signed components. Its bound for executable alternatives
also requires an error bound for every such alternative. No such global
bound is assumed here. To measure a marginal effect, change one feasible
lot decision, reprice the entire basket, and compare the resulting books
on paired lifetime paths. A loss used by one trade may be unavailable to
another. Adding independently estimated savings can count it twice.

[HiGHS](../../solvers/README.md) solves the sparse model. Rust checks
the incumbent against the original rows before and after integer rounding,
recomputes the objective and checks the reported lower bound for consistency.
The search gate requires an audited incumbent, a numerical bound within
the requested solve tolerance and a total gap of at most one US dollar
including the tangent error. A positive numerical gap remains visible as
`feasible`. SCIP runs only in the optional independent validation suite.
The claim applies to this search model. It excludes execution rounding,
differences from annual tax, and long-term policy value.

### Pricing fitted orders

The broker resubmits the same search request with `fixed` quantities.
First Rust obtains a fresh lower bound before fixing any order. It drops
the exact allocation anchor and trial realization interval, uses the full
issuer band, and replaces the proposal's cash cushion with spending at
limit-to-mark ratios. Unknown purchase ratios use a conservative half
mark under the positive cent-rounded limit convention. The model allows
one cent per possible posting for cash rounding and omits the fee reserve.
Estimated fees remain in the objective. Continuous buys and lower risk
tangents keep this a relaxation. The comparison retains the source menu,
equity range, trading restrictions and class constraints at marks.

Rust then pins the sales, exits and purchases and computes the marked
objective including the quadratic correction. For the same request and
ratios the broker may reuse the first bound. A missing bound or an order
outside this model leaves the closing gap unavailable. The comparison
requires coverage of the modeled alternatives and a sound solver bound.
The verifier independently determines whether the orders pass review.

The Lean results separate coverage of the relaxation, rounding, model
error and sampling error. Lifetime comparisons require one valuation
date and unit, eligibility under the household's protected outcomes and
error bounds that hold across every alternative. An observed maximum
over a finite study applies only to its tested comparisons. Paired
confidence intervals alone cannot supply either global bound.

## From search to orders

The broker passes batches of lots to `estimate_fees`. It passes solver
decisions and the original lot marks to `propose_continuous`, which
selects sales and exits, rounds sell quantities, and preserves separate
orders for symbols bought within the same class. The proposal uses
`fund_continuous` to limit purchases to emitted sale proceeds and available
cash after the reserve and the larger of estimated fees and fees rounded to
cents. It rounds the spending ceiling down. `mark_continuous` computes
preliminary class balances.
`validate_continuous` checks the proposal against the supplied source lots,
restrictions, reserve and allocation constraints. These preliminary checks
allow for later whole-share adjustments. The final orders still need a
fresh rounded review.

## Order fitting

`fit` takes proposed buy amounts, marks and exposures, the marked
post-trade allocation, grouped sales, opening USD cash, the requested
reserve and fee policy. Rust computes buffered limits using decimal
arithmetic and rounds to cents with ties to even. It fits whole shares
against the limits, commissions and spread allowances, then rechecks
the fitted spending in decimals. Each returned order includes its
symbol, shares, limit price and limit notional.

With an allocation anchor, the fitter enforces the class and company
bands and the bond floor. It minimizes absolute class errors first and
then minimizes the deviation from the proposed symbol purchases at that
class fit. A manually assembled proposal without an anchor uses its
per-symbol whole-share budgets as the preferred quantities. The same
model may reduce purchases to keep the cash reserve or redirect part
of that budget to a selected fund with bond exposure to meet the floor.
The broker adapter supplies quotes and attaches their source dates to
the returned orders. Update the adapter and `finplan-rebalance` together
when deploying this request and response format.

`export_order_terms` prices the staged sell CSV from grouped marks and
computes whether buy limits, commissions and spread allowances fit the
smaller of reported and settled USD after the requested reserve. Missing USD evidence
contributes zero. The staging decision uses opening USD only. The native
pretrade review separately checks the actual sales and purchases before
the broker writes a bundle.

## Review

The broker uses `finalize` to obtain the marked allocation and transaction
cost for the rounded plan. An independent caller can submit those two
figures to `verify`, which requires both and checks them against the same
calculation. Both operations check quantities, available cash, eligibility,
issuer limits and tax evidence from the original book and final orders.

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

The broker replays retained orders against current inputs and the frozen
constraints. The native receipt supplies opening and closing allocations
and one-share tolerances. The household review also checks restricted
lots, blocked buys, the marked reserve, bond floor and allocation targets.
Changes to the bound software or inputs require fresh preparation.

The shared integral books use cents and, for this isolated
broker ledger, billionths of a share. A broker order or transaction
can originate several adjusted lots. A partial sale needs an unambiguous
reference. An annual assessment uses the shared Rust tax engine on
the opening and closing facts, including released basis and fees.

`rejected` identifies violations. `limited` means the modeled checks
passed with explicit missing evidence or assumptions. `verified` means
all supplied checks passed without those limitations. The result
never grants trading authority.

[Lean review](../../spec/Merrillfront/Simulator/Step/Review.lean)
characterizes acceptance after executing the basket on the opening
household. The generic cost theorem assumes a sound lower bound and
an explicit allowance for every approximation. The Rust adapter, its
units, the floating-point solvers and their bounds remain outside that
proof. The gate exercises them with invented cases.

## Household policy review

For `operation: "review"`, the request's `kind` selects a calculation.

* `band` reports the permitted range. A weight exactly at either trigger
  stays put, following the same rule as the scheduled simulator.
* `exchange` applies the destination after a breach, in the supplied
  account order, and reports any shortfall.
* `draw` allocates a requested exchange to eligible balances after rounding
  to cents. It refuses an uncovered amount.
* `residual` computes the managed mix after accounting for outside equity
  and rejects an unreachable target.
* `cashflow` reports dated sales and the least extra cash needed for a
  schedule. The broker supplies opening cash and a protected minimum.
  Income precedes bills on the same day. The optional horizon includes
  its final day and counts 30 days per month. The bond review uses zero
  opening cash and its configured horizon. The sale projection uses all
  future events and opening cash above the protected minimum.
* `funding` indexes the reserve and caps a proposed sale at the available
  balance. It reports any remaining need.

These are planning decisions. Internal exchanges and proposed sales do
not increase settled cash available to stage purchases.

## Monthly check-in

The `check_in` review compares observed income and spending through the last
closed month. A nonzero difference at the materiality threshold counts.
The forecast includes opening cash after today's settlements, the rest of
the current month and twelve full months. Only balances strictly below the
floor count as shortfalls. Both ends of the allocation band are in bounds.
Stale data can support a dated preview only. The caller supplies the budget,
cash floor and review schedule and handles storage and presentation.

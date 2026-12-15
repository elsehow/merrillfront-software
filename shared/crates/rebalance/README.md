# Rebalance search and order review

The broker passes policy, lots, quotes and reference data to
`finplan-rebalance` over standard input. Each request contains an
`operation` and a `request` object. The three operations have distinct
outputs and guarantees.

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
eligible complete exits and eligible long-term gain trims for concentrated
direct positions. A direct position is concentrated here if its value is
at least the issuer band in dollars. Search bounds apply only to the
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

## Order fitting

`fit` uses integer purchases, prices at buy limits, commissions and
spread allowances. It enforces class and company bands and the bond
floor. It minimizes absolute class errors, then minimizes deviation
from the chosen symbol purchases at the best class fit.

## Review

`verify` reconstructs quantities, cash, commissions, allocations,
issuer limits and tax evidence from the original book and the final
orders. The shared integral books use cents and, for this isolated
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

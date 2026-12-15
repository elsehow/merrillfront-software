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

The standard objective includes trading costs, position preferences,
idle cash and risk. Company risk uses a fixed piecewise-linear price.
Class risk uses lower tangents to a quadratic. The receipt adds the
difference between these tangents and the quadratic at the incumbent
to the numerical gap. A minimum-turnover request can include a second
stage. Its spending cap uses the first stage's lower bound plus the
allowed extra turnover. Tax and fees then determine the choice within
that cap.

[HiGHS and SCIP](../../solvers/README.md) solve the same sparse model.
Rust checks their incumbents against the original rows before and after
integer rounding, compares the bounds and reports any disagreement.
The search gate requires both audited incumbents and a numerical gap
of at most one US dollar. A positive gap remains visible as `feasible`.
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

# Company weights in the rebalancing rule

For the benchmark input, deployment selection, warnings and the abstract API, see
[rebalance-api-and-warnings.md](rebalance-api-and-warnings.md).

The broker's rebalancing rule (`rule.propose`, reached through
`composition_workflow.propose` and `portfolio rebalance`) takes a
`CompositionPolicy` assembled from the workspace's pinned records. No sources,
quotes or identifiers are refreshed by this path.

`target_fund` identifies the benchmark. The pinned bundle must include its dated
composition even if it is unheld, or preparation rejects the request. Choosing a
benchmark does not make it an eligible or mandatory purchase.

The packet embeds `bundle`, `direct_rows`, `allocation`, `security_classes`,
`max_company_drift_weight`, `target_basis` (`published_stock_only_v1`) and
`identity_basis` (`identifiers_only_v1`), plus `target_fund` and
`additional_holdings` (default empty). The installed
`MERRILLFRONT_BIN_DIR/finplan-rebalance` and the evaluation date come from the
application; the JSON cannot select an executable or override today's date.

An invented test policy uses allocation
`{"equity":"0.9","bond":"0","reit":"0","cash":"0.1"}` and
`max_company_drift_weight: "0.05"`. That is an absolute five percentage-point
limit per company, measured against the initial total value of the scoped
household, not five percent of each company's weight. It is a test setting, not
a recommended tolerance.

## Native company arithmetic

`tax_optimize::composition_optimizer` calls the existing Rust projection to
compile per-symbol company exposures and frozen pre-trade target dollars.
Rust applies the issuer constraints to every basket. See the
[rebalancing rule](../crates/rebalance/README.md) for how it picks sales and purchases.

The same native module applies emitted marked-dollar trades, subtracts fees,
reprojects the result, and checks every company against the frozen target. It
rejects oversales, unknown instruments and negative cash. The verifier
checks source lots, quantities, gains and account funding. Explicit other-account
holdings affect the household target but supply no tradable lots or broker cash.
The after projection also reports targets at the reduced post-fee value; the
separate `fixed_target_drift_usd` is the constraint check and displayed comparison.
The emitted-trade check discloses a fixed two-cent numerical tolerance, not a
whole-share relaxation. The optimization constraints use the exact authored band.

The rule fits whole-share purchases itself. The same native call then books the
basket and checks the native company constraints alongside allocation,
limit-price funding, commission and bond-floor checks. The receipt rejects a
basket that leaves a company outside the band instead of silently widening it. Retained orders, downloads and the
web cache bind the policy, frozen facts, source portfolio, trades, evaluation
date and executable identity. Plan details show before/after company drift;
the JSON download retains all rows and evidence.

## Coverage and remaining limits

Only `identifiers_only_v1` is accepted. A match by identifier does not establish
the issuer relationship. By default complete coverage is required for holdings,
the target and every buy candidate, including reported unweighted and non-stock
flags. Actual fund weights are never normalized to hide gaps. Incomplete held
funds, unknown candidates, mixed equity/bond/cash instruments and conflicting
classifications fail closed. Bond classification is explicit; the adapter does
not infer a fund's bond exposure from its name.

The policy can be infeasible alongside the allocation, tax, cash or whole-share
constraints. No optimal feasible solve means no successful company-constrained
proposal. Order export gates still apply. The composition review always reports
`recommendation_eligible: false`.

Bounded regression examples live in
`broker/tests/planner/test_composition_optimizer.py` and
`shared/crates/tax-optimize/tests/composition_optimizer.rs`.

## Explicit unidentified-stock budget

An optional `max_unidentified_weight` permits quantified unidentified published
stocks, measured against the initial portfolio value. Omission preserves strict
coverage. This is a policy input, not a recommended tolerance. Both initial actual
and target unknown dollars must fit the budget; post-trade actual unknown dollars
must also fit. Missing sources, unweighted rows, estimated identities, non-stock
categories (even reported zero-weight derivatives), and outside-stock residuals
remain blockers. No unknown weight is normalized away.

For known company drift `d`, actual unknown dollars `A`, and target unknown dollars
`T`, the true drift is bounded by `[d - T, d + A]`. Both bounds must fit the company
band. A company absent from all identified rows is checked too. The same native
coefficients constrain the existing dollar optimizer and whole-share fitter.
Native emitted-trade review reports these intervals and before/after bounds on
maximum absolute company drift. It certifies strict improvement only when the
post-trade worst-case bound is below the pre-trade best-case bound. Unknown actual
and target exposures never cancel by assumption. Plan details display unknown
dollars and possible proposed drift; downloads retain every interval.

No real-account uncertainty tolerance is selected here.

## Explicit fund normalization and unsourced holdings

Two further opt-in request fields exist. Both default to absent, which keeps
every statement above unchanged; neither is a recommended tolerance.

`max_ignored_fund_weight` is an owner limit on the share of a fund outside its
published, weighted stocks: the larger of the complement of the published stock
weight and the reported non-stock weight. A held fund within the limit is
projected on its stocks normalized to 100%, and its weightless stock rows (and
those of a stock-only target) are tolerated, since their combined weight cannot
exceed that share. A fund above the limit, or reporting a negative category
weight (financing), is never normalized. Each normalization is listed in
`Coverage.normalized_funds` with the share and dollars ignored and raises a
`fund_normalized` warning. The ignored rows are assumed to follow the fund's
stocks; that is an approximation, not derivative accounting.

A provider's `Cash`, `Money Market` and `Cash Collateral and Margins` rows are
read as one net category. They carry no company exposure whatever their sign,
and a provider can show a payable for unsettled trades as negative cash beside
the money-market position that will pay it. The fund is still refused when
those rows are negative in total, when a negative one sits beside a cash-like
row with no weight, or when any other category is negative. Every other
category counts in full, so offsetting exposures cannot hide.

`unsourced_as_unidentified` names held instruments the owner accepts without a
usable source. Their whole value is added to unidentified stock, so they are
admitted only under `max_unidentified_weight` and widen every drift interval.
Any other unsourced holding remains a missing source. Listed in
`Coverage.unsourced_symbols`; warning `unsourced_accepted`.

The guided broker workflow records both in the owner's mandate
(`broker/docs/rebalance-cli.md`).

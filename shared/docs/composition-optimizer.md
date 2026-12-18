# VT composition in the existing lot optimizer

For current deployment selection, abstract API, UI boundaries and structured
warning semantics, see [rebalance-api-and-warnings.md](rebalance-api-and-warnings.md).
The dated verification sections below are historical test records, not current
readiness certifications.

The broker's existing `compute_optimal_actions` pipeline accepts an optional
`CompositionPolicy`. The normal CLI and web planner also load this policy when
the broker configuration explicitly sets `composition_policy: /absolute/policy.json`.
No sources, quotes or identifiers are refreshed by this path.

The benchmark is an input: set `target_fund` explicitly to identify it. VT is
the default, not a required current holding or a hard-coded benchmark. The pinned
bundle must include the selected target fund's dated composition even if that
fund is unheld; otherwise preparation rejects the request. Benchmark selection
does not make that fund an eligible or mandatory purchase.

The JSON packet embeds `bundle`, `direct_rows`, `allocation`, `security_classes`,
`max_company_drift_weight`, `target_basis` and `identity_basis`. The two bases
have no default; a packet that omits either is rejected. Optional fields are
`target_fund` (default VT), `security_master`, and `additional_holdings` (default empty).
Bundle and registry use the existing frozen composition/security-master formats.
The installed `MERRILLFRONT_BIN_DIR/finplan` and evaluation date are selected by
the application; the JSON cannot select an executable or override today's date.
Configuration is opt-in; this change enables no real portfolio or recommendation.

For example, an **invented test policy** uses allocation
`{"equity":"0.9","bond":"0","reit":"0","cash":"0.1"}` and
`max_company_drift_weight: "0.05"`. That is an absolute five percentage-point
limit per company, measured against the explicitly scoped household's initial
total value, not a five-percent relative deviation from each company weight.
It is a test setting, not a recommended tracking tolerance.

## One solver, native company arithmetic

`tax_optimize::composition_optimizer` calls the existing Rust projection to
compile per-symbol company exposures and frozen pre-trade target dollars.
Rust applies the issuer constraints to the same economic objective
for every basket. The company risk price guides choices within the hard
limits. See the [economic search](../crates/rebalance/README.md) for
eligible trims, cost components and solver guarantees.

The same native module applies emitted marked-dollar trades, subtracts fees,
reprojects the result, and checks every company against the frozen target. It
rejects oversales, unknown instruments and negative cash. The lot engine still
checks source lots, quantities, gains and account funding. Explicit other-account
holdings affect the household target but supply no tradable lots or broker cash.
The after projection also reports targets at the reduced post-fee value; the
separate `fixed_target_drift_usd` is the constraint check and displayed comparison.
The emitted-trade check discloses a fixed two-cent numerical tolerance, not a
whole-share relaxation. The optimization constraints use the exact authored band.

The existing whole-share buy fitter also consumes the native company constraints,
alongside its allocation, limit-price funding, commission and bond-floor checks.
It can adjust quantities within the solver's selected buy basket. Whole-share
finalization reruns native review; infeasible or altered orders fail instead of
silently widening the band. It does not reopen the lot-sale decision when no
integer buy solution exists. Retained orders, downloads and the
web cache bind the policy, frozen facts, source portfolio, trades, evaluation
date and executable identity. Plan details show before/after company drift;
the JSON download retains all rows and evidence.

## Coverage and remaining limits

Only `identifiers_only_v1` or `security_master_v1` is accepted. The latter passes
the immutable registry through the existing dated issuer resolver. A current
OpenFIGI security match alone does not supply missing issuer/historical evidence.
By default complete coverage is required for holdings, the target and all buy candidates,
including reported unweighted and non-stock flags. Actual fund weights are never
normalized to hide gaps. Stock-only target normalization remains explicit.
Incomplete held funds, unknown candidates, mixed equity/bond/cash instruments
and conflicting classifications fail closed. Bond classification is explicit;
the adapter does not infer a fund's economic bond exposure from its name.

This policy can be infeasible alongside the existing allocation, tax-trading,
cash or whole-share constraints. No optimal feasible solve means no successful
company-constrained proposal. Existing order
export gates remain required. The composition review itself always reports
`recommendation_eligible: false`. Synthetic checks verify this integration,
not the financial model or a private portfolio's readiness.

Bounded regression examples live in
`broker/tests/planner/test_composition_optimizer.py` and
`shared/crates/tax-optimize/tests/composition_optimizer.rs`.

## Development verification, 2026-10-28

The invented $1,100 example starts with $800/$200 in two companies and $100
cash. A 90% equity policy implies frozen $495 company targets. The historical
minimum-turnover solver sold 25 shares of the first fund ($250, $125 gain)
and bought 24 shares of the second ($240). Initial company drift of +$305/-$295
becomes +$55/-$55; finalized fees are $0.70 and cash is $109.30. A tighter band
also passes through the existing whole-share fitter. Separate cases reject
altered rounding, stale evidence, changed policy, missing coverage and an
infeasible buy universe, and exercise the dated security-master issuer path.

- Ten broker integration tests pass; the full broker development gate reports
  885 passed, 15 skipped and 12 deselected, with one pre-existing date-sensitive
  failure: `test_expected_future_gains_scales_with_gain_ratio`.
- Twenty selected Rust composition tests pass, including four new native
  optimizer/review tests, with synthetic market and housing features enabled.
- Shared facts/trades: 667 passed and 24 subtests passed.
- Broker frontend: 59 tests pass; TypeScript checking and production build pass.
- `python3 tools/check.py` was run. It stops at existing Rust formatting
  differences outside this change. The broker gate was therefore run separately.

These are bounded software checks. No household files, live quotes, broker
connections, private validation, release selections or execution were used.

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

No real-account uncertainty tolerance has been selected. Public-reference
collection and the repeatable evidence queue are described in
[issuer-review.md](issuer-review.md).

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

An explicit alternative, `target_basis: "reported_stock_market_values_v1"`, uses
complete provider equity market values for the stock-only target, including rows
with blank percentage weights. It requires dated issuer resolution and fails on
any missing market value. Actual fund weights and all non-stock gates remain
unchanged. See [vt-stock-value-target.md](vt-stock-value-target.md).

### Dated Vanguard export corroboration

`python -m tools.facts.vanguard_bridge` compares pinned advisor holdings bytes
with pinned investor `AdditionalFundData` bytes offline. Supply `--primary`,
`--supplement`, their respective `--primary-sha256` / `--supplement-sha256`, and
an unused `--output` path. Retain the original retrieval receipts separately.
Both holdings dates must match. Exact supplied CUSIP/SEDOL/ISIN fields must
identify a unique row; names and tickers are not matching evidence. Duplicate
joins, value discrepancies beyond displayed precision, and quantity differences
stay in the exception queue. The output preserves source hashes and row indices.

This command produces an audit, not an issuer registry or a replacement provider
export. A displayed `$0` is a reported value with a one-dollar display quantum,
not evidence of unrounded economic zero. Depositary-receipt ISIN-to-LEI mappings
do not by themselves identify the underlying company. A corroborated dated ISIN
can be checked against a same-date GLEIF archive, but company claims still require
supported instrument relationships and actual resolver verification.

`python -m tools.facts.vanguard_issuer` converts a verified `--bridge` and one
or more same-date GLEIF `--subset` files into a new immutable registry and audit.
Supply the investor `--source-uri`, original evidence `--observed-on`, explicit
freshness end `--valid-until`, and unused `--destination`; optional `--master`
appends to a prior registry. Inputs are the sealed outputs of the bridge and
GLEIF archive selector; verify their raw captures and original retrieval receipts
before importing. The registry records the supplement/archive hashes and bridge
identity. A seal detects changes; it does not establish source authority.

Claims apply only to the reported holdings day. Evidence observed later can
support that historical day, but neither offline replay nor historical holdings
extend claims to today's direct holdings. The importer admits ordinary, preferred and explicitly classified `EQ.REIT`
securities using dated issuer relationships. REITs resolve to the legal issuing
trust or company; no property or subsidiary look-through is inferred. Depositary
receipts, rights, warrants and fund-share classifications remain explicit
exceptions. Run the
actual resolver and native readiness report after import; admitted-claim counts
are not dollar coverage or optimizer eligibility.

The Vanguard investor parser retains `marketValueBaseCurrency` for every equity
row, including zero or blank percentage rows. Each displayed dollar amount keeps
its original text and decimal display quantum in `reported_value_display`; a
missing dollar field remains missing. `prepare()` carries that provenance into
the bound target-resolution evidence. Investor reserves and derivatives are
also retained as reported non-stock categories, including zero-weight rows.

An investor export can be imported as its own source with a new receipt and its
original checked date. This does not patch the advisor export or refresh source
age. Select `reported_stock_market_values_v1` explicitly to normalize all reported
equity values into the target. This basis does not represent total-fund NAV or
include derivative exposure, and does not repair incomplete weights in actual
holdings. Unknown company values remain in the target denominator and coverage
gap. Displayed zero is not a claim of unrounded economic zero.

### Reviewed signed exposure ledgers (native interface)

Schema-2 projection requests can provide `economic_funds` for actual holdings and
buy candidates whose complete reviewed accounting differs from the ordinary
stock-weight representation. Each fund supplies a source hash, positive
`net_assets`, a complete `source_rows` count, and uniquely identified rows with
an evidence hash, signed `nav_value`, and an `exposure` object. Row kinds are
`stock` (company required), `cash`, `financing`, `receivable`, and `derivative`.
All values must use the same currency units and valuation date. The ledger must
sum exactly to net assets; source rounding does not authorize an invented plug.

A derivative supplies a separate signed `company_exposure` map in those same
units. Its accounting fair value is not its company exposure. An absent map
fails even when fair value is zero; an empty map asserts reviewed zero company
sensitivity. Ordinary stocks use their signed physical value. Native code
checks complete rows, evidence references, reconciliation and bounded gross
exposure before constructing coefficients. Hashes bind reviewed facts; they do
not establish the source's authority or validate the economic interpretation.
This interface does not accept a raw provider file as a reviewed ledger.

These funds must be disjoint from existing fund/direct definitions and the
stock-based target fund. The target still uses the existing explicit basis.
Native projection reports physical-stock NAV in `mapped_company_usd`, known
signed non-stock NAV in `reviewed_noncompany_nav_usd`, and additional derivative
sensitivity in `derivative_company_exposure_usd`. The first two reconcile to the
fund's marked capital; physical NAV plus derivative sensitivity reconciles to
company exposure. Fund financing never changes spendable brokerage cash.
Negative coefficients survive native optimizer preparation and emitted-trade
review. Existing CVXPY affine constraints support signed coefficients.

The native interface is tested with invented complete ledgers. The dated
reviewed-ledger admission and broker transport are described below. Automatic
provider-to-ledger conversion still requires verified economic interpretations;
no real Vanguard derivative fields have been promoted to exposure coefficients.

### Dated ledger admission and broker transport

`CompositionPolicy` accepts `economic_reviews`, `economic_authorities`,
`economic_evidence_root`, and `economic_max_age_days` (default seven days).
`tools.facts.economic_ledger.admit` validates the sealed
`economic_ledger_reviews` packet against those explicitly configured authorities,
the retained `<sha256>.raw` files, and the dated security master. The packet's
`funds` entries declare `as_of`, common `currency`, a native `ledger`,
`source_evidence`, and per-row `identities`. The evidence table is indexed by each
record's digest; records declare source URI/hash, authority, applicability
`from`/`to`, observation/freshness dates, and review rationale. The source evidence
must authorize `nav` and bind the ledger's source hash. Each row requires `nav`
authority; derivatives additionally require `company_exposure` authority.

Every stock company and derivative component must resolve through supplied
security identifiers at the ledger's date. Unknown or conflicting identifiers,
unauthorized derivatives, incomplete identity inventories, changed raw bytes,
and expired evidence fail admission. Admission does no dollar arithmetic: the
native projection must still accept the ledger. Reviewed ledgers cannot silently
replace an existing bundle fund, direct security, or target. The original sources
and receipts remain independently retained.

The existing broker readiness, optimizer, whole-share fitter and final review
now carry this admission. Final review rechecks retained evidence bytes, including
when reusing an already prepared proposal. The admission also binds the validator
implementation; changing it requires a fresh proposal. Company-constrained dollar solves use
the existing transaction-cost budget constraint so that post-solve budget cuts do
not silently invalidate company bands. Whole-share sizing can still be infeasible
with the selected fixed sales; that case fails rather than weakening the band or
cash reserve. Invented tests cover both an executable signed-fund proposal and
this rejection case. Actual provider economic interpretations remain unverified;
the normalized review format is not an automatic raw-provider converter.

The [private-validation handoff](vt-private-validation-handoff.md) records the
required inputs, explicit mandate choices, callable workflow, development
verification limits, and outstanding evidence for the original fictional
portfolio. It does not authorize private validation in this VM or select a release.

The offline readiness CLI exposes the same economic review inputs through
`--economic-reviews`, `--economic-authorities`, `--economic-evidence-root`, and
`--economic-max-age-days`. The first three must be supplied together. Use
`--require-ready` in an automated refresh check: the report is always retained,
and blocked inputs exit with status 3. Without that flag the command remains a
diagnostic report generator. CLI/broker parity and changed-evidence rejection
are tested against the native engine.

### Current direct-security evidence

`tools.facts.security_master_current.current_registry` accepts a same-day
GLEIF subset and retained same-day OpenFIGI captures. Historical holdings can
supply ISIN query candidates, but do not create current identifier assertions.
For each supported direct observation, its supplied CUSIP and SEDOL queries and
its single candidate ISIN query must share an exact returned FIGI. Ambiguous
candidates, missing identifiers, inconsistent instrument types and depositary
receipts remain unresolved. Supported ordinary/preferred/REIT securities link
to the explicitly mapped issuer LEI; no ultimate-parent relationship is inferred.

The importer preserves previous facts and adds a separate OpenFIGI authority
with identifier-only capability. Claims apply only on the evaluation day and
expire the next day; they cannot repair older fund snapshots by backdating.
The existing bounded collector also accepts `public_security_identifier_plan`,
with the same identifier-only payload restrictions, rate limits, retained
receipts and offline replay behavior as the original SCHF pilot. All captures
and actual-security decisions remain outside Git.

The current importer exposes a CLI with `--subset`, `--candidates`, `--captures`,
`--evaluated-on`, optional `--master`, and an unused `--destination`. Its
`candidates()` helper uses exact historical CUSIP/SEDOL pairs to prepare candidate
ISINs; `query_plan()` includes only unambiguous mapped candidates and public
identifier fields. Verify retained reference receipts before planning. Planning
a query establishes no identity or issuer relationship.

## Conditional physical-stock analysis

The owner authorized approximate figures with explicit uncertainty disclosure on
October 29, 2026. This analysis path leaves the verified workflow unchanged.
`composition-scenario` (demo mode only) accepts reviewed stock rows in common
units within each fund and explicit assumptions. Rust normalizes **all** rows,
including separately labeled unmatched groups. It emits a conditional model for
the existing optimizer; the result is not issuer evidence or full fund economics.

The offline broker module `src.planner.composition_approximation` consumes that
scenario and an independently invented marked portfolio. It preserves the marked
balances and sleeve dollar anchors, uses explicitly invented $1 share units,
cost basis equal to value and zero costs, then calls the economic
optimizer and buy share fitter. It retains native emitted-trade review, a separate
unmatched-stock reassignment review, and native drift-error stress cases. The
scenario is bound into the policy hash. Application policy configuration cannot
install it, verified workflow readiness rejects it, and retained analysis reviews
cannot validate outside demo mode. Order review always blocks export of these
conditional plans, including in demo mode and independently of other blockers.

The associated `src.planner.composition_approximation_report` renderer provides
scenario selection, proposed dollar trades, before/after group drift, unmatched
bounds, stress assumptions, original balances and source limitations. It performs
no exposure accounting. The native `composition-sensitivity` command treats its
error budgets as assumptions about maximum per-group drift error, **not** measured
errors or confidence intervals. Its interval comparison checks whether the
worst-case after drift is smaller than the best-case before drift under that
assumption. Unmatched-only intervals do not cover misidentified groups, date
changes, omitted fund cash/derivatives or valuation differences.

Example invocation (paths refer to caller-retained invented inputs):

```sh
MERRILLFRONT_MODE=demo python -m src.planner.composition_approximation \
  --scenario /reviewed/scenario.json --portfolio /invented/portfolio.json \
  --binary /installation/finplan --destination /new/report-case \
  --today 2026-10-30 --band .005
```

The normal installation environment variables are still required. The example
band is 0.50 percentage point of original portfolio value, not a real-account
policy. Minimizing traded dollars does not minimize sale-ticket count; zero costs
can produce many small sales. Solver disagreements remain in retained results
and the report. Buy units are whole shares; the general sell path may emit
fractional quantities. Real tax lots, prices and costs would change the proposal.

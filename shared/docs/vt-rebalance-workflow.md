# VT company-weight rebalancing workflow

VT is the worked example for this workflow. The benchmark is a configurable
input (`target_fund`, default `VT`), independent of current holdings and eligible
purchases. Supply its dated composition in the pinned bundle even if you do not
own it. Other target funds must satisfy the same composition and identity checks.

The working mandate compares company exposure within the explicitly allocated
equity sleeve with VT's published physical-stock weights. It is not exact
share-class replication or a claim that a physical-stock target includes every
VT derivative. Company exposure adds direct positions and the corresponding
constituents of all held funds. Actual fund weights are never normalized to hide
gaps; stock-only target normalization includes identified and unidentified rows.

## Five steps and their acceptance conditions

| Step | Development acceptance | What remains external |
| --- | --- | --- |
| Dated exposure map | Frozen source receipts; an explicit dated issuer registry; direct, fund, target and buy-candidate resolution | Source evidence covering the dates and instruments of the intended portfolio |
| Residual accounting | Native dollar reconciliation; missing sources, missing weights, cash categories and derivatives remain visible; only quantified unknown stocks may use an explicit budget | Classified reserves, derivative contract/notional/delta and underlying evidence; missing stock weights |
| Matching mandate | Explicit allocation, company band and optional unidentified-stock budget; no implicit default real-account policy | Owner-selected real-account tolerances and scope |
| Rebalancing rule | Rule-decided basket (stock band, company limit, excess), explicit frozen quotes, whole-share orders, native emitted-trade review of cash, fees, wash screens and tax | Actual reconciled lots, tax facts and eligible account universe |
| Repeatability and private validation | Exact frozen replay; weight changes recalculate using valid issuer facts; changed identifiers and expired evidence block; versioned output | Actual-account validation in the separately authorized private environment |

A passing input check is not a feasible solve. A feasible solve is not a validated
recommendation or execution permission. No private release selection changes.

## Portfolio-wide readiness

From `shared/`, run the following with an explicitly selected development binary:

```sh
MERRILLFRONT_MODE=demo PYTHONPATH=. .venv/bin/python -m tools.trades.composition_readiness \
  --bundle /path/frozen-bundle.json --portfolio /path/invented-portfolio.json \
  --master /path/dated-registry.json --binary /path/finplan \
  --identity-basis security_master_v1 \
  --today 2026-10-28 --destination /path/new-readiness-report
```

The portfolio contains `holdings`, `direct_rows`, `allocation`, `target_basis`,
optional `target_fund`, and optional `candidates` with `symbol` and
`asset_class`. The report values actual instruments and all coverage buckets
using shared Rust. It includes target diagnostics and full identity resolution.
Add `--max-company-drift-weight` and, only for an explicitly authored policy,
`--max-unidentified-weight` to attempt native optimizer input compilation. With
no company band selected, input readiness remains false. Native compilation also
checks unheld buy candidates. The HTML and JSON retain the full list of observed
blockers, the native projection, evidence identity and source dates.

The report does not refresh source dates. After parser changes, old bundles are
rejected by their implementation fingerprint. Reimport the original retained raw
bytes into a new store using their original checked dates, with new receipts;
never edit the old bundle's fingerprint or overwrite its receipts. The reusable
`python -m tools.facts.composition_reimport --bundle /path/old-bundle.json
--raw-root /path/original-store/raw --destination /path/new-reimport --today
2026-10-28` command performs that replay, verifies hashes, preserves provider
check dates and retains normal source acceptance/freshness gates. Schwab's
`BBG FIGI` and `FIGI` columns are supported; conflicting populated values fail.

## Offline proposal through the existing engine

`broker/src/planner/composition_workflow.py` accepts existing `OptimizerInputs`
with an explicit `security_master_v1` composition policy. `readiness(inputs)`
returns the shared report. `propose(inputs, prices=..., quote_dates=...)` checks
readiness, takes the rule's basket, prices its whole-share orders at explicit dated
Decimal quotes, finalizes through `finalize_buy_orders`,
and validates the final evidence against the policy and source portfolio.

No quote fetching, source refresh, account connection or second optimizer exists
in this wrapper. Missing, stale, future-dated or nonfinite buy quotes fail.
Classification, stale valuations and other existing gates still apply.
The returned `CompositionProposal` holds readiness, plan and fitted orders for
review. It does not grant recommendation or execution authority.

The normal broker planner retains its existing composition-policy integration;
this offline API adds a repeatable review path without replacing that pipeline.

## Invented lifecycle exercise

Under the installed isolated demo runtime, from `broker/`:

```sh
.venv/bin/python -m src.planner.composition_demo \
  --binary /path/synthetic/finplan --destination /path/new-invented-workflow
```

The exercise combines two invented companies, three invented fund compositions
(including an invented VT-shaped target), direct Cedar stock, cash, invented lots
and explicit $10 quotes. The $1,210 portfolio starts with $905 Cedar and $205 Elm;
a 90% equity allocation implies $544.50 per company. The 5% company band is an
invented test mandate. It exercises direct/fund aggregation, the rule's basket,
whole-share orders, fees and final native review. It reruns identical
inputs, changes fund weights while retaining valid issuer evidence, introduces a
changed CUSIP and expires sources. All successful/blocked outputs are retained.
It is distinct from the original 267-position fictional portfolio and from real
VT compositions; it cannot certify their readiness.

## Private validation handoff

Only in the separately authorized private environment, the operator must:

1. Select the account scope, equity allocation, company tolerance and any allowed
   unidentified-stock budget. Include frozen other-account holdings explicitly;
   they cannot supply tradable lots or cash to another account.
2. Reconcile actual quantities, tax lots, basis, prices, cash, realized activity,
   restrictions and valuations through the existing account adapters. Bind dated
   composition/issuer facts to all holdings, the target and buy candidates.
3. Require a ready exposure report and an optimal feasible existing-engine plan;
   fit and review the final quantities with the intended dated quotes. Verify
   taxes, fees, cash, wash rules, restrictions and the reported drift intervals.
4. Re-run the broker execution checks. Changes
   to sources, policy, date, quotes, executable or trades require regeneration as
   specified by those gates. Passing this development exercise supplies no
   household recommendation ID, release selection or authority to trade.

No household files, credentials, private task history or study outputs should be
brought into this development VM. Passing invented tests is not model validation.

## Current public-reference constraints

The retained original portfolio requires more than resolving SCHF's remaining
security names: VT and several other funds contain missing stock weights and
reported derivatives. The current 80-record issuer registry does not cover the
older source dates across this full universe. The readiness report exposes that
limitation instead of promoting prior CUSIP/SEDOL comparison groups into issuers.

Official SEC submission metadata is accessible and identifies N-PORT filings
for Vanguard International Equity Index Funds, Schwab Strategic Trust and
iShares Trust. Tested SEC bulk-data and filing-document endpoints return HTTP
403 here. Metadata alone does not contain the holdings/issuer relationships;
no positive identity claim is derived from it. A broader reviewed dated issuer
source, corrected provider identifiers and complete economic exposure facts
remain needed. Paid providers, credentials and private access are not enabled.


## Development verification, 2026-10-28

The full broker gate passes: 893 passed, 15 skipped and 12 deselected. The previous
date-sensitive future-gains test now freezes its scenario clock; no production
tax behavior was changed. Five workflow integration tests exercise native direct
and fund aggregation, final quantities, missing/stale quotes with network blocked,
unheld candidates, changed identities, expiry and unselected policy.

Shared facts/trades passed 678 tests and 24 subtests, followed by two passing
reimport tests. Frontend: 59 tests, TypeScript and production build pass. Root
`python3 tools/check.py` still stops on existing unrelated Rust formatting
changes; the broker and shared Python gates were run independently. No native
accounting/scoring implementation changed in this milestone.

The retained 267-position public-reference report remains blocked. The invented
four-instrument workflow passed replay, weight refresh, identity mutation,
expiry and whole-share checks. Neither result is private model validation.

The additional [reported stock-value target](vt-stock-value-target.md) can use a
complete market-value table when target percentages are missing. It is opt-in;
the original retained VT table still lacks two valuations, so the full original
portfolio remains blocked. This is independent of its unresolved issuer evidence.

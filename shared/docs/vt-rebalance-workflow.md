# Company-weight rebalancing workflow

The benchmark is a fund chosen by the mandate (`target_fund`, for example VT).
It does not have to be held or bought. Its dated composition must be in the
pinned bundle, and it must pass the same composition and identity checks as
every held fund.

The mandate compares company exposure within the explicitly allocated equity
sleeve with the target fund's published stock weights. Company exposure adds
direct positions and the corresponding constituents of every held fund. The
target basis is `published_stock_only_v1`: published stock weights, including
unidentified rows, are normalized to 100%. Actual fund weights are never
normalized to hide gaps unless the mandate sets `max_ignored_fund_weight`.
The comparison is not share-class replication and does not include derivatives.

## Identity

Securities are matched to companies by reported identifiers only
(`identifiers_only_v1`): a CUSIP issuer prefix or a SEDOL. Ticker and country
are never used to match. A match by identifier is a statement about the
identifier, not a check of the issuer. Rows that do not match stay in the
denominator as unidentified stock, and the mandate's `max_unidentified_weight`
bounds how much of that the rule may tolerate.

## Readiness

From `shared/`, with a development binary:

```sh
MERRILLFRONT_MODE=demo PYTHONPATH=. .venv/bin/python -m tools.trades.composition_readiness \
  --bundle /path/frozen-bundle.json --portfolio /path/invented-portfolio.json \
  --binary /path/finplan --identity-basis identifiers_only_v1 \
  --today 2026-10-28 --destination /path/new-readiness-report
```

The portfolio file contains `holdings`, `direct_rows`, `allocation`,
`target_basis`, optional `target_fund`, and optional `candidates` with `symbol`
and `asset_class`. The report values actual instruments and every coverage
bucket with the shared Rust code, and keeps all blockers, the native
projection, the evidence identity and the source dates. Add
`--max-company-drift-weight` and, only for an explicitly authored policy,
`--max-unidentified-weight` to compile the native optimizer input. Without a
company band, input readiness stays false. `--require-ready` exits with status 3
when native inputs are blocked.

The report does not refresh source dates. The composition store keeps every
download it imported. A stored fund file is usable while the current reader
turns that download into exactly the stored holdings; otherwise the store asks
for a new import, which gets a new receipt.

## Proposal

`broker/src/planner/composition_workflow.py` takes `OptimizerInputs` with a
composition policy. `readiness(inputs)` returns the shared report.
`propose(inputs, prices=..., quote_dates=...)` checks readiness, takes the
rule's basket, books its whole-share orders at the explicit dated quotes in one
native call, and validates the evidence against the policy and source portfolio.
Missing, stale, future-dated or nonfinite buy quotes fail. The result is for
review. It grants no recommendation or execution authority.

## What stays outside this repository

Real holdings, tax lots, quotes, tolerances, source captures and any
actual-account validation belong in the separately authorized private
environment. Tests here use invented inputs, and a passing test is not model
validation.

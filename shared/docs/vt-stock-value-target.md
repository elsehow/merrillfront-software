# A stock-only target from reported market values

`reported_stock_market_values_v1` is an explicit alternative target basis. It
uses every row in the provider's equity market-value table, including rows with
blank or zero percentage weights. It requires dated `security_master_v1` issuer
resolution. The existing `published_stock_only_v1` default remains unchanged.

For the declared equity budget, shared Rust calculates each company's target
from its reported equity market values divided by the total of **all** reported
equity market values. Unknown identities remain in the denominator and in the
native unidentified-target budget. It never normalizes only the matched rows.
The values must share the provider's common fund-value units; the ratio is
unitless. The parser currently retains this table for the supported Vanguard
schemas. Other providers do not acquire inferred value tables.

Every source row must have a finite, nonnegative reported market value. Missing
values, duplicate row IDs, incomplete tables, a zero denominator and out-of-range
values fail. Positive unidentified exposure that underflows native precision
also fails. Native arithmetic assigns finite-decimal allocation residue to the
largest mapped company, consistently with the existing projection convention.

This is a different explicit target contract, not a repair to published fund
percentages. Actual fund exposures continue to use their original reported
weights and coverage flags. A target with complete values can be usable while
the same fund remains an ineligible holding/buy candidate because its actual
weights, reserves or derivatives are incomplete. Cash, derivatives, financing
and duplicated fund-of-fund views are excluded from this stock-only target.
Source equity classification alone is not a verified legal issuer relationship.

## Integration and evidence

Set `CompositionPolicy.target_basis` to `reported_stock_market_values_v1` to
select this basis. The shared transport binds every source value row to the
frozen bundle, original source date and dated issuer resolver. Native projection,
optimizer coefficients, existing whole-share constraints and final emitted-trade
review consume the same target. UI plan details disclose the chosen value basis.

The offline readiness report lists exact observations with missing market values
before reporting the native rejection. It never treats a blank as zero. After
this parser change, use `tools.facts.composition_reimport` to create a new bundle
from retained bytes without changing their provider check dates or old receipts.

Under the isolated demo runtime, the existing lifecycle exercise supports:

```sh
.venv/bin/python -m src.planner.composition_demo \
  --binary /path/finplan --destination /path/new-example --stock-value-target
```

This invented variant omits one target percentage but supplies both market
values. It deliberately does not hold or buy that incomplete target fund. It
runs the existing lot optimizer, whole-share fitter, native review, exact replay,
weight refresh, changed-identifier and expiry checks. It selects no real-account
policy and supplies no trading authority.

## What the retained public sources establish

The retained September 30, 2026 VT source has 10,187 equity rows. The existing
percentage-based table has 38 blank weights. Thirty-six of those rows have
reported market values; two have neither a percentage nor a market value:

- PHOSAGRO PJSC-BLOCKED GDRS, SEDOL BLNM4K7, reported quantity 214.
- MMC NORILSK NICKEL PJSC-ADR, SEDOL BYSW6D0, reported quantity 11.

Their blank valuations cannot be assumed zero from their names, quantities,
trading restrictions or a different share class. The new target basis therefore
still rejects this snapshot. Obtaining dated valuations for these two rows would
close this particular target-value gap; issuer mapping, actual-fund coverage and
other portfolio gates would still need to pass.

The retained iShares exports supply futures notionals even where market value
and reported percentage are zero. Their headers supply shares outstanding, not
an authoritative common-date net-asset denominator. Vanguard derivative rows
use populated `marketValue` fields with blank `notionalValue` in observed cases.
These fields must not be silently treated as interchangeable. Dated fund-value,
contract/delta and underlying-index evidence remains necessary for economic
exposure accounting. No derivative was admitted by this change.

## Bounded verification, 2026-10-28

- Native composition, stock-basis and optimizer tests: 26 passed. These cover
  unknown value retention, missing/negative/oversized values, incomplete tables,
  duplicate IDs, zero totals, numeric underflow and unchanged actual-fund gates.
- Shared facts/trades: 687 passed and 24 subtests passed.
- Full broker development gate: 894 passed, 15 skipped, 12 deselected. After the
  native precision guard and final demo update, all six offline workflow tests
  and the full invented value-target lifecycle passed with the retained final
  executable, including the actionable missing-value diagnostic.
- Frontend: 59 tests, TypeScript and production build passed.
- `tax-optimize` library Clippy with `--no-deps -D warnings` passed. The initial
  dependency-inclusive invocation stopped on two existing preference/housing
  lints. Root `python3 tools/check.py` stopped on existing unrelated Rust
  formatting differences. Edited native files pass `rustfmt --check`.

The two original-source valuation gaps were reproduced with the final executable.
No price refresh, private validation, real-account policy selection or trade
execution was performed. Invented checks are not financial model validation.

# Composition and tax integration validation

The conditional VT demonstration is an economic search with invented
basis equal to value and zero costs. It does not establish tax-aware selection.
The regression cases in `broker/tests/planner/test_composition_optimizer.py`
exercise the existing tax-aware optimizer with native company constraints:

- Equal exposure lots with different bases select the higher-basis lot.
- Equal gains with different holding periods select the long-term lot.
- A loss lot is preferred over a gain lot when its modeled harvest is valuable.
- A recent realized loss blocks buying its symbol; an incompatible company
  mandate returns infeasible instead of overriding that restriction.
- Material commissions and spreads preserve cash and company bounds through
  the existing whole-share buy fitter and native emitted-trade review.
- The joint US/Canadian tax model solves with company constraints; emitted
  quantities are reassessed against the shared statutory tax implementation.
  This model reports before-credit country tax effects, not a complete combined
  household tax result.

These are bounded invented integration cases, not financial model validation.
They do not certify cross-account wash/superficial-loss detection, complete
foreign tax credits, future tax assumptions, or any real account's facts.
A hard company bound can force taxable sales even when they are expensive.
Minimum turnover minimizes dollar turnover rather than the number of tickets.

## Exposure validation protocol

Retain public-reference validation outside Git, with hashes of source artifacts
and native binary. Compare official presentations on exact security identifiers,
quantities, and declared rounding precision. Two presentations from the same
provider corroborate parsing and consistency; they are not independent custody
records. Repeated publication of an unchanged dated basket does not establish
that its weights still match the current portfolio.

Reassess the same emitted trades with the native composition scenario/review
commands after converting uncertain links to unidentified mass. Preserve every
row in the denominator. Test existing unmatched rows, ticker/country estimates,
date-sensitive crosswalks, and their combination separately. A diagnostic budget
of 100% permits computing bounds; it does not select an acceptable trading
policy. Report the before/after worst-case drift intervals and whether strict
improvement is certified under each scenario.

These bounds remain conditional on retained comparison groups, source dates,
and normalization of physical stocks. Unmeasured cash, derivative/notional,
corporate-action, and market-movement effects must not be represented as zero
error. Generic assumed error stresses are not empirical confidence intervals.

Before an actual order workflow, separately validate the account's lot/basis and
tax facts, selected policy, and emitted orders in its private environment. No
private validation or release selection is authorized by these development tests.

## Repeatable iShares evidence review

`tools.facts.ishares_evidence` retains all provider categories, source dates,
market values and notionals from a CSV or the named SpreadsheetML Holdings sheet.
It performs no portfolio arithmetic. An identifier-enriched export can corroborate
only a unique full observation from the same fund and date: ticker, name, class,
location, exchange, currency, market value, notional, quantity, price and FX rate
must match. Explicit regional column aliases are supported. Dates, ambiguous rows
and conflicting identifiers fail closed; reported identifiers are still provider
claims, not verified issuer relationships. Raw hashes bind both sides. Reports
are separate files and cannot overwrite existing receipts.

Run from `shared` with reviewed public files outside Git. Set `MERRILLFRONT_BIN_DIR`
to the directory containing the current `mf-broker-import`. The example uses a
default development build. Packaged installs can find their adjacent `bin`.

```sh
export MERRILLFRONT_BIN_DIR="$PWD/target/debug"
PYTHONPATH=. .venv/bin/python -m tools.facts.ishares_evidence inventory \
  --source /path/to/public-holdings.xls --evaluated-on YYYY-MM-DD \
  --destination /path/to/new-inventory.json
PYTHONPATH=. .venv/bin/python -m tools.facts.ishares_evidence bridge \
  --original /path/to/public-holdings.xls --enriched /path/to/identifier-export.csv \
  --destination /path/to/new-bridge.json
```

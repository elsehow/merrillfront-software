# Fund composition maintenance and native drift projection

`tools.facts.compositions` maintains provider fund data. The broker's
rebalancing rule consumes a frozen bundle of it; see
[composition-optimizer.md](composition-optimizer.md) for policy and coverage and
[vt-rebalance-workflow.md](vt-rebalance-workflow.md) for readiness and proposals.

The fund catalog treats the target fund like every other fund. The policy selects
it as the equity target; equity, bond and cash weights are explicit allocation
choices. Geographic targets are not maintained here.

## Implemented boundary

`tools.facts.compositions` reuses `exposures.parse`, `Identities`, the freshness
checks and atomic writes, and the sealed-artifact hash convention. No household
file is needed to import or maintain a catalog. The store is separate from the
other caches and from import and export receipts.

The native `tax_optimize::composition` module does the actual, target and delta
arithmetic with the shared `Symbol`, `AssetClass`, `Currency<USD>`,
`AllocationWeight` and `TargetAllocation` types. The Python broker adapter uses
`Portfolio`, `TaxLot.market_value` and `Cash` values and delegates the projection
to the shared engine. It does not fetch quotes or calculate risk.

Company drift is reported in dollars and as fractions of total portfolio value.
This is deterministic exposure accounting, not a calibrated risk model, and it
implies no tracking-error estimate or order execution.

## Lifecycle

1. Register each fund's provider, official page and exact HTTPS download URL,
   minimum published coverage and maximum accepted composition turnover.
   Declare provider-specific holdings-age limits, check frequency and retry delay.
2. Import downloaded bytes or explicitly refresh due sources. Each attempt gets
   an immutable check receipt. Raw data and normalized snapshots are addressed
   by content hash. Same-data checks do not change the composition identity.
3. Reject invalid weights, duplicate securities, future dates and insufficient
   coverage. Quarantine unexpectedly large composition changes or backward
   effective dates. Keep accepted data on failure. A pending snapshot can be
   accepted only by its exact identity with a recorded reason; acceptance does
   not pretend to be a new provider check.
4. Inspect `status`: effective date, successful check date, latest attempt,
   refresh due, pending change and readiness. A failed latest check or pending
   change blocks a new bundle, while retained data stays available for diagnosis.
5. Freeze the exact required funds. All must satisfy freshness/coverage policies.
   The bundle embeds normalized data, sources and checks.
   Consumers can replay it without the mutable cache. For new calculations,
   validate freshness against the calculation date, not just the freeze date.
6. Bind holdings, direct-company identities, allocation, target-fund policy and
   native executable to each projection. Separate dependency keys can also bind
   a risk model. A changed fund, identity resolver, allocation, holdings or model
   requires recomputing affected outputs. This is content invalidation, not an
   automatic job queue; maintenance does not start simulations or trades.

One store-wide file lock coalesces concurrent maintainers. Refresh performs one
bounded attempt per due source with the existing download timeout. A scheduler
may invoke `refresh`; this change installs no schedule. Network refresh requires
private mode, so development tests inject invented bytes.

## Commands

Maintenance commands take a catalog file and a store directory:

```sh
.venv/bin/python -m tools.facts.compositions status \
  --catalog CATALOG.json --store STORE --today 2026-10-05
.venv/bin/python -m tools.facts.compositions import --symbols VT \
  --file VT.json --catalog CATALOG.json --store STORE --today 2026-10-05
.venv/bin/python -m tools.facts.compositions freeze --symbols VT OTHER \
  --catalog CATALOG.json --store STORE --today 2026-10-05
```

`freeze` prints and retains an immutable bundle. `accept --symbols FUND
--snapshot HASH --reason TEXT` records an explicit disposition of the current
quarantined snapshot. Register direct file URLs rather than guessing provider
download pages; a provider URL change needs a catalog update and a new import.

`tools.trades.composition.prepare` builds the sealed inputs of a native company
projection from a frozen bundle. It has no command line.

## Coverage and unsupported assumptions

- Companies are identified by reported identifiers only (CUSIP issuer prefix or
  SEDOL). Ultimate-parent and ADR mapping is incomplete. Raw security rows are
  preserved; perfect entity resolution is not claimed.
- Actual company exposures use published positive stock weights unchanged.
  Provider non-stock categories, missing stock weights, missing identities and
  unavailable sources stay separately visible. The target basis is
  `published_stock_only_v1`, which normalizes all published stock weights
  including unidentified ones. Neither side normalizes over only the identified
  companies.
- Fund-of-funds recursion, short positions and leveraged exposures are
  unsupported. All marked holdings must share a USD valuation basis. Unknown
  holdings remain unresolved and are never silently treated as the target fund.
- REIT holdings are in the equity sleeve, as in the native convention. An
  independent REIT target is rejected. Bonds and cash keep their coarse native
  categories; there is no bond-duration model.
- A zero company drift is meaningful only with complete coverage. It does not
  show validity, diversification or suitability.

Tests cover failed refresh retention, freshness versus check date, review of
large changes, frozen replay, source and identity invalidation, overlapping
holdings, equity-target scaling, explicit gaps and a Python-to-Rust fixture.
Run `python3 tools/check.py` at the repository root for both component gates.

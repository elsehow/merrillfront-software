# Fund composition maintenance and native drift projection

The existing broker lot optimizer now consumes frozen company identities and
compositions through an opt-in constraint and emitted-trade review path. See
[VT composition optimizer integration](composition-optimizer.md) for policy,
coverage requirements, configuration and bounded verification.

An opt-in [persistent security master](security-master.md) now supports reusable
identifier evidence, dated issuer relationships, exception review and bounded
public-reference maintenance. It does not promote existing estimates or change
the selected preview or native completeness gate.

The fund catalog treats VT like every other fund. The projection policy selects
VT as its equity target; equity, bond and cash weights remain explicit allocation
choices. Geographic targets are not maintained by this new projection. Existing
optimizer behavior is unchanged until a caller explicitly adopts these inputs.

## Implemented boundary

`tools.facts.compositions` maintains provider data. It reuses `exposures.parse`,
`Identities`, freshness checks and atomic writes, and the existing sealed-artifact
hash convention. No household file is needed to import or maintain a catalog.
The new store is separate from legacy caches and import/export receipts.

The native `tax_optimize::composition` module performs the actual/target/delta
arithmetic, using existing `Symbol`, `AssetClass`, `Currency<USD>`,
`AllocationWeight` and `TargetAllocation` types. Allocation deserialization now
uses the existing weight/normalization validators. The Python broker adapter
uses existing `Portfolio`, `TaxLot.market_value` and `Cash` values, and delegates
projection to the shared engine. It does not fetch quotes or calculate risk.

This is maintenance and deterministic exposure infrastructure, not a calibrated
portfolio-wide risk model or a replacement optimizer. Company drift is reported
in dollars and fractions of total portfolio value. No tracking-error estimate,
new risk penalty, ranking or order execution is implied. Native simulation and
scoring remain the only outcome authority. The existing exploratory residual
calibration can consume the same pinned bundle and records its identity.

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
may invoke `refresh`; this change installs no schedule. Network refresh retains
an explicit private-mode gate, so development tests inject invented bytes.

## Invented walkthrough

After installing the pinned environments and building the synthetic binaries,
run from `shared/` with a new destination outside the checkout:

```sh
MERRILLFRONT_MODE=demo .venv/bin/python -m tools.demo.composition \
  --destination /tmp/invented-composition-demo \
  --binary "$PWD/target/debug/finplan"
```

This writes a catalog, two invented provider files, a store, bundle, marked
portfolio and native projection. The `VT` label has wholly invented 60/40
company weights. The $1,000 portfolio has a 70/20/10 equity/bond/cash target.
Its $300 direct Company A position plus $400 of a 20/80 fund produce actual
company exposures of $380/$320 versus targets $420/$280. Equity, bond and cash
totals are on target despite company drift of -$40/+$40.

The equity drift row is a summary of the company rows and unresolved equity,
not another independent risk exposure to add to them.

Maintenance commands, using those invented files and the fixture date:

```sh
.venv/bin/python -m tools.facts.compositions status \
  --catalog /tmp/invented-composition-demo/catalog.json \
  --store /tmp/invented-composition-demo/store --today 2026-10-05

.venv/bin/python -m tools.facts.compositions import --symbols VT \
  --file /tmp/invented-composition-demo/VT.json \
  --catalog /tmp/invented-composition-demo/catalog.json \
  --store /tmp/invented-composition-demo/store --today 2026-10-05

.venv/bin/python -m tools.facts.compositions freeze --symbols VT INVENTED_FUND \
  --catalog /tmp/invented-composition-demo/catalog.json \
  --store /tmp/invented-composition-demo/store --today 2026-10-05
```

`freeze` prints and retains an immutable bundle. `accept --symbols FUND
--snapshot HASH --reason TEXT` records an explicit disposition of the current
quarantined snapshot. Register direct file URLs rather than guessing provider
download pages; provider URL changes require a catalog update and new import.

`tools.trades.composition` provides `prepare`, which builds the sealed inputs of
a native company projection from a frozen bundle, and `project` and `paper`,
which run the native executable on them. It has no command line. A frozen bundle
is an explicit opt-in input and does not select a private software release or
alter an existing recommendation.

## Coverage and unsupported assumptions

- Company identity retains the existing CUSIP-issuer/SEDOL resolver and explicitly
  labeled ticker-country estimates. Ultimate-parent and ADR mapping is incomplete.
  Raw security rows are preserved; no new assertion of perfect entity resolution.
- Actual company exposures use published positive stock weights unchanged.
  Provider non-stock categories, missing stock weights, missing identities and
  unavailable sources are separately visible. The default target remains the
  published-fund basis; schema 2 also supports explicit `published_stock_only_v1`.
  Neither convention normalizes over just identified companies. Separate actual
  and target gaps and unquantified flags prevent false completeness claims.
- Fund-of-funds recursion, short positions and leveraged exposures are unsupported.
  All marked holdings must use a common USD valuation basis. Unknown holdings
  remain unresolved; missing accounts must not silently be represented as VT.
- REIT holdings are included in the equity sleeve, matching the existing native
  convention. An additional independent REIT target is rejected. Bonds and cash
  retain their coarse native categories here; this is not bond-duration modeling.
- A zero-company-drift result is meaningful only with complete coverage. It is
  not proof of model validity, diversification, or suitability. No calibrated
  company covariance model, sector beta model or private validation is added.

Meaningful tests cover failed refresh retention, freshness versus check date,
review of large changes, frozen replay, source/identity invalidation, overlapping
holdings, equity-target scaling, explicit gaps and a Python-to-Rust fixture.
Run `python3 tools/check.py` at the repository root for both component gates.

## Boundary beyond the invented-only exercise

The bounded zero-friction exercise described below is implemented. A general
lot/tax/cost-aware correction workflow remains follow-up work, not enabled by it:

1. **Reconciled inputs and drift report.** Wire the opt-in projection into an
   application entry point using explicitly selected accounts, a common USD
   valuation date, reviewed direct-company identities and fresh frozen funds.
   Display unresolved actual/target dollars and estimated identities prominently;
   incomplete coverage must not be presented as zero drift. Record account scope,
   holdings, valuation and composition identities so stale reports are detectable.
2. **Proposed trades, not orders.** Feed the same frozen facts into the shared
   native optimizer. First specify the company-drift objective and its interaction
   with existing tax, turnover, cash and asset-allocation constraints. Dollar drift
   alone is not a calibrated risk penalty. Do not implement competing selection
   arithmetic in Python or substitute an unvalidated covariance model.
3. **Post-trade verification.** Use shared native accounting to apply candidate
   trades to an invented portfolio, then project the resulting holdings with the
   same composition and policy. Report before/after drift, unresolved coverage,
   estimated taxes, costs, cash and constraint violations. Bind the proposal to
   its exact inputs and executable; changed inputs require recomputation.
4. **Review-only vertical slice.** Exercise the complete path with invented
   overlapping stocks/funds, incomplete identities, stale sources, failed refresh,
   infeasible constraints and tax-sensitive trades. Include a no-trade outcome
   when no acceptable improvement exists. Expose a human-review proposal only;
   execution is deliberately outside this project's goal. No broker integration
   or private release selection is part of this workflow.

The first useful milestone is a reproducible before/after proposal on invented
inputs, with explicit reasons for every blocked proposal. It does not require
live quotes or a broker connection, and synthetic success is not model validation.

## Failure-handling follow-up verification

Malformed provider shapes are normalized to validation errors at the parser
boundary. They retain raw bytes, create failed check receipts, block new freezes,
respect retry delays and do not interrupt independent funds. The focused
maintenance/transport selection passes 24 tests plus 3 subtests on Linux.
`python3 tools/check.py` still stops at the pre-existing workspace formatting
failures; later stages, including the broker gate, were not reached in that run.

## Public-data practical probe (2026-10-27)

An offline probe used a user-confirmed independently invented 267-position CSV,
normalized to exactly 1.0, and public Vanguard compositions dated 2026-09-30.
No provider holdings, input allocations or generated reports are committed here.
Retained inputs, retrieval receipts, scripts and output packets live outside the
checkout under `/home/agent/merrillfront-demo/synthetic-composition/`.

The investor site's public `irr/funds/profile/{fundId}-AdditionalFundData`
response uses `holdingDetails.asOfDate` and `equityHoldings`, unlike the older
advisor format. The parser now supports both. Missing weights, rounded zeros and
non-equity components remain gaps; ISIN domicile is not inferred as issuer
country. Tests use invented provider responses, not copied public holdings.

Results and limitations:

- Eight imports passed an explicitly investigative 90% published-weight threshold:
  VT, VTI, VWO, VEA, VB, VIG, VXF and VV. This threshold is not recommendation
  eligibility. VOO's published rounded equity weights sum to 100.13%, so it was
  rejected, not silently normalized. Specific public iShares downloads and the
  SCHF page returned HTTP 403, leaving those funds unresolved.
- VT lists 10,187 equity rows, but only 1,994 have positive published weights;
  those weights total 91.71%. A $1 million VT-only control has zero known-company
  drift but $82,900 unresolved on each side and `complete_coverage=false`.
  Zero drift therefore does not establish complete measurement.
- The larger fixture was scaled to an invented $1 million valuation, with explicit
  synthetic bond/cash classification and sleeve-preserving targets. $445,568.42
  of actual equity and $76,100.04 of target equity remain unresolved. The CSV
  lacks verified identifiers for its 253 direct positions, which were deliberately
  not matched by ticker alone. This is a partial-coverage diagnostic, not a usable
  complete company-drift report.
- A separate hand-authored overlapping VT/VTI/NVIDIA fixture used NVIDIA's public
  constituent identifier. Replacing $100,000 of direct NVIDIA with $100,000 VT
  reduced its known exposure by $95,480, matching an independent calculation from
  the published 4.52% weight. Equity/bond/cash totals were unchanged. This is an
  arithmetic counterexample, not optimizer output; taxes/costs were not modeled
  and coverage remained incomplete. Conservation checks passed on all four runs.

The synthetic native executable SHA-256 was
`277ab0cd6f998768cd240702f4bab8c0682a56604bbb9fd9aa0a94ca402e0f48`.
Successful packets bind executable and input identities. The first probe attempt
was blocked by the executable's demo-mode guard; the second explicitly used
`MERRILLFRONT_MODE=demo`. Initial test invocations also exposed missing worktree
venv links and synthetic feature selection; corrected bounded runs passed all
7 projection tests, the Python/native integration test, and 153 facts/transport
Python tests plus 24 subtests. `python3 tools/check.py` still stops at existing
workspace formatting failures, before the broker gate.

The practical result is **partial success, not end-to-end readiness**. Next work
is (1) a documented source of sufficiently precise published fund weights, without
normalizing away missing components, (2) verified direct-security metadata with
explicit ambiguity handling, and (3) reliable public source acquisition for the
other providers. Until then, expose coverage blockers rather than claiming to
have measured or corrected the full portfolio. There is no live-trading goal.

## Higher-precision public holdings and stock-only target audit (2026-10-27)

The advisor product application's public JavaScript identifies the endpoint
`https://advisors.vanguard.com/investments/products/api/funds/{fundId}/holdings/latest`.
Its `latestEffectiveDate` format is already supported. This is a holdings source,
not an ETF creation basket. Raw responses, URL/time/hash receipts and both probe
attempts remain outside the checkout; earlier results are preserved.

For the same 2026-09-30 VT snapshot, published physical-stock weights total
**98.35044%**, versus 91.71% in the investor site's rounded response. The other
reported categories explain essentially the whole difference from 100%:

| Provider category | Sum of published percentages |
| --- | ---: |
| Physical stocks (`equity`) | 98.35044% |
| Fixed income | 0% |
| Short-term reserves (net, including negative currency balances) | 1.04495% |
| Derivatives (including equity index futures and currency forwards) | 0.60483% |
| **Sum** | **100.00022%** |

This is arithmetic reconciliation of provider categories, **not independently
audited NAV or economic-exposure accounting**. Derivatives are not simply cash;
index futures can add equity exposure without a company-level allocation here.
Do not also add the overlapping `allocationToUnderlyingFunds` or
`shortTermReservesMoneyMarket` views. There are 38 physical-stock rows without a
published percentage, with aggregate reported market value $21,062.14. Missing
weights are not all exactly zero. The tiny category excess is consistent with
published precision but does not prove source completeness.

An explicitly defined **published physical-stock-only VT benchmark** can use
`company's published percentage / 98.35044`, rather than treating all of the
remaining percentage as missing stocks. The retained audit exports exact rational
numerators/denominator, approximate weights, excluded categories, source/script
hashes, unidentified-company weight and unweighted-stock rows. It does not replace
raw compositions or change native projection semantics. NVIDIA, for example, is
4.51689% of the reported fund basis and about 4.59264849% of the published stock-only
basis. The latter is a conditional benchmark convention, not a claim to reproduce
VT's full economic exposures. Keep unidentified equity within the denominator;
never normalize only the companies successfully matched. Keep missing-source
flags even after conditioning. At this audit stage native conditioning had not
been implemented; the subsequent schema-2 implementation below adds the explicit
versioned policy without changing actual fund holdings.

The more precise response also explains why rejecting VOO as merely a rounding
error was an incomplete diagnosis: its stock total is 100.01615%, short-term
reserves -0.11872% and derivatives 0.10261%, summing to 100.00004%. This is outside
the current long-only company-weight model. It remains rejected; do not normalize
its actual holdings or pretend negative financing is missing coverage.

### Explicit direct-security metadata review

`tools.facts.security_identities.candidates(bundle, securities)` generates
content-addressed candidates from pinned, non-estimated public constituent
identities. Ticker equality retrieves candidates only; country/name collisions
are not ranked or auto-selected. `review(...)` requires an explicit candidate
content ID or `None` for **every** requested security, plus a rationale.
`reviewed_rows(...)` verifies candidate evidence, source snapshots, security
names, implementation identity and receipt contents before returning metadata for
`prepare`. Changed dependencies require re-review. This is reproducible input
provenance, not an authorization/signature mechanism or ultimate-parent validation.
Do not feed unreviewed candidate metadata directly into projection.

The independent fixture's descriptions were reviewed against all retrieved
candidate names, CUSIPs and provider countries, including cross-country ticker
collisions and distinct share classes. 252 direct securities received explicit
provider-linked selections; VYLR has no candidate and remains unresolved. There is
no reusable rule preferring US tickers, inferring country from ISIN or accepting
a unique ticker without description review. The review receipt and per-symbol
choices are retained outside the checkout.

The precise-source native rerun (still on the original total-fund target basis)
reduces unresolved actual equity from $445,568.42 to $194,832.77 and unresolved
target equity from $76,100.04 to $15,152.81 on the invented $1 million fixture.
Coverage remains incomplete: SCHF, DGRO, IEMG and IEFA still lack accepted public
sources, VOO is unsupported, and residual non-stock/identity gaps persist. Other
official provider URLs also returned HTTP 403; no access controls were bypassed.
The VT-only known-company control and hand-authored overlap reduction still pass;
this is measurement progress, not optimizer correction or model validation.

Verification: 161 facts/transport/identity-review tests and 24 subtests pass,
including invented ticker collisions, explicit unresolved choices, stale or altered
review dependencies, malformed review shapes and duplicate symbols. The existing
synthetic executable was reused for the four conservation-checked projections;
no Rust code changed. `python3 tools/check.py` was rerun and still stops at the
pre-existing `cargo fmt --all --check` failure, before reaching the broker gate.

## Schema-2 native stock target, coverage and paper exercise

`ProjectionRequest.schema_version=2` requires coverage facts for every fund.
`target_basis` is either `published_fund` or
`published_stock_only_v1`; the Python transport requires the caller to state it. The latter divides each target company's full published
stock fraction by `fund_coverage[VT].published_equity_weight`, **including
unidentified stocks in that denominator**. Neither actual fund weights nor the
explicit equity/bond/cash policy are rescaled. Request identities include the
policy, denominator and complete source book; frozen bundles bind the raw source
hashes and catalog, and the store checks that the reader in use still reads each
retained download into the stored holdings. Altered source/policy inputs
require recomputation. Legacy schema-1 requests replay only on their original
basis and cannot establish verified published-stock coverage.

Provider percentages are preserved as exact decimal strings and rejected if not
exactly representable by the native 96-bit decimal type (maximum scale 28).
Summation does not silently hide a tiny overfull source behind Python's default
28-digit precision. Finite native multiplication/division still rounds: each
fund's rounding residue is assigned to its largest mapped weight (lexicographically
last company on ties) and disclosed as `arithmetic_rounding_adjustment_usd`. That
is an arithmetic conservation adjustment, not reconstructed missing exposure.

Actual and target coverage independently distinguish:

- mapped company dollars;
- unidentified **published** stock dollars;
- the complement outside the published stock basis (not inferred cash);
- missing source/security-identity dollars;
- legacy unclassified/unverified data;
- symbols with unweighted stock rows or estimated identities;
- funds with reported non-stock rows on an unconditioned basis, even when their
  net percentage is zero. Offsetting reserves/derivatives cannot establish full
  company coverage.

`complete_published_stock_coverage` excludes the non-stock complement but requires
no unidentified stocks, missing sources, estimates or unweighted-stock flags.
`complete_coverage` additionally requires no noncompany dollars or reported
non-stock exposure flags. These are structural statements about supplied facts,
not independent verification of a provider or ultimate-parent mapping. The old
`unresolved_*_usd` fields remain aliases for all noncompany dollars; do not add
those aliases again to the coverage categories. Sleeve values still describe
marked **instruments**, not economic look-through. Provider category percentages
are diagnostics, not an audited NAV/cash/derivative ledger.

Conflicting source links that place the same SEDOL under distinct CUSIP issuers
are now unresolved rather than silently merging two issuers. Invented tests also
cover share classes, unlinked ADRs, listing country, ticker collisions/reuse and
row-order invariance. Corporate actions or changed metadata require new frozen
facts/review; no automatic historical-parent or ticker-reuse inference is added.

### Readable retained reports

```sh
.venv/bin/python -m tools.trades.composition_report /path/to/projection.json
```

Reports show separate coverage dollars and unquantified flags, known company
dollars/drift, instrument sleeves, provider category diagnostics and exact
request/bundle/executable identities. They validate retained content bindings;
they do **not** claim current freshness or authenticate source truth. Re-evaluate
through `prepare/project` against an explicit date for a fresh calculation.

### Bounded invented-only correction selection

`tax_optimize::composition_paper` and CLI `finplan composition-paper --request FILE`
implement **one equal-dollar marked equity reallocation** on a declared grid.
CLI access requires `MERRILLFRONT_MODE=demo`; Python transport exposes it as
`tools.trades.composition.paper`. This is deliberately not the existing
lot optimizer, a risk model or an account-aware tax/cost calculation. It has no
quotes, share quantities, account routes, order output or execution capability.

The versioned model `invented_marked_equity_grid_zero_friction_v1` requires
explicit `invented_zero_tax_zero_costs=true`, schema-2 stock-only inputs, and full
coverage for current equity and candidate symbols. Unsupported taxes/costs,
estimates, missing sources/weights and non-stock exposures block proposals.
Policy declares permitted buy symbols, dollar step, maximum transfer, sell-side
turnover fraction, minimum squared-drift improvement and evaluation limit. The
uncalibrated objective is the sum of squared company drift **weights** (fractions
of total portfolio value), not expected utility, risk or return. Sell balances are
aggregated by symbol; no lot/tax/account constraints are inferred. Cash and bond
instrument sleeves remain unchanged. Each candidate is reprojected through the
same shared implementation and conservation gates.

The exhaustive single-pair grid is limited to 128 buy symbols, 1000 transfer
steps, 10,000 candidate evaluations and two million projection work units. An
oversized search is **blocked**, not silently truncated. Ties are deterministic;
no acceptable improvement produces `no_change`. No-change and blocked results
contain no transfer. A proposed result includes hypothetical marked holdings and
the native after-projection; `recommendation_eligible` is always false. Proposals
are local to the declared grid, not a global optimum or financial recommendation.

The invented walkthrough now also writes `projection.md`, `paper.json` and
`paper.md`. Its known-answer zero-friction result reallocates $50 of
`INVENTED_FUND` into `INVENTED_A`, eliminating the $40 company imbalance while
preserving bond/cash sleeves. This proves software arithmetic only. More general
taxes, costs and account constraints remain unsupported rather than being treated
as zero on real inputs. There is no live-trading end goal.

### Preserved public-data probe under the new convention

`probe-results-stockbasis-v1-final/` outside the checkout retains five native
projections, readable reports, the blocked paper request, reviewed identity
receipt, frozen public bundle, and executable/software/input identities. Earlier
rounded, precise and first schema-2 results are preserved separately.

VT's published-stock denominator remains exactly **0.9835044**. A $1 million
VT-only control preserves actual mapped stocks $983,493.20, unidentified published
stocks $11.20 and outside-stock-basis amount $16,495.60. With a target stock budget
of $983,504.40 its known-company drift is zero; with a full $1 million stock budget
it is **not** zero. Neither control asserts full coverage (38 stock rows still
lack weights). The independently invented 267-position fixture likewise remains
incomplete; its paper search correctly returns `blocked` with zero evaluations.
Actual gaps split into $184,780 missing source/identity, $10,048.1130863 outside
published stock basis and $4.6599882 unidentified published stocks. Target
unidentified stocks are $10.4537496731, plus the independent missing-weight flags.
Independent raw-percentage/reviewed-CUSIP checks match selected NVIDIA, Apple,
Microsoft and Alphabet actual/target totals within $1e-18, as well as outside-basis
and missing-source dollar categories. These checks do not establish complete
identity mapping or economic-exposure accounting.
The hand-authored NVIDIA reduction still matches $95,483.11 of actual exposure;
new target-basis drift differs from the older total-fund-basis diagnostic.

Public acquisition limitations remain explicit: SCHF/DGRO/IEMG/IEFA downloads
were denied (HTTP 403), VOO's >100% stocks/negative financing remain unsupported,
and VYLR is unresolved. No access-control bypass, guessed weights, market-value
reconstruction or normalization of actual holdings is used.

Verification logs are retained outside the checkout. The facts/trades Python
selection passes **558 tests plus 24 subtests**; native selection passes the
existing 7 tests, 9 stock-basis tests, 8 paper tests and Python/native integration.
Library Clippy passes with `--no-deps -D warnings`. The full `tools/check.py`
continues to stop at existing workspace formatting failures before its broker
stage. The two focused broker adapter tests pass with explicit demo/native-bin
environment; no full broker or full-gate pass is claimed. Earlier standalone
broker collection without `MERRILLFRONT_BIN_DIR` failed and was corrected. See
retained logs for verification; no baseline gate failures were repaired here.

## Offline hardening follow-up (2026-10-27)

Malformed constituent metadata is rejected during provider parsing. Names,
tickers, CUSIPs, SEDOLs and countries must be text or null; null becomes explicitly
absent metadata. Numeric identifiers are not coerced into strings, since lost
leading zeros cannot be recovered that way. Previously, nested identifiers could
raise outside the parser's failure boundary, while other invalid metadata could
enter an accepted snapshot. Failed imports now retain their raw bytes and failure
receipts, preserve the previous accepted snapshot, block new freezes, and respect
retry delays without interrupting independent funds. Parser identity changes
require reimport and new bundles/reviews; existing retained receipts stay intact.

The paper search work estimate now includes every marked equity balance's fund
constituents, the target expansion and a conservative additional buy expansion.
Previously it counted each fund only once, underestimating repeated balances in
the same fund across accounts. An invented forty-account, hundred-company case
now blocks an oversized grid before evaluating candidates; an explicitly narrowed
grid still produces a valid no-change result. The work limit is a conservative
structural budget, not a wall-clock guarantee; the transport timeout still applies.

Invented identity regressions cover share-class grouping, a SEDOL-linked foreign
listing, a separately identified ADR, and a corporate action reusing a ticker.
The ADR is not merged based on its description, and the changed issuer requires a
new explicit review while the earlier bundle and review remain replayable.

Both the workload and metadata regressions failed before their fixes. The updated
facts/trades suite passes **582 tests plus 24 subtests**; **26 native/integration
tests** and library Clippy pass. The repository `python3 tools/check.py` was run
again and still stops at unchanged workspace formatting failures before reaching
its broker stage. A separate broker development gate using the synthetic binary
completed with **875 passed, 15 skipped, 12 deselected and one failure** in the
previously recorded `test_expected_future_gains_scales_with_gain_ratio`: its fixed
April expense date is now in the past. No public-source refresh or private study
was run.

## Browser composition downloads (2026-10-28)

The importer supports the iShares SpreadsheetML `.xls` download as well as CSV.
It selects exactly one named `Holdings` worksheet, validates that worksheet as
XML, and reads the explicit source date and column names. It does not substitute
the `Historical` worksheet. Invalid links in an unrelated disclaimer worksheet
are not repaired or incorporated into holdings. Original workbook bytes and
notices remain in the retained raw source. Formulas, entity declarations,
ambiguous sheets, malformed rows and unsupported cell types fail ingestion.
Sparse cell indices and optional columns do not shift the published weights.

Schwab single-cell disclaimer paragraphs after a blank CSV separator are handled
as footer text. Invalid or inconsistent dates, truncated rows, and holdings after
a footer are still rejected. Published stock weights stay unchanged; excluded
cash, collateral and derivative rows remain diagnostics. iShares missing-ticker
markers become absent tickers. Distinct unidentified rows can be distinguished by
their descriptions for duplicate detection only; those descriptions never create
company identities.

A catalog source can declare `acquisition: "manual_file"`, retain its official
HTTPS `page`, and omit `url` when a downloaded file arrives without a verified
download URL. These sources require explicit local imports. `refresh_due` never
fetches them; status can report that a new import is due, and freshness limits
still block expired bundles. The check date records the local import inspection,
not an asserted remote retrieval. Archive/member hashes and acquisition details
are retained in a separate import receipt. Existing download registrations remain
unchanged in behavior.

The user-supplied `mf-vt2.zip` contained four public composition files, all dated
2026-10-26. A new store and twelve-fund bundle were written outside the checkout
under `manual-compositions-20261028-v1/`; the eight retained Vanguard sources keep
their original check dates. Earlier receipts and probe outputs were not changed.

| Fund | Published stock percentage | Positive-weight stock rows | Published-zero stock rows |
| --- | ---: | ---: | ---: |
| SCHF | 99.8024952646% | 1,419 | 1 |
| DGRO | 99.72535% | 391 | 0 |
| IEMG | 99.69169% | 2,803 | 48 |
| IEFA | 99.43563% | 2,616 | 9 |

No stock rows in these files lack published weights, but rounded zeros do not
establish exact zero economic exposure. None of the four files provides the
CUSIP/SEDOL evidence used by the company resolver. Available ticker/country links
remain labeled estimates, ambiguous identities remain unresolved, and Schwab's
FIGI column is not an implemented company-mapping authority. The source-file gaps
are resolved for this snapshot; verified company mapping and future acquisition
remain separate work. VOO's overfull signed exposure remains unsupported.

Independent raw-weight sums matched the imported totals. Four invented $1,000
balances reconciled through shared Rust with separate stock/outside-stock amounts,
and the combined paper request was blocked with zero candidates evaluated.
The facts/trades suite passes **605 tests plus 24 subtests**. The required repository
gate still stops at the existing workspace formatting differences; its broker
stage was run separately and finished with **875 passed, 15 skipped, 12 deselected
and the same date-sensitive test failure** documented above. Public files and
results remain outside the software repository; tests contain only invented inputs.

## Identity evidence and expanded invented-portfolio report (2026-10-28)

`tools.facts.fund_identity_evidence.audit(bundle, symbols, today=...)` records each
selected fund's positive-weight stock rows, resolver status, and candidate metadata
with snapshot/row references. It retrieves ticker matches across countries and
names equal after case/whitespace handling. Candidates are never promoted to
identifiers by this audit. Missing/zero-weight counts remain in source coverage;
the audit does not claim those rows have been individually resolved.

Projection transport requires an explicit `identity_basis`:

- `provider_and_estimated_v1` retains the existing, flagged ticker/country estimates.
- `identifiers_only_v1` excludes inferred matches from the company book. Shared
  Rust carries their published stock weights into unresolved stock coverage.

Both modes preserve holdings, raw published weights, target denominators and
allocations. The policy is bound into the sealed input receipt and shown in the
readable report; an identifier-only report rejects a book that admits estimated
identities. Older packets without this field retain the existing estimate-inclusive
policy. The policy controls identity admission, not a second accounting engine.
Source CUSIP-issuer/SEDOL links still do not establish every ultimate parent or ADR
relationship, and direct metadata remains subject to explicit review.

The full independently invented 267-position, $1 million fixture was rerun with
all twelve accepted sources. Its 252 previous direct-security selections were
revalidated against unchanged raw source hashes and matching complete metadata;
VYLR remains unresolved. The new evidence table covers **7,229** positive-weight
rows: **5,207** ticker/country estimates and **2,022** unresolved rows. No new
identifier assignments were justified. Nineteen inspected cases document country
differences, ticker punctuation, share-class distinctions and ambiguity. All 1,419
SCHF source FIGIs were also retained as evidence; no FIGI-to-issuer bridge is
asserted.

| Actual equity coverage in invented dollars | Earlier report | Expanded identifiers only | Expanded including estimates |
| --- | ---: | ---: | ---: |
| Mapped company groups | $723,141.23 | $723,141.23 | $884,286.90 |
| Stocks with unresolved identity | $4.66 | $179,140.44 | $17,994.77 |
| Outside published stock basis | $10,048.11 | $10,479.33 | $10,479.33 |
| Missing/unsupported source or direct identity | $184,780.00 | $5,213.00 | $5,213.00 |

Every identifier-only company actual, target and drift matches the earlier
report. The $161,145.67 increase in mapped amounts in the estimate-inclusive view
is provisional identity matching, not new identifier-backed coverage. The new
sources explain $179,567 previously missing at fund level, including $431.22
outside their published stock bases. Remaining missing/unsupported balances are
VOO ($5,019) and direct VYLR ($194). Missing-weight flags and unmapped derivatives
persist; both expanded views remain incomplete and the paper request is blocked.

The largest identifier-evidence task is SCHF's $117,928.62 of published stocks,
followed by DGRO $31,543.13, IEMG $22,218.29 and IEFA $7,445.74. These amounts come
from separate native projections of the same invented fund balances. Unweighted
rows are not assigned invented dollar impacts. Source dates remain mixed:
2026-09-30 for Vanguard and 2026-10-26 for the four browser downloads.

`identity-review-20261028-v1/` outside the checkout retains both full reports,
all-company CSVs, complete candidate evidence, review dispositions, per-fund gap
components, independent checks and exact replay receipts. Prior outputs remain
unchanged. The facts/trades suite passes **610 tests plus 24 subtests**. Independent
raw-weight/category and selected company checks pass; both full packets replay
identically, and invented native known-answer checks verify the identity policy.
The required repository gate still stops at existing formatting differences. A
separate broker gate has 875 passes and the same date-sensitive failure, with
15 skips and 12 deselections. Synthetic checks are software evidence only.

## Earlier checkout verification (2026-10-24)

The new native projection tests (7) and Python-to-native integration test pass.
The facts/transport selection passes 150 tests plus 18 subtests; the broker's
two new adapter tests pass. `tax-optimize` library Clippy with `--no-deps -D
warnings` passes, as does formatting of the changed Rust files. Shared frontend
lint/type/build/test and broker type/build/test pass (90 shared and 58 broker tests).

The full checkout is **not gate-clean**. `python3 tools/check.py` was attempted
with the pinned dependencies. Existing formatting differences stop its final
run; an earlier run reached existing Clippy failures in
`preference/src/housing/elicitation.rs`. Incidental formatting of unrelated files
was removed from this change. Independent broader checks also found:

- Native workspace tests cannot compile unchanged
  `strategy/tests/property_integration.rs`: its matches omit three existing
  `Action` variants (`SetSpending`, `Commitments`, `Rebalance`).
- Shared Python collection lacks the housing experiment import path. Supplying
  that path gives 791 passes and 92 subtest passes, with 16 unrelated housing
  failures: 15 lack `HOUSING_PAIRWISE_NATIVE`, and one compares `/var` and
  `/private/var` temporary paths on macOS.
- The broker gate has 875 passes, 15 skips, 12 deselections and one failure in
  `test_expected_future_gains_scales_with_gain_ratio`. Its fixed April fixture
  does not freeze the clock; its expense is now in the past. The unchanged test
  passes when explicitly run at its authored 2026-04-04 date.

These failures are recorded, not bypassed or repaired as part of fund maintenance.
No live source refresh, private validation, recommendation publication or release
selection was performed. Synthetic passes do not validate a financial model.

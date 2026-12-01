# Repeatable security identity maintenance

The registry makes identity decisions reusable across composition updates.
Weights and source-file hashes change every refresh; an established security
link does not need another manual decision just because its weight changed.

This is opt-in as `security_master_v1`. It does not select a private release,
replace earlier receipts, change the `/vt/` preview, or relax native coverage
checks. The original fictional portfolio's unresolved exposure has **not** been
promoted to confirmed coverage by this software change.

## Workflow and trust

`tools/facts/security_master.py` distinguishes stable **company**, **security**
and **listing** entities. Listings link to securities. Ordinary/preferred shares
need an explicit issuer link; ADRs need an explicit underlying-company link.
Names, CUSIP prefixes, tickers and FIGIs do not establish ultimate-parent links.
Corporate actions are dated assertions and retirements, not automatic merges.
Descriptive entity names are immutable labels in this first schema; richer
dated naming histories are not implemented.

Provider parsers preserve FIGI, ISIN, exchange and currency where supplied, in
addition to CUSIP/SEDOL. Numeric identifiers are rejected. An exact provider
observation can also have an explicit reviewed alias to a security. Its key
includes provider, ticker, name, country, exchange, currency and identifiers,
but excludes weights, source dates and fund membership. No global punctuation
or country normalization is applied. Changed identity metadata needs evidence.

Assertions carry evidence IDs and half-open `[from, to)` intervals. Evidence
contains an authority, source URI, retained raw-byte hash, observation date,
freshness deadline and rationale. Resolution uses both the holding's source
date and the evaluation date. Future or expired evidence cannot silently count
as current. A known retirement remains effective after its evidence expires so
an old incorrect assertion cannot revive.

Each authority is configured with allowed claim types and its usage basis.
For example, a mapping adapter can assert identifiers/listing links without
being allowed to assert issuers. Checksums detect changed bytes; they are not
signatures, proof of vendor correctness, or a grant of data rights. `import`
consumes an **already reviewed** normalized reference export and verifies the
new evidence files against their hashes. Trust is a configuration decision.
The checked-in example contains only invented companies and evidence.

Registry revisions are append-only, atomically written under their content hash,
and idempotent for repeated imports. Corrections explicitly retire earlier
assertions. Conflicting active claims become exceptions; first/newest/best-looking
matches never win automatically. Exact names only retrieve review candidates.
Exception receipts retain source row hashes, fund membership and original
weights, with stable observation IDs across weight changes.

Both VT and held funds use the same explicit registry snapshot. The adapter
builds the existing native composition input. Shared Rust still owns portfolio
dollars, coverage, drift and paper scoring. Each projection embeds its registry
and resolution receipt. No command advances a release pointer.

## Public reference adapter

`tools/facts/security_master_openfigi.py` is a replaceable first adapter. Official
[API documentation](https://www.openfigi.com/api/documentation) and
[terms](https://www.openfigi.com/docs/terms-of-service) were inspected on 2026-10-28.
The mapping API supports exact CUSIP/SEDOL/ISIN queries and returns FIGI,
share-class/composite identifiers and descriptive metadata. It does not supply
the issuer relationship this engine needs. The terms dedicate FIGI identifiers
to the public domain; this is not a blanket grant of rights to every third-party
identifier or reference dataset. No paid service, account or key was installed.

The adapter bridges **already registered securities** to FIGIs. It never seeds
companies from names/tickers. It retains raw responses, including composite
FIGIs and descriptions. Only returned FIGIs and share-class FIGIs become links
in this version; no additional composite/exchange relationship is guessed.
Multiple share classes, unsupported types, warnings and malformed jobs remain
exceptions. Contradictory claims are retained, and the conflicting identifier
stays unresolved on both sides regardless of response order.

`plan` creates batches of at most ten exact-identifier jobs. `fetch` sends one
request to a fixed public HTTPS endpoint, with a 20-second timeout, an 8 MiB
response limit, no redirects and no credential/key lookup. Only standard security
identifiers leave the process, never holdings, balances or internal entity IDs.
Capture receipts bind the exact request/response bytes, batch and HTTP result.
Failed captures cannot enter the capture-aware import path. Reviewed offline
fixture responses can also be imported; that trust comes from review, not HTTP.

`update` combines cache reuse, one lookup batch and validated import. It returns
`cached`, `needs_reference_review`, `cooldown`, `failed`, `imported` or
`imported_with_exceptions`. No eligible queries is not treated as cached success
when security/issuer evidence is missing or stale. Cached lookup responses are
not an assertion that all source observations resolve; run the exception queue
for each new composition. Failures
retain the input registry. Rechecks default to 30 days, bounded to 1–90 days.
Today's API result is never backdated onto historical holdings. Historical
analysis needs historical evidence.

A **serial** scheduler must carry the latest capture receipt across all jobs
sharing its public quota, honor `not_before`, and persist outputs before taking
the next step. Successful captures impose at least three seconds between calls;
provider retry/reset intervals and at least a minute after failures also apply.
The tool does not sleep or loop internally. No schedule has been installed.
Transport tests use invented responses. A separately authorized
[SCHF public-reference pilot](schf-identity-pilot.md) now measures current security
links against retained reference data; those observations do not automatically
populate issuer or historical assertions in this registry.

## Commands

From `shared/`, using the pinned environment:

```sh
PYTHONPATH=. .venv/bin/python -m tools.facts.security_master init \
  --authorities authorities.json --store registry

PYTHONPATH=. .venv/bin/python -m tools.facts.security_master import \
  --master registry/INPUT_HASH.json --reference reference.json \
  --evidence-root reference-evidence --store registry

PYTHONPATH=. .venv/bin/python -m tools.facts.security_master resolve \
  --master registry/INPUT_HASH.json --bundle bundle.json \
  --today 2026-10-28 --output new-resolution.json

PYTHONPATH=. .venv/bin/python -m tools.facts.security_master review \
  --master registry/INPUT_HASH.json --resolution new-resolution.json \
  --exception OBSERVATION_HASH --security SECURITY_ID --evidence review-evidence.json \
  --evidence-root reference-evidence \
  --valid-from 2026-10-28 --valid-to 2027-01-28 \
  --reason 'Document the reviewed evidence' --store registry

MERRILLFRONT_MODE=demo PYTHONPATH=. .venv/bin/python -m tools.trades.composition \
  --bundle bundle.json --portfolio invented-portfolio.json \
  --security-master registry/INPUT_HASH.json --binary /path/to/synthetic/finplan \
  --today 2026-10-28
```

Review binds the exact exception receipt and selected security ID. An alias
cannot override unknown or conflicting supplied strong IDs; those require
reference assertions or corrections. Direct securities use registry IDs or
explicit aliases in the `direct` provider namespace, never a ticker fallback.

In an authorized reference-data ingestion workflow, this makes one bounded
public mapping request when needed (no quotes):

```sh
PYTHONPATH=. .venv/bin/python -m tools.facts.security_master_openfigi update \
  --master registry/INPUT_HASH.json --authority APPROVED_MAPPING_AUTHORITY \
  --store registry --destination new-maintenance-attempt \
  --prior-receipt previous-attempt/capture.json
```

Omit `--prior-receipt` only on the quota's first request. The command prints the
next immutable registry path. Inspect `update.json`; retain `capture.json` (or
`prior_capture.json` during cooldown). Standalone `plan`, `fetch` and `import`
support staged capture/review. For several batches planned from one snapshot,
`import --batch-master` supplies the original snapshot while the importer checks
the current registry is its unchanged extension and queried evidence is active.

## Invented lifecycle and remaining work

```sh
MERRILLFRONT_MODE=demo PYTHONPATH=. .venv/bin/python -m tools.demo.security_identity \
  --destination /path/to/new-invented-run --binary /path/to/synthetic/finplan
```

This creates invented source files and reference evidence. Three initial
exceptions fall to one after identifier mapping, then zero after an explicit
alias review. New weights reuse the mapping: native company drift changes from
$120 to $90 in a $1,000 invented portfolio. Changed identity metadata returns
$300 to native unidentified exposure and makes coverage incomplete, after an
explicit invented source-change disposition. The original native packet replays
exactly. Outputs include all source receipts, registry versions, mappings, native
results, checks and a manifest. Nothing reads the original portfolio or network.

The first real population needs reviewed security-to-company facts and identifier
evidence. Existing CUSIP-prefix/SEDOL groupings and ticker estimates cannot simply
be renamed as authoritative issuer links. SCHF remains the first proposed fund
to evaluate, followed by the iShares funds. Missing identifiers can be addressed
with official exports or explicit review aliases; ambiguity remains visible.

This version does not implement a corporate-action feed, fuzzy matching,
ultimate-parent consolidation, paid-vendor adapters or a distributed scheduler.
Corporate actions can be imported as explicit dated assertions/retirements.
Missing weights, VOO's financing and non-stock exposures remain separate issues.
Passing synthetic checks verifies software behavior, not financial-model validity
or actual provider match coverage.

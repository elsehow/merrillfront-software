# Repeatable issuer evidence review

Security matches, issuer relationships and source-date applicability are separate
claims. An exact current FIGI match cannot establish who issued the security on an
older holdings date. CUSIP-prefix and SEDOL comparison groups are not verified
issuer records.

## Public GLEIF/ANNA importer

`python -m tools.facts.security_master_gleif` takes a dated official ISIN-to-LEI
archive, the prior SCHF pilot audit and reference records, and a new destination.
It constructs bounded query candidates from reference CUSIPs and SEDOLs, selects
matching ISINs from the archive and produces an exact `ID_ISIN` query plan. A
constructed ISIN is only a candidate. Country constructions are deliberately
limited to US/CA and GB/IE/JE/GG/IM; this is not global ISIN coverage.

Run the existing `tools.facts.schf_pilot_collect` explicitly with that query plan.
It transmits identifiers only, respects public quotas, retains immutable
request/response receipts and reuses successful captures. Add `--captures` to a
new importer invocation to create a registry. `--master` appends to a prior
immutable registry idempotently. The importer admits only same-day GLEIF issuer
facts and same-day exact API FIGIs for ordinary/preferred shares. ADRs, REITs,
other types, ambiguous issuers and mismatched FIGIs stay in the exception audit.
Each assertion begins on the observation date and expires the following day.
No scheduler is installed and no source-date history is inferred.

The importer validates archive bounds, schema, date, selected ISIN/LEI checksums,
and retained capture hashes. These protect integrity, not source authority:
the operator must select the official archive. GLEIF/ANNA coverage is incomplete;
no result is not evidence that an issuer or security does not exist.

## Reusable reviewed exceptions

`tools.facts.issuer_review.retain` preserves public document bytes, normalized
extracted text, source URL, extraction method and hashes. `decision` records a
reviewed disposition with exact excerpts, rationale, next action and exclusive
expiry. Notes may classify a source conflict, unsupported instrument, reference
gap or need for evidence. They cannot create a positive identity assertion or
rewrite a provider identifier.

`ReviewedDispositions` validates an immutable batch once. Matching uses the
provider and complete supplied identity observation, including strong IDs and
listing metadata. Weights and snapshot dates are excluded. Changed IDs, expiry,
future evidence and conflicting overlapping dispositions fail to reuse a note.
An unchanged source row can therefore reuse researched explanations without
silently inheriting a repaired identity. New positive relationships still require
the dated security master evidence path. Raw documents and actual-reference
reviews remain outside software Git.

## Offline queue and report

`python -m tools.facts.schf_issuer_review` accepts:

- `--source`: original pilot retained inputs with their original manifest.
- `--security-captures`: prior public identifier captures.
- `--issuer-root`: the new prepared subset, candidates, captures and registry.
- `--decisions-path`, `--evidence-root`: reviewed notes and hash-addressed evidence.
- `--nonstock-csv`: original provider bytes, matched to retained source hashes.
- `--destination`: a new directory, never an overwrite.
- `--binary`, `--evaluated-on`: selected native binary and explicit review date.

The report replays the original security audit, official GLEIF archive subset,
current registry and real resolver. It values disjoint status buckets and every
source row using shared Rust against the invented portfolio. It retains the
native requests, engine hash and results, emits the full CSV/JSON queue and an
HTML report, and lists every excluded non-stock source row. Reported non-stock
weights are not treated as derivative deltas or presumed cash. A reported
zero-weight future is still unsupported.

Use `MERRILLFRONT_MODE=demo` with a synthetic-data executable. The report is
read-only with respect to original sources and registry selection. It makes no
network calls. Current evidence can be replayed at its original observation date;
processing a later date requires new dated evidence and a new output directory.

## Limits and follow-up

This supplies automation for collection, integrity, matching, review reuse and
prioritization. New conflicts still need authoritative dated evidence or a
corrected provider export. Broad issuer coverage requires a broader reviewed
security-to-issuer source; ADRs and other legal forms need explicitly supported
relationships. Historical snapshots need historical identifier crosswalks.
Futures require contract, notional/delta and underlying exposure facts plus a
reviewed native model before they can participate in company drift accounting.

The optimizer's optional unidentified-stock budget is documented in
[composition-optimizer.md](composition-optimizer.md). No real-account tolerance
was selected. Neither this report nor passing invented tests establishes that a
portfolio is ready for trading.

## Bounded verification, 2026-10-28

- Native optimizer/review: 8 tests pass, including adversarial uncertainty cases.
- Existing broker solver and whole-share integration: 12 tests pass.
- Full broker development gate: 887 passed, 15 skipped, 12 deselected; one
  pre-existing date-sensitive failure in
  `test_expected_future_gains_scales_with_gain_ratio` remains.
- Shared facts/trades: 677 passed and 24 subtests passed. The existing facts
  tests require `PYTHONPATH=.:tools/facts` when invoked with importlib mode;
  the first direct invocation without that path failed collection, then passed
  with that test harness configuration. The final review-batch change was
  checked with the four affected tests.
- Broker frontend: 59 tests pass; TypeScript and production build pass.
- Root `python3 tools/check.py` was run; it stops on pre-existing Rust formatting
  differences outside these changes. Edited Rust files pass `rustfmt --check`.

Public-reference replay verified all 83 identifier queries without network calls,
registry idempotence and 80 actual current resolver successes. The offline report
replayed the official archive subset and retained source hashes. These are
software/evidence checks, not financial model validation or private validation.

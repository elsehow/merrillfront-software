# SCHF public identifier pilot

The owner explicitly authorized public OpenFIGI identifier lookups and retention
of their responses in this VM on 2026-10-28. The narrow exception is recorded in
`AGENTS.md`. Only public security identifiers are sent; portfolio values and
holdings files remain local. Original receipts, registry selections and the
existing VT preview are preserved. Public captures and portfolio reports stay
outside Git. Tests use invented inputs.

The pilot starts with the retained reviewed SCHF composition dated 2026-10-26,
the accepted reference universe including VT dated 2026-09-30, and the unchanged
invented portfolio. It has 1,419 positive SCHF stock rows with source FIGIs. The
first query plan contains 1,536 distinct candidate SEDOL/CUSIP lookups, ordered
by their affected source holdings' weights.

## Evidence policy

Names and tickers retrieve candidates only. A supported security link needs:

- An exact source FIGI in the response to a candidate reference's exact
  SEDOL/CUSIP lookup; or
- A source FIGI lookup that returns that exact FIGI, and a shared share-class
  FIGI with a candidate's exact-identifier response.

An exact source FIGI lookup may reveal a different ticker spelling or description,
which can retrieve further candidates from the complete accepted reference
universe. Those candidates must still pass identifier comparison. Multiple
share classes, conflicting retained reference groups, malformed responses and
unanswered candidate queries remain explicit exceptions. Repeated conflicting
public responses never silently replace one another.

Separator-insensitive ticker spelling also retrieves candidates (for example,
an explicit class suffix separated by a space). Original source symbols remain
intact, and no identity or share-class merger is inferred from that spelling.

Current identifier links do not independently establish relationships at the
older source dates. Retained CUSIP-issuer/SEDOL comparison groups are not newly
verified issuer or ultimate-parent relationships. No such claims are imported
into the security master by this pilot, and no rebalance eligibility is changed.

## Capture, audit and replay

`tools/facts/schf_pilot_collect.py` sends serial batches of at most ten jobs to
the fixed public mapping endpoint, reusing the bounded existing transport.
Each exact request and response is retained with hashes, observation time,
status and quota/cooldown metadata. Responses are limited to 8 MiB and requests
time out after 20 seconds. A batch gets at most three attempts; failed attempts
are retained. Rate/reset delays are honored in chunks no longer than 30 seconds.
Completed captures are reused by exact query identity. Use one collector per
public quota, never concurrent collectors.

The initial prepared batch was collected with an equivalent standalone runner;
its exact source is retained with the public capture artifact. Follow-up and
cache-replay runs use the checked-in collector. The capture format is identical.

`tools/facts/schf_identity_pilot.py` verifies consumed source files against their
original manifest, joins the retained source FIGIs to exact original row hashes,
and verifies request/response hashes and job ordering. Its report includes row
evidence, all retained candidate references, query observations, exceptions and
the next exact-identifier query plan. Audit category dollars come from the shared
Rust projection using disjoint category weights and the original fictional SCHF
balance. Category keys are audit labels, **not company identity assertions**.
The resulting measurement packet is not a rebalance input or company-drift report.

From `shared/`, using the pinned environment:

```sh
# Explicit network step, within the authorization recorded in AGENTS.md.
PYTHONPATH=. .venv/bin/python -m tools.facts.schf_pilot_collect \
  --root /path/to/pilot --plan /path/to/approved-query-plan.json

# Offline audit; destination must be new.
MERRILLFRONT_MODE=demo PYTHONPATH=. .venv/bin/python -m tools.facts.schf_identity_pilot \
  --source /path/to/retained-reviewed-artifact \
  --captures /path/to/pilot/captures --destination /path/to/new-report \
  --binary /path/to/synthetic/finplan
```

The report writes Markdown, HTML, JSON, CSV and a new receipt. If its follow-up
plan contains queries, run that explicit plan through the same capture store
and audit again into a new destination. Previously completed queries are reused.
Existing provider `no match` responses remain evidence rather than being
repeated indefinitely. These pilot captures are a frozen study of current
identifier coverage, not the security master's dated renewal scheduler.

Only one reviewed SCHF market snapshot is available. Replaying it with zero new
network requests checks cache reuse; the separately invented weight-change tests
check mapping reuse after reweighting. Neither is represented as a second real
composition snapshot. A second market-snapshot stability check remains pending.

## Observed pilot outcome, 2026-10-28

The completed pilot retained 1,726 distinct identifier queries in 175 successful
HTTP captures. There were no transport failures. Of 1,419 source rows, 1,406 had
exact FIGI links and two had share-class links; 11 remained unresolved. Linked
rows account for 99.48% of published stock weight. These are current security
links, not newly accepted historical issuer facts.

The remaining rows include source FIGIs returning OLD descriptions or different
share types, references absent from the older accepted universe, and one public
lookup with no identifier found. They require targeted source/reference review;
the pilot does not replace them with name-based guesses.

All report files, including the native category measurement, replayed byte for
byte with all 1,726 queries cached and zero new network calls. Independent raw
weight checks matched the native category dollar values and conservation totals.
The original VT preview and import manifest remained unchanged. The report is
served separately at `/schf-pilot/` through the existing private preview.

The facts/trades suite passes 667 tests plus 24 subtests. The required repository
gate retains its pre-existing Rust-formatting failure. The separately run broker
gate has 875 passes, 15 skips, 12 deselections and the known date-sensitive failure.

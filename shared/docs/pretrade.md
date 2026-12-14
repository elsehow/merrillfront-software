# Offline pretrade dry run

`finplan pretrade` executes supplied brokerage baskets against invocation-local
copies of the existing proved holdings and native cash books. It reads a dated
plan, its source reports and explicit opening-accounting evidence. It does not
refresh quotes, generate futures, rank candidates, publish a recommendation or
send orders. The input files and source books remain unchanged.

```sh
finplan pretrade --plan plan.yaml \
  --opening-trades trades.json \
  --opening-accounting accounting.json
```

The request is the same schema-2 opening-trades request used by `finplan score`:
explicit source revision, account, snapshot date, quantities, marks, US bases,
Canadian costs and finalized candidate sales, purchases and fees. The plan's
evaluation date and opening tax-year facts must match that snapshot. Accounting
evidence uses schema 2, including property
bindings, broker cash and historical currency costs. Missing evidence is an
error; the command never switches to approximate no-source accounting.

For evidence created under schema 1, keep the original file and regenerate
a new one from the dated holdings and cost records. Supply the entire lot's
`us_basis` in USD and `cad_cost` in CAD. Multiplying rounded per-unit values
may lose cents. Reconcile the totals to the source records and the native
inventory before binding the new evidence. Each share must correspond to
one unit of its declared property. Non-unit conversions and the retired
`canadian_policy` field are unsupported. Preserve the prior receipts for
the original engine and rerun admission for any new evidence.

Optional `--lifecycle-template`, `--descendant-depth` and
`--housing-whole-house-rent` arguments resolve the same plan inputs as scoring.
A synthetic-data executable continues to require `MERRILLFRONT_MODE=demo`.
Use invented inputs for development. Keep household inputs and retained output
outside the software repository.

The command writes a single JSON receipt to stdout. Source-admission failures
exit nonzero without a success receipt. Once admitted, the no-trade `hold` arm
and each candidate receive an individual accepted/refused record. Refusals
preserve the native validation error; invalid quantities, duplicate lot sales,
overspending, reserve breaches and hypothetical cash top-ups are refused. A
refused candidate does not prevent other candidates from being checked. The
command exits nonzero after emitting the receipt when any candidate is refused.
Duplicate, reserved or malformed candidate IDs invalidate the request itself.

`all_execution_feasible` reports execution checks only; it does not certify
loss deductibility or complete tax coverage. The separate
`tax_coverage_status` remains `not_certified`.

An accepted record includes the existing opening audit: executed quantities,
raw US short/long and Canadian income observations, fees, native cash funding,
closing cash and remaining lots. It also includes native positions after
replacement matching and proved-book statistics. Opening matches are posted
on those same proved books before the receipt is produced. `matched_cents` in those
statistics contains the US and Canadian amounts, in that order. These figures
come from the existing execution path; the command does not recompute basis,
gains, loss matching or annual tax in an adapter.

Replacement diagnostics distinguish observed matches from missing coverage.
The receipt includes acquisition-history screening, Canadian unresolved-loss
blockers, US scope diagnostics and whether the year's losses are decided as of
the snapshot. A same-symbol historical purchase does not establish replacement
capacity. An open 30-day window cannot establish final deductibility, and a
missing household history cannot be cleared by a zero count. The command
reports `final_deductibility_certified: false` and assesses no annual tax.

The receipt binds the request bytes, accounting evidence, plan fingerprint,
referenced source-file closure and executable hash. Those inputs are rechecked
before output. `receipt_sha256` hashes the JSON value before that field is
added. `execution_authority` is always false and `worlds_generated` is zero.

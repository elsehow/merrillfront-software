# VT rebalancing: development-to-private-validation handoff

Status as of 2026-10-29: the software path has passed invented end-to-end
exercises. The original fictional portfolio is still blocked by incomplete dated
identity and economic-exposure evidence. No actual-account validation, release
selection, broker connection, or trading has occurred in this development VM.
This document hands off a validation procedure, not an approved trading system.

## Scope and decisions that must be explicit

The current company mandate applies within the declared equity allocation.
Existing bond and brokerage-cash allocation, account funding, tax, wash-sale,
lot-selection and order gates remain in force. Decide the account scope and
tradable universe before generating a proposal; frozen other accounts can affect
company targets but cannot provide sale proceeds or spendable brokerage cash.

Select the VT target basis deliberately:

- `published_fund` uses published stock weights without stock normalization.
- `published_stock_only_v1` normalizes all published stock weights, including
  unidentified stocks; unweighted source rows still prevent completeness.
- `reported_stock_market_values_v1` normalizes the complete reported equity-value
  table. It does not represent total-fund NAV or add derivative exposures. Source
  display precision and missing-value semantics remain part of the evidence.

The retained VT investor export supports the third basis without missing target
valuations. That does not settle whether it is the desired real-account mandate.
The reviewed economic-ledger path currently supports actual funds and candidates;
it cannot silently replace the stock-based target with a derivative-inclusive one.

Select `max_company_drift_weight` explicitly. It is an absolute fraction of the
initial total portfolio value, not relative drift from each company weight.
Omitting `max_unidentified_weight` retains strict coverage. If a bounded unknown
stock policy is selected, native code checks the worst-case company intervals;
it does not use that budget to excuse missing weights, unidentified derivative
exposure, stale evidence or missing sources. Development tolerances are invented
examples and are not preselected real-account policy.

## Required frozen inputs

The separately authorized environment must construct these from its own reviewed
sources. Do not send account inputs or private validation outputs to this VM.

| Input | Required evidence and behavior |
|---|---|
| Portfolio and account scope | Dated lots, quantities, basis, marked values, cash, account restrictions and frozen additional holdings; existing accounting reconciliation must pass. |
| Fund composition bundle | Original provider bytes, source dates, original observation dates, parser identity, immutable import receipts and explicit source coverage. An offline reparse does not refresh observation dates. |
| Security master | Dated security-to-company relationships with retained evidence and authorized claim types. Current API matches are not historical issuer assertions. |
| Economic reviews, where needed | Complete signed NAV ledger in common currency units on one date; separately evidenced derivative company exposure; issuer-resolved component identities; explicit authority capabilities and retained raw bytes. |
| Policy | Explicit target basis, allocation, company band, unknown-stock policy, security classifications, buy universe and evidence age limits. |
| Buy quotes | Explicit finite prices and dates for selected buys. The offline workflow does not fetch missing quotes. |
| Software | Reviewed installation, executable identity, pinned toolchains/locks, and passing required checks in the validation environment. This development work does not change its release selection. |

Economic evidence needs both `nav` authority and, for derivatives,
`company_exposure` authority. Hashes verify retained bytes; they do not authenticate
an issuer, establish completeness or prove a financial interpretation. A source
review must establish those facts. The importer then verifies dates, permissions,
identity resolution and retained bytes; Rust checks reconciliation and arithmetic.
A derivative's accounting fair value must never be substituted for its exposure.

## Validation sequence

1. **Freeze sources and identities.** Use the existing composition store to
   import, review and freeze sources. Preserve old receipts. Reparse retained
   bytes with `tools.facts.composition_reimport` when the parser changes, preserving
   provider observation dates. Use dated bridge/import tools only where their
   evidence requirements hold. Record every unresolved or unsupported row.
2. **Inspect readiness.** Construct `OptimizerInputs` using the existing broker
   adapter and an explicit `CompositionPolicy`. Call
   `src.planner.composition_workflow.readiness(inputs)`. Include all declared buy
   candidates, even those not held. Retain the full report. All blockers must be
   resolved or accepted by the explicitly selected native uncertainty policy;
   deleting a flag or relabeling an equity as a bond is not a resolution.
3. **Generate the proposal.** Call
   `src.planner.composition_workflow.propose(inputs, prices=prices,
   quote_dates=quote_dates)`. This invokes the existing lot optimizer, its existing
   whole-share fitter and native emitted-trade review. No alternative solver,
   invented tracking penalty, quote fallback or order execution is implied.
4. **Check the executable result.** Retain the proposal, policy, source/evidence
   identities, quote dates and binary hash. Check `fixed_target_drift_usd`, the
   unknown-exposure intervals when applicable, cash after fees, lots and final
   integer orders. Use `validate_review(..., policy=policy)` before reusing or
   exporting a retained result. Changed trades, sources, evidence, policy,
   evaluation date or validator/binary identity require regeneration.
5. **Refresh and independently validate.** Repeat with a new dated source batch.
   Demonstrate rejection of stale/changed evidence and an infeasible mandate.
   Validate the actual-account result using the separately authorized private
   system's accounting and operational gates. Financial-model validation and
   any trade authorization remain separate outcomes.

The normal CLI/web planner accepts `composition_policy: /absolute/policy.json`
in broker configuration. The installed executable and current date come from the
application; policy JSON cannot select a program or override the evaluation date.
See [composition-optimizer.md](composition-optimizer.md) for packet fields and
[composition_workflow.py](../../broker/src/planner/composition_workflow.py) for the
exact callable interface. The standalone shared readiness CLI also accepts
`--economic-reviews`, `--economic-authorities`, and `--economic-evidence-root`
together, plus `--economic-max-age-days`. Supply the same frozen inputs and
mandate to obtain the broker readiness result. `--require-ready` retains the
JSON/HTML report and exits with status 3 if native inputs are blocked; this makes
automated refresh checks fail explicitly. Successful input readiness is still
not solver feasibility, private validation or trade authorization.

A whole-share failure does not prove that every alternative sale plan is
infeasible. The current fitter adjusts the selected buy basket with the chosen
sales fixed. It rejects when those sales cannot support integer buys, company
bands and cash reserves together. It does not reopen lot sales or relax the
mandate. Such a failure must remain visible to the private operator.

## Evidence from development

The following are software checks with invented inputs, not actual-account or
provider-model validation:

- Existing lot optimization, account funding, native company constraints and
  whole-share finalization pass ordinary and bounded-unknown examples.
- The signed-ledger example preserves +1.10 and −0.20 company coefficients. Its
  executable example sells 369 $1 shares and buys 366 $1 shares, passes native
  review, and reproduces identically on frozen replay.
- Negative financing remains fund NAV accounting, not brokerage cash. Zero-fair-
  value derivatives require separately reviewed exposure. Unknown component
  identities and unauthorized, changed or stale evidence are rejected.
- The executable example and a separate integer-infeasible example are tested;
  failing fixed-sale rounding is not converted into a successful proposal.
- Latest bounded checks: 31 native tests; 736 shared facts/trades tests with 24
  subtests; 898 broker tests with 15 skipped and 12 deselected. The final admission
  changes additionally passed the focused signed-workflow tests. These counts
  describe their test scopes, not full financial validation.
- Required root `python3 tools/check.py` remains failing on pre-existing Rust
  formatting differences outside this task. It stops before later gates. The
  broker gate and relevant component checks were run separately; this is not a
  claim that the root gate passed. Resolve and rerun required checks before a
  private release-validation decision.

No private release has been selected or altered. No real matching tolerance has
been selected. The composition review continues to report
`recommendation_eligible: false`.

## Remaining evidence for the original fictional portfolio

The retained September 30 Vanguard exports corroborate 10,186 of 10,187 VT rows.
Dated ordinary/preferred/REIT issuer facts currently resolve 3,408 VT rows. Native
reported-value projection maps about $721,276 of its $917,974 fictional equity
target, leaving about $196,698 unidentified. These are target-exposure dollars,
not a count-based coverage estimate or permission to tolerate the gap.

Same-day October 29 GLEIF and exact OpenFIGI CUSIP/SEDOL/ISIN agreement now
resolve 231 of 252 reviewed direct-stock observations. Native mapped actual
exposure is about $530,415; its missing-source/identity bucket is $17,679.
Those current assertions do not apply to older fund holdings. The collection
replays all 711 identifier queries from cache without network access.

Actual holdings still have unresolved current/direct identities, missing source
coverage, unweighted rows and non-stock exposures. VOO's precise source reports
100.01615% equities, −0.11872% reserves and 0.10261% derivatives. Those reported
categories do not by themselves prove a reconciled fair-value NAV ledger or
company sensitivities. Native signed-ledger support does not authorize converting
those fields automatically. Official financial-document requests on October 29
returned HTTP 403; no missing meaning was inferred from that failure.

To unblock that portfolio, obtain dated issuer evidence for remaining securities
and authoritative common-date NAV/derivative facts, then produce reviewed ledgers
and rerun the complete workflow. The original receipts and rejected sources stay
retained. This handoff does not declare that evidence work complete.

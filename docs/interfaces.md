# Interfaces

This repository is a set of tools. A caller keeps everything about a particular
household and broker in its own private package and reaches the tools only
through the interfaces on this page. Nothing here knows its caller.

## The three programs

Each program reads a JSON request on standard input and prints a JSON result.
The rebalancer takes `{"operation": ..., "request": {...}}`; the tax program takes
the request with `operation` inside it. Each may use the ones above it in this
list and never the ones below.

| Program | What it answers | Operations |
|---|---|---|
| `finplan-tax` | Tax questions about a household's facts. | `canadian_pools`, `canadian_opening_basis`, `canadian_loss_bank`, `year` (see `shared/docs/tax-program.md`) |
| `finplan-rebalance` | Which trades the rebalancing rule makes on a set of holdings, the review of a basket, and the company-drift views that feed its company limit. | `propose`, `rebalancing_rule`, `review` with `kind: "income"`, `composition_project`, `composition_optimizer`, `composition_review`, `rebalance_warnings`, `classify_securities` (`{"symbols": [...]}`) |
| `finplan-tpaw-preview` | A lifetime forecast for a policy. | `tpaw-preview compare-policies --request FILE` |

The settings a request carries are the caller's. The repository holds invented
examples only, in tests and in the demo.

## What is not an interface

- **The Rust crates.** Their boundaries move with the proofs. A caller that links
  a crate depends on internals and breaks without notice.
- **The Python packages under `broker/` and `shared/tools/` and `mf-broker-import`.**
  They read one broker's reports, format its orders and prepare fund data. That is
  a caller's business and they are being moved out of this repository. They call
  `finplan-tax`, `finplan-rebalance` and `mf-broker-import`, and no other
  program; `mf-broker-import` itself depends on no other crate in this workspace.

## Rules for what may live here

1. **No household workflow.** Check-ins, budgets, reviews of one household's
   cash or accounts and report wording belong to the caller.
2. **No broker formats.** Reading a broker's reports and writing its order
   tickets belong to the caller. The programs take holdings and return trades.
3. **No real settings.** Targets, limits, reserves, fees and fund choices arrive
   in the request.
4. **One rule.** The forecast runs the same rebalancing rule the rebalancer
   program runs, and both use the same tax calculation.
5. **Proofs are about what a program does.** Every statement proved under
   `shared/spec` is about code one of the three programs runs. Code that only a
   caller would run is not proved here, because a proof here could not follow it.

## Known gaps

- The tax program carries the 2026 rate tables only. It refuses other years, so
  an earlier return or an amendment cannot be checked until that year's tables
  are added.
- The forecast does not yet call the rebalancing rule; it carries an older
  review of its own.

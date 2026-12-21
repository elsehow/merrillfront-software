# Interfaces

This repository is a set of tools. A caller keeps everything about a particular
household and broker in its own private package and reaches the tools only
through the interfaces on this page. Nothing here knows its caller.

## The three programs

Each program reads a JSON request and prints a JSON result. Each one may use the
ones above it in this list and never the ones below.

| Program | What it answers | Operations today |
|---|---|---|
| `finplan-tax` | Tax questions about a household's facts. | `canadian_pools`, `canadian_opening_basis`, `canadian_loss_bank` |
| `finplan-rebalance` | Which trades the rebalancing rule makes on a set of holdings, and the review of a basket. | `propose`, `rebalancing_rule`, and `review` with `kind: "income"` |
| `finplan-tpaw-preview` | A lifetime forecast for a policy. | `tpaw-preview compare-policies --request FILE` |

The settings a request carries are the caller's. The repository holds invented
examples only, in tests and in the demo.

## What is not an interface

- **The Rust crates.** Their boundaries move with the proofs. A caller that links
  a crate depends on internals and breaks without notice.
- **The Python packages under `broker/` and `shared/tools/`, the `finplan` helper
  commands and `mf-broker-import`.** They read one broker's reports, format its
  orders and prepare fund data. That is a caller's business. They are being moved
  out of this repository; nothing new should depend on them.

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

- The tax program does not yet offer the year's returns for both countries,
  which the forecast computes internally (`shared/spec/taxes`).
- The forecast does not yet call the rebalancing rule; it carries an older
  review of its own.
- `finplan-tax` uses one lot-cost routine that lives in the rebalancer crate.

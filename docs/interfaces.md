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
| `finplan-tax` | Tax questions about a household's facts. | `canadian_pools`, `canadian_opening_basis`, `year` (see `shared/docs/tax-program.md`) |
| `finplan-rebalance` | Which trades the rebalancing rule makes on a set of holdings, the review of a basket, and the company-drift views that feed its company limit. | `propose`, `rebalancing_rule`, `review` with `kind: "income"`, `composition_project`, `composition_optimizer`, `composition_review`, `rebalance_warnings`, `classify_securities` (`{"symbols": [...]}`) |
| `finplan-tpaw-preview` | A lifetime forecast for a policy. | `tpaw-preview compare-policies --request FILE` |

The settings a request carries are the caller's. The repository holds invented
examples only, in tests and in the demo.

## The opening of a forecast request

`accounts.opening` states the household on the first month in whole numbers. The
ledger rounds none of them; whoever writes the request converts.

| Field | What it states |
|---|---|
| `accounts`, `account_names`, `account_funds`, `account_plans` | One entry per account: its treatment, name, two funds if sheltered, plan if pretax. Exactly one account is `taxable`, and it is named so. |
| `balances` | One `{"cash", "units"}` per account. `cash` is US cents. `units` is a sheltered account's `[stock, bond]`, each unit a hundred-millionth of a dollar (a cent is 1,000,000 units); absent or zero for the taxable account. |
| `pools` | Each Canadian identical-property pool by name: `asset`, `"stock"` or `"bond"`, and `ticks`, the price of one share in hundredths of a US cent. Both funds the rule buys are pools, held or not. |
| `lots` | The taxable lots: `pool`, `owner` (a filer), `share_parts` (ten-thousandths of a share), `us_cost` (US cents), `ca_cost` (Canadian cents), `acquired`. A lot is worth its shares at its pool's price. A lot with no shares is refused: leave it out. |
| `carried_losses` | For each filer, in filer order: US short-term and US long-term in US cents, and Canadian net capital loss in Canadian cents. |
| `usd_per_cad`, `start`, `tax_year`, `us_filing_status`, `dates_of_birth` | The exchange rate, the first month, the tax tables' year and the filers. |
| `tax_position`, `year_to_date` | The year before's tax and the opening year's figures so far, in cents. |

An invented opening, without its `tax_position` and `year_to_date`:

```json
{"start": "2030-04",
 "accounts": ["taxable", "pretax"], "account_names": ["taxable", "plan"],
 "account_funds": [null, ["WORLD", "AGG"]], "account_plans": [null, "ira"],
 "balances": [{"cash": 1250075}, {"cash": 0, "units": [4000000000000, 1500050000000]}],
 "pools": {"BONDS": {"asset": "bond", "ticks": 200000},
           "STOCKS": {"asset": "stock", "ticks": 503125}},
 "lots": [{"pool": "STOCKS", "owner": "00000000-0000-0000-0000-000000000001",
           "share_parts": 1205000, "us_cost": 410000, "ca_cost": 533025,
           "acquired": "2021-05-03"}],
 "carried_losses": [[0, 120000, 0], [0, 0, 45000]],
 "usd_per_cad": 0.75, "tax_year": 2026, "us_filing_status": "MarriedJoint",
 "dates_of_birth": ["1970-03-01", "1972-03-01"]}
```

The plan holds 40,000 dollars of stock and 15,000.50 of bonds; the lot is 120.5
shares at 50.3125 dollars. `accounts.owner_opening` names the `filers`, the
`purchase_owner`, the `cash_interest_owner` and any deaths.

## What is not an interface

- **The Rust crates.** Their boundaries move with the proofs. A caller that links
  a crate depends on internals and breaks without notice.
- **Anything that reads one broker's reports, formats its orders or prepares
  fund data.** That is a caller's business and lives in the caller's repository,
  which calls `finplan-tax` and `finplan-rebalance` and no other program.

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

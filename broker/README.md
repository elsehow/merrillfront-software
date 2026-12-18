# IBKR transition

The broker adapter reads an explicitly selected IBKR report bundle and proposes
account-level trade baskets. Merrillfront owns shared parsing, tax evaluation,
household simulation, and recommendation publication. This application preserves
broker-specific constraints and prepares proposed orders for review.

Development uses reviewed source and invented inputs. Private reports, tax-basis
evidence, credentials and original history remain outside this distribution.

## Development

After installing the shared toolchain, run these commands from the
repository root to check both components with invented inputs.

```sh
uv sync --locked --project shared
uv sync --locked --project broker
python3 tools/check.py
```

The check creates temporary invented broker configuration before collecting
tests. Explicit private validation requires `IBKR_PRIVATE_VALIDATION=1` and
configured private runtime locations. Missing private evidence fails that
validation.

The Merrillfront synthetic demo invokes `tools/offline_broker.py` with invented
reports and quotes to read the broker's allocation snapshot, its one operation
(`/api/optimizer/allocation-snapshot`). The tool reads one JSON command from
standard input and writes its result as JSON. It has no order execution
operation and uses frozen observations.

## Guided rebalance

`portfolio rebalance` walks a set of verifiable goals from collected inputs to a
valid proposal, for use by an operator agent. See `docs/rebalance-cli.md` for the
goals, commands and workspace, and `operator/REBALANCE_AGENT.md` for the agent's
instructions. A proposal's basket comes from the rebalancing rule in
`finplan-rebalance`: sell what is held above each company's target in the
benchmark fund, nearest cost first, and buy only the benchmark fund and a bond
fund. The owner states its nine settings in a `rule:` block of `config.yaml`
(`lower_trigger`, `lower_destination`, `upper_destination`, `upper_trigger`,
`max_gain_per_excess`, `min_excess_share`, `trading_cost`, `min_order_usd`,
`bond_fund`; none has a default). With `IBKR_REBALANCE_WORKSPACE` set to the
workspace holding the saved proposal, use `portfolio plan` to review proposed
orders and `portfolio export --plan-id ID --pretrade-accounting accounting.json`
to export the selected order basket. Without a selected workspace both commands
stop and ask for a proposal prepared with `portfolio rebalance`; the broker does
not solve a plan of its own.

The CLI uses `planner.orders` for the sale summary and `planner.income`
for projected income. Both require the matching `finplan-rebalance` binary.
Its sale summary checks quantities against source lots before grouping the
sales for display. A recent loss or an equivalent purchase can trigger an
advisory warning. The separate pretrade receipt checks still apply to exports.
The former dashboard formatters and their public view types have been removed.

## Installed runtime

Configure these locations explicitly:

| Setting | Meaning |
| --- | --- |
| `IBKR_TRANSITION_CONFIG` | External `config.yaml` selecting the report and account settings |
| `IBKR_TRANSITION_HISTORY` | Optional explicit absolute legacy normalized-sales CSV; absent history is never discovered from cwd |
| `IBKR_TRANSITION_STATE_DIR` | Writable broker caches outside both applications and source inputs |
| `MERRILLFRONT_APP_ROOT` | Compatible installed shared Python resources and tax tables |
| `MERRILLFRONT_PLAN` | The same selected household plan used by Merrillfront |
| `MERRILLFRONT_BIN_DIR` | Compatible native executables, including `finplan-tax` |
| `MERRILLFRONT_PYTHON` | Shared coordinator environment's interpreter |
| `MERRILLFRONT_MODE` | Private runtime or explicitly selected demo |

The Merrillfront demo additionally supplies this application's root, interpreter,
and immutable invented observations. It never discovers a sibling repository,
reads Downloads, or substitutes private configuration when inputs are absent.

Reports, tax-basis evidence, credentials, cached prices, recommendations, and
household configuration remain outside the source repository. A proposal or
published household recommendation is not authorization to place orders.

## Tax assessments

The broker uses the `finplan-tax` JSON operation `evaluate_bridge` for
holding-period and replacement screens and loss-bank calculations. The installed tax executable must support this operation.

The estimated Canadian cost of each imported lot comes from the operation
`canadian_opening_basis`. It averages identical properties in the shared cost
pool and decides which broker symbols share one (`canadian_pools`). The broker
keeps no cost pool or symbol table of its own.

Annual estimates and liquidation read `finplan-tax`'s proved `year` assessment. Member dates of birth and declared
US/CAD income facets, enacted figures, native Canadian gains and separate loss
carryforwards drive those assessments. The legacy profile's search tables,
aggregate income and optional NIIT switches do not override the enacted law.
Unsupported filing modes, missing members and incomplete engine responses are
refused; there is no graph fallback. Canadian regular tax remains separate from
minimum-tax excess in the estimate result.
Combined household estimates remain unavailable without complete basis and
source/category inputs.

The broker builds no departure or expatriation scenario of its own. Its
transport passes a caller's `expatriation_year` request to the engine. That
operation shares the existing §877A exclusion
allocator with the legacy bridge, then assesses the resulting annual return.
The allocation supplies the scenario's short- and long-term gains. The engine
uses exact calendar dates to price those gains, nets the return and reports
its tax and loss balances. Expatriation inputs and merged US gain facets must
fit the engine's existing 2^50-cent bound. The operation does not model
residence-year apportionment, exemptions or other expatriation assets and
elections.

## Pretrade review

`portfolio export --pretrade-accounting ACCOUNTING.json` checks the selected
rebalance's sales and purchases on native books before it writes the order
bundle. It builds the opening request, invokes `finplan pretrade` on that exact
request, and stores the receipt in `pretrade.json`. The accounting file must
supply all required evidence. Source-admission failures remain errors.

The native receipt separates `all_execution_feasible` from
`tax_coverage_status: not_certified`; execution acceptance does not certify
loss deductibility or authorize orders. A native refusal blocks the bundle. The source plan uses
its existing default lifecycle-template resolution; use the standalone native
command when explicit template or housing options are required. See the shared
[pretrade contract](../shared/docs/pretrade.md).

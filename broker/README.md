# IBKR transition

The broker adapter reads an explicitly selected IBKR report bundle and proposes
account-level trade baskets. Merrillfront owns shared parsing, tax evaluation,
and household simulation. This application preserves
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
`bond_fund`; none has a default). The `portfolio` command has one command
group, `rebalance`; the broker does not solve a plan of its own and writes no
order files. `planner.income` computes projected income and requires the
matching `finplan-rebalance` binary.

## Installed runtime

Configure these locations explicitly:

| Setting | Meaning |
| --- | --- |
| `IBKR_TRANSITION_CONFIG` | External `config.yaml` selecting the report and account settings |
| `IBKR_TRANSITION_HISTORY` | Optional explicit absolute legacy normalized-sales CSV; absent history is never discovered from cwd |
| `MERRILLFRONT_APP_ROOT` | Compatible installed shared Python resources and tax tables |
| `MERRILLFRONT_PLAN` | The same selected household plan used by Merrillfront |
| `MERRILLFRONT_BIN_DIR` | Compatible native executables, including `finplan-tax` |
| `MERRILLFRONT_PYTHON` | Shared coordinator environment's interpreter |
| `MERRILLFRONT_MODE` | Private runtime or explicitly selected demo |

The Merrillfront demo additionally supplies this application's root and interpreter. It never discovers a sibling repository,
reads Downloads, or substitutes private configuration when inputs are absent.

Reports, tax-basis evidence, credentials, cached prices, and household
configuration remain outside the source repository. A proposal is not
authorization to place orders.

## Tax assessments

The broker uses the `finplan-tax` JSON operation `canadian_loss_bank` to carry the
Canadian net capital loss balance through earlier years, in whole cents, by the
proved functions. The installed tax executable must support this operation.

The estimated Canadian cost of each imported lot comes from the operation
`canadian_opening_basis`. Each row's cost is its shares' part of the cost of its
identical-property pool, in whole cents, under the low, reference and high
estimates; the rows of a pool sum to its cost. `finplan-tax` also decides which broker symbols share one (`canadian_pools`). The broker
keeps no cost pool or symbol table of its own.

Annual estimates and liquidation read the proved annual assessment of `finplan-rebalance`. Member dates of birth and declared
US/CAD income facets, enacted figures, native Canadian gains and separate loss
carryforwards drive those assessments. The legacy profile's search tables,
aggregate income and optional NIIT switches do not override the enacted law.
Unsupported filing modes, missing members and incomplete engine responses are
refused; there is no graph fallback. Canadian regular tax remains separate from
minimum-tax excess in the estimate result.
Combined household estimates remain unavailable without complete basis and
source/category inputs.

The broker builds no departure or expatriation scenario of its own and sends the
engine only the annual `year` assessment.

# IBKR transition

The broker adapter reads an explicitly selected IBKR report bundle and proposes
account-level trade baskets. Merrillfront owns shared parsing, tax evaluation,
household simulation, and recommendation publication. This application preserves
broker-specific constraints and renders executable proposals for review.

Development uses reviewed source and invented inputs. Private reports, tax-basis
evidence, credentials and original history remain outside this distribution.

## Development

Use `.python-version` and `uv.lock` for the Python environment:

```sh
uv sync --locked
uv run --locked python tools/development_gate.py \
  --shared-root /absolute/path/to/merrillfront \
  --binaries /absolute/path/to/synthetic/binaries \
  --shared-python /absolute/path/to/merrillfront/.venv/bin/python
```

The gate creates temporary invented configuration before test collection and
never reads an existing household plan. Build the selected shared binaries with
Merrillfront's synthetic features first. Development tests use invented fixtures.
Explicit private validation requires
`IBKR_PRIVATE_VALIDATION=1` and configured private runtime locations. Once
requested, missing private evidence fails validation rather than being skipped.

The Merrillfront synthetic demo invokes `tools/offline_broker.py`, which uses the
production Flask read/proposal handlers with invented reports and quotes. Its
fixed route allowlist excludes order execution; it does not open a listener or
refresh prices. The deployment environment must also restrict network access.

## Guided rebalance

`portfolio rebalance` walks a set of verifiable goals from collected inputs to a
valid proposal, for use by an operator agent. See `docs/rebalance-cli.md` for the
goals, commands and workspace, and `operator/REBALANCE_AGENT.md` for the agent's
instructions. It reaches a reviewed solver proposal only; the household
recommendation and order export stay in the web application.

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
| `MERRILLFRONT_API_URL` | Optional explicit loopback HTTP endpoint for private spending/mapping views |

The Merrillfront demo additionally supplies this application's root, interpreter,
and immutable invented observations. It never discovers a sibling repository,
reads Downloads, or substitutes private configuration when inputs are absent.

Reports, tax-basis evidence, credentials, cached prices, recommendations, and
household configuration remain outside the source repository. A proposal or
published household recommendation is not authorization to place orders.

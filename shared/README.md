# Merrillfront

Merrillfront evaluates household plans and proposed opening trades with a shared
native simulator. Evaluation and trade commands consume the same published
allocation, continuation policy, accounting inputs, and evidence identities.
The broker adapter proposes executable baskets with the shared simulator.

Development uses reviewed software and independently invented inputs. Original
household inputs, historical studies, and licensed datasets remain in a separate
private environment. The [runtime boundary](docs/runtime-boundary.md) describes
the location contract and the remaining operational migration checks.

## Architecture

The Rust workspace owns typed financial state, events, cashflows, tax settlement,
market sampling, policy execution, and outcome scoring. Historical market blocks
are sampled into shared futures; candidate policies act on the state observable
at each simulated step. Evaluated actions and subsequent accounting produce each
path's outcomes: essential spending left unpaid, flexible spending paid against
its budget, and wealth at the end. Candidates are compared path by path on the
same futures; summaries across paths are the consumer's.

The Python coordinator prepares and binds inputs, schedules native evaluations,
checks evidence, and publishes one policy/basket together. It owns no alternative
tax or welfare formula. Confirmation futures remain separate from exploration.
Publication is revoked when household facts, choices, market inputs, or engine
identities change. Publication does not authorize order execution.

The command-line tools include `finplan plan-view` for materialized plans,
`finplan score` for path scoring, `finplan trade-compare` for comparing opening
baskets, and `finplan-tpaw-preview tpaw-preview` for approximate strategy comparisons.

Software, source inputs, writable state, and credentials have separate locations.
The [runtime boundary](docs/runtime-boundary.md)
records the contract and remaining migration checks.

## Development dependencies

Use the versions in `rust-toolchain.toml`, `.python-version`, `Cargo.lock`,
and `uv.lock`. The companion broker checkout has its own Python lock and environment.

```sh
uv sync --locked
```

## Synthetic build and gates

Development enables both synthetic data features. These generate independent
arithmetic market and housing observations; they never load licensed market data.
The real block-bootstrap, account, policy, and tax machinery remains in use.
These observations exercise software behavior and cannot support investment
recommendations.

```sh
MERRILLFRONT_MODE=demo CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 \
  cargo build --locked -p cli \
  --features market/synthetic-data,home-cost/synthetic-data \
  --bin finplan --bin finplan-tax --bin finplan-tpaw-preview
```

From the repository root of an approved clean export, run both components'
development checks:

```sh
python3 tools/check.py
```

The native gate runs formatting, clippy, Rust tests, and Python contract tests. It
supplies explicit application resources, limits build/test concurrency, and
rejects a checkout containing `config/household.yaml`. Export review is separate.

The live and replay scoring comparison uses a bounded two-year fixture with
accelerated mortality, preserving death, rollover, tax and overlay assertions.
The original full-lifetime diagnostic remains available explicitly:

```sh
MERRILLFRONT_LONG_PARITY=1 cargo test --locked --workspace \
  --features market/synthetic-data,home-cost/synthetic-data --test kernel_tax_parity
```

Run long diagnostics separately with resource limits. Passing the bounded gate
does not establish that the full-lifetime diagnostic passed.

## Invented planning demo

Create inputs and writable state outside both software installations. Supply the
companion broker's installed source and Python environment explicitly. Use new
output directories and a fresh demo roster base for each evaluation attempt;
never substitute reserved study futures.

```sh
uv run --locked python tools/demo/create.py \
  --destination /absolute/new/demo \
  --app-root /absolute/merrillfront \
  --binaries /absolute/merrillfront/target/debug \
  --python /absolute/merrillfront/.venv/bin/python \
  --broker-root /absolute/ibkr-transition \
  --broker-python /absolute/ibkr-transition/.venv/bin/python \
  --world-base 700000

uv run --locked python tools/runtime_launch.py \
  --config /absolute/new/demo/runtime.json
```

Input creation and runtime validation prepare the demo for offline commands.
Use `finplan --help` to list the available native commands. Keep the selected
inputs and executable stable until publication. Freeze the complete installation,
including coordinator modules, resources, dependencies and executables, before
rebuilding in parallel with a study. The demo uses an offline broker adapter and
invented observations.

## Installed private runtime

`tools/runtime_launch.py --config RUNTIME_JSON` validates an explicit runtime
configuration for CLI work. The JSON contains
`schema_version: 1` and an `environment` object. Core settings are:

| Setting | Location |
| --- | --- |
| `MERRILLFRONT_APP_ROOT` | Installed Python modules and reviewed resources |
| `MERRILLFRONT_BIN_DIR` | Compatible native executables |
| `MERRILLFRONT_PYTHON` | Installed Python environment's executable |
| `MERRILLFRONT_PLAN` | Selected plan outside software and writable state |
| `MERRILLFRONT_STATE_DIR` | Writable caches, jobs, receipts, and results |
| `MERRILLFRONT_MODE` | `private` or explicitly selected `demo` |
| `MERRILLFRONT_ENV_FILE` | Optional external connector credentials |

Planning recipes, lifecycle templates, policy space, observation mappings, native
search/evaluation settings, and broker configuration are explicit additional
inputs. Both consumers must select the same plan and report bundle. Mortality,
disability, and unemployment resources resolve from the selected installation or
explicit overrides, never from the binary's former build directory.

Private market builds require external `MERRILLFRONT_LICENSED_GFD_DIR`,
`MERRILLFRONT_MARKET_DATA_DIR`, and `MERRILLFRONT_HOUSING_DATA_DIR`. Licensed data
and resulting restricted build artifacts stay in the private environment.
`finplan runtime-info` identifies the compiled data profile. Synthetic binaries
refuse private mode. Prepared studies freeze `finplan export-calibration` from
the selected executable rather than consulting a source checkout.

Development also uses independently authored disability termination observations.
The restricted actuarial termination table stays external; a private installation
must explicitly provide its disability resource directory when that table is not
installed. Neither the clean exporter nor the benchmark packager accepts the
restricted market, housing, calibration or termination data paths. Benchmark
packaging requires the same complete per-file review as a clean source export.

Private validation is separate from development CI. In particular,
`tools/facts/check.py` accepts explicit plan, report, and notice locations; its
output stays private. A development commit does not deploy software. Release
promotion, compatible state snapshots, rollback, and remote access isolation
remain acceptance requirements of the migration epic. The [release-selection
tool](docs/release-selection.md) verifies immutable installations and records a
private-side selection without starting processes or changing household state.

The [offline pretrade command](docs/pretrade.md) checks supplied brokerage
baskets on the existing native books and returns execution receipts without
generating futures or placing orders.

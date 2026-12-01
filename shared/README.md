# Merrillfront

Merrillfront evaluates household plans and proposed opening trades with a shared
native simulator. Plan, Check, and Optimize consume the same published allocation,
continuation policy, accounting inputs, and evidence identities. The broker adapter
proposes executable baskets; it does not implement a separate household simulator.

Development uses reviewed software and independently invented inputs. Original
household inputs, historical studies, and licensed datasets remain in a separate
private environment. The [runtime boundary](docs/runtime-boundary.md) describes
the location contract and the remaining operational migration checks.

## Architecture

The Rust workspace owns typed financial state, events, cashflows, tax settlement,
market sampling, policy execution, and outcome scoring. Historical market blocks
are sampled into shared futures; candidate policies act on the state observable
at each simulated step. Evaluated actions and subsequent accounting produce goal
funding, consumption, shortfalls, and estate outcomes.

The Python coordinator prepares and binds inputs, schedules native evaluations,
checks evidence, and publishes one policy/basket together. It owns no alternative
tax or welfare formula. Confirmation futures remain separate from exploration.
Publication is revoked when household facts, choices, market inputs, or engine
identities change. Publication does not authorize order execution.

The React application presents three views:

- **Plan:** select the life paths that must remain possible and view their shared
  recommended policy.
- **Check:** compare spending continuations using that policy and opening basket.
- **Optimize:** inspect the allocation and executable trade proposal, or explicitly
  request a new native recommendation.

Software, source inputs, writable state, and credentials have separate locations.
The [runtime boundary](docs/runtime-boundary.md)
records the contract and remaining migration checks.

## Development dependencies

Use the versions in `rust-toolchain.toml`, `.python-version`, `.node-version`,
`Cargo.lock`, `uv.lock`, and `web/package-lock.json`. The companion broker checkout
has its own Python lock and environment.

```sh
uv sync --locked
npm --prefix web ci
```

If the pinned Node version is unavailable, the optional installer verifies its
official archive checksum and writes only the selected new directory:

```sh
python tools/migration/install_node.py --destination /absolute/new/node-runtime
```

Add that directory's `bin` to `PATH` for frontend commands.

## Synthetic build and gates

Development enables both synthetic data features. These generate independent
arithmetic market and housing observations; they never load licensed market data.
The real block-bootstrap, account, policy, and tax machinery remains in use.
These observations exercise software behavior and cannot support investment
recommendations.

```sh
MERRILLFRONT_MODE=demo CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 \
  cargo build --locked -p cli -p webserver \
  --features market/synthetic-data,home-cost/synthetic-data \
  --bin finplan --bin finplan-tax --bin merrillfront-web
npm --prefix web run build
```

From an approved clean export, run all development checks:

```sh
uv run --locked python tools/development_gate.py
```

The gate runs formatting, clippy, Rust tests, Python contract tests, and frontend
lint, types, tests, and build. It supplies explicit application resources, limits
build/test concurrency, and rejects a checkout containing `config/household.yaml`.
This tripwire is not a substitute for export review.

The routine kernel/oracle parity gate uses a bounded two-year fixture with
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

Open the loopback address printed by the server. Creating inputs or opening the
page does not start Monte Carlo. Optimize's recommendation button explicitly
starts the bounded native search. Keep the selected inputs and executable stable
until publication. Freeze the complete installation, including coordinator
modules, resources, dependencies and executables, before rebuilding in parallel
with a study. The demo cannot use the live broker transport or load a credential file.

## Installed private runtime

`tools/runtime_launch.py --config RUNTIME_JSON` validates an explicit runtime
configuration before starting the installed server. The JSON contains
`schema_version: 1` and an `environment` object. Core settings are:

| Setting | Location |
| --- | --- |
| `MERRILLFRONT_APP_ROOT` | Installed Python modules, frontend, and reviewed resources |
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

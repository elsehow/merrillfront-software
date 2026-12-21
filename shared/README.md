# Merrillfront

Merrillfront evaluates household plans and proposed opening trades with a shared
native simulator. The three programs a caller may use are in
[the interfaces](../docs/interfaces.md).

Development uses reviewed software and independently invented inputs. Original
household inputs, historical studies, and licensed datasets remain in a separate
private environment. The [runtime boundary](docs/runtime-boundary.md) describes
the location contract and the remaining operational migration checks.

## Architecture

The Rust workspace owns typed financial state, events, cashflows, tax settlement,
policy execution and the scheduled account ledger. The rebalancer and the
forecaster use the same accounting, simulation and scoring code.

The command-line programs are `finplan-tax`, `finplan-rebalance` (which also does
security classification, composition projection and review, and rebalance
warnings) and `finplan-tpaw-preview tpaw-preview` (approximate strategy comparisons). Each
reads one JSON request and prints one JSON result.

Software, source inputs, writable state, and credentials have separate locations.
The [runtime boundary](docs/runtime-boundary.md)
records the contract and remaining migration checks.

## Development dependencies

Use the versions in `rust-toolchain.toml` and `Cargo.lock`.

## Synthetic build and gates

Development enables the synthetic market-data feature. It generates independent
arithmetic market observations; it never loads licensed market data.
The real block-bootstrap, account, policy, and tax machinery remains in use.
These observations exercise software behavior and cannot support investment
recommendations.

```sh
CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 \
  cargo build --locked -p cli -p rebalance \
  --features market/synthetic-data \
  --bin finplan-tax --bin finplan-tpaw-preview --bin finplan-rebalance
```

From the repository root of an approved clean export, run the development checks:

```sh
python3 tools/check.py
```

The native gate runs formatting, clippy, the Rust tests, the proved Rust crates'
tests and the Lean build. It limits build/test concurrency and rejects a checkout
containing `config/household.yaml`. Export review is separate.

## Private market data

Private market builds require external `MERRILLFRONT_LICENSED_GFD_DIR` and
`MERRILLFRONT_MARKET_DATA_DIR`. Licensed data
and resulting restricted build artifacts stay in the private environment.
Mortality, disability, and unemployment resources resolve from the selected
installation or explicit overrides, never from the binary's former build
directory.

Development also uses independently authored disability termination observations.
The restricted actuarial termination table stays external; a private installation
must explicitly provide its disability resource directory when that table is not
installed. Neither the clean exporter nor the benchmark packager accepts the
restricted market, calibration or termination data paths. Benchmark
packaging requires the same complete per-file review as a clean source export.

Private validation is separate from development CI. A development commit does not deploy software. Release
promotion, compatible state snapshots, rollback, and remote access isolation
remain acceptance requirements of the migration epic.

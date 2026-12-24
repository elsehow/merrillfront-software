# Merrillfront

One Rust workspace holds the accounting, the tax law, the rebalancing rule and the
simulator. Its programs are listed in [the interfaces](../docs/interfaces.md);
each reads one JSON request and prints one JSON result.

## Development dependencies

Use the versions in `rust-toolchain.toml` and `Cargo.lock`.

## Build and check

```sh
CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 \
  cargo build --locked -p cli -p rebalance --bin finplan-tax --bin finplan-rebalance
```

From the repository root, run the development checks: formatting, clippy, the Rust
tests, the proved Rust crates' tests and the Lean build.

```sh
python3 tools/check.py
```

Licensed market data and what is built from it stay outside this repository.

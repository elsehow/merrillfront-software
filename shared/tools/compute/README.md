# Synthetic opening trade benchmark

From `shared`, pass the path to a synthetic-data build of `finplan` and
a new output directory outside the checkout.

```sh
cargo run --locked --offline --manifest-path tools/compute/Cargo.toml \
    --target-dir target/synthetic-benchmark -- \
    --binary "$FINPLAN" --output "$OUT" --paths 2 --workers 1 2
```

Repeat the command to resume an interrupted run. The runner checks the
saved configuration against the binaries and invented fixture. Use a
fresh directory when changing the runner, including when switching from
the former Python command. Keep previous runs for comparison.

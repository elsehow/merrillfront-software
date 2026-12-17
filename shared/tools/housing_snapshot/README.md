# Capture a housing snapshot

Run `tools/housing_snapshot/capture.sh` from `shared/` with `HOUSKI_API_KEY`
set to quote the Houski capture. Quote mode submits the count-phase requests
with `price_quote=true` and writes no dataset. The operator requires `curl`
and the pinned Rust toolchain.

An authorized operator can capture a vintage with
`tools/housing_snapshot/capture.sh --live --output /absolute/new-dataset`.
Live capture charges the vendor account. The destination must be new and
outside the software checkout. Keep `snapshot.toml` and `PROVENANCE.toml`
together. Select the external dataset with `MERRILLFRONT_HOUSING_DATA_DIR`
for the private build. The development gate tests the recipe and output
format with invented responses and does not connect to either data provider.

The capture uses exact bedroom strata and omits rows with fewer than 30
observations. Typed rent excludes detached houses because the vendor reports
per-unit estimates. Pooled counterfactual rent includes those units. The capture
checks the required median sanity bands before writing either file. It records
the latest StatCan rental CPI observation when available.

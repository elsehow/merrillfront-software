# Offline broker and reference readers

`mf-broker-import` reads broker reports and provider holdings from local files. New reviewed installations include the binary. Broker report and reference commands use a compatible importer. The shared tools use `MERRILLFRONT_BIN_DIR` if configured and otherwise discover a packaged `bin` directory or a build under the source checkout's Cargo target directory. The broker planner uses its explicitly configured `MERRILLFRONT_BIN_DIR`.

From `shared/`, build the reader with the locked development dependencies and invented market build:

```sh
cargo build --offline --locked -p mf-broker-import -p market --features market/synthetic-data
```

```sh
target/debug/mf-broker-import flex check /absolute/path/to/statement.xml
target/debug/mf-broker-import flex write /absolute/path/to/statement.xml /absolute/path/to/new-bundle
target/debug/mf-broker-import flex verify /absolute/path/to/new-bundle/2026-10-02.activity.json
target/debug/mf-broker-import portfolio /absolute/path/to/positions.csv /absolute/path/to/realized.csv
target/debug/mf-broker-import activity /absolute/path/to/realized.csv
target/debug/mf-broker-import activity-statement write /absolute/path/to/statement.csv /absolute/path/to/prior.positions.csv /absolute/path/to/exports
target/debug/mf-broker-import activity-statement verify /absolute/path/to/exports/2026-10-02.activity.json
target/debug/mf-broker-import reference ishares /absolute/path/to/holdings.xml
target/debug/mf-broker-import reference ishares-observations /absolute/path/to/holdings.xml
target/debug/mf-broker-import reference ishares-inventory /absolute/path/to/holdings.xml 2026-10-28
target/debug/mf-broker-import reference ishares-bridge /absolute/path/to/holdings.xml /absolute/path/to/enriched.csv
target/debug/mf-broker-import reference vanguard-bridge /absolute/path/to/primary.json /absolute/path/to/supplement.json "$primary_sha256" "$supplement_sha256"
```

Flex accepts one explicitly USD-base account for a year-to-date reporting period. It reconciles USD stock/ETF lots, broker short- and long-term gains, wash adjustments, corporate-action cash and USD/CAD balances. `write` creates a new dated bundle, while `verify` checks its hashes and reproduces the derivatives from the source XML. `derive` emits both derivatives and the audit in JSON. `security` aggregates verified open positions by broker contract ID. Neither command changes which statement the planning application uses.

`portfolio` reads Flex-derived pairs and older CSV pairs with their existing evidence rules. `activity` uses the same verifier to return the manifest path and verified audit for a realized export. A legacy CSV with no activity receipt returns `null`. The `activity-statement` commands normalize legacy detailed activity CSVs, carry forward adjusted holding dates from prior positions, and replay schema 1 evidence. The Python activity command forwards to the importer. Monetary amounts emitted by the Rust reader use decimal strings. The `reference` command supports `ishares`, `schwab`, and `vanguard` local exports. It preserves provider decimal tokens and reports the source date and SHA-256. A spreadsheet numeric cell appears as an object with a `decimal` string so text identifiers retain their original type. Reference consumers apply their own coverage and identity rules to these observations.

`ishares-observations` normalizes provider values as exact decimal strings. `ishares-inventory` emits the sealed USD inventory and binds it to the observation receipt. `ishares-bridge` compares original and enriched bytes from the same fund and date and records corroborated provider identifiers. The Python evidence command seals the observation and bridge reports for replay.

`vanguard-bridge` takes the expected SHA-256 of each retained export and emits the sealed v1 audit. It requires a unique same-date match that agrees on every supplied identifier. Dollar and share quantity comparisons use exact decimal arithmetic at the reported display precision. Reference files are limited to 32 MiB each. Vanguard bridge numeric observations support up to 256 input bytes and decimal exponents with magnitude up to 1024.

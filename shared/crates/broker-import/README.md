# Offline broker and reference readers

`mf-broker-import` reads broker reports and provider holdings from local files. It has no network or order interface. New reviewed installations include the binary. The existing Python commands use it when it is present in `MERRILLFRONT_BIN_DIR`. The iShares observation and bridge commands require a compatible importer. They also discover a packaged `bin` directory or the default source checkout's Cargo build when the variable is unset.

From `shared/`, build the reader with the locked development dependencies and invented market build:

```sh
cargo build --offline --locked -p mf-broker-import -p market --features market/synthetic-data
```

```sh
target/debug/mf-broker-import flex check /absolute/path/to/statement.xml
target/debug/mf-broker-import flex write /absolute/path/to/statement.xml /absolute/path/to/new-bundle
target/debug/mf-broker-import flex verify /absolute/path/to/new-bundle/2026-10-02.activity.json
target/debug/mf-broker-import portfolio /absolute/path/to/positions.csv /absolute/path/to/realized.csv
target/debug/mf-broker-import reference ishares /absolute/path/to/holdings.xml
target/debug/mf-broker-import reference ishares-observations /absolute/path/to/holdings.xml
target/debug/mf-broker-import reference ishares-bridge /absolute/path/to/holdings.xml /absolute/path/to/enriched.csv
```

Flex accepts one explicitly USD-base account for a year-to-date reporting period. It reconciles USD stock/ETF lots, broker short- and long-term gains, wash adjustments, corporate-action cash and USD/CAD balances. `write` creates a new dated bundle, while `verify` checks its hashes and reproduces the derivatives from the source XML. `derive` emits both derivatives and the audit in JSON. `security` aggregates verified open positions by broker contract ID. Neither command changes which statement the planning application uses.

`portfolio` reads Flex-derived pairs and older CSV pairs with their existing evidence rules. Legacy detailed activity CSV normalization and plan activation remain in the Python tooling. Monetary amounts emitted by the Rust reader use decimal strings. The `reference` command supports `ishares`, `schwab`, and `vanguard` local exports. It preserves provider decimal tokens and reports the source date and SHA-256. A spreadsheet numeric cell appears as an object with a `decimal` string so text identifiers retain their original type. Reference consumers apply their own coverage and identity rules to these observations.

`ishares-observations` normalizes provider values as exact decimal strings. `ishares-bridge` compares original and enriched bytes from the same fund and date and records only corroborated provider identifiers. The Python evidence command seals these reports with their content hashes for later replay and review.

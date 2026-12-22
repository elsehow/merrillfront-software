# Tax data examples

## Canadian payroll schedule

Edit `data/tax/ca/cpp_ei_2026.yaml` for newly verified rates and effective years.
The base row is the 2026 table. Later rows carry each unchanged parameter
forward. The projection applies exchange rates and table indices separately.
Annual contribution limits and the standard weekly benefit use the same
insurable earnings. Regular EI claims use the year of their monthly start.
Within-week and daily start rules are outside this monthly model.

From the shared workspace, generate the employee schedule and the marked
input block in `spec/Merrillfront/Law/Canada/Payroll.lean` with these commands.

```sh
cargo build --locked --workspace --features market/synthetic-data --example payroll_schedule
target/debug/examples/payroll_schedule
target/debug/examples/payroll_schedule --lean
```

Amounts in JSON are whole Canadian dollars and rates are parts per million.
The Lean block uses cents. Check the worked cases independently, including
the years on each side of the change, at and above the ceiling, with the
published rates and the rounding rule in EI Act s. 6(2). The gate compares
the marked block with the Rust export. It also checks independent payroll,
annual settlement and broker examples. Keep earlier years reproducible.

## Canadian and US income tax schedules

The bracket tables under `data/tax` contain nominal dollars and fractional
rates. They supply the annual assessment with its base figures and the dated
blocks in `spec/Merrillfront/Law/Canada/Rates.lean` and
`spec/Merrillfront/Law/US/Rates.lean`. The legal reasoning and worked
examples live alongside those blocks. `data/tax/PROVENANCE.toml` records the
sources and statutory references.

From `shared`, build the exporter and print the revised blocks.

```sh
cargo build --locked --offline -p tax --features market/synthetic-data --example tax_schedules
target/debug/examples/tax_schedules canada 2027
target/debug/examples/tax_schedules us 2027
```

Each vendored year has its own marked blocks. Replace them and review the
independent worked examples and Rust assessment tests against the cited
sources. The gate checks every year's blocks against the exporter. Projected indices, exchange rates and the
US senior deduction's enacted end are applied by the assessment adapter.

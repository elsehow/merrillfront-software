# Paired tax return benchmark

Run from `shared` with the locked toolchain and invented market data.

```sh
cargo run --release --locked --offline --features market/synthetic-data \
  -p tax --example one_name_bench
```

The example calls `tax::engine::one_name_with_baseline` for six invented single
and joint filings across 2026, 2028 and 2029. It covers income with and without
gains, carried losses, sub-cent values on both sides of the half-cent boundary,
and multiple exchange rates. It checks all four assessment fields and the
baseline tax against standalone returns and the reference SHA-256, including
each Decimal's sign and scale.

Each case reports medians of nine timing samples of 2,000 calls by default.
The first optional argument sets calls per sample. A second argument selects
one named case for timing while still verifying all six cases. CPU time comes
from Linux thread runtime accounting when available. Allocation counts come
from a separate batch and count allocation and reallocation requests. Bytes
are the sum of requested sizes, including the full size requested by a
reallocation. The allocator forwards requests to `System`.

## Zero-wage payroll change

One Linux run pinned both builds to the same CPU and used 5,000 calls per
sample. The two builds produced the same output fingerprint.

| Case | CPU ns/call before | CPU ns/call after | Requests/call before | Requests/call after | Bytes/call before | Bytes/call after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `single-gains` | 76,833 | 77,927 | 1,270 | 1,270 | 186,608 | 186,608 |
| `single-zero` | 40,435 | 41,010 | 641 | 641 | 94,568 | 94,568 |
| `joint-gains` | 143,854 | 101,337 | 2,456 | 1,316 | 336,592 | 190,672 |
| `joint-sub-cent` | 74,397 | 52,213 | 1,234 | 664 | 169,928 | 96,968 |
| `joint-zero` | 75,047 | 52,719 | 1,234 | 664 | 169,928 | 96,968 |
| `joint-losses` | 139,510 | 51,330 | 2,447 | 167 | 334,800 | 42,960 |

The single cases pay wages. In the joint cases, the spouse has zero wages,
and in `joint-losses` both filers have zero wages. A second pinned run at
3,000 calls per sample measured 30% lower CPU time for `joint-gains`, 63%
lower for `joint-losses`, and 2% higher for `single-zero`. Allocation counts
matched the first run.

## CPU sampling

After the example builds, run GNU `gprofng` from `shared`.

```sh
profile_dir=$(mktemp -d)
gprofng collect app -p hi -a off -o "$profile_dir/joint-gains.er" \
  target/release/examples/one_name_bench 30000 joint-gains
gprofng display text -functions "$profile_dir/joint-gains.er"
```

These are inclusive CPU sample shares from the original engine at `78f9957`.
Percentages overlap when one function calls another. The zero-wage profile had
fewer samples and gives a rougher split.

| Function | Single zero gains | Joint gains | Joint losses, zero wages |
| --- | ---: | ---: | ---: |
| `returns::year1_at` | 45% | 46% | 43% |
| `returns::assemble_from` | 27% | 33% | 41% |
| `canada::adjusted` | 50% | 60% | 56% |
| `canada::enhanced` | 40% | 49% | 53% |
| `canada::enhanced_schedule` | 17% | 24% | 34% |
| `RawVecInner::finish_grow` | 12% | 16% | 10% |
| `figures::canada_rates` | 11% | 2% | 2% |

`canada::enhanced` builds a three-band payroll schedule each time it runs.
Canadian net income and credit calculations repeatedly reach that path in both
return assembly phases, even when employment income is zero. `canada::credited`
also constructs two schedules each time it runs.

A heap trace of `joint-gains` attributed 76% of allocation events and 70% of
requested bytes to `canada::enhanced_schedule` on the original engine.

```sh
gprofng collect app -p off -H on -a off -o "$profile_dir/joint-heap.er" \
  target/release/examples/one_name_bench 10 joint-gains
gprofng display text -metrics i+%heapalloccnt:i+%heapallocbytes:name \
  -sort i+heapalloccnt -functions "$profile_dir/joint-heap.er"
```

Caching fixed Canadian table fields and reducing repeated threshold rounding
in the adapter saved one allocation request and 192 requested bytes per call.
Three pinned before-and-after cases showed about 2–4% lower process CPU time.
The experiment was reverted because the measured gain was small and the
allocation hotspot was in the shared tax assembly.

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
cargo build --locked --workspace --features market/synthetic-data,home-cost/synthetic-data --example payroll_schedule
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
target/debug/examples/tax_schedules canada
target/debug/examples/tax_schedules us
```

Replace the marked blocks and review the independent worked examples and
Rust assessment tests against the cited sources. The gate checks both
blocks against the exporter. Projected indices, exchange rates and the
US senior deduction's enacted end are applied by the assessment adapter.

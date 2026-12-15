# Numerical MILP solvers

`mf-milp` solves a sparse linear or mixed-integer problem with HiGHS and SCIP. It reads one JSON object from standard input and writes one JSON object to standard output.

## Build

Install CMake, a C/C++ toolchain, libclang, and the SCIP 10.0.2 headers and shared libraries. Set `SCIPOPTDIR` to the SCIP installation prefix and make sure its library directory is on the runtime library search path. On Linux, add the directory to `LD_LIBRARY_PATH` if needed. Cargo compiles HiGHS from the source packaged in `highs-sys`.

From `shared/solvers`, using the pinned toolchain and lockfile, run

```sh
cargo build --locked --release
cargo test --locked
```

Add `--offline` when the locked Cargo dependencies are already cached. The executable is `target/release/mf-milp` under this directory unless `CARGO_TARGET_DIR` is set.

For a reproducible offline Linux installation, cache the locked Rust dependencies with `cargo fetch --locked` before disconnecting. Provision the exact SCIP distribution and CMake and libclang locally, and then build from the reviewed checkout. A binary shipped beside its SCIP library can use a relative loader search path.

```sh
export SCIPOPTDIR=/absolute/path/to/scip-10.0.2
export RUSTFLAGS='-C link-arg=-Wl,--disable-new-dtags,-rpath,$ORIGIN'
cargo build --locked --offline --release
```

Install the solver beside `finplan-rebalance` and copy any SCIP shared libraries that the destination does not already provide. Use each library's runtime name, such as `libscip.so.10.0`, when placing it beside `mf-milp`. The Linux loader can check the dependency closure before transfer with `ldd`. Pass the built solver to the installation builder as `--solver-bin` and each adjacent library as a separate `--solver-library`. The installer compares the adapter's embedded Rust sources and lockfile with the reviewed export and runs a two-backend invented problem before sealing. Build the binary and libraries in a trusted environment. The comparison detects stale builds and does not authenticate third-party binaries. See [private release selection](../docs/release-selection.md).

From the repository root, `python3 tools/check.py` picks up `shared/solvers/target/release/mf-milp` when it is available. Set `SCIPOPTDIR` to build and test the locked standalone crate as part of the gate. If using a previously built runtime, set `MERRILLFRONT_SOLVER_BIN` to its absolute executable path before running the gate. The gate passes the selected solver to the Rust workspace checks and the broker tests. Set `CARGO_NET_OFFLINE=true` for a fully cached offline gate.

## Input

```json
{
  "variables": [
    {"lower": 0, "upper": 1, "integer": true, "objective": 4},
    {"lower": 0, "upper": 2, "objective": 1}
  ],
  "constraints": [
    {"upper": 3, "terms": [[0, 2], [1, 1]]}
  ],
  "sense": "maximize",
  "objective_offset": 0,
  "time_limit_seconds": 10,
  "node_limit": 1000,
  "absolute_gap": 0,
  "relative_gap": 0,
  "cross_check": true
}
```

Each variable defaults to continuous with zero objective coefficient. Missing or `null` bounds represent infinity. Each term contains the zero-based variable index and its coefficient. A row may list each nonzero variable once. The sense defaults to `minimize` and both gap limits and the objective offset default to zero. Time and node limits are optional and apply separately to each run. Both solvers use one thread and a fixed seed. SCIP runs by default. Set `cross_check` to `false` for a HiGHS-only solve.

Use finite coefficients with magnitudes above `1e-9` and finite bounds and costs with magnitudes below `1e20`. HiGHS accepts matrix coefficients up to `1e15` in magnitude and node limits up to `2147483647`. Such limits can be binding before the end of numerical optimization. For a pure LP, the MIP gap and node-limit settings do not govern the simplex solve.

## Output

The result has `highs` and `scip` members with fields `status`, `objective`, `bound`, `absolute_gap`, `relative_gap`, `nodes`, `values` and `message`. Status is `optimal`, `feasible`, `infeasible`, `unbounded`, `unknown` or `error`. `values` follows variable input order. An `unknown` result can still include a dual estimate from the solver. A stopped solve with an incumbent reports `feasible`, including when HiGHS reports a limit within a nonzero requested gap as optimal. An unavailable field is `null`. The message includes the native termination status or an error. When SCIP is skipped, it reports `unknown` and all remaining fields are `null`.

The `bound` is the numerical dual bound, a lower bound for minimization and an upper bound for maximization. The displayed relative gap is the absolute gap divided by the absolute incumbent objective. It is zero at a zero gap and `null` when the incumbent is zero and the gap is positive. Each solver applies its own native gap stopping rule. In particular SCIP computes the relative stopping gap with the smaller of the two absolute objective bounds and treats opposite signs as infinite gap.

The two solvers run independently. A recovered error from either solver leaves the other solver's result available. These are floating-point results, so callers should audit candidate variables and constraints in their original units before use.

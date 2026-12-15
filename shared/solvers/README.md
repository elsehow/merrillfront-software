# Numerical MILP solver

`mf-milp` solves sparse linear and mixed-integer models with HiGHS. It reads one JSON object from standard input and writes one object to standard output. The Rust rebalancer audits the solution against its original rows before and after rounding integers. A failed solve has no fallback.

## Production build

Install CMake, a C/C++ toolchain and libclang. Cargo compiles HiGHS from the sources packaged in `highs-sys`. From `shared/solvers`, use the pinned toolchain and lockfile.

```sh
cargo test --locked --release
cargo build --locked --release
```

The executable is `target/release/mf-milp` unless `CARGO_TARGET_DIR` is set. For an offline build, cache locked dependencies with `cargo fetch --locked` before disconnecting and add `--offline` to the build commands. The lockfile includes optional validation dependencies. Use `cargo tree --locked` to inspect the active build graph.

Install the solver beside `finplan-rebalance`. Check the dependency closure with `ldd` on Linux. Pass the binary as `--solver-bin` and any required runtime libraries as separate `--solver-library` arguments. The installer checks the embedded adapter sources and lockfile against the reviewed export and verifies the solution and bound of an invented integer problem. It rejects dual-engine responses and SCIP libraries. Build in a trusted environment. The comparison detects stale builds and cannot authenticate third-party binaries. See [private release selection](../docs/release-selection.md).

From the repository root, `python3 tools/check.py` tests and builds the locked solver unless `MERRILLFRONT_SOLVER_BIN` specifies an absolute prebuilt executable. It passes the selected runtime to the Rust workspace checks and broker tests.

## Independent validation

On a validation host with SCIP 10.0.2 headers and libraries, set `SCIPOPTDIR` to the installation prefix. On Linux run the following from `shared/solvers`.

```sh
export LD_LIBRARY_PATH="$SCIPOPTDIR/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cargo test --locked --release --features scip-validation
```

The repository gate adds this test stage when `SCIPOPTDIR` is set. Only the test harness can call SCIP. Both solvers must match known outcomes, including the exhaustive optimum for invented lot sales with a replacement ban. Different optimal assignments can have the same cost. The production binary always returns only HiGHS results.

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
  "relative_gap": 0
}
```

Each variable defaults to continuous with zero objective coefficient. Missing or `null` bounds represent infinity. Each term contains the zero-based variable index and its coefficient. A row may list each nonzero variable once. The sense defaults to `minimize` and both gap limits and the objective offset default to zero. Time and node limits are optional. HiGHS uses one thread and a fixed seed. Omit the retired `cross_check` field. An explicit `false` remains compatible. A request for `true` returns an error.

Use finite coefficients with magnitudes above `1e-9` and finite bounds and costs with magnitudes below `1e20`. HiGHS accepts matrix coefficients up to `1e15` in magnitude and node limits up to `2147483647`. Such limits can be binding before the end of numerical optimization. For a pure LP, the MIP gap and node-limit settings do not govern the simplex solve.

## Output

The result has a single `highs` member with fields `status`, `objective`, `bound`, `absolute_gap`, `relative_gap`, `nodes`, `values` and `message`. Status is `optimal`, `feasible`, `infeasible`, `unbounded`, `unknown` or `error`. `values` follows variable input order. An `unknown` result can still include a dual estimate from the solver. A stopped solve with an incumbent reports `feasible`, including when HiGHS reports a limit within a nonzero requested gap as optimal. An unavailable field is `null`. The message includes the native termination status or an error.

The `bound` is the numerical dual bound, a lower bound for minimization and an upper bound for maximization. The displayed relative gap is the absolute gap divided by the absolute incumbent objective. It is zero at a zero gap and `null` when the incumbent is zero and the gap is positive. HiGHS applies its native gap stopping rule. Audit candidate variables and constraints in their original units before use.

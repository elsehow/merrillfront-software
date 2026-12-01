//! `TpawStrategy` — selective port of `bengmathew/tpaw`'s withdrawal +
//! allocation math.
//!
//! ## Vocabulary mapping (load-bearing)
//!
//! Our user-facing names follow the Python alpha (`merrillfront` Python
//! tree on `main`, see plan.py + report.py just before commit 8455f04).
//! They differ from upstream TPAW's terminology:
//!
//! | Concept                          | Upstream TPAW     | Ours (Rust)     |
//! |----------------------------------|-------------------|-----------------|
//! | Must-spend (fixed)               | `essential`       | `essential`     |
//! | Cuttable wants (wealth-scaled)   | `discretionary`   | **`flexible`**  |
//! | Policy bonus (NPV-scan leftover) | `general`         | **`discretionary`** |
//! | Sum of all three                 | `total` (derived) | `total` (derived) |
//!
//! **It's a swap-plus-rename:** what TPAW calls `discretionary` we call
//! `flexible`; what TPAW calls `general` we call `discretionary`. When
//! reading ported code, mentally translate at the cross-check boundary;
//! when writing user-facing output, use ours. Cross-check tests use
//! upstream names for upstream-API arguments and ours for our types — the
//! conversion is explicit and reviewable.
//!
//! ## Module layout
//!
//! - `mertons` — Merton's stock-allocation formula (pure scalar math)
//! - `precompute` — backward-NPV scan + per-month Merton + spending tilt
//! - `single_month` — per-turn integration into one outcome (consumes
//!   `crate::withdrawal::common` primitives + emits
//!   `crate::withdrawal::result::MonthResult`)
//! - `strategy` — `TpawStrategy` struct + `Strategy::init_path` impl
//!
//! Shared (strategy-agnostic) drain primitives + result records live in
//! `crate::withdrawal`. See [`crate::withdrawal`].
//!
//! ## Upstream provenance
//!
//! `~/Projects/tpaw/src/lib/simulate/run/` — `mertons_formula.rs`,
//! `tpaw_precompute.rs`, `run_tpaw.rs`. The port is file-aligned: each
//! upstream file maps to one of ours with the same function shapes
//! but our naming conventions. Per-file upstream SHA pinning lives in
//! `SYNC.md`. Shared-primitive provenance lives in `../withdrawal/SYNC.md`.

pub mod cashflow;
pub mod mertons;
pub mod optimizable;
pub mod precompute;
pub mod single_month;
pub mod spending_policy;
pub mod strategy;

pub use cashflow::TpawCashflowProjection;
pub use optimizable::TpawParams;
pub use strategy::{TpawConfig, TpawError, TpawPathState, TpawStrategy};

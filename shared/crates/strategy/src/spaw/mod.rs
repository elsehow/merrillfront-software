//! `SpawStrategy` — Static-Plus-Adjustment Withdrawal. Selective port
//! of upstream `bengmathew/tpaw`'s SPAW family.
//!
//! ## Module layout
//!
//! - `precompute` — backward-NPV scan with fixed per-month allocation
//!   and input spending-tilt schedule (SPAW takes spending_tilt as an
//!   input, unlike TPAW which derives it via Merton)
//!
//! Shared (strategy-agnostic) drain primitives + result records live in
//! `crate::withdrawal`. See [`crate::withdrawal`].
//!
//! ## Vocabulary swap
//!
//! Upstream's `discretionary` (bucket name) is our `flexible`; upstream's
//! `general` is our `discretionary`. Applied throughout this module's
//! types, args, and local variables. Cross-check tests translate
//! explicitly at the port boundary. See `SYNC.md`.
//!
//! ## Upstream provenance
//!
//! `~/Projects/tpaw/src/lib/simulate/run/` — `spaw_precompute.rs`,
//! `run_spaw.rs`. Per-file upstream SHA pinning lives in `SYNC.md`.
//! Shared-primitive provenance lives in `../withdrawal/SYNC.md`.

pub mod cashflow;
pub mod optimizable;
pub mod precompute;
pub mod single_month;
pub mod strategy;

pub use cashflow::SpawCashflowProjection;
pub use optimizable::SpawParams;
pub use strategy::{SpawConfig, SpawError, SpawPathState, SpawStrategy};

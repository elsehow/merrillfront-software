//! Workspace-wide TEST FIXTURE crate (h61hjy) — dev-dependency only.
//!
//! Seeded from `scoring/tests/common/mod.rs` (the shared harness for the
//! whole-pipeline hazard/intervention integration tests, bead rygi/gr9g):
//! constants, time helpers, household builders, flat-market series, hazard
//! toggles + canonical-chain construction, TPAW/SPAW strategy builders, the
//! `StaticWithdrawalStrategy` test double, forced-death samplers, the large-N
//! runner, and stats helpers. Consumed as a `[dev-dependencies]` entry by
//! scoring / strategy (and opportunistically others); it must NEVER appear in
//! a production (`--edges normal`) dependency graph.
//!
//! Keep the fixtures here general and parameterized; keep property assertions
//! and genuinely scenario-specific setup in the test files. Back-pointer:
//! `docs/architecture/2026-05-10-rust-monorepo-design.md` (testing discipline);
//! crate docs in `crates/testkit/README.md`.

pub mod audit;
pub mod cad;
pub mod chains;
pub mod households;
pub mod interventions;
pub mod log_builders;
pub mod market_fixtures;
pub mod mortality;
pub mod plan_builder;
pub mod run;
pub mod samplers;
pub mod stats;
pub mod strategies;
pub mod time;
pub mod trial;
pub mod view;

pub use audit::*;
pub use cad::*;
pub use chains::*;
pub use households::*;
pub use interventions::*;
pub use log_builders::*;
pub use market_fixtures::*;
pub use mortality::*;
pub use plan_builder::*;
pub use run::*;
pub use samplers::*;
pub use stats::*;
pub use strategies::*;
pub use time::*;
pub use trial::*;
pub use view::*;

// Leaf literal helpers (ADR 0112). `ymd` is NOT re-exported here — testkit's
// tuple-taking [`log_builders::ymd`] wraps it for the `(y, m, d)` DOB consts.
pub use test_support::{cad, dec, median, quantile, usd};

// ============================================================================
// Constants (the scoring hazard/intervention harness defaults)
// ============================================================================

/// Horizon in months (10 years). Long enough that forced hazards bite and the
/// large-N medians stabilize; short enough to keep the matrix fast.
/// `build_tpaw` / `build_spaw` / `build_*_retired`, `run_policy`, and
/// `horizon_turns` are hard-bound to this constant (and `START`); tests running
/// a different horizon must use the parameterized `tpaw_with` / `spaw_with`
/// cores instead.
pub const HORIZON: usize = 120;
/// Seed count — `>= 128` per the bead so median bequest / `ess_es` are stable
/// (NOT mean-over-5; this sidesteps the z4d4 golden fragility).
pub const N_SEEDS: u64 = 128;
/// Horizon start (2026-01).
pub const START: (i32, u32) = (2026, 1);
/// Monthly salary for the salaried earner, USD.
pub const SALARY: i64 = 10_000;
/// Initial portfolio balance, USD.
pub const INITIAL_BALANCE: f64 = 500_000.0;
/// Stock fraction of the initial portfolio.
pub const STOCK_FRACTION: f64 = 0.6;
/// Small fixed monthly essential the strategies withdraw (frozen under the
/// income-only seam). Below the salary so income accumulates into wealth.
pub const ESSENTIAL: f64 = 2_000.0;

// `run_experiment` scoring knob — the same value the scoring integration test
// uses (so the harness scores paths identically to production callers). The
// EU-FR / ICU knobs were retired with the objective param cascade (ADR 0082).
pub const TAIL_ALPHA: f64 = 0.10;

/// Default base household essential, USD/mo, for the income-dependent (retired)
/// fixture. Below the salary so the inert household funds it from income +
/// builds a small surplus, but income loss (disability/unemployment) pushes the
/// realized essential withdrawal below the target → essential shortfall.
pub const BASE_ESSENTIAL: i64 = 8_000;

/// The FX level for the non-parity arm (USD per CAD). A clear departure from
/// parity so the tax/FTC conversion delta is material; constant across the
/// horizon (the debit==report regime — see `score.rs`
/// `full_path_debit_equals_report_under_non_parity_fx`).
pub const NON_PARITY_FX: f64 = 1.35;

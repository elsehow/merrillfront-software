//! `crates/scoring/` — per-path scoring.
//!
//! Score function + PathScore. Strategy-agnostic; preference-driven.
//!
//! See `docs/architecture/decisions/0009-scoring-layer.md` for the layering
//! rationale.

pub mod housing_path;
pub mod housing_quality;
pub mod score;
pub mod spending_budget;
pub mod trade_value;
pub mod utility;

pub use score::{
    MonthlyProfile, PathScore, lived_months, monthly_profile_from_view, nw_snapshot_month,
    score_path,
};
pub use utility::crra_utility;

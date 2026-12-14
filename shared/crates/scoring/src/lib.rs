//! `crates/scoring/` — Phase 3 scoring layer.
//!
//! Score function + PathScore + R-U 2002 Expected Shortfall + PolicyScore
//! + run_experiment. Strategy-agnostic; preference-driven.
//!
//! See `docs/architecture/decisions/0009-scoring-layer.md` for the
//! Policy / Score / PolicyScore layering rationale, and
//! `docs/plans/2026-05-13-phase-3-design.md` for the design spec.

pub mod beneficiary;
pub mod expected_shortfall;
pub mod housing_path;
pub mod housing_quality;
pub mod policy_score;
pub mod profile_output;
pub mod run_experiment;
pub mod score;
pub mod spending_budget;
mod stats;
pub mod trade_value;
pub mod utility;

pub use beneficiary::{BeneficiaryTargets, DonorGifts};
pub use expected_shortfall::expected_shortfall;
pub use policy_score::{PolicyScore, aggregate};
pub use profile_output::{
    MonthlyProfileRow, PerPathProfileRow, SpendingNullYear, aggregate_monthly_profiles,
    aggregate_spending_null, per_path_profile_rows, write_monthly_profile_csv,
    write_per_path_monthly_csv,
};
pub use run_experiment::{
    Scored, run_experiment, run_experiment_with_paths, run_experiment_with_rewriter,
};
pub use score::{
    MonthlyProfile, PathScore, lived_months, monthly_profile_from_view, nw_snapshot_month,
    score_path,
};
pub use utility::crra_utility;

//! `crates/scoring/` — Phase 3 scoring layer.
//!
//! Score function + PathScore + R-U 2002 Expected Shortfall + PolicyScore
//! + run_experiment. Strategy-agnostic; preference-driven.
//!
//! See `docs/architecture/decisions/0009-scoring-layer.md` for the
//! Policy / Score / PolicyScore layering rationale, and
//! `docs/plans/2026-05-13-phase-3-design.md` for the design spec.

pub mod admissibility;
pub mod beneficiary;
pub mod expected_shortfall;
pub mod goal;
pub mod goal_funding;
pub mod goal_utility;
pub mod household_decision;
pub mod housing_path;
pub mod policy_score;
pub mod profile_output;
pub mod run_experiment;
pub mod score;
pub mod spending_budget;
mod stats;
pub mod trade_value;
pub mod utility;

pub use admissibility::AdmissibilityGate;
pub use beneficiary::{BeneficiaryTargets, DonorGifts};
pub use expected_shortfall::expected_shortfall;
pub use goal::{
    Goal, GoalId, GoalScoreStat, GoalUnit, NativeScore, PairedScores, PeriodFunding,
    aggregate_scores, co_optimal, co_optimal_in_family, first_discriminating_goal, leximin_compare,
};
pub use goal_funding::{
    GoalBindingPlan, GoalDemand, GoalLifecycle, GoalPlan, GoalSpendingNull, GoalSpendingNullYear,
    GoalYearFunding, PathGoalFunding, aggregate_goal_spending_null, all_paths,
    goal_evidence_for_path, goal_funding_by_year_for_path, goal_funding_details_from_monthly,
    goal_funding_for_path, goal_funding_from_monthly, goal_plans_from_specs, goal_scorecard,
    goal_scores_for_path, planned_flex_demand_by_priority,
};
pub use policy_score::{PolicyScore, aggregate};
pub use profile_output::{
    MonthlyProfileRow, PerPathProfileRow, SpendingNullYear, aggregate_monthly_profiles,
    aggregate_spending_null, per_path_profile_rows, write_monthly_profile_csv,
    write_per_path_monthly_csv,
};
pub use run_experiment::{
    run_experiment, run_experiment_kernel, run_experiment_kernel_with_rewriter,
    run_experiment_with_paths, run_experiment_with_rewriter,
};
pub use score::{
    MonthlyProfile, PathScore, lived_months, monthly_profile_from_view, nw_snapshot_month,
    score_path,
};
pub use utility::crra_utility;

pub use household_decision::{
    DECISION_FRAMEWORK, DecisionReason, HouseholdComparison, compare_household,
    compare_household_in_family, paired_moments,
};

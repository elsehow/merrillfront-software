//! Shared spending-policy decision for preview and the detailed strategy.
//! Accounting and return application remain the evaluator's responsibility.

pub(super) fn planned_ceiling(
    flexible_budget: f64,
    flexible_withdrawal: f64,
    ceiling: Option<f64>,
) -> f64 {
    let top_up = (flexible_budget - flexible_withdrawal).max(0.0);
    ceiling.map_or(top_up, |v| v.min(top_up))
}

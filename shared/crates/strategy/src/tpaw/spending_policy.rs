//! Shared spending-policy decision for preview and the detailed strategy.
//! Accounting and return application remain the evaluator's responsibility.
use super::single_month::TpawRunParams;
use crate::withdrawal::result::SingleMonthOutcomePublic;

/// Retain surplus above the scheduled flexible budget while permitting the
/// ordinary TPAW allowance to top up a flexible funding shortfall. The ceiling
/// must enter the native month calculation BEFORE allocation/returns; clipping
/// an already-computed withdrawal would make the accounting inconsistent.
pub fn spending_decision(
    planned: bool,
    flexible_budget: f64,
    params: &TpawRunParams,
    mut run: impl FnMut(&TpawRunParams) -> SingleMonthOutcomePublic,
) -> SingleMonthOutcomePublic {
    let allowance = run(params);
    if !planned {
        return allowance;
    }
    run(&TpawRunParams {
        withdrawal_start_month: params.withdrawal_start_month,
        discretionary_spending_ceiling: Some(planned_ceiling(
            flexible_budget,
            allowance.month_result.withdrawals_flexible,
            params.discretionary_spending_ceiling,
        )),
        discretionary_spending_floor: params.discretionary_spending_floor,
        funding_rule: params.funding_rule,
    })
}

pub(super) fn planned_ceiling(
    flexible_budget: f64,
    flexible_withdrawal: f64,
    ceiling: Option<f64>,
) -> f64 {
    let top_up = (flexible_budget - flexible_withdrawal).max(0.0);
    ceiling.map_or(top_up, |v| v.min(top_up))
}

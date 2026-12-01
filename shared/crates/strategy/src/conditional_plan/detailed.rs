//! Translate shared conditional-policy decisions into the detailed engine's
//! typed actions. The caller supplies spendable wealth and the corresponding
//! eligible account book; reserved accounts/tax cash cannot be silently added.
//! This is a policy adapter, not a second projection, tax model, or new strategy.
use super::{
    PolicyError,
    schedule::{Schedule, State},
};
use domain::currency::{Currency, USD};
use sim::PortfolioState;
use sim::action::{Action, AllocationDecision, WithdrawalDecision};
use std::collections::BTreeMap;

pub fn actions(
    policy: &Schedule<'_>,
    state: &mut State,
    month: usize,
    spendable: &PortfolioState,
    planned: bool,
) -> Result<Vec<Action>, PolicyError> {
    if policy.has_housing() {
        return Err(PolicyError(
            "housing forecasts require a native capital/consumption adapter",
        ));
    }
    if !spendable.spendable_balance().is_finite() || spendable.spendable_balance() < 0.0 {
        return Err(PolicyError("invalid decision month or spendable balance"));
    }
    // Decisions must precede the month's sampled returns. Forecast inputs,
    // realized wealth and the resolved fork are sufficient; tests verify this
    // agrees with the preview under arbitrary subsequent returns.
    let d = policy.step(
        state,
        month,
        spendable.spendable_balance(),
        0.0,
        0.0,
        planned,
    )?;
    Ok(actions_from_step(
        d.outcome.month_result,
        spendable,
        d.forecast.income[month].max(0.0),
    ))
}

/// Only accounting adapters may choose the income offset: it must be the
/// income the native portfolio fold will credit, not a net-tax forecast.
pub(super) fn actions_from_step(
    w: crate::withdrawal::result::MonthResult,
    spendable: &PortfolioState,
    ledger_income: f64,
) -> Vec<Action> {
    let amount = Currency::<USD>::from_f64_retain;
    let essential = amount(w.withdrawals_essential);
    let flexible = amount(w.withdrawals_flexible);
    let discretionary = amount(w.withdrawals_discretionary);
    let attribution = sim::account_routing::proportional_by_balance(
        spendable,
        essential + flexible + discretionary,
    );
    vec![
        Action::Withdrawal(
            WithdrawalDecision::new(essential, flexible, discretionary, attribution)
                .with_prescribed_discretionary(amount(w.prescribed_discretionary))
                .with_income_offset(amount(ledger_income)),
        ),
        Action::Allocation(AllocationDecision {
            stock_fraction: w.after_withdrawals_allocation_savings_portfolio,
            per_account: BTreeMap::new(),
        }),
    ]
}

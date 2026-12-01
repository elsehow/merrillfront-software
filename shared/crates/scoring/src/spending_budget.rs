//! Opening-month spending from the completed native ledger, in today's USD.
//! No policy is re-solved here; housing capital costs remain scheduled cash
//! requirements and are not relabeled as recurring consumption.
//! Each observation belongs to its sampled path. If opening-month world facts
//! differ, consumers must retain that variation rather than present one path's
//! budget as a deterministic quote for the current household.
use cashflow::{MfnWindow, YearMonth};
use serde::{Deserialize, Serialize};
use sim::{action::WithdrawalDecision, housing_accounting::HousingReceipt, view::SimView};

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
pub struct OpeningBudget {
    pub essential_target_usd: f64,
    pub flexible_target_usd: f64,
    pub essential_funded_usd: f64,
    pub flexible_funded_usd: f64,
    pub discretionary_funded_usd: f64,
    pub current_targets_funded: bool,
    /// None when scheduled costs are not funded. This is the opening month's
    /// extra only, not a perpetual allowance or an annualized recurring budget.
    pub extra_after_scheduled_usd: Option<f64>,
}

fn budget(essential: f64, flexible: f64, paid: &WithdrawalDecision) -> OpeningBudget {
    let essential_funded_usd = paid.essential.to_f64_lossy();
    let flexible_funded_usd = paid.flexible.to_f64_lossy();
    let discretionary_funded_usd = paid.discretionary.to_f64_lossy();
    let available = flexible_funded_usd + discretionary_funded_usd;
    // Monetary reporting tolerance only; not a materiality or preference band.
    let current_targets_funded =
        essential_funded_usd + 0.01 >= essential && available + 0.01 >= flexible;
    OpeningBudget {
        essential_target_usd: essential,
        flexible_target_usd: flexible,
        essential_funded_usd,
        flexible_funded_usd,
        discretionary_funded_usd,
        current_targets_funded,
        extra_after_scheduled_usd: current_targets_funded.then_some((available - flexible).max(0.)),
    }
}

pub(crate) fn observe(
    view: &SimView<'_>,
    cap: u32,
    paid: Option<&WithdrawalDecision>,
    housing: Option<&HousingReceipt>,
) -> Option<OpeningBudget> {
    if cap == 0 {
        return None;
    }
    let paid = paid?;
    let (essential, flexible) = if let Some(receipt) = housing {
        let observation = receipt.observation.as_ref()?;
        // Old housing receipts cannot establish a post-choice flexible target.
        (
            observation.essential_demand_usd,
            observation.flexible_demand_usd?,
        )
    } else {
        let origin = YearMonth::from_date(view.horizon().start_at.date());
        let window = MfnWindow::from_origin(origin, 1);
        let cashflow = view.cashflow_scored();
        (
            cashflow.essential_per_month(window)[0],
            cashflow.flex_per_month(window)[0],
        )
    };
    Some(budget(essential, flexible, paid))
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{Currency, USD};
    fn paid(essential: f64, flexible: f64, extra: f64) -> WithdrawalDecision {
        WithdrawalDecision::new(
            Currency::<USD>::from_f64_retain(essential),
            Currency::<USD>::from_f64_retain(flexible),
            Currency::<USD>::from_f64_retain(extra),
            Default::default(),
        )
    }
    #[test]
    fn extra_requires_all_scheduled_costs_including_unnamed_flexible_spending() {
        let funded = budget(100., 50., &paid(100., 40., 20.));
        assert_eq!(funded.extra_after_scheduled_usd, Some(10.));
        assert_eq!(
            budget(101., 50., &paid(100., 40., 20.)).extra_after_scheduled_usd,
            None
        );
        assert_eq!(
            budget(100., 61., &paid(100., 40., 20.)).extra_after_scheduled_usd,
            None
        );
        assert_eq!(
            budget(100., 50., &paid(100., 50., 0.)).extra_after_scheduled_usd,
            Some(0.)
        );
    }
}

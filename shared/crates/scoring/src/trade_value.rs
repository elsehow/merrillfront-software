//! A path's household outcomes.
//!
//! Each path reports what happened on it, in real dollars: the essential
//! spending left unpaid, the flexible spending paid against its budget, and
//! the wealth at the end. It adds no utility, weight or goal and compares no
//! decisions: any comparison of two decisions on the same paths is left, with
//! these numbers, for a person to weigh.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use sim::view::SimView;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Observation {
    pub lifespan_months: u32,
    /// Essential spending left unpaid over the lived months, real USD.
    pub essential_shortfall_usd: f64,
    /// The flexible budget over the lived months, real USD.
    pub flexible_planned_usd: f64,
    /// Flexible spending paid toward that budget: each month, what was paid
    /// or the month's budget, whichever is less.
    pub flexible_paid_usd: f64,
    /// Wealth at the end of the household's life (or the horizon), after the
    /// final taxes, home equity included, real USD.
    pub terminal_wealth_usd: f64,
    #[serde(default)]
    pub opening_budget: Option<crate::spending_budget::OpeningBudget>,
    #[serde(default)]
    pub details: Details,
    /// Occupied monthly housing characteristics.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub housing_periods: Option<Vec<crate::housing_quality::Period>>,
}

impl Observation {
    pub fn with_housing_quality(
        mut self,
        view: &SimView<'_>,
        catalogue: Option<&[crate::housing_quality::Choice]>,
    ) -> Self {
        self.housing_periods = crate::housing_path::utility_periods(view, catalogue);
        self
    }

    /// The share of the flexible budget paid. A path that budgeted nothing
    /// was short of nothing: its fraction is one.
    pub fn flexible_paid_fraction(&self) -> f64 {
        if self.flexible_planned_usd > 0.0 {
            self.flexible_paid_usd / self.flexible_planned_usd
        } else {
            1.0
        }
    }
}

#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Details {
    /// Complete monthly inputs to the essential shortfall.
    pub essential_periods: Option<Vec<crate::score::EssentialPeriod>>,
    /// Monthly assessments/payments/refunds remain an explicit reporting gap.
    pub tax_periods: Option<serde_json::Value>,
}

/// Read a completed path. Taxes and trading costs have already reduced what
/// the native engine paid and what is left at the end.
pub fn observe(view: &SimView<'_>) -> Result<Observation> {
    ensure!(
        !view
            .log()
            .iter()
            .any(|e| e.variant == "Action::SetHousingPosition"),
        "legacy housing positions lack funded housing/service receipts"
    );
    let (score, essential_periods) = crate::score::score_path_with_essentials(view);
    let spent = view.collect_withdrawals_by_month();
    let mut housing = vec![None; spent.len()];
    for env in view
        .log()
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
    {
        ensure!(
            env.occurred_at >= view.horizon().start_at,
            "housing receipt predates the path"
        );
        let m = env.occurred_at.months_since(view.horizon().start_at) as usize;
        ensure!(
            m < housing.len() && housing[m].is_none(),
            "duplicate or out-of-range housing receipt"
        );
        housing[m] = Some(sim::housing_accounting::decode(env)?);
    }
    ensure!(
        view.portfolio().state().housing().is_none() || housing.iter().any(Option::is_some),
        "owned home lacks native housing cash accounting"
    );
    check_housing_receipts(&spent, &housing)?;
    let (flexible_planned_usd, flexible_paid_usd) =
        crate::score::monthly_profile_from_view(view).flexible_planned_and_paid();
    let cap = score.lifespan_months as usize;
    let complete = cap <= spent.len() && spent[..cap].iter().all(Option::is_some);
    Ok(Observation {
        lifespan_months: score.lifespan_months,
        essential_shortfall_usd: score.essential_shortfall,
        flexible_planned_usd,
        flexible_paid_usd,
        terminal_wealth_usd: score.terminal_wealth,
        opening_budget: crate::spending_budget::observe(
            view,
            score.lifespan_months,
            spent.first().and_then(Option::as_ref),
            housing.first().and_then(Option::as_ref),
        ),
        details: Details {
            essential_periods: complete.then_some(essential_periods),
            ..Details::default()
        },
        housing_periods: None,
    })
}

/// An outstanding house or loan requires a receipt every month, and a
/// receipt requires the month's account withdrawal; legacy scheduled balances
/// cannot fill gaps.
fn check_housing_receipts(
    spent: &[Option<sim::action::WithdrawalDecision>],
    housing: &[Option<sim::housing_accounting::HousingReceipt>],
) -> Result<()> {
    ensure!(
        spent.len() == housing.len(),
        "different housing/spending horizons"
    );
    let mut outstanding = false;
    for (w, h) in spent.iter().zip(housing) {
        match (w, h) {
            (Some(_), Some(h)) => {
                ensure!(
                    [h.cash_cost_usd, h.service_usd]
                        .iter()
                        .all(|v| v.is_finite() && *v >= 0.0),
                    "invalid housing receipt"
                );
                outstanding = h.home_value_cad > 0.0
                    || h.mortgage_balance_cad > 0.0
                    || h.unpaid_costs_cad > 0.0;
            }
            (Some(_), None) => ensure!(!outstanding, "missing monthly housing/service receipt"),
            (None, Some(_)) => anyhow::bail!("housing receipt lacks an account withdrawal"),
            (None, None) => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::Currency;
    use sim::{action::WithdrawalDecision, housing_accounting::HousingReceipt};

    fn receipt() -> HousingReceipt {
        HousingReceipt {
            valuation: None,
            cash_cost_usd: 101.,
            sale_proceeds_usd: 0.,
            service_usd: 200.,
            home_value_cad: 1000.,
            mortgage_balance_cad: 800.,
            unpaid_costs_cad: 0.,
            observation: None,
            sales: vec![],
            acquisitions: vec![],
            sale_tax: vec![],
        }
    }

    #[test]
    fn ownership_requires_contiguous_receipts() {
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(100.),
            Currency::zero(),
            Currency::zero(),
        );
        let mut h = receipt();
        // $101 of cash costs against $100 paid: the accounts could not pay it
        // all. The month is still read; the shortfall shows in essentials.
        assert!(check_housing_receipts(&[Some(w.clone())], &[Some(h.clone())]).is_ok());
        assert!(
            check_housing_receipts(
                &[Some(w.clone()), Some(w.clone())],
                &[Some(h.clone()), None]
            )
            .is_err()
        );
        assert!(check_housing_receipts(&[None], &[Some(h.clone())]).is_err());
        h.home_value_cad = 0.;
        h.mortgage_balance_cad = 0.;
        assert!(check_housing_receipts(&[Some(w.clone()), Some(w)], &[Some(h), None]).is_ok());
    }

    fn obs(shortfall: f64, paid: f64, wealth: f64) -> Observation {
        Observation {
            lifespan_months: 600,
            essential_shortfall_usd: shortfall,
            flexible_planned_usd: 1000.0,
            flexible_paid_usd: paid,
            terminal_wealth_usd: wealth,
            opening_budget: None,
            details: Details::default(),
            housing_periods: None,
        }
    }

    #[test]
    fn a_path_without_a_flexible_budget_was_short_of_nothing() {
        let mut o = obs(0., 0., 0.);
        o.flexible_planned_usd = 0.;
        assert_eq!(o.flexible_paid_fraction(), 1.0);
    }
}

use strategy::conditional_plan::{Assumptions, Forecast, ForecastPolicy};

fn forecast(later_cost: f64) -> Forecast {
    let mut f = Forecast {
        income: vec![1000.; 120],
        essential: vec![1000.; 120],
        flexible: vec![500.; 120],
    };
    f.essential[60] = later_cost;
    f
}
fn prepared(f: Forecast) -> ForecastPolicy {
    ForecastPolicy::new(
        f,
        500_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap()
}

#[test]
fn observed_budget_and_forecast_revisions_keep_the_original_anchor() {
    let p = prepared(forecast(1000.));
    let f = p.forecast();
    let observed = strategy::conditional_plan::CurrentBudget {
        income: f.income[40],
        essential: f.essential[40],
        flexible: f.flexible[40],
    };
    let ordinary = p.step(40, 250_000., 0., 0., false).month_result;
    let actual = p
        .step_observed(40, 250_000., 0., 0., false, observed)
        .month_result;
    assert_eq!(actual.withdrawals_total, ordinary.withdrawals_total);
    assert_eq!(
        actual.after_withdrawals_allocation_savings_portfolio,
        ordinary.after_withdrawals_allocation_savings_portfolio
    );
    let revised = p.revised(f.clone()).unwrap();
    assert_eq!(
        revised
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
    // Altering an already-past entry may alter a freshly computed expected
    // trajectory, but cannot rewrite the anchor of this existing policy.
    let mut history = f.clone();
    history.essential[0] = 300_000.;
    let revised = p.revised(history.clone()).unwrap();
    assert_eq!(
        revised
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
    let reset = prepared(history);
    assert_ne!(
        reset
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
}

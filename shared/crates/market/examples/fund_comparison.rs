//! Offline observed-fund/Treasury-proxy comparison through the native loaders.
//! JSON on stdin: daily fund_prices, daily par_yields, ladder spec, and named
//! windows {name: {start: "YYYY-MM", end: "YYYY-MM"}}. No automatic window choice.
use market::historical::{
    bond_ladder::{
        DailyParYields, LadderSpec, historical_income_fund, historical_ladder, month_end_curves,
    },
    fund_comparison::{compare_income_fund, compare_income_fund_calendar_cash, compare_ladder},
    fund_history::{DailyFundPrice, observed_months},
};
use serde::Deserialize;
use std::{collections::BTreeMap, io::Read};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Window {
    start: domain::YearMonth,
    end: domain::YearMonth,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    fund_prices: Vec<DailyFundPrice>,
    par_yields: Vec<DailyParYields>,
    spec: LadderSpec,
    windows: BTreeMap<String, Window>,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let request: Request = serde_json::from_str(&input)?;
    if request.windows.is_empty() || request.windows.keys().any(|s| s.trim().is_empty()) {
        return Err("named comparison windows are required".into());
    }
    let observed = observed_months(&request.fund_prices)?;
    let modeled = historical_ladder(&month_end_curves(&request.par_yields)?, request.spec)?;
    let income_fund =
        historical_income_fund(&month_end_curves(&request.par_yields)?, request.spec, None)?;
    let comparisons = request
        .windows
        .iter()
        .map(|(name, w)| compare_ladder(&observed, &modeled, w.start, w.end).map(|c| (name, c)))
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    let income_comparisons = request
        .windows
        .iter()
        .map(|(name, w)| {
            compare_income_fund(&observed, &income_fund, w.start, w.end).map(|c| (name, c))
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    let calendar_cash = request
        .windows
        .iter()
        .map(|(name, w)| {
            compare_income_fund_calendar_cash(&observed, &income_fund, w.start, w.end)
                .map(|c| (name, c))
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "kind": "observed_fund_treasury_comparison_v1", "spec": request.spec,
            "sampled_futures": 0, "parameter_fitting_performed": false,
            "tax_character_validated": false, "calibration_validated": false,
            "recommendation_authority": false,
            "cash_comparison": "combined_observed_distributions_versus_proxy_coupons_less_expenses",
            "comparisons": comparisons,
            "monthly_net_income_fund_comparisons":income_comparisons,
            "income_fund_calendar_cash_diagnostics":calendar_cash,
            "calendar_cash_convention":"ex_date_entitlements_reinvested_per_period_opening_dollar",
            "income_fund_limitations":["monthly positive economic net income is a modeling assumption",
                "capital-gain distributions, fund tax elections, flows and in-kind redemptions remain unresolved",
                "ordinary-labeled issuer payouts do not identify earned net investment income",
                "ex-date calendar aggregation does not certify payment dates or tax reporting years"],
        }))?
    );
    Ok(())
}

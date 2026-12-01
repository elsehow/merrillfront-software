//! Offline proxy validation. Input: {"spec": LadderSpec, "curves":
//! [DailyParYields, ...]}. Outputs historical nominal components, no futures.
use market::historical::bond_ladder::{
    DailyParYields, LadderSpec, historical_accrual_ladder, historical_ladder,
    historical_vintage_ladder, month_end_curves,
};
use serde::Deserialize;
use serde_json::json;
use std::io::Read;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    spec: LadderSpec,
    curves: Vec<DailyParYields>,
    /// Research counterfactual: original issuance term, not historical holdings.
    original_term_months: Option<u32>,
    #[serde(default)]
    accrual_income: bool,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let request: Request = serde_json::from_str(&input)?;
    let curves = month_end_curves(&request.curves)?;
    let months = if request.accrual_income {
        historical_accrual_ladder(&curves, request.spec, request.original_term_months)?
    } else {
        match request.original_term_months {
            Some(term) => historical_vintage_ladder(&curves, request.spec, term)?,
            None => historical_ladder(&curves, request.spec)?,
        }
    };
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema_version":3,"kind":"rolling_treasury_ladder_proxy_v3",
            "role":"historical_proxy_calibration_only", "sampled_futures":0,
            "spec":request.spec,
            "original_term_months":request.original_term_months,
            "economic_accrual_book":request.accrual_income,
            "accrual_convention":"effective_yield_at_each_acquisition_current_price_proportional_reinvestment",
            "shareholder_distribution_policy_modeled":false,
            "constituents":"counterfactual_maturity_ladder_not_historical_fund_holdings",
            "coupon_vintage":if request.original_term_months.is_some() {
                "past_issue_month_curve_at_original_term"
            } else { "par_at_entry_remaining_maturity" },
            "curve":"semiannual_par_bootstrap_loglinear_discounts_flat_short_par_quote",
            "coupon_timing":"semiannual_equal_model_months",
            "roll":"at_minimum_remaining_maturity_buy_min_of_maximum_and_original_term",
            "income":"scheduled_coupons_less_expenses_reinvested_month_end",
            "tax_character_validated":false,"credit_risk_modeled":false,
            "first_curve":curves.first().unwrap().observed_on,
            "last_curve":curves.last().unwrap().observed_on,
            "months":months
        }))?
    );
    Ok(())
}

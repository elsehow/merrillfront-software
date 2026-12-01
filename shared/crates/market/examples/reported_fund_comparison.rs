//! Offline check of published cumulative periods against monthly proxy history.
use market::historical::{
    fund_comparison::{ReportedPeriod, compare_reported_periods},
    fund_history::ReinvestedMonth,
};
use serde::Deserialize;
use std::io::Read;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    reported: Vec<ReportedPeriod>,
    modeled: Vec<ReinvestedMonth>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let r: Request = serde_json::from_str(&input)?;
    let comparison = compare_reported_periods(&r.reported, &r.modeled)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "kind":"reported_fund_period_comparison_v1", "comparison":comparison,
            "return_units":"cumulative_nominal_usd_fraction",
            "reported_rounding_retained":true, "periods_may_overlap":true,
            "monthly_observations_inferred":false, "parameter_fitting_performed":false,
            "worlds_generated":0, "calibration_validated":false,
            "tax_character_validated":false, "recommendation_authority":false,
        }))?
    );
    Ok(())
}

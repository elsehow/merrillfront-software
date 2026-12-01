//! Offline issuer/feed reconciliation; no fitting, future draws or tax claims.
use market::historical::{fund_comparison::compare_reinvested, fund_history::ReinvestedMonth};
use serde::Deserialize;
use std::io::Read;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    observed: Vec<ReinvestedMonth>,
    modeled: Vec<ReinvestedMonth>,
    start: domain::YearMonth,
    end: domain::YearMonth,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let r: Request = serde_json::from_str(&input)?;
    let comparison = compare_reinvested(&r.observed, &r.modeled, r.start, r.end)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "kind": "reinvested_return_comparison_v1", "comparison": comparison,
            "worlds_generated": 0, "parameter_fitting_performed": false,
            "calibration_validated": false, "tax_character_validated": false,
            "recommendation_authority": false,
        }))?
    );
    Ok(())
}

//! Compare a declared equity proxy to the native base deck without drawing futures.
//! Input returns are nominal USD; the existing dated-market join converts them.
use domain::YearMonth;
use market::historical::{fund_comparison::metrics, fund_history::ReinvestedMonth};
use rust_decimal::prelude::ToPrimitive;
use serde::Deserialize;
use sim::{Column, dated_market::DatedMarket, market_forecast::GlobalForecast};
use std::io::Read;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    label: String,
    observed: Vec<ReinvestedMonth>,
    start: YearMonth,
    end: YearMonth,
}

fn equities(deck: &DatedMarket) -> Vec<f64> {
    deck.columns()
        .iter()
        .find_map(|c| match c {
            Column::Sampled { symbol, series } if symbol.as_str() == "SYNTH_STOCKS" => Some(
                series
                    .iter()
                    .map(|r| r.value().to_f64().expect("valid rate"))
                    .collect(),
            ),
            _ => None,
        })
        .expect("native equity column")
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let r: Request = serde_json::from_str(&input)?;
    let build = || DatedMarket::global(GlobalForecast::household())?.window(r.start, r.end);
    let base = build()?;
    let proxy = build()?.with_equity_proxy(&r.label, &r.observed)?;
    let pairs = equities(&proxy)
        .into_iter()
        .zip(equities(&base))
        .collect::<Vec<_>>();
    let observations = base
        .calendar()
        .iter()
        .zip(&pairs)
        .map(|(month, (observed, modeled))| {
            serde_json::json!({"month":month,"proxy_return":observed,"base_return":modeled,
            "base_minus_proxy":modeled-observed})
        })
        .collect::<Vec<_>>();
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "kind":"native_equity_proxy_comparison_v1",
            "base":base.receipt(), "proxy":proxy.receipt(),
            "units":"monthly returns as consumed by the real-dollar simulator",
            "base_definition":"developed-country local-real returns weighted by country GDP proxy; not exact global MCW",
            "proxy_definition":"declared nominal USD total returns deflated by same-month US CPI",
            "metrics":metrics(&pairs)?, "observations":observations,
            "worlds_generated":0, "parameter_fitting_performed":false,
            "calibration_validated":false,"tax_character_validated":false,
            "recommendation_authority":false,
        }))?
    );
    Ok(())
}

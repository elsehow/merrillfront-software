//! Descriptive stats on the vendored rate + inflation series.
//! Run: cargo run --example rate_inflation_stats -p market

use market::V7_OBSERVATIONS;
use rust_decimal::prelude::ToPrimitive;

fn main() {
    let series: &[market::MarketObservation] = &V7_OBSERVATIONS;
    let real_rate: Vec<f64> = series
        .iter()
        .map(|o| o.macros.real_rate.value().to_f64().unwrap_or(0.0))
        .collect();
    let inflation: Vec<f64> = series
        .iter()
        .map(|o| o.macros.inflation.value().to_f64().unwrap_or(0.0))
        .collect();
    let n = real_rate.len() as f64;
    let real_rate_mean = real_rate.iter().sum::<f64>() / n;
    let inflation_mean = inflation.iter().sum::<f64>() / n;
    let real_rate_var = real_rate
        .iter()
        .map(|v| (v - real_rate_mean).powi(2))
        .sum::<f64>()
        / n;
    let inflation_var = inflation
        .iter()
        .map(|v| (v - inflation_mean).powi(2))
        .sum::<f64>()
        / n;
    let real_rate_min = real_rate.iter().copied().fold(f64::INFINITY, f64::min);
    let real_rate_max = real_rate.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let inflation_min = inflation.iter().copied().fold(f64::INFINITY, f64::min);
    let inflation_max = inflation.iter().copied().fold(f64::NEG_INFINITY, f64::max);

    println!(
        "real_rate: n={}, mean={:.4}, sd={:.4}, range=[{:.4}, {:.4}]",
        real_rate.len(),
        real_rate_mean,
        real_rate_var.sqrt(),
        real_rate_min,
        real_rate_max
    );
    println!(
        "inflation: n={}, mean={:.4} (annualized {:.4}), sd={:.4}, range=[{:.4}, {:.4}]",
        inflation.len(),
        inflation_mean,
        inflation_mean * 12.0,
        inflation_var.sqrt(),
        inflation_min,
        inflation_max
    );
}

//! Invented arithmetic observations for software development only.
//! No fitted parameters, downloaded observations, or licensed input reads.
//! The legacy calendar/shape is retained to exercise the same loader and joins.
use std::fmt::Write;
use std::path::Path;

pub fn write(out: &Path) {
    let mut series = String::from("stocks,bonds,real_rate,inflation\n");
    let mut rates = String::new();
    let mut inflation = String::new();
    let mut stocks = Vec::new();
    let mut bonds = Vec::new();
    for i in 0..1857 {
        let cycle = ((i * 7 % 24) as f64 - 11.5) / 11.5;
        let slow = ((i / 12 % 10) as f64 - 4.5) / 4.5;
        let stock = (0.005 + 0.05 * cycle + 0.01 * slow) as f32;
        let bond = (0.0015 - 0.008 * cycle + 0.003 * slow) as f32;
        let rate = (0.02 + 0.01 * slow) as f32;
        let cpi = (0.002 + 0.001 * cycle) as f32;
        writeln!(series, "{stock},{bond},{rate},{cpi}").unwrap();
        writeln!(rates, "{rate}").unwrap();
        writeln!(inflation, "{cpi}").unwrap();
        stocks.push(f64::from(stock));
        bonds.push(f64::from(bond));
    }
    save(out, "v7_series.csv", series);
    save(out, "v7_real_rate_series.csv", rates);
    save(out, "v7_inflation_series.csv", inflation);
    let mut scalars = String::from("use crate::calibration::types::AnnualizedAndLogStats;\n");
    for (name, returns) in [("stocks", stocks), ("bonds", bonds)] {
        let logs: Vec<_> = returns.iter().map(|r| r.ln_1p()).collect();
        let mean = logs.iter().sum::<f64>() / logs.len() as f64;
        let variance = logs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / logs.len() as f64;
        let annual_mean = (1. + returns.iter().sum::<f64>() / returns.len() as f64).powi(12) - 1.;
        writeln!(scalars, "pub const V7_ANNUALIZED_AND_LOG_STATS_{}: AnnualizedAndLogStats = AnnualizedAndLogStats {{ annualized_non_log_mean: {:?}, annualized_log_variance: {:?}, log_monthly_mean: {:?} }};", name.to_uppercase(), annual_mean, 12. * variance, mean).unwrap();
        // Circular blocks of this invented sequence, annualized log growth.
        // These are fixture statistics, not empirical market calibration.
        let mut prefix = vec![0.];
        for x in logs.iter().cycle().take(logs.len() + 1440) {
            prefix.push(prefix.last().unwrap() + x);
        }
        let mut table = String::from("mean,variance\n0,0\n");
        for n in 1..=1440 {
            let values: Vec<_> = (0..logs.len())
                .map(|i| (prefix[i + n] - prefix[i]) * 12. / n as f64)
                .collect();
            let m = values.iter().sum::<f64>() / values.len() as f64;
            let v = values.iter().map(|x| (x - m).powi(2)).sum::<f64>() / values.len() as f64;
            let arithmetic = values.iter().map(|x| x.exp_m1()).sum::<f64>() / values.len() as f64;
            writeln!(table, "{},{}", arithmetic as f32, v as f32).unwrap();
        }
        save(out, &format!("v7_empirical_stats_{name}.csv"), table);
    }
    save(out, "annualized_stats.rs", scalars);
    save(out, "cape_regression_coefficients.rs", r#"
use crate::calibration::types::{AnnualLogMeanFromOneOverCAPERegressionInfo, FiveTenTwentyThirtyYearsSlopeAndIntercept, SlopeAndIntercept};
// Deliberately invented coefficients; never estimates of a market relationship.
const LINE: SlopeAndIntercept = SlopeAndIntercept { slope: 0.5, intercept: 0.03 };
const HORIZONS: FiveTenTwentyThirtyYearsSlopeAndIntercept = FiveTenTwentyThirtyYearsSlopeAndIntercept { five_year: LINE, ten_year: LINE, twenty_year: LINE, thirty_year: LINE };
pub const V7_ANNUAL_LOG_MEAN_FROM_ONE_OVER_CAPE_REGRESSION_INFO_STOCKS: AnnualLogMeanFromOneOverCAPERegressionInfo = AnnualLogMeanFromOneOverCAPERegressionInfo { full: HORIZONS, restricted: HORIZONS };
"#.into());
    for (name, start, count, base, amplitude) in [
        ("sp500_dividend_yield.csv", 1871, 1857, 0.02, 0.005),
        ("treasury_10yr_yield.csv", 1871, 1857, 0.03, 0.01),
        ("cad_usd_real.csv", 1971, 664, 1.4, 0.1),
        ("cad_short_rate_real.csv", 1962, 765, 0.02, 0.01),
        ("cad_long_rate_real.csv", 1976, 597, 0.03, 0.01),
    ] {
        let mut csv = String::from("date,value\n");
        for i in 0..count {
            let wave = ((i % 24) as f64 - 11.5) / 11.5;
            writeln!(
                csv,
                "{}-{:02},{:.9}",
                start + i / 12,
                i % 12 + 1,
                base + amplitude * wave
            )
            .unwrap();
        }
        save(out, name, csv);
    }
    let mut housing = String::from("iso,year,real_capgain,rental_yield\n");
    for (i, iso) in [
        "AUS", "BEL", "CHE", "DEU", "DNK", "ESP", "FIN", "FRA", "GBR", "ITA", "JPN", "NLD", "NOR",
        "PRT", "SWE", "USA",
    ]
    .iter()
    .enumerate()
    {
        // Stagger one fixture's coverage to exercise the existing missing-data
        // gate. No return or rental observation is copied from that country.
        let first = if *iso == "JPN" { 1960 } else { 1871 };
        for year in first..=2020 {
            let cycle = (year % 12) as f64 - 5.5;
            writeln!(
                housing,
                "{iso},{year},{},{}",
                0.02 + 0.01 * cycle + i as f64 * 0.0002,
                0.04 + 0.001 * cycle
            )
            .unwrap();
        }
    }
    save(out, "jst_developed_housing.csv", housing);
    save(
        out,
        "snapshot.toml",
        format!(
            r#"
[provenance]
snapshot_date = "2026-01-01"
upstream_repo = "SYNTHETIC: arithmetic fixtures"
upstream_git_sha = "none"
historical_returns_version = "invented-development-v2"
sp500_source = "invented"
real_earnings_source = "invented"
tips_yield_source = "invented"
[inputs]
sp500_closing_value = 1000.0
real_earnings_10yr = 50.0
tips_yield_20yr = 0.02
snapshot_date_ms = 0
[outputs]
expected_annual_stocks = 0.05
expected_annual_bonds = 0.02
expected_monthly_stocks = {:?}
expected_monthly_bonds = {:?}
annual_empirical_log_variance_stocks = 0.02
annuity_loading_lambda = 0.05
term_life_factor = 1.0
permanent_life_factor = 1.0
"#,
            1.05_f64.powf(1. / 12.) - 1.,
            1.02_f64.powf(1. / 12.) - 1.
        ),
    );
}

fn save(out: &Path, name: &str, value: String) {
    std::fs::write(out.join(name), value).expect("write invented market fixture");
}

//! Joint-dependence descriptive stats on the V7 4-symbol historical series.
//!
//! Computes the 4x4 Pearson correlation matrix of
//! (stocks, bonds, real_rate, inflation) over the full window and over
//! four historian-recognized regimes:
//!   - 1871-01..1933-01  gold-standard / pre-Fed era + Depression onset
//!   - 1933-01..1980-01  gold-suspended / Bretton-Woods / Great-Inflation era
//!   - 1980-01..2009-01  Volcker tightening + Great Moderation
//!   - 2009-01..2025-10  ZIRP / post-GFC + COVID era
//!
//! Also reports per-regime summary moments (mean, sd, min, max) for each
//! leg and the lag-1 autocorrelation of real_rate (sanity check: real_rate
//! is a level, not a return — should be very persistent).
//!
//! Caveat: the first 12 entries' real_rate is a proxy (12 * monthly
//! inflation, no 12-mo trailing history) per ADR 0029. Those entries fall
//! entirely inside the 1871-01..1933-01 regime; their proxy values can be
//! large outliers and will perturb that regime's real_rate-involving
//! correlations.
//!
//! Run: cargo run --example joint_dependence_stats -p market --release

use market::{AssetId, MarketObservation, V7_OBSERVATIONS};
use rust_decimal::prelude::ToPrimitive;

const LEG_NAMES: [&str; 4] = ["stocks", "bonds", "real_rate", "inflation"];

fn leg(q: &MarketObservation, i: usize) -> f64 {
    match i {
        0 => q.assets[&AssetId::Sp500Us].total_return(),
        1 => q.assets[&AssetId::Treasury10YrUs].total_return(),
        2 => q.macros.real_rate.value().to_f64().unwrap_or(0.0),
        3 => q.macros.inflation.value().to_f64().unwrap_or(0.0),
        _ => unreachable!(),
    }
}

/// Pearson correlation of two equal-length f64 slices.
/// Returns NaN if either slice has zero variance.
fn pearson(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len());
    let n = x.len() as f64;
    let mx = x.iter().sum::<f64>() / n;
    let my = y.iter().sum::<f64>() / n;
    let mut sxy = 0.0;
    let mut sxx = 0.0;
    let mut syy = 0.0;
    for i in 0..x.len() {
        let dx = x[i] - mx;
        let dy = y[i] - my;
        sxy += dx * dy;
        sxx += dx * dx;
        syy += dy * dy;
    }
    sxy / (sxx.sqrt() * syy.sqrt())
}

/// Mean, sd (population), min, max of an f64 slice.
fn moments(x: &[f64]) -> (f64, f64, f64, f64) {
    let n = x.len() as f64;
    let m = x.iter().sum::<f64>() / n;
    let v = x.iter().map(|v| (v - m).powi(2)).sum::<f64>() / n;
    let mn = x.iter().cloned().fold(f64::INFINITY, f64::min);
    let mx = x.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    (m, v.sqrt(), mn, mx)
}

/// Lag-1 autocorrelation: Pearson(x[..n-1], x[1..]).
fn lag1_autocorr(x: &[f64]) -> f64 {
    if x.len() < 2 {
        return f64::NAN;
    }
    let head = &x[..x.len() - 1];
    let tail = &x[1..];
    pearson(head, tail)
}

/// Build per-leg f64 vectors from a slice of the observations series.
fn columns(window: &[MarketObservation]) -> [Vec<f64>; 4] {
    let mut cols: [Vec<f64>; 4] = Default::default();
    for q in window {
        for (i, col) in cols.iter_mut().enumerate() {
            col.push(leg(q, i));
        }
    }
    cols
}

fn print_corr_matrix(title: &str, n: usize, cols: &[Vec<f64>; 4]) {
    println!("\n{} (n={} months)", title, n);
    print!("{:>12}", "");
    for name in LEG_NAMES.iter() {
        print!(" {:>10}", name);
    }
    println!();
    for i in 0..4 {
        print!("{:>12}", LEG_NAMES[i]);
        for j in 0..4 {
            let r = if i == j {
                1.0
            } else {
                pearson(&cols[i], &cols[j])
            };
            print!(" {:>10.4}", r);
        }
        println!();
    }
}

fn print_moments(title: &str, cols: &[Vec<f64>; 4]) {
    println!("\n{} — per-leg moments", title);
    println!(
        "{:>12} {:>12} {:>12} {:>12} {:>12}",
        "leg", "mean", "sd", "min", "max"
    );
    for i in 0..4 {
        let (m, sd, mn, mx) = moments(&cols[i]);
        println!(
            "{:>12} {:>12.6} {:>12.6} {:>12.6} {:>12.6}",
            LEG_NAMES[i], m, sd, mn, mx
        );
    }
}

/// Convert a (year, month) start date to a SERIES index, given the series
/// starts at 1871-01.
fn ym_to_idx(year: i32, month: u32) -> usize {
    ((year - 1871) * 12 + (month as i32 - 1)) as usize
}

fn main() {
    let series: &[MarketObservation] = &V7_OBSERVATIONS;
    let n_total = series.len();
    println!("V7 SERIES: {} months (1871-01 through 2025-09)", n_total);

    // Sanity check on regime boundaries.
    let r1_lo = ym_to_idx(1871, 1); // 0
    let r1_hi = ym_to_idx(1933, 1); // 744
    let r2_hi = ym_to_idx(1980, 1); // 1308
    let r3_hi = ym_to_idx(2009, 1); // 1656
    let r4_hi = n_total; // 1857
    assert_eq!(r1_lo, 0);
    assert_eq!(r1_hi, 744);
    assert_eq!(r2_hi, 1308);
    assert_eq!(r3_hi, 1656);
    assert_eq!(r4_hi - r3_hi, 201);

    // ----- Full window -----
    let full_cols = columns(series);
    print_corr_matrix("FULL WINDOW 1871-01..2025-10", n_total, &full_cols);
    print_moments("FULL WINDOW", &full_cols);

    // ----- Regime breaks -----
    let regimes: [(&str, usize, usize); 4] = [
        (
            "R1 1871-01..1933-01 (gold-std / pre-Fed + Depression onset)",
            r1_lo,
            r1_hi,
        ),
        (
            "R2 1933-01..1980-01 (gold-suspended / Bretton-Woods / Great Inflation)",
            r1_hi,
            r2_hi,
        ),
        (
            "R3 1980-01..2009-01 (Volcker + Great Moderation)",
            r2_hi,
            r3_hi,
        ),
        (
            "R4 2009-01..2025-10 (ZIRP / post-GFC + COVID)",
            r3_hi,
            r4_hi,
        ),
    ];

    for (label, lo, hi) in regimes.iter() {
        let cols = columns(&series[*lo..*hi]);
        print_corr_matrix(label, hi - lo, &cols);
        print_moments(label, &cols);
    }

    // ----- Real-rate persistence: lag-1 autocorrelation -----
    println!("\nReal-rate lag-1 autocorrelation (sanity check; real_rate is a level)");
    let full_rr: Vec<f64> = series
        .iter()
        .map(|q| q.macros.real_rate.value().to_f64().unwrap_or(0.0))
        .collect();
    println!("  full window     : {:.6}", lag1_autocorr(&full_rr));
    for (label, lo, hi) in regimes.iter() {
        let rr: Vec<f64> = series[*lo..*hi]
            .iter()
            .map(|q| q.macros.real_rate.value().to_f64().unwrap_or(0.0))
            .collect();
        println!("  {:<70}: {:.6}", label, lag1_autocorr(&rr));
    }

    println!("\nNote: ADR 0029 — first 12 SERIES entries use a proxy real_rate");
    println!("(12 * monthly inflation, no 12-mo trailing history). These fall");
    println!("entirely inside regime R1 and can drive large outliers in that");
    println!("regime's real_rate-involving correlations + moments.");
}

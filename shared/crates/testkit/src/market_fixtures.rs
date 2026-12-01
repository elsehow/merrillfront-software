//! Flat-market series + sampler fixtures (clean directional arithmetic).

use domain::time::Timestamp;
use market::MarketObservation;

use crate::START;
use crate::time::ts;

/// A flat market: every month returns `stock_ret` on stocks, parity FX
/// (1 CAD = 1 USD), zero on everything else. Block 1 (one row drawn per turn).
pub fn flat_market_series(stock_ret: f64) -> Vec<MarketObservation> {
    (0..12)
        .map(|m| {
            MarketObservation::test_fixture(
                domain::YearMonth::new(2026, m + 1).unwrap(),
                stock_ret,
                0.0,
                0.0,
                0.0,
            )
        })
        .collect()
}

/// A flat market carrying a CONSTANT non-parity `SYNTH_CADUSD` level — used for
/// the FX-active arm. Zero returns so it isolates the FX leg.
pub fn flat_market_series_with_fx(stock_ret: f64, cad_usd: f64) -> Vec<MarketObservation> {
    (0..12)
        .map(|m| {
            MarketObservation::test_fixture_with_fx(
                domain::YearMonth::new(2026, m + 1).unwrap(),
                stock_ret,
                0.0,
                0.0,
                0.0,
                cad_usd,
            )
        })
        .collect()
}

/// A flat-return market sampler (one row drawn per turn, block 1) for the
/// `MarketPlusDeath` chain. `stock_ret` on stocks, `bond_ret` on bonds, parity
/// FX, zero macros — the same clean-arithmetic fixture the cash-mechanics probes
/// use.
pub fn flat_market_sampler(stock_ret: f64, bond_ret: f64) -> sim::BlockBootstrapSampler {
    block1_sampler(
        flat_series(stock_ret, bond_ret, 0.0, 0.0),
        ts(START.0, START.1),
        "intervention-pipeline-market",
    )
}

/// Twelve-row constant series: `stock_ret` / `bond_ret` returns + constant
/// `real_rate` / `inflation` legs, parity FX. The parameterized core the
/// per-test flat markets are built from.
pub fn flat_series(
    stock_ret: f64,
    bond_ret: f64,
    real_rate: f64,
    inflation: f64,
) -> Vec<MarketObservation> {
    (1..=12)
        .map(|m| {
            MarketObservation::test_fixture(
                domain::YearMonth::new(2026, m).unwrap(),
                stock_ret,
                bond_ret,
                real_rate,
                inflation,
            )
        })
        .collect()
}

/// As [`flat_series`] but carrying a CONSTANT `SYNTH_CADUSD` level.
pub fn flat_series_with_fx(
    stock_ret: f64,
    bond_ret: f64,
    real_rate: f64,
    inflation: f64,
    cad_usd: f64,
) -> Vec<MarketObservation> {
    (1..=12)
        .map(|m| {
            MarketObservation::test_fixture_with_fx(
                domain::YearMonth::new(2026, m).unwrap(),
                stock_ret,
                bond_ret,
                real_rate,
                inflation,
                cad_usd,
            )
        })
        .collect()
}

/// Wrap a constant series in a block-1 `BlockBootstrapSampler` under the
/// canonical synthetic symbols, anchored at `start`, with the given sampler id.
pub fn block1_sampler(
    series: Vec<MarketObservation>,
    start: Timestamp,
    id: &str,
) -> sim::BlockBootstrapSampler {
    use domain::symbol::Symbol;
    sim::BlockBootstrapSampler::new(
        series,
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        start,
        events::SamplerId(id.into()),
    )
}

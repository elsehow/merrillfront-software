//! `SYNTH_TIPS` — synthetic real-bond asset class.
//!
//! Returns are derived from the rate-stochastic process: a real bond of
//! duration `D` years has approximate return
//!     r_bond ≈ carry − D · Δr_real
//! where `carry` is the previous month's real rate (annualized → monthly)
//! and `Δr_real` is the month-over-month real-rate change.
//!
//! v1.3.0 ships with `DURATION_YEARS = 10` (matches the 10-yr TIPS proxy
//! in the vendored series). Configurable in a future patch if downstream
//! comparisons reveal sensitivity. Per ADR 0030.
//!
//! Relocated from `crates/strategy/src/` in v1.3.0.1 (ADR 0029 amendment).
//! Sampler emission of SYNTH_TIPS as a 5th symbol requires this function
//! at sampler-construction time.

use domain::rate::ReturnRate;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;

pub const DURATION_YEARS: f64 = 10.0;

/// Compute the SYNTH_TIPS monthly return from the prior month's real rate
/// and the current month's real rate.
///
/// `prior_real_rate`: annualized real rate at month t-1.
/// `curr_real_rate`: annualized real rate at month t.
///
/// Approximation: `monthly_return = carry/12 − D · (curr − prior)`.
pub fn synth_tips_return(prior_real_rate: ReturnRate, curr_real_rate: ReturnRate) -> ReturnRate {
    // safe: rust_decimal `Decimal` is always finite (it cannot represent
    // NaN/Inf), so `to_f64()` is total — its only `None` case is non-finite,
    // which is unreachable. A malformed real-rate input cannot panic here.
    let prior_f = prior_real_rate
        .value()
        .to_f64()
        .expect("invariant: Decimal is always finite, to_f64 is total");
    let curr_f = curr_real_rate
        .value()
        .to_f64()
        .expect("invariant: Decimal is always finite, to_f64 is total");
    let carry_monthly = prior_f / 12.0;
    let delta = curr_f - prior_f;
    let r = carry_monthly - DURATION_YEARS * delta;
    ReturnRate::new(Decimal::from_f64_retain(r).unwrap_or(Decimal::ZERO))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rate(d: i64, scale: u32) -> ReturnRate {
        ReturnRate::new(Decimal::new(d, scale))
    }

    #[test]
    fn flat_rate_returns_carry_only() {
        let r = rate(2, 2);
        let ret = synth_tips_return(r, r);
        let v = ret.value().to_f64().unwrap();
        assert!((v - 0.02 / 12.0).abs() < 1e-9, "got {v}");
    }

    #[test]
    fn rising_rates_produce_capital_loss() {
        let prior = rate(2, 2);
        let curr = rate(3, 2);
        let ret = synth_tips_return(prior, curr);
        let v = ret.value().to_f64().unwrap();
        assert!(v < -0.09, "got {v}");
        assert!(v > -0.11, "got {v}");
    }

    #[test]
    fn falling_rates_produce_capital_gain() {
        let prior = rate(3, 2);
        let curr = rate(2, 2);
        let ret = synth_tips_return(prior, curr);
        let v = ret.value().to_f64().unwrap();
        assert!(v > 0.09, "got {v}");
    }
}

//! Discount curve abstraction.
//!
//! Built for two implementations:
//! - `FlatRealRateCurve` — single scalar rate (v1.3.0 default)
//! - (v1.3.x patch) curve-fitted impl matching current TIPS curve
//!
//! Consumers: `pv_of_cashflows` (this crate), `AnnuityPolicy` pricing
//! (v1.3.1), GHP construction (v1.3.0), DeguestStrategy (v1.3.2).

use domain::rate::ReturnRate;
use domain::time::Timestamp;
use rust_decimal::prelude::ToPrimitive;

pub trait DiscountCurve {
    /// Discount factor `D(from, to)` such that a $1 cashflow at `to` has
    /// present value `D(from, to)` at `from`. Monotonically decreasing
    /// in (to - from) under any positive rate.
    fn discount_factor(&self, from: Timestamp, to: Timestamp) -> f64;
}

/// Flat real-rate discount curve. Single scalar annual rate; monthly
/// horizon converted via `years = months / 12.0` and discounted as
/// `(1 + r)^(-years)`.
pub struct FlatRealRateCurve {
    annual_rate_f64: f64,
}

impl FlatRealRateCurve {
    pub fn new(annual_rate: ReturnRate) -> Self {
        Self {
            annual_rate_f64: annual_rate
                .value()
                .to_f64()
                .expect("ReturnRate convertible to f64"),
        }
    }
}

impl DiscountCurve for FlatRealRateCurve {
    fn discount_factor(&self, from: Timestamp, to: Timestamp) -> f64 {
        let months = to.months_since(from);
        if months == 0 {
            return 1.0;
        }
        let years = (months as f64) / 12.0;
        (1.0 + self.annual_rate_f64).powf(-years)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use test_support::ts;

    fn rate(decimal: rust_decimal::Decimal) -> ReturnRate {
        ReturnRate::new(decimal)
    }

    #[test]
    fn flat_curve_returns_unity_at_t0() {
        let curve = FlatRealRateCurve::new(rate(rust_decimal::Decimal::new(2, 2)));
        let t = ts(2030, 1);
        assert!((curve.discount_factor(t, t) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn flat_curve_monotone_decreasing() {
        let curve = FlatRealRateCurve::new(rate(rust_decimal::Decimal::new(3, 2)));
        let t0 = ts(2030, 1);
        let t1 = ts(2031, 1);
        let t10 = ts(2040, 1);
        let d1 = curve.discount_factor(t0, t1);
        let d10 = curve.discount_factor(t0, t10);
        assert!(d10 < d1);
        assert!(d1 < 1.0);
        assert!(d10 > 0.0);
    }

    #[test]
    fn flat_curve_known_value() {
        // 5% annual rate, 12 months: discount factor ≈ 1/1.05 = 0.95238...
        let curve = FlatRealRateCurve::new(rate(rust_decimal::Decimal::new(5, 2)));
        let t0 = ts(2030, 1);
        let t12 = ts(2031, 1);
        let d = curve.discount_factor(t0, t12);
        assert!((d - 1.0 / 1.05).abs() < 1e-6, "got {d}");
    }
}

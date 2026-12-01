//! Fixed-coupon pricing for historical fund proxies. This is not a yield or
//! return forecast. Par quotes are interpolated on a semiannual coupon grid,
//! then bootstrapped into discount factors. Between discount nodes we use
//! log-linear interpolation. Below the first par quote its yield is held flat;
//! beyond the last quote we reject extrapolation. Those are model assumptions,
//! not a reconstruction of Treasury's original fitted curve.
use std::collections::BTreeMap;

mod accrual;
pub use accrual::{BondAccrual, BondIncome};

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum BondError {
    #[error("invalid par-yield curve or nonpositive implied discount factor")]
    InvalidCurve,
    #[error("bond maturity is outside the supported curve")]
    Maturity,
    #[error("invalid coupon or bond price")]
    Price,
}

#[derive(Clone, Debug)]
pub struct DiscountCurve {
    /// First entry is D(0)=1, followed by six-month nodes.
    discount: Vec<f64>,
}
impl DiscountCurve {
    /// Annual semiannual-bond-equivalent par rates as fractions, keyed by tenor
    /// in months. Use endpoint observations, not monthly average yield levels.
    pub fn from_par_yields(quotes: &BTreeMap<u32, f64>) -> Result<Self, BondError> {
        if quotes.is_empty()
            || quotes
                .iter()
                .any(|(m, y)| *m == 0 || *m > 360 || m % 6 != 0 || !y.is_finite() || *y <= -2.)
        {
            return Err(BondError::InvalidCurve);
        }
        let last = *quotes.last_key_value().unwrap().0;
        let mut discount = vec![1.];
        let mut prior_discount_sum = 0.;
        for month in (6..=last).step_by(6) {
            let (&right_m, &right_y) = quotes.range(month..).next().unwrap();
            let yield_ = match quotes.range(..=month).next_back() {
                Some((&left_m, &left_y)) if left_m != right_m => {
                    left_y
                        + (right_y - left_y) * (month - left_m) as f64 / (right_m - left_m) as f64
                }
                _ => right_y,
            };
            let coupon = yield_ / 2.;
            let d = (1. - coupon * prior_discount_sum) / (1. + coupon);
            if !d.is_finite() || d <= 0. {
                return Err(BondError::InvalidCurve);
            }
            discount.push(d);
            prior_discount_sum += d;
        }
        Ok(Self { discount })
    }

    pub fn discount(&self, months: u32) -> Result<f64, BondError> {
        let i = months as usize / 6;
        let w = (months % 6) as f64 / 6.;
        let left = *self.discount.get(i).ok_or(BondError::Maturity)?;
        if w == 0. {
            return Ok(left);
        }
        let right = *self.discount.get(i + 1).ok_or(BondError::Maturity)?;
        Ok((left.ln() * (1. - w) + right.ln() * w).exp())
    }

    /// Value per unit of face, including accrued interest. Coupon timing uses
    /// equal model months; it is not an actual-day-count broker quote engine.
    pub fn dirty_price(&self, months: u32, annual_coupon: f64) -> Result<f64, BondError> {
        if months == 0 || !annual_coupon.is_finite() || annual_coupon < 0. {
            return Err(BondError::Price);
        }
        let mut price = self.discount(months)?;
        for at in coupon_months(months) {
            price += annual_coupon / 2. * self.discount(at)?;
        }
        if !price.is_finite() || price <= 0. {
            return Err(BondError::Price);
        }
        Ok(price)
    }

    /// Coupon giving unit clean price. Negative-yield curves use a zero coupon
    /// at its actual premium price; they do not manufacture negative coupons.
    pub fn par_coupon(&self, months: u32) -> Result<f64, BondError> {
        if months == 0 {
            return Err(BondError::Maturity);
        }
        let pv = coupon_months(months)
            .try_fold(0., |sum, at| Ok::<_, BondError>(sum + self.discount(at)?))?
            / 2.;
        let denominator = pv - accrued_fraction(months);
        let coupon = ((1. - self.discount(months)?) / denominator).max(0.);
        if !denominator.is_finite() || denominator <= 0. || !coupon.is_finite() {
            return Err(BondError::Price);
        }
        Ok(coupon)
    }
}

fn coupon_months(months: u32) -> impl Iterator<Item = u32> {
    let first = (months - 1) % 6 + 1;
    (first..=months).step_by(6)
}
fn accrued_fraction(months: u32) -> f64 {
    (6 - ((months - 1) % 6 + 1)) as f64 / 12.
}

#[cfg(test)]
mod tests {
    use super::*;
    fn flat(yield_: f64) -> DiscountCurve {
        DiscountCurve::from_par_yields(&BTreeMap::from([(12, yield_), (36, yield_)])).unwrap()
    }
    #[test]
    fn par_quotes_reprice_and_flat_curve_matches_independent_discount_formula() {
        let quotes = BTreeMap::from([(12, 0.03), (36, 0.05), (60, 0.04)]);
        let curve = DiscountCurve::from_par_yields(&quotes).unwrap();
        for (m, y) in quotes {
            assert!((curve.dirty_price(m, y).unwrap() - 1.).abs() < 1e-12);
        }
        for month in 0..=36 {
            let expected = 1.03_f64.powf(-(month as f64) / 6.);
            assert!((flat(0.06).discount(month).unwrap() - expected).abs() < 1e-12);
        }
        // Odd remaining maturities carry accrued interest in their full price.
        for month in 13..=36 {
            let coupon = curve.par_coupon(month).unwrap();
            let clean =
                curve.dirty_price(month, coupon).unwrap() - coupon * accrued_fraction(month);
            assert!((clean - 1.).abs() < 1e-12);
        }
    }
    #[test]
    fn price_risk_does_not_change_a_held_bonds_coupon() {
        let before = flat(0.03).dirty_price(24, 0.03).unwrap();
        let higher = flat(0.08).dirty_price(24, 0.03).unwrap();
        let independent =
            (1..=4).map(|n| 0.015 / 1.04_f64.powi(n)).sum::<f64>() + 1. / 1.04_f64.powi(4);
        assert!((higher - independent).abs() < 1e-12);
        assert!(higher < before);
        assert!(flat(0.01).dirty_price(24, 0.03).unwrap() > before);
        assert_eq!(flat(-0.01).par_coupon(24).unwrap(), 0.);
        assert!(flat(-0.01).dirty_price(24, 0.).unwrap() > 1.);
    }
    #[test]
    fn malformed_curves_and_uncovered_maturities_are_rejected() {
        for quotes in [
            BTreeMap::new(),
            BTreeMap::from([(13, 0.03)]),
            BTreeMap::from([(12, f64::NAN)]),
            BTreeMap::from([(12, -2.)]),
            BTreeMap::from([(12, 0.), (36, 10.)]),
        ] {
            assert!(DiscountCurve::from_par_yields(&quotes).is_err());
        }
        assert!(flat(0.03).discount(37).is_err());
        assert!(flat(0.03).dirty_price(0, 0.03).is_err());
        assert!(flat(0.03).dirty_price(12, -0.03).is_err());
    }
}

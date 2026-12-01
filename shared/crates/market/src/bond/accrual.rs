//! Economic effective-yield accounting at acquisition cost. This is not a
//! statutory premium-amortization election, OID or market-discount tax model.
use super::{BondError, DiscountCurve};

#[derive(Clone, Debug)]
pub struct BondAccrual {
    months: u32,
    coupon: f64,
    carrying_value: f64,
    monthly_rate: f64,
}

/// Amounts per unit of face. Interest is earned income; coupon and principal
/// are cash receipts. Their difference changes the acquisition carrying value.
#[derive(Clone, Copy, Debug)]
pub struct BondIncome {
    pub interest: f64,
    pub coupon: f64,
    pub principal: f64,
}

impl BondAccrual {
    pub fn new(months: u32, coupon: f64, dirty_price: f64) -> Result<Self, BondError> {
        if months == 0
            || months > 360
            || !coupon.is_finite()
            || coupon < 0.
            || !dirty_price.is_finite()
            || dirty_price <= 0.
        {
            return Err(BondError::Price);
        }
        // Reuse the coupon/pricing convention, including odd-month remaining
        // maturities. Solve in log growth for numerical stability. The broad
        // supported bracket is -50%..+100% per MONTH; reject outside it rather
        // than returning a clipped yield or an unconverged estimate.
        let price = |log_growth: f64| {
            DiscountCurve {
                discount: (0..=months.div_ceil(6))
                    .map(|i| (-log_growth * f64::from(6 * i)).exp())
                    .collect(),
            }
            .dirty_price(months, coupon)
        };
        let (mut low, mut high) = (-2_f64.ln(), 2_f64.ln());
        if price(low)? < dirty_price || price(high)? > dirty_price {
            return Err(BondError::Price);
        }
        for _ in 0..100 {
            let mid = (low + high) / 2.;
            if price(mid)? > dirty_price {
                low = mid;
            } else {
                high = mid;
            }
        }
        let log_growth = (low + high) / 2.;
        if (price(log_growth)? - dirty_price).abs() > dirty_price * 1e-11 {
            return Err(BondError::Price);
        }
        Ok(Self {
            months,
            coupon,
            carrying_value: dirty_price,
            monthly_rate: log_growth.exp_m1(),
        })
    }

    pub fn carrying_value(&self) -> f64 {
        self.carrying_value
    }

    pub fn accrue_month(&mut self) -> Result<BondIncome, BondError> {
        if self.months == 0 {
            return Err(BondError::Maturity);
        }
        let remaining = self.months - 1;
        let income = BondIncome {
            interest: self.carrying_value * self.monthly_rate,
            coupon: if remaining % 6 == 0 {
                self.coupon / 2.
            } else {
                0.
            },
            principal: if remaining == 0 { 1. } else { 0. },
        };
        let after = self.carrying_value + income.interest - income.coupon - income.principal;
        if !after.is_finite()
            || (remaining > 0 && after <= 0.)
            || (remaining == 0 && after.abs() > 1e-8)
        {
            return Err(BondError::Price);
        }
        self.months = remaining;
        self.carrying_value = if remaining == 0 { 0. } else { after };
        Ok(income)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn premium_discount_and_negative_yield_reconcile_all_cash_to_acquisition_cost() {
        for yield_ in [-0.01, 0., 0.01, 0.08] {
            let curve = DiscountCurve::from_par_yields(&BTreeMap::from([(36, yield_)])).unwrap();
            for months in [1, 13, 24, 35, 36] {
                for coupon in [0., 0.02, 0.06] {
                    let opening = curve.dirty_price(months, coupon).unwrap();
                    let mut book = BondAccrual::new(months, coupon, opening).unwrap();
                    let mut interest = 0.;
                    let mut cash = 0.;
                    for _ in 0..months {
                        let before = book.carrying_value();
                        let income = book.accrue_month().unwrap();
                        let expected = before * ((1. + yield_ / 2.).powf(1. / 6.) - 1.);
                        assert!((income.interest - expected).abs() < 1e-11);
                        interest += income.interest;
                        cash += income.coupon + income.principal;
                    }
                    assert!((opening + interest - cash).abs() < 1e-10);
                    assert_eq!(book.carrying_value(), 0.);
                    assert!(book.accrue_month().is_err());
                }
            }
        }
    }

    #[test]
    fn six_percent_coupon_bought_at_one_percent_yield_earns_one_percent_carry() {
        let curve = DiscountCurve::from_par_yields(&BTreeMap::from([(24, 0.01)])).unwrap();
        let opening = curve.dirty_price(24, 0.06).unwrap();
        let mut book = BondAccrual::new(24, 0.06, opening).unwrap();
        let mut interest = 0.;
        let mut coupons = 0.;
        for _ in 0..6 {
            let step = book.accrue_month().unwrap();
            interest += step.interest;
            coupons += step.coupon;
        }
        assert!((interest - opening * 0.005).abs() < 1e-12);
        assert_eq!(coupons, 0.03);
        assert!(interest < coupons);
        assert!((book.carrying_value() - (opening + interest - coupons)).abs() < 1e-12);
    }

    #[test]
    fn malformed_or_unpriceable_acquisitions_are_rejected() {
        for price in [0., -1., f64::NAN, f64::INFINITY, 1e200] {
            assert!(BondAccrual::new(24, 0.03, price).is_err());
        }
        for months in [0, 361] {
            assert!(BondAccrual::new(months, 0.03, 1.).is_err());
        }
        assert!(BondAccrual::new(24, f64::NAN, 1.).is_err());
    }
}

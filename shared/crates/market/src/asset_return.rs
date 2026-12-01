//! `AssetReturn` — decomposed per-asset return for tax-aware modeling.
//! Each period's return splits into cash-paid components (yield, interest,
//! withholding) and price-paid component (appreciation, unrealized until
//! disposition). Source country + asset class drive tax character via
//! `TaxFacet` resolution in the tax crate.

use domain::{AssetClass, Country};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct AssetReturn {
    /// Cash dividends paid during the period. Tax character per
    /// source_country + asset_class (US equity → qualified;
    /// CA equity → eligible; foreign → ordinary with FTC).
    pub dividend_yield: f64,
    /// Cash interest paid during the period. Always ordinary income
    /// (US Sch B / CA T1 line 12100).
    pub interest_yield: f64,
    /// Foreign tax withheld at source on dividends/interest.
    /// FTC-eligible in resident jurisdiction (US Form 1116 / CA T2209).
    pub foreign_withholding: f64,
    /// Unrealized price change during the period. Tax-deferred until
    /// `TradeEvent::Sell` triggers realization.
    pub price_appreciation: f64,
    pub source_country: Country,
    pub asset_class: AssetClass,
}

impl AssetReturn {
    /// Total return = yield + interest + appreciation. Compatibility
    /// shim for strategy fold-portfolio sites during the migration
    /// window. Tax projections read components separately.
    pub fn total_return(&self) -> f64 {
        self.dividend_yield + self.interest_yield + self.price_appreciation
    }

    /// Net-of-withholding total — what reaches the investor's account
    /// before any resident-jurisdiction tax.
    pub fn net_cash_yield(&self) -> f64 {
        self.dividend_yield + self.interest_yield - self.foreign_withholding
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn arb_return() -> impl Strategy<Value = AssetReturn> {
        (
            -0.05f64..0.10,
            -0.01f64..0.10,
            0.0f64..0.05,
            -0.50f64..0.50,
            prop_oneof![
                Just(Country::US),
                Just(Country::CA),
                Just(Country::International)
            ],
            prop_oneof![
                Just(AssetClass::Equity),
                Just(AssetClass::Bond),
                Just(AssetClass::Reit),
                Just(AssetClass::Cash)
            ],
        )
            .prop_map(|(dy, iy, fw, pa, c, ac)| AssetReturn {
                dividend_yield: dy,
                interest_yield: iy,
                foreign_withholding: fw,
                price_appreciation: pa,
                source_country: c,
                asset_class: ac,
            })
    }

    proptest! {
        #[test]
        fn total_return_equals_sum_of_components(r in arb_return()) {
            prop_assert!((r.total_return() - (r.dividend_yield + r.interest_yield + r.price_appreciation)).abs() < 1e-12);
        }

        #[test]
        fn net_cash_yield_lte_gross_yield(r in arb_return()) {
            prop_assert!(r.net_cash_yield() <= r.dividend_yield + r.interest_yield + 1e-12);
        }
    }

    #[test]
    fn asset_return_serde_roundtrip() {
        let r = AssetReturn {
            dividend_yield: 0.015,
            interest_yield: 0.0,
            foreign_withholding: 0.0,
            price_appreciation: 0.08,
            source_country: Country::US,
            asset_class: AssetClass::Equity,
        };
        let json = serde_json::to_string(&r).unwrap();
        let back: AssetReturn = serde_json::from_str(&json).unwrap();
        assert_eq!(r.dividend_yield, back.dividend_yield);
        assert_eq!(r.source_country, back.source_country);
    }
}

//! Property: production engine agrees with naive-from-the-pub oracle
//! to within ±$1 across the entire taxable-income range.

use domain::currency::{CAD, Currency, USD};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::ca::federal::compute_federal_tax_net;
use tax::oracle::{ca_basic, us_basic};
use tax::us::federal::{FilingStatus, compute_ordinary_tax};

proptest! {
    #[test]
    fn us_engine_agrees_with_oracle_mfj_2026(income in 0u32..2_000_000) {
        let dec = Decimal::new(income as i64, 0);
        let engine = compute_ordinary_tax(Currency::<USD>::new(dec), FilingStatus::MarriedJoint, 2026).unwrap().amount();
        let oracle = us_basic::us_mfj_tax_2026_naive(Currency::<USD>::new(dec)).amount();
        let diff = (engine - oracle).abs();
        prop_assert!(
            diff < Decimal::new(1, 0),
            "engine {} vs oracle {} on income {} (diff {})",
            engine, oracle, dec, diff
        );
    }

    #[test]
    fn ca_engine_agrees_with_oracle_net_2026(income in 0u32..300_000) {
        let dec = Decimal::new(income as i64, 0);
        let engine = compute_federal_tax_net(Currency::<CAD>::new(dec), 2026).unwrap().amount();
        let oracle = ca_basic::ca_federal_tax_2026_naive(Currency::<CAD>::new(dec)).amount();
        let diff = (engine - oracle).abs();
        prop_assert!(
            diff < Decimal::new(1, 0),
            "engine {} vs oracle {} on income {} (diff {})",
            engine, oracle, dec, diff
        );
    }
}

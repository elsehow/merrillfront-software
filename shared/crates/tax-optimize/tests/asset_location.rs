//! Target-allocation validation tests.

use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;
use tax_optimize::asset_location::{AllocationWeight, AssetLocationError, TargetAllocation};

fn weight(s: &str) -> AllocationWeight {
    AllocationWeight::new(Decimal::from_str(s).unwrap()).unwrap()
}

fn target_60_40() -> TargetAllocation {
    TargetAllocation {
        equity: weight("0.60"),
        bond: weight("0.40"),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    }
}

#[test]
fn target_allocation_must_sum_to_one() {
    let bad = TargetAllocation {
        equity: weight("0.5"),
        bond: weight("0.3"),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    };
    assert_eq!(
        bad.validated().unwrap_err(),
        AssetLocationError::NotNormalized(Decimal::from_str("0.8").unwrap())
    );
    assert!(target_60_40().validated().is_ok());
}

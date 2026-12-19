//! Phantom-typed quantities. Mixing units is a compile error.
//!
//! Quantities of different unit tags do not mix. Mirrors the
//! [`crate::currency::Currency`] pattern.

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;
use std::marker::PhantomData;

/// Marker trait for unit tag types (e.g. [`Share`]).
pub trait UnitTag: Send + Sync + 'static {}

/// Share of a stock or ETF.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Share;
impl UnitTag for Share {}

/// Quantity of unit `U`. Exact decimal arithmetic; no floats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Quantity<U: UnitTag>(Decimal, PhantomData<U>);

// Manual serde (not derive) — see `decimal_serde` module docs for the full
// "why" (bincode + `deserialize_any` incompatibility, v1.0.6 32.4% perf
// cost). JSON wire form unchanged (`"123.45"` string); bincode wire form
// is a 20-byte `(i128 mantissa, u32 scale)` tuple.
impl_decimal_newtype_serde!(Quantity<U: UnitTag>);

impl<U: UnitTag> Quantity<U> {
    pub fn new(amount: Decimal) -> Self {
        Self(amount, PhantomData)
    }

    pub fn amount(&self) -> Decimal {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    #[test]
    fn quantity_serde_roundtrip() {
        let q = Quantity::<Share>::new(Decimal::new(15050, 2)); // 150.50
        let json = serde_json::to_string(&q).unwrap();
        let back: Quantity<Share> = serde_json::from_str(&json).unwrap();
        assert_eq!(q, back);
    }

    #[test]
    fn quantity_bincode_wire_size_is_20_bytes() {
        let q = Quantity::<Share>::new(Decimal::new(15050, 2));
        let bytes = bincode::serialize(&q).unwrap();
        assert_eq!(bytes.len(), 20);
    }

    #[test]
    fn quantity_bincode_roundtrip() {
        let q = Quantity::<Share>::new(Decimal::new(-9_876_543_210_i64, 5));
        let bytes = bincode::serialize(&q).unwrap();
        let back: Quantity<Share> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(q, back);
    }

    proptest! {
        #[test]
        fn quantity_bincode_roundtrip_proptest(
            mantissa in (i64::MIN/2)..(i64::MAX/2),
            scale in 0u32..=28,
        ) {
            let d = Decimal::from_i128_with_scale(mantissa as i128, scale);
            let q = Quantity::<Share>::new(d);
            let bytes = bincode::serialize(&q).unwrap();
            let back: Quantity<Share> = bincode::deserialize(&bytes).unwrap();
            prop_assert_eq!(q, back);
        }
    }
}

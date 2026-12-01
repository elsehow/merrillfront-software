//! Phantom-typed quantities. Mixing units is a compile error.
//!
//! `Quantity<Share> + Quantity<Bond>` does not typecheck. Mirrors the
//! [`crate::currency::Currency`] pattern.

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;
use std::marker::PhantomData;
use std::ops::{Add, Sub};

/// Marker trait for unit tag types (e.g. [`Share`], [`Bond`], [`OptionContract`]).
pub trait UnitTag: Send + Sync + 'static {
    /// Short label for the unit (e.g. "share", "bond", "option").
    fn label() -> &'static str;
}

/// Share of a stock or ETF.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Share;
impl UnitTag for Share {
    fn label() -> &'static str {
        "share"
    }
}

/// Individual bond.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bond;
impl UnitTag for Bond {
    fn label() -> &'static str {
        "bond"
    }
}

/// Single option contract (typically representing 100 underlying shares).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OptionContract;
impl UnitTag for OptionContract {
    fn label() -> &'static str {
        "option"
    }
}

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

    pub fn zero() -> Self {
        Self(Decimal::ZERO, PhantomData)
    }

    pub fn amount(&self) -> Decimal {
        self.0
    }
}

impl<U: UnitTag> Add for Quantity<U> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.0 + other.0)
    }
}

impl<U: UnitTag> Sub for Quantity<U> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self::new(self.0 - other.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    #[test]
    fn share_addition_preserves_tag() {
        let a = Quantity::<Share>::new(Decimal::from(10));
        let b = Quantity::<Share>::new(Decimal::from(20));
        let sum = a + b;
        assert_eq!(sum.amount(), Decimal::from(30));
    }

    #[test]
    fn bond_subtraction() {
        let a = Quantity::<Bond>::new(Decimal::from(30));
        let b = Quantity::<Bond>::new(Decimal::from(20));
        let diff = a - b;
        assert_eq!(diff.amount(), Decimal::from(10));
    }

    #[test]
    fn zero_constructors() {
        assert_eq!(Quantity::<Share>::zero().amount(), Decimal::ZERO);
        assert_eq!(Quantity::<Bond>::zero().amount(), Decimal::ZERO);
        assert_eq!(Quantity::<OptionContract>::zero().amount(), Decimal::ZERO);
    }

    #[test]
    fn tag_labels() {
        assert_eq!(Share::label(), "share");
        assert_eq!(Bond::label(), "bond");
        assert_eq!(OptionContract::label(), "option");
    }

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
        let q = Quantity::<Bond>::new(Decimal::new(-9_876_543_210_i64, 5));
        let bytes = bincode::serialize(&q).unwrap();
        let back: Quantity<Bond> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(q, back);
    }

    proptest! {
        #[test]
        fn quantity_arithmetic_preserves_decimal_precision(
            a_hundredths in 0i64..1_000_000_000_000,
            b_hundredths in 0i64..1_000_000_000_000,
        ) {
            let a = Quantity::<Share>::new(Decimal::new(a_hundredths, 2));
            let b = Quantity::<Share>::new(Decimal::new(b_hundredths, 2));
            let sum = a + b;
            prop_assert_eq!(sum.amount(), Decimal::new(a_hundredths, 2) + Decimal::new(b_hundredths, 2));
        }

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

    // Compile-time invariant: Quantity<Share> + Quantity<Bond> does not
    // typecheck. Documented; no runtime test possible.
}

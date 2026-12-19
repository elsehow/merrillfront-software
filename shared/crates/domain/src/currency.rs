//! Phantom-typed currency. Mixing currencies is a compile error.
//!
//! `Currency<USD> + Currency<CAD>` does not typecheck. Cross-currency conversion
//! is explicit.

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;
use std::marker::PhantomData;
use std::ops::{Add, Sub};

/// Planning reference FX shared by opening-lot defaults and the tax seam.
/// One CAD in USD; calibrated reference, not an observed acquisition rate.
/// Provenance: data/tax/PROVENANCE.toml. Real acquisition/realization FX
/// overrides this reference at the respective boundaries.
pub const REFERENCE_CAD_USD: Decimal = Decimal::from_parts(73, 0, 0, false, 2);

/// Marker trait for currency tag types (e.g. [`USD`], [`CAD`]).
pub trait CurrencyTag: Send + Sync + 'static {}

/// United States Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct USD;
impl CurrencyTag for USD {}

/// Canadian Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CAD;
impl CurrencyTag for CAD {}

/// Amount of money in currency `C`. Exact decimal arithmetic; no floats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Currency<C: CurrencyTag>(Decimal, PhantomData<C>);

// Manual serde (not derive) — see `decimal_serde` module docs for the full
// "why" (bincode + `deserialize_any` incompatibility, v1.0.6 32.4% perf
// cost). JSON wire form unchanged (`"123.45"` string); bincode wire form
// is a 20-byte `(i128 mantissa, u32 scale)` tuple.
impl_decimal_newtype_serde!(Currency<C: CurrencyTag>);

impl<C: CurrencyTag> Currency<C> {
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

impl<C: CurrencyTag> Add for Currency<C> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.0 + other.0)
    }
}

impl<C: CurrencyTag> Sub for Currency<C> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self::new(self.0 - other.0)
    }
}

// `unit_price * quantity = total`. Quantity is unit-tagged and dimensionally
// non-currency, so this is a one-way op with no Currency*Currency collision.
impl<C: CurrencyTag, U: crate::quantity::UnitTag> std::ops::Mul<crate::quantity::Quantity<U>>
    for Currency<C>
{
    type Output = Self;
    fn mul(self, q: crate::quantity::Quantity<U>) -> Self {
        Self::new(self.0 * q.amount())
    }
}

/// Scale a money amount by a dimensionless `Decimal` (a tax/FX rate is not
/// money). `Currency<C> * Decimal -> Currency<C>` keeps the currency tag.
impl<C: CurrencyTag> std::ops::Mul<rust_decimal::Decimal> for Currency<C> {
    type Output = Self;
    fn mul(self, rhs: rust_decimal::Decimal) -> Self {
        Currency::new(self.amount() * rhs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    #[test]
    fn usd_addition_preserves_tag() {
        let a = Currency::<USD>::new(Decimal::from(10));
        let b = Currency::<USD>::new(Decimal::from(20));
        let sum = a + b;
        assert_eq!(sum.amount(), Decimal::from(30));
    }

    #[test]
    fn usd_subtraction() {
        let a = Currency::<USD>::new(Decimal::from(30));
        let b = Currency::<USD>::new(Decimal::from(20));
        let diff = a - b;
        assert_eq!(diff.amount(), Decimal::from(10));
    }

    #[test]
    fn currency_times_quantity_yields_currency() {
        use crate::quantity::{Quantity, Share};
        let unit_price: Currency<USD> = Currency::new(Decimal::new(200, 0));
        let qty: Quantity<Share> = Quantity::new(Decimal::new(50, 0));
        let total = unit_price * qty;
        assert_eq!(total.amount(), Decimal::new(10_000, 0));
    }

    #[test]
    fn zero_constructors() {
        assert_eq!(Currency::<USD>::zero().amount(), Decimal::ZERO);
        assert_eq!(Currency::<CAD>::zero().amount(), Decimal::ZERO);
    }

    #[test]
    fn currency_serde_roundtrip() {
        let c = Currency::<USD>::new(Decimal::new(12345, 2)); // 123.45
        let json = serde_json::to_string(&c).unwrap();
        let back: Currency<USD> = serde_json::from_str(&json).unwrap();
        assert_eq!(c, back);
    }

    #[test]
    fn currency_bincode_wire_size_is_20_bytes() {
        let c = Currency::<USD>::new(Decimal::new(12345, 2));
        let bytes = bincode::serialize(&c).unwrap();
        assert_eq!(
            bytes.len(),
            20,
            "expected (i128, u32) = 20 bytes, got {}",
            bytes.len()
        );
    }

    #[test]
    fn currency_bincode_roundtrip() {
        let c = Currency::<USD>::new(Decimal::new(-9_876_543_210_i64, 5));
        let bytes = bincode::serialize(&c).unwrap();
        let back: Currency<USD> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(c, back);
    }

    proptest! {
        #[test]
        fn currency_arithmetic_preserves_decimal_precision(
            a_cents in 0i64..1_000_000_000_000,
            b_cents in 0i64..1_000_000_000_000,
        ) {
            let a = Currency::<USD>::new(Decimal::new(a_cents, 2));
            let b = Currency::<USD>::new(Decimal::new(b_cents, 2));
            let sum = a + b;
            prop_assert_eq!(sum.amount(), Decimal::new(a_cents, 2) + Decimal::new(b_cents, 2));
        }

        #[test]
        fn currency_bincode_roundtrip_proptest(
            mantissa in (i64::MIN/2)..(i64::MAX/2),
            scale in 0u32..=28,
        ) {
            let d = Decimal::from_i128_with_scale(mantissa as i128, scale);
            let c = Currency::<USD>::new(d);
            let bytes = bincode::serialize(&c).unwrap();
            let back: Currency<USD> = bincode::deserialize(&bytes).unwrap();
            prop_assert_eq!(c, back);
        }
    }
}

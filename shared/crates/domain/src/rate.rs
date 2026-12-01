//! Rate newtypes. [`TaxRate`], [`InterestRate`], and [`ReturnRate`] are
//! distinct types with no `From`/`Into` between them — never confused.

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;

macro_rules! rate_newtype {
    ($name:ident, $doc:literal) => {
        #[doc = $doc]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(Decimal);

        impl $name {
            pub fn new(value: Decimal) -> Self {
                Self(value)
            }

            pub fn value(&self) -> Decimal {
                self.0
            }

            pub fn zero() -> Self {
                Self(Decimal::ZERO)
            }
        }
    };
}

rate_newtype!(TaxRate, "Marginal/effective tax rate. e.g., 0.22 for 22%.");
rate_newtype!(InterestRate, "Interest rate. e.g., 0.05 for 5%.");
rate_newtype!(ReturnRate, "Investment return rate. e.g., 0.07 for 7%.");

// Manual serde — see `decimal_serde` module docs for the "why".
// JSON: string form ("0.22"); bincode: 20-byte `(i128, u32)` tuple.
impl_decimal_newtype_serde!(TaxRate);
impl_decimal_newtype_serde!(InterestRate);
impl_decimal_newtype_serde!(ReturnRate);

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn tax_rate_constructed_and_accessed() {
        let r = TaxRate::new(Decimal::new(22, 2)); // 0.22
        assert_eq!(r.value(), Decimal::new(22, 2));
    }

    #[test]
    fn interest_rate_constructed_and_accessed() {
        let r = InterestRate::new(Decimal::new(5, 2)); // 0.05
        assert_eq!(r.value(), Decimal::new(5, 2));
    }

    #[test]
    fn return_rate_constructed_and_accessed() {
        let r = ReturnRate::new(Decimal::new(7, 2)); // 0.07
        assert_eq!(r.value(), Decimal::new(7, 2));
    }

    #[test]
    fn rate_zero_constructors() {
        assert_eq!(TaxRate::zero().value(), Decimal::ZERO);
        assert_eq!(InterestRate::zero().value(), Decimal::ZERO);
        assert_eq!(ReturnRate::zero().value(), Decimal::ZERO);
    }

    #[test]
    fn rates_serde_roundtrip() {
        let r = TaxRate::new(Decimal::new(22, 2));
        let json = serde_json::to_string(&r).unwrap();
        let back: TaxRate = serde_json::from_str(&json).unwrap();
        assert_eq!(r, back);

        let r2 = InterestRate::new(Decimal::new(5, 2));
        let json2 = serde_json::to_string(&r2).unwrap();
        let back2: InterestRate = serde_json::from_str(&json2).unwrap();
        assert_eq!(r2, back2);

        let r3 = ReturnRate::new(Decimal::new(7, 2));
        let json3 = serde_json::to_string(&r3).unwrap();
        let back3: ReturnRate = serde_json::from_str(&json3).unwrap();
        assert_eq!(r3, back3);
    }

    #[test]
    fn tax_rate_bincode_wire_size_is_20_bytes() {
        let r = TaxRate::new(Decimal::new(22, 2));
        let bytes = bincode::serialize(&r).unwrap();
        assert_eq!(bytes.len(), 20);
    }

    #[test]
    fn return_rate_bincode_wire_size_is_20_bytes() {
        let r = ReturnRate::new(Decimal::new(7, 2));
        let bytes = bincode::serialize(&r).unwrap();
        assert_eq!(bytes.len(), 20);
    }

    #[test]
    fn interest_rate_bincode_wire_size_is_20_bytes() {
        let r = InterestRate::new(Decimal::new(5, 2));
        let bytes = bincode::serialize(&r).unwrap();
        assert_eq!(bytes.len(), 20);
    }

    #[test]
    fn tax_rate_bincode_roundtrip() {
        let r = TaxRate::new(Decimal::new(22, 2));
        let bytes = bincode::serialize(&r).unwrap();
        let back: TaxRate = bincode::deserialize(&bytes).unwrap();
        assert_eq!(r, back);
    }

    #[test]
    fn return_rate_bincode_roundtrip() {
        let r = ReturnRate::new(Decimal::new(73, 4));
        let bytes = bincode::serialize(&r).unwrap();
        let back: ReturnRate = bincode::deserialize(&bytes).unwrap();
        assert_eq!(r, back);
    }

    #[test]
    fn interest_rate_bincode_roundtrip() {
        let r = InterestRate::new(Decimal::new(5, 2));
        let bytes = bincode::serialize(&r).unwrap();
        let back: InterestRate = bincode::deserialize(&bytes).unwrap();
        assert_eq!(r, back);
    }

    // Compile-time check: TaxRate, InterestRate, ReturnRate are distinct
    // types with no From/Into between them. Documented; no runtime test
    // possible.
}

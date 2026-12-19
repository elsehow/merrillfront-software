//! The tax rate newtype.

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;

/// Marginal/effective tax rate. e.g., 0.22 for 22%.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaxRate(Decimal);

impl TaxRate {
    pub fn new(value: Decimal) -> Self {
        Self(value)
    }

    pub fn value(&self) -> Decimal {
        self.0
    }
}

// Manual serde — see `decimal_serde` module docs for the "why".
// JSON: string form ("0.22"); bincode: 20-byte `(i128, u32)` tuple.
impl_decimal_newtype_serde!(TaxRate);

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
    fn rates_serde_roundtrip() {
        let r = TaxRate::new(Decimal::new(22, 2));
        let json = serde_json::to_string(&r).unwrap();
        let back: TaxRate = serde_json::from_str(&json).unwrap();
        assert_eq!(r, back);
    }

    #[test]
    fn tax_rate_bincode_wire_size_is_20_bytes() {
        let r = TaxRate::new(Decimal::new(22, 2));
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
}

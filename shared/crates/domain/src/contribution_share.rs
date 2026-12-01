//! `ContributionShare` — fraction in [0, 1] representing a member's
//! contribution proportion to a jointly-owned account. Sum across owners
//! must equal 1.0 within Decimal-scale epsilon (ADR 0006).

use rust_decimal::Decimal;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ContributionShare(Decimal);

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum ContributionShareError {
    #[error("share {0} is outside [0, 1]")]
    OutOfRange(Decimal),
    #[error("contribution shares sum to {0}, expected 1.0 within 1e-6")]
    SumNotOne(Decimal),
}

impl ContributionShare {
    pub fn new(share: Decimal) -> Result<Self, ContributionShareError> {
        if share < Decimal::ZERO || share > Decimal::ONE {
            return Err(ContributionShareError::OutOfRange(share));
        }
        Ok(Self(share))
    }

    pub fn value(&self) -> Decimal {
        self.0
    }
}

// Manual serde — see `decimal_serde` module docs for the "why".
// JSON: string form ("0.5"); bincode: 20-byte `(i128, u32)` tuple.
impl serde::Serialize for ContributionShare {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        crate::decimal_serde::serialize_decimal(self.0, s)
    }
}

impl<'de> serde::Deserialize<'de> for ContributionShare {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v = crate::decimal_serde::deserialize_decimal(d)?;
        ContributionShare::new(v).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    #[test]
    fn share_in_range_accepted() {
        assert!(ContributionShare::new(Decimal::from_str("0.5").unwrap()).is_ok());
        assert!(ContributionShare::new(Decimal::ZERO).is_ok());
        assert!(ContributionShare::new(Decimal::ONE).is_ok());
    }

    #[test]
    fn share_out_of_range_rejected() {
        assert!(ContributionShare::new(Decimal::from_str("1.5").unwrap()).is_err());
        assert!(ContributionShare::new(Decimal::from_str("-0.1").unwrap()).is_err());
    }
}

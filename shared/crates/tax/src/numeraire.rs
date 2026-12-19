//! Explicit monetary units at the simulation/tax boundary. Tax records and
//! carryforwards are nominal; the portfolio uses purchasing-power dollars.
//! A price level is a conversion, not an instruction to index a tax rule.

use domain::currency::{Currency, CurrencyTag};
use rust_decimal::Decimal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PriceLevel(Decimal);

impl PriceLevel {
    pub const BASE: Self = Self(Decimal::ONE);

    pub fn new(value: Decimal) -> Option<Self> {
        (value > Decimal::ZERO).then_some(Self(value))
    }

    pub fn value(self) -> Decimal {
        self.0
    }

    pub fn nominal<C: CurrencyTag>(self, real: Currency<C>) -> Currency<C> {
        Currency::new(real.amount() * self.0)
    }

    pub fn real<C: CurrencyTag>(self, nominal: Currency<C>) -> Currency<C> {
        Currency::new(nominal.amount() / self.0)
    }
}

impl serde::Serialize for PriceLevel {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        domain::decimal_serde::serialize(&self.0, s)
    }
}
impl<'de> serde::Deserialize<'de> for PriceLevel {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let value = domain::decimal_serde::deserialize(d)?;
        Self::new(value).ok_or_else(|| serde::de::Error::custom("price level must be positive"))
    }
}

/// Declared indices for each jurisdiction's indexed tables. These are not
/// payment prices; the policy supplies each country's indexing assumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableIndices {
    pub us: PriceLevel,
    pub ca: PriceLevel,
    /// None preserves the historical explicitly shared federal/provincial policy.
    /// New separate-table policies record the provincial index here.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bc: Option<PriceLevel>,
}
impl TableIndices {
    pub fn bc_index(self) -> PriceLevel {
        self.bc.unwrap_or(self.ca)
    }
    pub const BASE: Self = Self {
        bc: None,
        us: PriceLevel::BASE,
        ca: PriceLevel::BASE,
    };
}
impl From<PriceLevel> for TableIndices {
    fn from(shared: PriceLevel) -> Self {
        Self {
            bc: None,
            us: shared,
            ca: shared,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{Currency, USD};

    #[test]
    fn separate_bc_index_roundtrips() {
        let mut separate = TableIndices::BASE;
        separate.bc = Some(PriceLevel::new(Decimal::new(125, 2)).unwrap());
        let encoded = serde_json::to_value(separate).unwrap();
        assert_eq!(encoded["bc"], "1.25");
        assert_eq!(
            serde_json::from_value::<TableIndices>(encoded).unwrap(),
            separate
        );
    }

    #[test]
    fn inflation_and_deflation_roundtrip_and_invalid_levels_fail() {
        assert!(PriceLevel::new(Decimal::ZERO).is_none());
        assert!(PriceLevel::new(-Decimal::ONE).is_none());
        for value in [Decimal::new(5, 1), Decimal::ONE, Decimal::from(2)] {
            let p = PriceLevel::new(value).unwrap();
            let amount = Currency::<USD>::new(Decimal::from(12345));
            assert_eq!(p.real(p.nominal(amount)), amount);
        }
    }
}

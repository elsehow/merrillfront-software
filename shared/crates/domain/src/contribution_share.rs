//! `ContributionShare` — fraction in [0, 1] representing a member's
//! contribution proportion to a jointly-owned account. `ContributionShares`
//! holds every owner's share, and they sum to 1.0 within Decimal-scale
//! epsilon (ADR 0006) however they are built or read.

use crate::id::MemberId;
use rust_decimal::Decimal;
use std::collections::BTreeMap;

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

/// Each owner's share of an account, keyed in `MemberId` order. The shares
/// add up to one, give or take a millionth, so they cannot all be zero and
/// there is always someone to divide income among. Income is divided by each
/// share over all of them, so shares a millionth short of one lose nothing.
///
/// The map is private: [`ContributionShares::new`] is the only way to build
/// one, and reading one from JSON or bincode goes through it too. The wire
/// form is the bare map.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(
    try_from = "BTreeMap<MemberId, ContributionShare>",
    into = "BTreeMap<MemberId, ContributionShare>"
)]
pub struct ContributionShares(BTreeMap<MemberId, ContributionShare>);

impl ContributionShares {
    /// Refuses shares that do not add up to one within ADR 0006 epsilon
    /// (1e-6), including none at all.
    pub fn new(
        shares: BTreeMap<MemberId, ContributionShare>,
    ) -> Result<Self, ContributionShareError> {
        let sum: Decimal = shares.values().map(|s| s.value()).sum();
        let eps = Decimal::new(1, 6); // 1e-6
        if (sum - Decimal::ONE).abs() > eps {
            return Err(ContributionShareError::SumNotOne(sum));
        }
        Ok(Self(shares))
    }

    /// Each owner and their share, in `MemberId` order.
    pub fn iter(&self) -> impl Iterator<Item = (&MemberId, &ContributionShare)> {
        self.0.iter()
    }
}

impl TryFrom<BTreeMap<MemberId, ContributionShare>> for ContributionShares {
    type Error = ContributionShareError;
    fn try_from(shares: BTreeMap<MemberId, ContributionShare>) -> Result<Self, Self::Error> {
        Self::new(shares)
    }
}

impl From<ContributionShares> for BTreeMap<MemberId, ContributionShare> {
    fn from(shares: ContributionShares) -> Self {
        shares.0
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

    fn share(value: &str) -> ContributionShare {
        ContributionShare::new(Decimal::from_str(value).unwrap()).unwrap()
    }

    #[test]
    fn shares_are_checked_when_read_from_json_and_bincode() {
        let (a, b) = (MemberId::new(), MemberId::new());
        let good = BTreeMap::from([(a, share("0.6")), (b, share("0.4"))]);
        let shares = ContributionShares::new(good.clone()).unwrap();
        // The wire form is the bare map, as before.
        let json = serde_json::to_string(&shares).unwrap();
        assert_eq!(json, serde_json::to_string(&good).unwrap());
        assert_eq!(
            serde_json::from_str::<ContributionShares>(&json).unwrap(),
            shares
        );
        let bytes = bincode::serialize(&shares).unwrap();
        assert_eq!(
            bincode::deserialize::<ContributionShares>(&bytes).unwrap(),
            shares
        );
        for bad in [
            BTreeMap::from([(a, share("0.6")), (b, share("0.5"))]),
            BTreeMap::from([(a, share("0.5"))]),
            BTreeMap::new(),
        ] {
            assert!(ContributionShares::new(bad.clone()).is_err());
            let json = serde_json::to_string(&bad).unwrap();
            assert!(serde_json::from_str::<ContributionShares>(&json).is_err());
            let bytes = bincode::serialize(&bad).unwrap();
            assert!(bincode::deserialize::<ContributionShares>(&bytes).is_err());
        }
    }
}

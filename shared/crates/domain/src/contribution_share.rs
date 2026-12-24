//! Each owner's share of a jointly-owned account.

use crate::id::MemberId;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// The wire form of one share: an exact decimal string.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
struct Share(#[serde(with = "crate::decimal_serde")] Decimal);

/// Each owner's share of an account, from 0 to 1, keyed in `MemberId` order.
/// The shares add up to one, give or take a millionth, so they cannot all be
/// zero and there is always someone to divide income among. Income is divided
/// by each share over all of them, so shares a millionth short of one lose
/// nothing.
///
/// The map is private: [`ContributionShares::new`] is the only way to build
/// one, and reading one goes through it too. The wire form is the bare map.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "BTreeMap<MemberId, Share>")]
pub struct ContributionShares(BTreeMap<MemberId, Share>);

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum ContributionShareError {
    #[error("share {0} is outside [0, 1]")]
    OutOfRange(Decimal),
    #[error("contribution shares sum to {0}, expected 1.0 within 1e-6")]
    SumNotOne(Decimal),
}

impl ContributionShares {
    pub fn new(shares: BTreeMap<MemberId, Decimal>) -> Result<Self, ContributionShareError> {
        for &share in shares.values() {
            if share < Decimal::ZERO || share > Decimal::ONE {
                return Err(ContributionShareError::OutOfRange(share));
            }
        }
        let sum: Decimal = shares.values().sum();
        if (sum - Decimal::ONE).abs() > Decimal::new(1, 6) {
            return Err(ContributionShareError::SumNotOne(sum));
        }
        Ok(Self(
            shares.into_iter().map(|(m, s)| (m, Share(s))).collect(),
        ))
    }

    /// Each owner and their share, in `MemberId` order.
    pub fn iter(&self) -> impl Iterator<Item = (MemberId, Decimal)> {
        self.0.iter().map(|(member, share)| (*member, share.0))
    }
}

impl TryFrom<BTreeMap<MemberId, Share>> for ContributionShares {
    type Error = ContributionShareError;
    fn try_from(shares: BTreeMap<MemberId, Share>) -> Result<Self, Self::Error> {
        Self::new(shares.into_iter().map(|(m, s)| (m, s.0)).collect())
    }
}

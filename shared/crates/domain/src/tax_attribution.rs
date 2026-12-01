//! `TaxAttribution` — who within a household reports an account's income on
//! which tax return. Orthogonal to `Jurisdiction` (which rule book) and to
//! `legal_owners` (brokerage's title).
//!
//! Per arch doc § Joint vs individual accounts.

use crate::contribution_share::{ContributionShare, ContributionShareError};
use crate::id::MemberId;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TaxAttribution {
    /// One person reports all income on their return (typical IRA, RRSP).
    SoleOwner(MemberId),
    /// CA-style §74.1 attribution: income reported by contributor share.
    /// Weights sum to 1.0; stored as `BTreeMap` for deterministic order.
    SplitByContribution(BTreeMap<MemberId, ContributionShare>),
    /// US MFJ-style: both spouses jointly report all income on a joint return.
    JointAndSeveral(BTreeSet<MemberId>),
}

impl TaxAttribution {
    /// Construct a `SplitByContribution` enforcing sum-to-one within ADR 0006
    /// epsilon (1e-6).
    pub fn split_by_contribution(
        shares: BTreeMap<MemberId, ContributionShare>,
    ) -> Result<Self, ContributionShareError> {
        let sum: Decimal = shares.values().map(|s| s.value()).sum();
        let eps = Decimal::new(1, 6); // 1e-6
        if (sum - Decimal::ONE).abs() > eps {
            return Err(ContributionShareError::SumNotOne(sum));
        }
        Ok(Self::SplitByContribution(shares))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    #[test]
    fn sole_owner_serde_roundtrip() {
        let m = MemberId::new();
        let t = TaxAttribution::SoleOwner(m);
        let json = serde_json::to_string(&t).unwrap();
        let back: TaxAttribution = serde_json::from_str(&json).unwrap();
        assert_eq!(t, back);
    }

    #[test]
    fn split_by_contribution_preserves_weights() {
        let a = MemberId::new();
        let b = MemberId::new();
        let mut shares = BTreeMap::new();
        shares.insert(
            a,
            ContributionShare::new(Decimal::from_str("0.8").unwrap()).unwrap(),
        );
        shares.insert(
            b,
            ContributionShare::new(Decimal::from_str("0.2").unwrap()).unwrap(),
        );
        let t = TaxAttribution::split_by_contribution(shares).unwrap();
        let json = serde_json::to_string(&t).unwrap();
        let back: TaxAttribution = serde_json::from_str(&json).unwrap();
        assert_eq!(t, back);
    }

    #[test]
    fn joint_and_several_is_symmetric_in_member_set() {
        let a = MemberId::new();
        let b = MemberId::new();
        let mut s1 = BTreeSet::new();
        s1.insert(a);
        s1.insert(b);
        let mut s2 = BTreeSet::new();
        s2.insert(b);
        s2.insert(a);
        assert_eq!(
            TaxAttribution::JointAndSeveral(s1),
            TaxAttribution::JointAndSeveral(s2)
        );
    }
}

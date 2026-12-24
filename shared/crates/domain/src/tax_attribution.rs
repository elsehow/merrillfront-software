//! `TaxAttribution` — who within a household reports an account's income on
//! which tax return.
//!
//! Every attribution names at least one owner, and gives each a weight.
//!
//! An attribution is also how the account is held, as the specification's
//! `Holding` is (`shared/spec/Merrillfront/Core/Ownership/Spec.lean`): alone or in
//! common, each owner's share their own (`SoleOwner`, `SplitByContribution`),
//! or jointly with right of survivorship (`JointAndSeveral`, `Joint`). The
//! weights are what each owner furnished toward the account.

use crate::contribution_share::ContributionShares;
use crate::id::MemberId;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TaxAttribution {
    /// One person reports all income on their return (typical IRA, RRSP).
    SoleOwner(MemberId),
    /// CA-style §74.1 attribution: income reported by contributor share.
    SplitByContribution(ContributionShares),
    /// Held jointly. With nothing else stated, each owner reports an equal
    /// part of the income. A US married-filing-jointly return adds the parts
    /// back together; Canadian returns are separate.
    JointAndSeveral(JointOwners),
    /// Held jointly with right of survivorship, or by spouses as tenants by
    /// the entirety, each owner with the share of the account they furnished.
    /// Income is divided by those shares.
    Joint(ContributionShares),
}

/// The members who hold an account jointly: at least one, in `MemberId`
/// order. The wire form is the bare set.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "BTreeSet<MemberId>", into = "BTreeSet<MemberId>")]
pub struct JointOwners(BTreeSet<MemberId>);

#[derive(Debug, thiserror::Error, PartialEq, Eq)]
#[error("a joint account needs at least one owner")]
pub struct NoJointOwner;

impl TryFrom<BTreeSet<MemberId>> for JointOwners {
    type Error = NoJointOwner;
    fn try_from(owners: BTreeSet<MemberId>) -> Result<Self, Self::Error> {
        if owners.is_empty() {
            return Err(NoJointOwner);
        }
        Ok(Self(owners))
    }
}

impl From<JointOwners> for BTreeSet<MemberId> {
    fn from(owners: JointOwners) -> Self {
        owners.0
    }
}

impl TaxAttribution {
    /// Whether the account is held jointly with right of survivorship (the
    /// specification's `Holding.joint`), which takes at least two owners. A
    /// joint attribution with one owner is held alone.
    pub fn is_joint(&self) -> bool {
        matches!(self, Self::JointAndSeveral(_) | Self::Joint(_)) && self.weights().len() >= 2
    }

    /// Each owner and the weight their part of the income is divided by, in
    /// `MemberId` order. Only the proportions matter: a sole owner weighs
    /// one, a split or `Joint` owner their share, and each `JointAndSeveral`
    /// owner one.
    pub fn weights(&self) -> Vec<(MemberId, Decimal)> {
        match self {
            Self::SoleOwner(member) => vec![(*member, Decimal::ONE)],
            Self::JointAndSeveral(owners) => owners.0.iter().map(|m| (*m, Decimal::ONE)).collect(),
            Self::SplitByContribution(shares) | Self::Joint(shares) => shares.iter().collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ADA: &str = "00000000-0000-0000-0000-000000000001";
    const BEN: &str = "00000000-0000-0000-0000-000000000002";

    /// Each form reads from JSON, gives its owners' weights, and writes back
    /// as it was.
    #[test]
    fn every_attribution_reads_from_json_and_weighs_its_owners() {
        for (json, weights, joint) in [
            (format!(r#"{{"SoleOwner":"{ADA}"}}"#), vec!["1"], false),
            (
                format!(r#"{{"SplitByContribution":{{"{ADA}":"0.4","{BEN}":"0.6"}}}}"#),
                vec!["0.4", "0.6"],
                false,
            ),
            (
                format!(r#"{{"JointAndSeveral":["{ADA}","{BEN}"]}}"#),
                vec!["1", "1"],
                true,
            ),
            // A joint attribution of one owner is held alone.
            (
                format!(r#"{{"JointAndSeveral":["{ADA}"]}}"#),
                vec!["1"],
                false,
            ),
            (
                format!(r#"{{"Joint":{{"{ADA}":"0.25","{BEN}":"0.75"}}}}"#),
                vec!["0.25", "0.75"],
                true,
            ),
        ] {
            let read: TaxAttribution = serde_json::from_str(&json).unwrap();
            let got = read.weights();
            for (n, (owner, weight)) in got.iter().enumerate() {
                assert_eq!(*owner, MemberId::from_u128(n as u128 + 1), "{json}");
                assert_eq!(weight.to_string(), weights[n], "{json}");
            }
            assert_eq!(got.len(), weights.len(), "{json}");
            assert_eq!(read.is_joint(), joint, "{json}");
            assert_eq!(serde_json::to_string(&read).unwrap(), json);
        }
    }

    /// No owner at all, a share outside 0 to 1, and shares that do not add up
    /// to one are refused.
    #[test]
    fn an_attribution_that_does_not_divide_the_whole_is_refused() {
        for json in [
            r#"{"JointAndSeveral":[]}"#.to_string(),
            r#"{"Joint":{}}"#.to_string(),
            format!(r#"{{"Joint":{{"{ADA}":"0.6","{BEN}":"0.5"}}}}"#),
            format!(r#"{{"SplitByContribution":{{"{ADA}":"0.5"}}}}"#),
            format!(r#"{{"SplitByContribution":{{"{ADA}":"1.5","{BEN}":"-0.5"}}}}"#),
            format!(r#"{{"SplitByContribution":{{"{ADA}":0.4,"{BEN}":0.6}}}}"#),
        ] {
            assert!(
                serde_json::from_str::<TaxAttribution>(&json).is_err(),
                "{json}"
            );
        }
    }
}

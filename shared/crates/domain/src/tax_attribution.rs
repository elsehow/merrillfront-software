//! `TaxAttribution` — who within a household reports an account's income on
//! which tax return. Orthogonal to `Jurisdiction` (which rule book) and to
//! `legal_owners` (brokerage's title).
//!
//! Per arch doc § Joint vs individual accounts.
//!
//! Every attribution names at least one owner, and gives each a weight.
//!
//! An attribution is also how the account is held, as the specification's
//! `Holding` is (`shared/spec/Merrillfront/Core/Ownership/Spec.lean`): alone or in
//! common, each owner's share their own (`SoleOwner`, `SplitByContribution`),
//! or jointly with right of survivorship (`JointAndSeveral`, `Joint`). The
//! weights are what each owner furnished toward the account.

use crate::contribution_share::{ContributionShare, ContributionShareError, ContributionShares};
use crate::id::MemberId;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TaxAttribution {
    /// One person reports all income on their return (typical IRA, RRSP).
    SoleOwner(MemberId),
    /// CA-style §74.1 attribution: income reported by contributor share.
    /// Weights sum to 1.0; stored in `MemberId` order.
    SplitByContribution(ContributionShares),
    /// Held jointly. With nothing else stated, each owner reports an equal
    /// part of the income. A US married-filing-jointly return adds the parts
    /// back together; Canadian returns are separate.
    JointAndSeveral(JointOwners),
    /// Held jointly with right of survivorship, or by spouses as tenants by
    /// the entirety, by two or more owners, each with the share of the account
    /// they furnished. Income is divided by those shares. Appended for binary
    /// stability; built through [`TaxAttribution::joint`].
    Joint(ContributionShares),
}

/// A joint holding names fewer than two owners.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
#[error("a joint holding needs at least two owners")]
pub struct TooFewJointOwners;

/// The members who hold an account jointly: at least one, in `MemberId`
/// order. Built and read only through [`JointOwners::new`]; the wire form is
/// the bare set.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "BTreeSet<MemberId>", into = "BTreeSet<MemberId>")]
pub struct JointOwners(BTreeSet<MemberId>);

#[derive(Debug, thiserror::Error, PartialEq, Eq)]
#[error("a joint account needs at least one owner")]
pub struct NoJointOwner;

impl JointOwners {
    pub fn new(owners: BTreeSet<MemberId>) -> Result<Self, NoJointOwner> {
        if owners.is_empty() {
            return Err(NoJointOwner);
        }
        Ok(Self(owners))
    }

    pub fn iter(&self) -> impl Iterator<Item = &MemberId> {
        self.0.iter()
    }
}

impl TryFrom<BTreeSet<MemberId>> for JointOwners {
    type Error = NoJointOwner;
    fn try_from(owners: BTreeSet<MemberId>) -> Result<Self, Self::Error> {
        Self::new(owners)
    }
}

impl From<JointOwners> for BTreeSet<MemberId> {
    fn from(owners: JointOwners) -> Self {
        owners.0
    }
}

impl TaxAttribution {
    /// Construct a `SplitByContribution` enforcing sum-to-one within ADR 0006
    /// epsilon (1e-6).
    pub fn split_by_contribution(
        shares: BTreeMap<MemberId, ContributionShare>,
    ) -> Result<Self, ContributionShareError> {
        ContributionShares::new(shares).map(Self::SplitByContribution)
    }

    /// Construct a `JointAndSeveral` of at least one owner.
    pub fn joint_and_several(owners: BTreeSet<MemberId>) -> Result<Self, NoJointOwner> {
        JointOwners::new(owners).map(Self::JointAndSeveral)
    }

    /// Construct a `Joint` holding of at least two owners, each with what
    /// they furnished.
    pub fn joint(shares: ContributionShares) -> Result<Self, TooFewJointOwners> {
        if shares.iter().count() < 2 {
            return Err(TooFewJointOwners);
        }
        Ok(Self::Joint(shares))
    }

    /// Whether the account is held jointly with right of survivorship (the
    /// specification's `Holding.joint`), which takes at least two owners. A
    /// joint attribution with one owner is held alone.
    pub fn is_joint(&self) -> bool {
        match self {
            Self::JointAndSeveral(owners) => owners.iter().count() >= 2,
            Self::Joint(shares) => shares.iter().count() >= 2,
            Self::SoleOwner(_) | Self::SplitByContribution(_) => false,
        }
    }

    /// Everyone who owns some of the account, in `MemberId` order.
    pub fn owners(&self) -> Vec<MemberId> {
        self.weights()
            .into_iter()
            .map(|(member, _)| member)
            .collect()
    }

    /// A member's weight: zero if they are not an owner.
    pub fn weight_of(&self, member: MemberId) -> Decimal {
        self.weights()
            .into_iter()
            .find(|(owner, _)| *owner == member)
            .map_or(Decimal::ZERO, |(_, weight)| weight)
    }

    /// Each owner and the weight their part of the income is divided by, in
    /// `MemberId` order. Only the proportions matter: a sole owner weighs
    /// one, a split or `Joint` owner their share, and each `JointAndSeveral`
    /// owner one.
    pub fn weights(&self) -> Vec<(MemberId, Decimal)> {
        match self {
            Self::SoleOwner(member) => vec![(*member, Decimal::ONE)],
            Self::SplitByContribution(shares) => shares
                .iter()
                .map(|(member, share)| (*member, share.value()))
                .collect(),
            Self::JointAndSeveral(owners) => owners
                .iter()
                .map(|member| (*member, Decimal::ONE))
                .collect(),
            Self::Joint(shares) => shares
                .iter()
                .map(|(member, share)| (*member, share.value()))
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    fn share(value: &str) -> ContributionShare {
        ContributionShare::new(Decimal::from_str(value).unwrap()).unwrap()
    }

    /// Four members in `MemberId` order.
    fn four() -> [MemberId; 4] {
        let mut ids: Vec<_> = (0..4).map(|_| MemberId::new()).collect();
        ids.sort();
        [ids[0], ids[1], ids[2], ids[3]]
    }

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
            TaxAttribution::joint_and_several(s1).unwrap(),
            TaxAttribution::joint_and_several(s2).unwrap()
        );
    }

    #[test]
    fn a_joint_account_without_owners_is_refused_when_built_or_read() {
        assert_eq!(
            TaxAttribution::joint_and_several(BTreeSet::new()),
            Err(NoJointOwner)
        );
        let json = r#"{"JointAndSeveral":[]}"#;
        assert!(serde_json::from_str::<TaxAttribution>(json).is_err());
        let m = MemberId::new();
        let joint = TaxAttribution::joint_and_several([m].into()).unwrap();
        let json = serde_json::to_string(&joint).unwrap();
        assert_eq!(json, format!(r#"{{"JointAndSeveral":["{m}"]}}"#));
        assert_eq!(
            serde_json::from_str::<TaxAttribution>(&json).unwrap(),
            joint
        );
    }

    /// Shares that do not add up to one, or none at all, are refused whether
    /// they are built or read from JSON. Well-formed shares read back as they
    /// were written.
    #[test]
    fn shares_that_do_not_add_up_to_one_are_refused_when_built_or_read() {
        let member = MemberId::new();
        for shares in [BTreeMap::from([(member, share("0.5"))]), BTreeMap::new()] {
            assert!(TaxAttribution::split_by_contribution(shares.clone()).is_err());
            assert!(ContributionShares::new(shares.clone()).is_err());
            let json = format!(
                r#"{{"SplitByContribution":{}}}"#,
                serde_json::to_string(&shares).unwrap()
            );
            assert!(serde_json::from_str::<TaxAttribution>(&json).is_err());
        }
        let split = TaxAttribution::split_by_contribution(BTreeMap::from([
            (member, share("0.4")),
            (MemberId::new(), share("0.6")),
        ]))
        .unwrap();
        let json = serde_json::to_string(&split).unwrap();
        assert_eq!(
            serde_json::from_str::<TaxAttribution>(&json).unwrap(),
            split
        );
    }

    #[test]
    fn a_joint_holding_needs_two_owners() {
        let [ada, ben, ..] = four();
        assert_eq!(
            TaxAttribution::joint(
                ContributionShares::new(BTreeMap::from([(ada, share("1"))])).unwrap()
            ),
            Err(TooFewJointOwners)
        );
        // A joint attribution of one owner is held alone.
        assert!(
            !TaxAttribution::joint_and_several([ada].into())
                .unwrap()
                .is_joint()
        );
        assert!(
            TaxAttribution::joint_and_several([ada, ben].into())
                .unwrap()
                .is_joint()
        );
    }
}

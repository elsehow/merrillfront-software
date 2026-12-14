//! `TaxAttribution` — who within a household reports an account's income on
//! which tax return. Orthogonal to `Jurisdiction` (which rule book) and to
//! `legal_owners` (brokerage's title).
//!
//! Per arch doc § Joint vs individual accounts.
//!
//! An account's income is divided among its owners by weights, as
//! `shared/spec/Merrillfront/Core/Shares/Spec.lean` divides it (`Shares.parts`): the
//! parts add up to exactly the whole, and each is within a cent of its owner's
//! exact share. Every attribution names at least one owner, so there is always
//! someone to divide among.
//!
//! An attribution is also how the account is held, as the specification's
//! `Holding` is (`shared/spec/Merrillfront/Core/Ownership/Spec.lean`): alone or in
//! common, each owner's share their own (`SoleOwner`, `SplitByContribution`),
//! or jointly with right of survivorship (`JointAndSeveral`, `Joint`). The
//! weights are what each owner furnished toward the account. At a death the
//! dead owner's weight passes to their successors ([`TaxAttribution::pass`]).

use crate::contribution_share::{ContributionShare, ContributionShareError, ContributionShares};
use crate::id::MemberId;
use rust_decimal::{Decimal, RoundingStrategy};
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

    /// Who takes `died`'s share of this account at their death, each with a
    /// weight, by how it is held (`Death.successorsOf` in the
    /// specification). Held jointly with right of survivorship, the surviving
    /// joint owners take it alike, by survivorship: joint tenants hold equal
    /// undivided interests, and no will or beneficiary designation changes
    /// that. Held alone or in common, it passes to `successors`: the
    /// surviving spouse, or else the heirs in their shares.
    pub fn takers(
        &self,
        died: MemberId,
        successors: &[(MemberId, Decimal)],
    ) -> Vec<(MemberId, Decimal)> {
        if self.is_joint() {
            self.owners()
                .into_iter()
                .filter(|owner| *owner != died)
                .map(|owner| (owner, Decimal::ONE))
                .collect()
        } else {
            successors.to_vec()
        }
    }

    /// The ownership after `died`'s death, their share passed to whoever
    /// takes it ([`Self::takers`]), as the specification's
    /// `Death.passHolding` passes it. `None` if no one takes it: held alone
    /// or in common with no successors.
    pub fn pass_at_death(
        &self,
        died: MemberId,
        successors: &[(MemberId, Decimal)],
    ) -> Option<Self> {
        self.pass(died, &self.takers(died, successors))
    }

    /// The ownership after `died`'s share has passed to `successors`, each
    /// with a weight, as the specification's `Ownership.passTo` passes it:
    /// every other owner's weight is multiplied by the successors' total
    /// weight, and each successor gains the dead owner's weight times theirs.
    /// If `died` had no share, they are only taken off the list. Either way
    /// `died` owns nothing afterwards. One owner left holds the account
    /// alone; several hold it as it was held, jointly or in common, as
    /// `Death.passHolding` keeps a joint holding joint while two owners or
    /// more are left. `None` if the successors are
    /// none, weigh nothing, include `died`, or name someone twice, or if no
    /// one would be left.
    pub fn pass(&self, died: MemberId, successors: &[(MemberId, Decimal)]) -> Option<Self> {
        let succession: Decimal = successors.iter().map(|(_, weight)| *weight).sum();
        let named: BTreeSet<MemberId> = successors.iter().map(|(member, _)| *member).collect();
        if successors.is_empty()
            || succession <= Decimal::ZERO
            || successors.iter().any(|(_, weight)| *weight < Decimal::ZERO)
            || named.contains(&died)
            || named.len() != successors.len()
        {
            return None;
        }
        let before = self.weights();
        let theirs = self.weight_of(died);
        let mut after: BTreeMap<MemberId, Decimal> = BTreeMap::new();
        for (member, weight) in before.iter().filter(|(member, _)| *member != died) {
            let weight = if theirs.is_zero() {
                *weight
            } else {
                *weight * succession
            };
            after.insert(*member, weight);
        }
        if !theirs.is_zero() {
            for (member, weight) in successors {
                *after.entry(*member).or_default() += theirs * *weight;
            }
        }
        let total: Decimal = after.values().copied().sum();
        if after.is_empty() || total <= Decimal::ZERO {
            return None;
        }
        if after.len() == 1 {
            return after.keys().next().map(|only| Self::SoleOwner(*only));
        }
        let shares = ContributionShares::new(
            after
                .iter()
                .map(|(member, weight)| Ok((*member, ContributionShare::new(*weight / total)?)))
                .collect::<Result<_, ContributionShareError>>()
                .ok()?,
        )
        .ok()?;
        if self.is_joint() {
            Some(Self::Joint(shares))
        } else {
            Some(Self::SplitByContribution(shares))
        }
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

    /// Divide `amount` among the owners by their weights, in `MemberId`
    /// order, as the specification's `Shares.parts` does. Each owner's part
    /// is the amount up to the end of their weight, rounded down to a cent,
    /// less the amount up to its start, rounded down to a cent; the last cut
    /// is the whole amount, unrounded. So the parts add up to exactly
    /// `amount`, each is within a cent of its exact share, and a fraction of
    /// a cent one owner's part rounds away is carried into the next owner's.
    /// A loss is divided as the gain of the same size would be, negated. A
    /// sole owner's part is `amount` itself.
    pub fn divide(&self, amount: Decimal) -> Vec<(MemberId, Decimal)> {
        if let Self::SoleOwner(member) = self {
            return vec![(*member, amount)];
        }
        let weights = self.weights();
        let total: Decimal = weights.iter().map(|(_, weight)| *weight).sum();
        let whole = amount.abs();
        let mut before = Decimal::ZERO;
        let mut cut = Decimal::ZERO;
        weights
            .into_iter()
            .map(|(member, weight)| {
                before += weight;
                let next = if before == total {
                    whole
                } else {
                    (whole * before / total).round_dp_with_strategy(2, RoundingStrategy::ToZero)
                };
                let part = next - cut;
                cut = next;
                let part = if amount < Decimal::ZERO && !part.is_zero() {
                    -part
                } else {
                    part
                };
                (member, part)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    fn d(value: &str) -> Decimal {
        Decimal::from_str(value).unwrap()
    }

    fn two() -> (MemberId, MemberId) {
        let (a, b) = (MemberId::new(), MemberId::new());
        (a.min(b), a.max(b))
    }

    fn split(shares: &[(MemberId, &str)]) -> TaxAttribution {
        TaxAttribution::split_by_contribution(
            shares
                .iter()
                .map(|(m, s)| (*m, ContributionShare::new(d(s)).unwrap()))
                .collect(),
        )
        .unwrap()
    }

    fn parts(attribution: &TaxAttribution, amount: &str) -> Vec<Decimal> {
        attribution
            .divide(d(amount))
            .into_iter()
            .map(|(_, part)| part)
            .collect()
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

    #[test]
    fn a_sole_owner_gets_the_amount_itself() {
        let m = MemberId::new();
        for amount in ["9000", "0.123456789", "-12.5", "0"] {
            assert_eq!(
                TaxAttribution::SoleOwner(m).divide(d(amount)),
                vec![(m, d(amount))]
            );
        }
    }

    #[test]
    fn a_split_account_divides_by_its_shares() {
        let (a, b) = two();
        let quarter = split(&[(a, "0.25"), (b, "0.75")]);
        assert_eq!(
            quarter.divide(d("9000")),
            vec![(a, d("2250")), (b, d("6750"))]
        );
        // A cent that cannot be divided goes to the second owner, whose cut
        // ends at the whole.
        assert_eq!(parts(&quarter, "0.01"), [d("0"), d("0.01")]);
        // A loss is divided as the same gain would be.
        assert_eq!(parts(&quarter, "-9000.01"), [d("-2250"), d("-6750.01")]);
    }

    #[test]
    fn a_joint_account_divides_equally() {
        let (a, b) = two();
        let joint = TaxAttribution::joint_and_several([a, b].into()).unwrap();
        assert_eq!(
            joint.divide(d("0.03")),
            vec![(a, d("0.01")), (b, d("0.02"))]
        );
    }

    #[test]
    fn parts_add_up_to_the_whole_and_each_is_within_a_cent() {
        let ids: Vec<_> = {
            let mut ids: Vec<_> = (0..3).map(|_| MemberId::new()).collect();
            ids.sort();
            ids
        };
        let thirds = split(&[
            (ids[0], "0.333333"),
            (ids[1], "0.333333"),
            (ids[2], "0.333333"),
        ]);
        for amount in ["1000000", "0.01", "123.456789", "-77.77", "0"] {
            let whole = d(amount);
            let parts = parts(&thirds, amount);
            assert_eq!(parts.iter().copied().sum::<Decimal>(), whole, "{amount}");
            for part in parts {
                assert!(
                    (part - whole / Decimal::from(3)).abs() < d("0.01"),
                    "{amount}"
                );
            }
        }
        assert_eq!(
            parts(&thirds, "1000000"),
            [d("333333.33"), d("333333.33"), d("333333.34")]
        );
    }

    fn share(value: &str) -> ContributionShare {
        ContributionShare::new(d(value)).unwrap()
    }

    fn shares_of(attribution: &TaxAttribution) -> Vec<(MemberId, Decimal)> {
        attribution.weights()
    }

    /// Four members in `MemberId` order, as the specification's Ada, Ben,
    /// Cy and Di.
    fn four() -> [MemberId; 4] {
        let mut ids: Vec<_> = (0..4).map(|_| MemberId::new()).collect();
        ids.sort();
        [ids[0], ids[1], ids[2], ids[3]]
    }

    fn shares(pairs: &[(MemberId, &str)]) -> ContributionShares {
        ContributionShares::new(pairs.iter().map(|(m, s)| (*m, share(s))).collect()).unwrap()
    }

    /// `Death/Examples.lean`: Ada and Ben hold the brokerage jointly, a
    /// quarter and three quarters. At her death her share passes to Ben by
    /// survivorship, who then holds it alone, whether or not they are
    /// married; her heirs take none of it. Her own account passes to her
    /// spouse, all of it. A death of someone with no share of an account
    /// leaves it as it was.
    #[test]
    fn a_joint_share_passes_to_the_surviving_joint_owner() {
        let [ada, ben, cy, di] = four();
        let brokerage = TaxAttribution::joint(shares(&[(ada, "0.25"), (ben, "0.75")])).unwrap();
        assert!(brokerage.is_joint());
        let spouse = [(ben, Decimal::ONE)];
        let children = [(cy, Decimal::ONE), (di, Decimal::ONE)];
        for successors in [&spouse[..], &children[..], &[]] {
            assert_eq!(
                brokerage.pass_at_death(ada, successors),
                Some(TaxAttribution::SoleOwner(ben))
            );
        }
        assert_eq!(
            TaxAttribution::SoleOwner(ada).pass_at_death(ada, &spouse),
            Some(TaxAttribution::SoleOwner(ben))
        );
        assert_eq!(
            TaxAttribution::SoleOwner(ben).pass_at_death(ada, &spouse),
            Some(TaxAttribution::SoleOwner(ben))
        );
        // Held alone with no one to take it, it cannot pass.
        assert_eq!(TaxAttribution::SoleOwner(ada).pass_at_death(ada, &[]), None);
    }

    /// Held in common by Ada and Ben, a quarter and three quarters, Ada's
    /// quarter passes to her two children, an eighth each, and Ben keeps
    /// three quarters, still in common.
    #[test]
    fn heirs_take_a_share_held_in_common_in_their_shares() {
        let [ada, ben, cy, di] = four();
        let brokerage = split(&[(ada, "0.25"), (ben, "0.75")]);
        let children = [(cy, Decimal::ONE), (di, Decimal::ONE)];
        let after = brokerage.pass_at_death(ada, &children).unwrap();
        assert!(matches!(after, TaxAttribution::SplitByContribution(_)));
        assert_eq!(
            shares_of(&after),
            vec![(ben, d("0.75")), (cy, d("0.125")), (di, d("0.125"))]
        );
        assert_eq!(after.weight_of(ada), Decimal::ZERO);
        assert_eq!(
            after.divide(d("80")),
            vec![(ben, d("60")), (cy, d("10")), (di, d("10"))]
        );
        // Then Ben, alone, leaves it all to the children equally.
        let ben_alone = TaxAttribution::SoleOwner(ben)
            .pass_at_death(ben, &children)
            .unwrap();
        assert_eq!(shares_of(&ben_alone), vec![(cy, d("0.5")), (di, d("0.5"))]);
    }

    /// Ada, Ben and Cy hold an account jointly, Cy having furnished half. At
    /// Ada's death her quarter passes to Ben and Cy alike, by survivorship,
    /// though Ben is her spouse: an eighth each. They go on holding it
    /// jointly, three eighths and five. A joint account Ada held with Cy
    /// alone passes to Cy, though Ben survives her.
    #[test]
    fn surviving_joint_owners_take_the_share_alike_and_keep_holding_jointly() {
        let [ada, ben, cy, _] = four();
        let spouse = [(ben, Decimal::ONE)];
        let three =
            TaxAttribution::joint(shares(&[(ada, "0.25"), (ben, "0.25"), (cy, "0.5")])).unwrap();
        assert_eq!(
            three.takers(ada, &spouse),
            vec![(ben, Decimal::ONE), (cy, Decimal::ONE)]
        );
        let after = three.pass_at_death(ada, &spouse).unwrap();
        assert!(after.is_joint());
        assert_eq!(shares_of(&after), vec![(ben, d("0.375")), (cy, d("0.625"))]);
        // One left holds it alone.
        assert_eq!(
            after.pass_at_death(ben, &[]),
            Some(TaxAttribution::SoleOwner(cy))
        );
        let with_cy = TaxAttribution::joint(shares(&[(ada, "0.5"), (cy, "0.5")])).unwrap();
        assert_eq!(
            with_cy.pass_at_death(ada, &spouse),
            Some(TaxAttribution::SoleOwner(cy))
        );
    }

    #[test]
    fn a_joint_holding_needs_two_owners_and_a_succession_needs_successors() {
        let [ada, ben, ..] = four();
        assert_eq!(
            TaxAttribution::joint(
                ContributionShares::new(BTreeMap::from([(ada, share("1"))])).unwrap()
            ),
            Err(TooFewJointOwners)
        );
        let held = TaxAttribution::SoleOwner(ada);
        assert_eq!(held.pass(ada, &[]), None);
        assert_eq!(held.pass(ada, &[(ben, Decimal::ZERO)]), None);
        assert_eq!(held.pass(ada, &[(ada, Decimal::ONE)]), None);
        assert_eq!(
            held.pass(ada, &[(ben, Decimal::ONE), (ben, Decimal::ONE)]),
            None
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

    #[test]
    fn an_owner_with_no_share_gets_nothing() {
        let (a, b) = two();
        for (shares, expected) in [
            ([(a, "0"), (b, "1")], ["0", "10.005"]),
            ([(a, "1"), (b, "0")], ["10.005", "0"]),
        ] {
            assert_eq!(parts(&split(&shares), "10.005"), expected.map(d).to_vec());
        }
    }
}

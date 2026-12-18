//! Does production divide a jointly owned account's income the way
//! `shared/spec` says?
//!
//! `shared/spec/Merrillfront/Core/Shares/Spec.lean` divides an account's income among
//! its owners by weights (`Shares.parts`), and proves that the parts add up
//! to the whole and that each is its owner's share to within a cent. Its
//! weights are proportions of their own total, so they need not add up to
//! anything, and they cannot all be zero.
//!
//! Production divides every realized gain, dividend, interest payment and
//! distribution of an account among its owners by `TaxAttribution::divide`:
//! a sole owner takes all of it, an account split by contribution is divided
//! by its shares, and a jointly held account equally. Shares are fractions
//! that add up to one within a millionth, refused otherwise when built or
//! read; income is divided by each share over all of them, as the
//! specification's weights are. These tests compare `divide` with a
//! transcription of the specification's.

use domain::id::MemberId;
use domain::{ContributionShare, ContributionShares, TaxAttribution};
use proptest::prelude::*;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

fn share(value: &str) -> ContributionShare {
    ContributionShare::new(Decimal::from_str(value).unwrap()).unwrap()
}

/// Shares are fractions that must add up to one, give or take a millionth,
/// so three owners can each be given 0.333333. Income is divided by each
/// share over all of them, as the specification divides by weights, so a
/// million dollars comes to exactly a million, not $999,999.
#[test]
fn shares_a_millionth_short_of_one_divide_all_the_income() {
    let mut owners: Vec<_> = (0..3).map(|_| MemberId::new()).collect();
    owners.sort();
    let shares: BTreeMap<_, _> = owners.iter().map(|m| (*m, share("0.333333"))).collect();
    let split = TaxAttribution::split_by_contribution(shares).unwrap();
    let cents = |c: i64| Decimal::new(c, 2);
    assert_eq!(
        split.divide(Decimal::from(1_000_000)),
        vec![
            (owners[0], cents(33_333_333)),
            (owners[1], cents(33_333_333)),
            (owners[2], cents(33_333_334)),
        ]
    );
}

/// Shares that do not add up to one, or none at all, are refused whether
/// they are built or read from JSON. So is a joint account with no owner.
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
    assert!(TaxAttribution::joint_and_several(BTreeSet::new()).is_err());
    assert!(serde_json::from_str::<TaxAttribution>(r#"{"JointAndSeveral":[]}"#).is_err());
    // Well-formed shares read back as they were written.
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

// --- The specification's division -------------------------------------------

/// `Shares.divide`, transcribed: each owner gets the income up to the end of
/// their weight, rounded down, less the income up to its start, rounded down.
/// In cents.
fn spec_parts(income: u64, weights: &[u64]) -> Vec<u64> {
    let total: u128 = weights.iter().map(|w| u128::from(*w)).sum();
    let income = u128::from(income);
    let mut before = 0u128;
    weights
        .iter()
        .map(|w| {
            let start = income * before / total;
            before += u128::from(*w);
            u64::try_from(income * before / total - start).unwrap()
        })
        .collect()
}

/// Owners with whole-number weights out of a million that add up to a
/// million, give or take one: the shares production accepts, written exactly.
fn weights() -> impl Strategy<Value = Vec<u64>> {
    (prop::collection::vec(0u64..1_000, 1..6), -1i64..=1).prop_map(|(raw, slack)| {
        let raw_total: u64 = raw.iter().sum::<u64>().max(1);
        let mut weights: Vec<u64> = raw.iter().map(|w| w * 1_000_000 / raw_total).collect();
        let short = 1_000_000 - weights.iter().sum::<u64>();
        weights[0] += short;
        // No share is over one.
        weights[0] = weights[0].saturating_add_signed(slack).min(1_000_000);
        weights
    })
}

fn production(weights: &[u64]) -> (Vec<MemberId>, TaxAttribution) {
    let mut owners: Vec<_> = weights.iter().map(|_| MemberId::new()).collect();
    owners.sort();
    let shares = owners
        .iter()
        .zip(weights)
        .map(|(m, w)| {
            let w = i64::try_from(*w).unwrap();
            (*m, ContributionShare::new(Decimal::new(w, 6)).unwrap())
        })
        .collect();
    (
        owners,
        TaxAttribution::split_by_contribution(shares).unwrap(),
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// On a whole number of cents, production's parts are the
    /// specification's, owner by owner.
    #[test]
    fn split_parts_are_the_specifications(income in 0u64..100_000_000_000, weights in weights()) {
        let (owners, split) = production(&weights);
        let expected: Vec<_> = owners
            .iter()
            .zip(spec_parts(income, &weights))
            .map(|(m, cents)| (*m, Decimal::new(i64::try_from(cents).unwrap(), 2)))
            .collect();
        prop_assert_eq!(split.divide(Decimal::new(i64::try_from(income).unwrap(), 2)), expected);
    }

    /// A joint account's parts are the specification's with equal weights.
    #[test]
    fn joint_parts_are_the_specifications(income in 0u64..100_000_000_000, owners in 1usize..5) {
        let members: BTreeSet<_> = (0..owners).map(|_| MemberId::new()).collect();
        let joint = TaxAttribution::joint_and_several(members.clone()).unwrap();
        let expected: Vec<_> = members
            .iter()
            .zip(spec_parts(income, &vec![1; owners]))
            .map(|(m, cents)| (*m, Decimal::new(i64::try_from(cents).unwrap(), 2)))
            .collect();
        prop_assert_eq!(joint.divide(Decimal::new(i64::try_from(income).unwrap(), 2)), expected);
    }

    /// Production's amounts need not be whole cents, and can be losses. The
    /// parts still add up to exactly the whole, and each is within a cent of
    /// its exact share.
    #[test]
    fn any_amount_divides_into_parts_that_add_up(
        mantissa in -10_000_000_000_000i64..10_000_000_000_000, scale in 0u32..8,
        weights in weights(),
    ) {
        let (_, split) = production(&weights);
        let whole = Decimal::new(mantissa, scale);
        let parts = split.divide(whole);
        prop_assert_eq!(parts.iter().map(|(_, p)| *p).sum::<Decimal>(), whole);
        let total: Decimal = weights.iter().map(|w| Decimal::from(*w)).sum();
        for ((_, part), weight) in parts.iter().zip(&weights) {
            let exact = whole * Decimal::from(*weight) / total;
            prop_assert!((*part - exact).abs() < Decimal::new(1, 2), "{part} vs {exact}");
        }
    }
}

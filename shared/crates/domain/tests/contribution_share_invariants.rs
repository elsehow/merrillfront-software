use domain::id::MemberId;
use domain::{ContributionShare, TaxAttribution};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::str::FromStr;

#[test]
fn split_sums_to_one_accepted() {
    let a = MemberId::new();
    let b = MemberId::new();
    let mut shares = BTreeMap::new();
    shares.insert(
        a,
        ContributionShare::new(Decimal::from_str("0.6").unwrap()).unwrap(),
    );
    shares.insert(
        b,
        ContributionShare::new(Decimal::from_str("0.4").unwrap()).unwrap(),
    );
    assert!(TaxAttribution::split_by_contribution(shares).is_ok());
}

#[test]
fn split_not_summing_rejected() {
    let a = MemberId::new();
    let b = MemberId::new();
    let mut shares = BTreeMap::new();
    shares.insert(
        a,
        ContributionShare::new(Decimal::from_str("0.6").unwrap()).unwrap(),
    );
    shares.insert(
        b,
        ContributionShare::new(Decimal::from_str("0.5").unwrap()).unwrap(),
    ); // sum = 1.1
    assert!(TaxAttribution::split_by_contribution(shares).is_err());
}

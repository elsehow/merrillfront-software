//! Independent examples for the loss cap, and the bridge's refusal of bad requests.
use rust_decimal::Decimal as D;
use std::{collections::BTreeMap, str::FromStr};
use tax::{
    bridge::{Request, compile},
    income,
    us::federal::FilingStatus,
};
fn d(s: &str) -> D {
    D::from_str(s).unwrap()
}
#[test]
fn the_loss_cap_halves_for_married_filing_separately() {
    assert_eq!(income::loss_cap(FilingStatus::MarriedSeparate), d("1500"));
}
#[test]
fn invalid_requests_and_graphs_fail_closed() {
    assert!(compile(Request::CanadianBank { inclusion: d("0") }).is_err());
    assert!(
        compile(Request::CanadianBank {
            inclusion: d("1.5")
        })
        .is_err()
    );
    let graph = compile(Request::CanadianBank { inclusion: d(".5") })
        .unwrap()
        .program;
    assert!(graph.evaluate(&BTreeMap::new()).is_err());
    let mut graph = graph;
    graph.version = 99;
    assert!(graph.evaluate(&BTreeMap::new()).is_err());
}

//! Independent arithmetic examples for the loss netting, and the bridge's refusal of bad requests.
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
fn independent_netting_examples_preserve_character_and_loss_capacity() {
    // Schedule D: ST loss offsets LT gain; remaining LT gain keeps its rate.
    let n = income::netting(d("-12000"), d("20000"), d("3000"));
    assert_eq!(
        (n.taxable_st, n.taxable_lt, n.carry_st, n.carry_lt),
        (d("0"), d("8000"), d("0"), d("0"))
    );
    // $8k ST + $7k LT loss: the $3k ordinary deduction uses ST first.
    let n = income::netting(d("-8000"), d("-7000"), d("3000"));
    assert_eq!(
        (n.ordinary_offset, n.carry_st, n.carry_lt),
        (d("3000"), d("5000"), d("7000"))
    );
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

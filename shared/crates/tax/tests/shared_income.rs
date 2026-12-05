//! Independent arithmetic examples first; graph parity is a separate contract check.
use rust_decimal::Decimal as D;
use std::{collections::BTreeMap, str::FromStr};
use tax::{
    bridge::{Request, compile},
    income::{self, CaPolicy, UsPolicy},
    us::federal::FilingStatus,
};
fn d(s: &str) -> D {
    D::from_str(s).unwrap()
}
fn policies() -> (UsPolicy, CaPolicy) {
    (
        UsPolicy::load(FilingStatus::MarriedJoint, 2026).unwrap(),
        CaPolicy::load(2026).unwrap(),
    )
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
fn unused_deduction_shelters_preferential_income_and_preserves_losses() {
    let (us, _) = policies();
    // No ordinary income: 32,200 deduction shelters first 32,200 of LTCG.
    let a = income::us_account(d("0"), d("0"), d("0"), d("0"), d("140000"), &us);
    assert_eq!(a.income.lt_taxable, d("107800"));
    assert_eq!(a.income.lt_tax, d("1335")); // (107800 − 98900) × .15
    // Schedule D carryover worksheet: none of a loss is consumed below deduction.
    let a = income::us_account(d("10000"), d("0"), d("0"), d("-9000"), d("0"), &us);
    assert_eq!(a.net.carry_st, d("9000"));
    assert_eq!(a.income.magi, d("7000")); // allowed deduction still reduces AGI
    let a = income::us_account(d("33200"), d("0"), d("0"), d("-9000"), d("0"), &us);
    assert_eq!(a.net.carry_st, d("8000")); // only $1k absorbed
}
#[test]
fn niit_lesser_of_and_capital_loss_deduction() {
    assert_eq!(
        income::niit(d("260000"), d("20000"), d("250000"), d(".038")),
        d("380")
    );
    assert_eq!(
        income::niit(d("400000"), d("5000"), d("250000"), d(".038")),
        d("190")
    );
    let (us, _) = policies();
    let a = income::us_account(d("300000"), d("5000"), d("0"), d("-9000"), d("0"), &us);
    assert_eq!(a.income.nii, d("2000"));
    assert_eq!(a.income.niit, d("76"));
}
#[test]
fn canadian_bank_scale_and_bpa_net_income_are_distinct() {
    let (_, ca) = policies();
    // C$100k gross gains include C$50k; C$40k allowable bank leaves C$10k taxable.
    let a = income::ca_account(d("0"), d("100000"), d("40000"), &ca);
    assert_eq!((a.taxable_gain, a.bank), (d("10000"), d("0")));
    let a = income::ca_account(d("0"), d("-20000"), d("40000"), &ca);
    assert_eq!((a.taxable_gain, a.bank), (d("0"), d("50000")));
    // Fully bank-sheltered gains still count in net income for the federal BPA.
    let a = income::ca_account(d("120000"), d("300000"), d("150000"), &ca);
    let b = income::ca_account(d("120000"), d("0"), d("0"), &ca);
    assert_eq!(
        a.income.federal - b.income.federal,
        (ca.bpa_max - ca.bpa_min) * d(".14")
    );
    assert_eq!(b.income.federal + b.income.bc, d("26715.0478"));
    assert_eq!(
        income::bpa(ca.bpa_end, ca.bpa_max, ca.bpa_min, ca.bpa_start, ca.bpa_end),
        ca.bpa_min
    );
}
#[test]
fn canadian_minimum_tax_applies_when_a_carried_loss_shelters_a_large_gain() {
    let (_, ca) = policies();
    // Invented: C$300k ordinary income, C$1M gain, C$500k allowable bank.
    // Regular federal 72,976.05 − 14,829 × .14 = 70,899.99.
    // Minimum (800,000 − 181,440) × .205 − 14,829 × .07 = 125,766.77.
    let a = income::ca_account(d("300000"), d("1000000"), d("500000"), &ca);
    assert_eq!(a.taxable_gain, d("0"));
    assert_eq!(a.income.federal, d("70899.99"));
    assert_eq!(a.minimum_tax.federal, d("54866.78"));
    assert_eq!(
        a.minimum_tax.bc,
        d("54866.78") * ca.bc[0].1 / ca.federal[0].1
    );
    // The same income without the gain, or with a modest sheltered gain, owes none.
    for gain in ["0", "300000"] {
        let b = income::ca_account(d("300000"), d(gain), d("500000"), &ca);
        assert_eq!((b.minimum_tax.federal, b.minimum_tax.bc), (d("0"), d("0")));
    }
    // A net capital loss adds nothing to the minimum-tax base.
    let c = income::ca_account(d("300000"), d("-400000"), d("0"), &ca);
    assert_eq!(c.minimum_tax.federal, d("0"));
}
#[test]
fn single_uses_single_preferential_brackets() {
    let us = UsPolicy::load(FilingStatus::Single, 2026).unwrap();
    let a = income::us_account(d("0"), d("0"), d("0"), d("0"), d("70000"), &us);
    assert_eq!(a.income.lt_tax, d("667.5")); // (70000 − 16100 − 49450) × .15
}
#[test]
fn graph_matches_numeric_kernel_across_signs_and_thresholds() {
    let (us, ca) = policies();
    let graph = compile(Request::Annual {
        us: us.clone(),
        ca: ca.clone(),
    })
    .unwrap()
    .program;
    for salary in [0, 32200, 33200, 250000, 700000] {
        for st in [-500000, -3000, 0, 3000, 500000] {
            for lt in [-100000, 0, 98900, 613700] {
                let inputs: BTreeMap<_, _> = [
                    ("salary", salary),
                    ("distributions", 15000),
                    ("qualified", 10000),
                    ("st", st),
                    ("lt", lt),
                    ("ca_ordinary", 120000),
                    ("ca_gain", st),
                    ("ca_bank", 40000),
                ]
                .into_iter()
                .map(|(k, v)| (k.into(), D::from(v)))
                .collect();
                let r = graph.evaluate(&inputs).unwrap();
                let u = income::us_account(
                    D::from(salary),
                    D::from(15000),
                    D::from(10000),
                    D::from(st),
                    D::from(lt),
                    &us,
                );
                let c = income::ca_account(D::from(120000), D::from(st), D::from(40000), &ca);
                assert_eq!(
                    r["us_tax"],
                    u.income.ordinary_tax + u.income.lt_tax + u.income.niit
                );
                assert_eq!(r["ca_tax_cad"], c.income.federal + c.income.bc);
                assert_eq!(r["carryforward_st"], u.net.carry_st);
                assert_eq!(r["carryforward_lt"], u.net.carry_lt);
                assert_eq!(r["ca_bank"], c.bank);
            }
        }
    }
}
#[test]
fn invalid_policies_and_graphs_fail_closed() {
    assert!(
        compile(Request::Brackets {
            brackets: vec![(d("100"), d(".1")), (d("0"), d(".2"))]
        })
        .is_err()
    );
    let graph = compile(Request::Netting).unwrap().program;
    assert!(graph.evaluate(&BTreeMap::new()).is_err());
    let mut graph = graph;
    graph.version = 99;
    assert!(graph.evaluate(&BTreeMap::new()).is_err());
}

/// A recorded account must return what the generic rule returns over `Float`,
/// to the last bit, for any income. Invented amounts from a fixed generator,
/// including losses, zeros and amounts on both sides of every threshold.
#[test]
fn recorded_accounts_replay_the_generic_rules_bit_for_bit() {
    use tax::arithmetic::Float as F;
    let mut state = 0x2026_1204_u64;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 11) as f64 / (1u64 << 53) as f64
    };
    let mut amount = |scale: f64, signed: bool| match (next() * 6.) as u32 {
        0 => 0.,
        1 => -0.,
        _ => scale * next().powi(3) * if signed && next() < 0.4 { -1. } else { 1. },
    };
    for filing in [FilingStatus::MarriedJoint, FilingStatus::Single] {
        let us = UsPolicy::load(filing, 2026).unwrap();
        let ca = CaPolicy::load(2026).unwrap();
        let (fast_us, fast_ca) = (
            income::UsFloatAccount::new(&us),
            income::CaFloatAccount::new(&ca),
        );
        for case in 0..20_000 {
            let (salary, payouts, qualified) =
                (amount(1e6, false), amount(2e5, false), amount(1.5e5, false));
            let (st, lt) = (amount(1.2e6, true), amount(1.5e6, true));
            let a = income::us_account(F(salary), F(payouts), F(qualified), F(st), F(lt), &us);
            let expected = [
                a.income.ordinary_tax.0,
                a.income.lt_tax.0,
                a.income.niit.0,
                a.net.carry_st.0,
                a.net.carry_lt.0,
            ];
            let got = fast_us.assess(salary, payouts, qualified, st, lt);
            assert_eq!(
                got.map(f64::to_bits),
                expected.map(f64::to_bits),
                "US case {case}: {got:?} against {expected:?}"
            );
            let (ordinary, gain, bank) =
                (amount(1e6, false), amount(1.5e6, true), amount(5e5, false));
            let c = income::ca_account(F(ordinary), F(gain), F(bank), &ca);
            let expected = [c.income.federal.0, c.income.bc.0, c.bank.0];
            let got = fast_ca.assess(ordinary, gain, bank);
            assert_eq!(
                got.map(f64::to_bits),
                expected.map(f64::to_bits),
                "Canadian case {case}: {got:?} against {expected:?}"
            );
        }
    }
}

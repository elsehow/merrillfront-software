//! Independent monetary-unit examples; no household or reserved study inputs.
use domain::currency::{CAD, Currency, CurrencyTag, USD};
use domain::id::MemberId;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::CaLossCarryforward;
use tax::numeraire::{NominalAnnualReturn, PriceLevel};
use tax::us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover};
use tax::{AnnualReturn, Jurisdiction, TaxYear, lines};
use tax_optimize::threader::NominalYearThreader;

fn money<C: CurrencyTag>(n: i64) -> Currency<C> {
    Currency::new(Decimal::from(n))
}
fn level(n: i64) -> PriceLevel {
    PriceLevel::new(Decimal::from(n)).unwrap()
}
fn ret<C: CurrencyTag>(
    year: i32,
    jurisdiction: Jurisdiction,
    items: &[(&str, i64)],
) -> NominalAnnualReturn<C> {
    let mut r = AnnualReturn::empty(TaxYear(year), jurisdiction);
    for (key, value) in items {
        r.line_items.insert((*key).into(), money(*value));
    }
    NominalAnnualReturn::from_nominal(r)
}

#[test]
fn nominal_loss_banks_do_not_inflate_or_deflate_between_years() {
    let member = MemberId::from_path_local(0, 0);
    let mut t = NominalYearThreader::new(
        BTreeMap::from([(member, CaLossCarryforward::new(money(20_000)))]),
        UsCapitalLossCarryover::new(money(10_000), money(20_000)),
    );
    for (year, index, st_left) in [
        (2027, level(2), 7_000),
        (2028, PriceLevel::new(Decimal::new(5, 1)).unwrap(), 4_000),
    ] {
        let us = ret(year, Jurisdiction::Us, &[(lines::US_1040_LINE_1A, 200_000)]);
        t.settle(
            &us,
            &BTreeMap::new(),
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            tax::numeraire::TableIndices {
                bc: None,
                us: index,
                ca: level(4),
            },
        )
        .unwrap();
        let (ca, us) = t.loss_state();
        assert_eq!(us.short_term(), money(st_left)); // $3,000 nominal per year
        assert_eq!(us.long_term(), money(20_000));
        assert_eq!(ca[&member].balance(), money(20_000)); // no CA gains yet
    }
    let us = ret(
        2029,
        Jurisdiction::Us,
        &[
            (lines::US_1040_LINE_1A, 200_000),
            (lines::US_1040_SCH_D_LONG_TERM, 24_000),
        ],
    );
    let ca = BTreeMap::from([(
        member,
        ret(2029, Jurisdiction::Ca, &[(lines::CA_T1_LINE_12700, 40_000)]),
    )]);
    t.settle(
        &us,
        &ca,
        &BTreeSet::new(),
        FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
        tax::numeraire::TableIndices {
            bc: None,
            us: level(2),
            ca: level(4),
        },
    )
    .unwrap();
    let (ca, us) = t.loss_state();
    assert_eq!(us, UsCapitalLossCarryover::zero());
    assert_eq!(ca[&member].balance(), money(0));
}

#[test]
fn fixed_niit_threshold_and_payment_date_are_separate_from_indexed_brackets() {
    let mut t = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero());
    let us = ret(2030, Jurisdiction::Us, &[(lines::US_1040_LINE_2B, 300_000)]);
    let actual = t
        .settle(
            &us,
            &BTreeMap::new(),
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            level(2),
        )
        .unwrap();
    // At table index 2, $300k nominal is $150k in indexed-table units.
    // Ordinary brackets/deduction double, but NIIT still starts at $250k
    // nominal: exactly $50k * 3.8% = $1,900 added to nominal regular tax.
    let base = ret::<USD>(2030, Jurisdiction::Us, &[(lines::US_1040_LINE_2B, 150_000)]);
    let regular = tax_optimize::settle_year(
        base.as_nominal(),
        &BTreeMap::new(),
        BTreeMap::new(),
        UsCapitalLossCarryover::zero(),
    )
    .unwrap()
    .settlement;
    let expected = regular.us_tax.amount() * Decimal::from(2) + Decimal::from(1900);
    assert_eq!(actual.as_nominal().us_tax.amount(), expected);
    assert_eq!(
        actual.at_payment_price(level(4)).us_tax.amount(),
        expected / Decimal::from(4)
    );
}

#[test]
fn fixed_cpp_exemption_and_donation_tier_are_not_indexed() {
    let index = level(2);
    // $3,500 nominal exempt, even when the indexed earnings ceiling doubles.
    let exempt = tax::ca::cpp_ei::cpp_employee_at_index(money(1750), 2026, index).unwrap();
    assert_eq!(exempt.contribution, money(0));
    let employee = tax::ca::cpp_ei::cpp_employee_at_index(money(3500), 2026, index).unwrap();
    assert_eq!(
        index.nominal(employee.contribution).amount(),
        Decimal::new(20825, 2)
    );
    let self_employed =
        tax::ca::cpp_ei::cpp_self_employed_at_index(money(3500), 2026, index).unwrap();
    assert_eq!(
        index.nominal(self_employed.contribution).amount(),
        Decimal::new(41650, 2)
    );
    let credit =
        tax::ca::charitable::donation_credit_at_index(money(100), money(10_000), 2026, index)
            .unwrap();
    let reference = tax::ca::charitable::donation_credit(money(200), money(20_000), 2026).unwrap();
    assert_eq!(index.nominal(credit), reference);
}

#[test]
fn base_index_matches_existing_settlement_and_repeated_year_cannot_consume_banks() {
    let member = MemberId::from_path_local(0, 0);
    let banks = BTreeMap::from([(member, CaLossCarryforward::new(money(8_000)))]);
    let carry = UsCapitalLossCarryover::new(money(10_000), money(5_000));
    let us = ret(
        2027,
        Jurisdiction::Us,
        &[
            (lines::US_1040_LINE_1A, 180_000),
            (lines::US_1040_SCH_D_LONG_TERM, 50_000),
        ],
    );
    let ca = BTreeMap::from([(
        member,
        ret(
            2027,
            Jurisdiction::Ca,
            &[
                (lines::CA_T1_LINE_10100, 240_000),
                (lines::CA_T1_LINE_12700, 70_000),
            ],
        ),
    )]);
    let mut t = NominalYearThreader::new(banks.clone(), carry);
    let result = t
        .settle(
            &us,
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            PriceLevel::BASE,
        )
        .unwrap();
    let ca_plain: BTreeMap<_, AnnualReturn<CAD>> = ca
        .iter()
        .map(|(m, r)| (*m, r.as_nominal().clone()))
        .collect();
    let old = tax_optimize::settle_year(us.as_nominal(), &ca_plain, banks, carry).unwrap();
    assert_eq!(result.as_nominal(), &old.settlement);
    assert_eq!(t.loss_state(), (&old.ca_banks, old.us_carryover));
    assert!(
        t.settle(
            &us,
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            level(2)
        )
        .is_err()
    );
    assert_eq!(t.loss_state(), (&old.ca_banks, old.us_carryover));
}

#[test]
fn separate_country_indices_preserve_nominal_liabilities_and_treaty_units() {
    use domain::{
        currency::ExchangeRate,
        time::{Date, Timestamp},
    };
    use tax::numeraire::TableIndices;
    let member = MemberId::from_path_local(0, 0);
    let us = ret::<USD>(2030, Jurisdiction::Us, &[(lines::US_1040_LINE_2B, 300_000)]);
    let ca = BTreeMap::from([(
        member,
        ret::<CAD>(
            2030,
            Jurisdiction::Ca,
            &[(lines::CA_T1_LINE_10100, 600_000)],
        ),
    )]);
    let empty_us = ret::<USD>(2030, Jurisdiction::Us, &[]);
    for (us_index, ca_index, fx) in [
        (level(2), level(3), Decimal::new(8, 1)),
        (
            level(3),
            PriceLevel::new(Decimal::new(5, 1)).unwrap(),
            Decimal::new(17, 1),
        ),
    ] {
        let fx = ExchangeRate::new(
            fx,
            Timestamp::from_date(Date::from_ymd(2031, 1, 1).unwrap()),
        );
        let settle = |us: &NominalAnnualReturn<USD>,
                      ca: &BTreeMap<MemberId, NominalAnnualReturn<CAD>>,
                      indices: TableIndices| {
            NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
                .settle(
                    us,
                    ca,
                    &BTreeSet::new(),
                    FilingStatus::MarriedJoint,
                    fx,
                    indices,
                )
                .unwrap()
        };
        // Compute each country's stand-alone nominal liability with its own
        // index. Joint assessment must preserve both before applying credits.
        let us_only = settle(&us, &BTreeMap::new(), us_index.into());
        let ca_only = settle(&empty_us, &ca, ca_index.into());
        let joint = settle(
            &us,
            &ca,
            TableIndices {
                bc: None,
                us: us_index,
                ca: ca_index,
            },
        );
        let actual = joint.as_nominal();
        let expected_us = us_only.as_nominal().us_tax.amount();
        let expected_ca = ca_only.as_nominal().ca_tax.amount();
        let close =
            |a: Decimal, b: Decimal| assert!((a - b).abs() < Decimal::new(1, 15), "{a} != {b}");
        close(actual.us_tax.amount(), expected_us);
        close(actual.ca_tax.amount(), expected_ca);
        // No social insurance or third-country source tax in this fixture:
        // the shared treaty rule leaves the larger nominal national liability.
        close(actual.ftc.amount(), expected_us.min(expected_ca));
        close(actual.total().amount(), expected_us.max(expected_ca));
        close(
            joint.at_payment_price(level(4)).total().amount(),
            actual.total().amount() / Decimal::from(4),
        );
    }
}

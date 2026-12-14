//! Independent annual examples for the shared nominal settlement boundary.
//! Expected amounts are literal worksheet arithmetic from the statutes' 2026
//! figures, not calls back into the tax engine. These do not certify
//! acquisition history, FTCs, fund-distribution classification, or future
//! provincial indexing.
//!
//! Every household here is a married couple of US citizens resident in
//! Canada, one spouse with all the income, both under 65 in every year
//! settled: no aged or senior deduction, no age amount, no §72(t) in play.
//!
//! Sources checked 2026-10-13:
//! IRS Rev. Proc. 2025-32 (2026 brackets and standard deduction):
//! https://www.irs.gov/irb/2025-45_IRB
//! IRS Pub. 505, 2026 qualified-dividends/capital-gain worksheet:
//! https://www.irs.gov/publications/p505
//! IRS Form 8960 instructions (capital losses and fixed NIIT threshold):
//! https://www.irs.gov/instructions/i8960
//! CRA 2026 rates and BC payroll basic personal amount (NOT its prorated rate):
//! https://www.canada.ca/en/revenue-agency/services/tax/individuals/tax-rates-brackets/current-year.html
//! https://www.canada.ca/en/revenue-agency/services/forms-publications/payroll/t4032-payroll-deductions-tables/t4032bc-july/t4032bc-july-general-information.html
use domain::currency::{CAD, Currency, CurrencyTag, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use std::{
    collections::{BTreeMap, BTreeSet},
    str::FromStr,
};
use tax::ca::CaLossCarryforward;
use tax::engine::Household;
use tax::numeraire::{NominalAnnualReturn, PriceLevel, TableIndices};
use tax::us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover};
use tax::{AnnualReturn, Jurisdiction, TaxYear, lines};
use tax_optimize::threader::NominalYearThreader;

fn earner() -> MemberId {
    MemberId::from_path_local(0, 0)
}
fn spouse() -> MemberId {
    MemberId::from_path_local(0, 1)
}
/// The married couple, both born on New Year's Day of `year`.
fn couple(year: i32) -> Household {
    Household::born_on(&[earner(), spouse()], Date::from_ymd(year, 1, 1).unwrap())
}
fn amount<C: CurrencyTag>(value: &str) -> Currency<C> {
    Currency::new(Decimal::from_str(value).unwrap())
}
/// `member`'s return of `items`, the form lines tallied as theirs.
fn annual<C: CurrencyTag>(
    member: MemberId,
    year: i32,
    jurisdiction: Jurisdiction,
    items: &[(&str, i64)],
) -> NominalAnnualReturn<C> {
    let mut result = AnnualReturn::empty(TaxYear(year), jurisdiction);
    for &(line, value) in items {
        result
            .line_items
            .insert(line.into(), Currency::new(Decimal::from(value)));
    }
    tax::engine::tally_form_lines(&mut result, member);
    NominalAnnualReturn::from_nominal(result)
}
/// The joint US return's tax before credits, the earner's items alone and no
/// Canadian return: nothing for Canada to tax or either country to credit.
fn us_settlement(
    threader: &mut NominalYearThreader,
    year: i32,
    items: &[(&str, i64)],
    index: PriceLevel,
) -> Currency<USD> {
    threader
        .settle(
            &annual(earner(), year, Jurisdiction::Us, items),
            &BTreeMap::new(),
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            index,
        )
        .unwrap()
        .as_nominal()
        .us_tax
}
/// Within `cents` of `expected`: the engine settles in whole US cents, each
/// Canadian figure converted and rounded to a cent.
#[track_caller]
fn within<C: CurrencyTag>(actual: Currency<C>, expected: &str, cents: i64) {
    let gap = (actual.amount() - Decimal::from_str(expected).unwrap()).abs();
    assert!(
        gap <= Decimal::new(cents, 2),
        "{} is not within {cents} cents of {expected}",
        actual.amount()
    );
}

#[test]
fn mixed_distributions_and_realized_loss_match_the_2026_worksheet() {
    // Both 60 at the end of 2026.
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(couple(1966));
    let tax = us_settlement(
        &mut ledger,
        2026,
        &[
            (lines::US_1040_LINE_1A, 100_000),
            (lines::US_1040_LINE_3B_DOMESTIC, 20_000),
            (lines::US_1040_LINE_3A, 10_000),
            (lines::US_1040_SCH_D_SHORT_TERM, -7_000),
            (lines::US_1040_SCH_D_LONG_TERM, 12_000),
        ],
        PriceLevel::BASE,
    );
    // §1222(11): the net short-term loss of 7,000 nets against the long-term
    // gain of 12,000, a net capital gain of 5,000.
    // AGI = 100,000 + 20,000 + 10,000 + 5,000 = 135,000; §63(c) joint
    // standard deduction 32,200; taxable income 102,800.
    // §1(h): adjusted net capital gain = 10,000 qualified + 5,000 = 15,000;
    // ordinary taxable income = 102,800 - 15,000 = 87,800.
    // Ordinary tax: 24,800 * 10% + (87,800 - 24,800) * 12% = 10,040.
    // Of the 15,000, 98,900 - 87,800 = 11,100 is at 0% and 3,900 at 15%: 585.
    // §1411: AGI 135,000 is under the joint 250,000 threshold: no NIIT.
    assert_eq!(tax, amount("10625"));
    // The loss was used up against the gain: nothing is carried.
    assert_eq!(ledger.loss_state().1, UsCapitalLossCarryover::zero());
}

/// The joint return of 2026 with a net capital loss: wages 300,000, 5,000
/// of dividends, a 9,000 short-term loss and a 2,000 long-term gain.
fn loss_year(ledger: &mut NominalYearThreader) -> Currency<USD> {
    us_settlement(
        ledger,
        2026,
        &[
            (lines::US_1040_LINE_1A, 300_000),
            (lines::US_1040_LINE_3B_DOMESTIC, 5_000),
            (lines::US_1040_SCH_D_SHORT_TERM, -9_000),
            (lines::US_1040_SCH_D_LONG_TERM, 2_000),
        ],
        PriceLevel::BASE,
    )
}

#[test]
fn loss_deduction_reduces_niit() {
    // Both 60 at the end of 2026.
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(couple(1966));
    // The year's net capital loss is 9,000 - 2,000 = 7,000; §1211(b) allows
    // 3,000 against other income. AGI = 300,000 + 5,000 - 3,000 = 302,000;
    // taxable income 302,000 - 32,200 = 269,800, all ordinary:
    // 24,800 * 10% + 76,000 * 12% + 110,600 * 22% + 58,400 * 24%
    // = 2,480 + 9,120 + 24,332 + 14,016 = 49,948.
    // §1411: net investment income is the 5,000 of dividends less the 3,000
    // of capital loss §1211(b) allows (Form 8960 line 5a: Form 1040 line 7a,
    // the loss as deducted), 2,000; MAGI 302,000 is 52,000 over 250,000:
    // 2,000 * 3.8% = 76.
    assert_eq!(loss_year(&mut ledger), amount("50024"));
}

#[test]
fn remaining_loss_survives_a_low_income_year() {
    // Both 60 at the end of 2026, 61 at the end of 2027.
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(couple(1966));
    loss_year(&mut ledger);
    // §1212(b)(1): the 7,000 net loss less the 3,000 allowed, 4,000, is
    // carried. The law carries it short-term, the loss being the short-term
    // one's excess; the engine records every gain alike, whatever its holding
    // period (a gap of the specification), so only the amount is checked.
    let carried = ledger.loss_state().1;
    assert_eq!(carried.short_term() + carried.long_term(), amount("4000"));
    let later = us_settlement(
        &mut ledger,
        2027,
        &[(lines::US_1040_SCH_D_LONG_TERM, 3500)],
        PriceLevel::BASE,
    );
    // The 4,000 carried absorbs the 3,500 gain; §1211(b) would allow the
    // other 500 against income, but taxable income is below zero: AGI -500
    // less the 32,200 deduction. §1212(b)(2)(A) treats as a short-term gain
    // only the lesser of the 500 and adjusted taxable income (taxable income
    // plus the 500), which is below zero: nothing. The 500 is carried again.
    assert_eq!(later, amount("0"));
    let carried = ledger.loss_state().1;
    assert_eq!(carried.short_term() + carried.long_term(), amount("500"));
}

#[test]
fn indexed_preferential_brackets_do_not_index_the_niit_threshold() {
    // Both 63 at the end of 2035: short of 65, so the amounts doubled are
    // the basic ones alone.
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(couple(1972));
    let tax = us_settlement(
        &mut ledger,
        2035,
        &[(lines::US_1040_SCH_D_LONG_TERM, 280_000)],
        PriceLevel::new(Decimal::from(2)).unwrap(),
    );
    // Declared future-table assumption doubles deduction and brackets: the
    // joint deduction is 64,400 and the 0% bracket ends at 197,800. Taxable
    // income 280,000 - 64,400 = 215,600, all net capital gain:
    // (215,600 - 197,800) * 15% = 2,670. §1411(b)'s 250,000 joint threshold
    // is fixed in nominal dollars: (280,000 - 250,000) * 3.8% = 1,140.
    assert_eq!(tax, amount("3810"));
}

#[test]
fn foreign_fund_cash_uses_full_canadian_income_and_preserves_capital_loss_bank() {
    let member = spouse();
    let mut ledger = NominalYearThreader::new(
        BTreeMap::from([(member, CaLossCarryforward::new(amount("8000")))]),
        UsCapitalLossCarryover::zero(),
    )
    // Both 60 at the end of 2026.
    .with_household(couple(1966));
    // This tests the annual-return boundary after an explicitly supplied
    // foreign-income classification. It does not infer that classification
    // from a market return. The US return has nothing: the fund's cash is
    // income only Canada reads, so neither country credits the other.
    let ca = BTreeMap::from([(
        member,
        annual::<CAD>(
            member,
            2026,
            Jurisdiction::Ca,
            &[(lines::CA_T1_LINE_12100_FOREIGN, 52_500)],
        ),
    )]);
    let result = ledger
        .settle(
            &annual(member, 2026, Jurisdiction::Us, &[]),
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::cad_to_usd_rate_from_level(Decimal::new(125, 2)),
            TableIndices::BASE,
        )
        .unwrap();
    // A US fund's distribution is foreign income in full (s. 12(1)(k), no
    // gross-up or dividend credit): net and taxable income CAD 52,500.
    // Federal (s. 117(2), 118(1)): 52,500 * 14% - 16,452 * 14% = 5,046.72.
    // BC: 50,363 * 5.6% + (52,500 - 50,363) * 7.7% - 13,216 * 5.6%
    //   = 2,820.328 + 164.549 - 740.096 = 2,244.781; BC's tax reduction is
    //   gone above net income of about 45,000.
    // Total CAD 7,291.501, at USD 0.80 per CAD USD 5,833.2008.
    within(result.as_nominal().ca_tax, "5833.2008", 2);
    within(result.as_nominal().total(), "5833.2008", 2);
    // No capital gain to absorb the carried net capital loss: it is kept.
    assert_eq!(ledger.loss_state().0[&member].balance(), amount("8000"));
}

/// The settlement of 2027's Canadian return of CAD 105,000 of foreign income
/// and a gift of `gift`, federal tables doubled and BC's at 2026 levels, at
/// USD 0.80 per CAD; and the threader, for its carryforwards and archive.
fn frozen_bc_year(gift: i64) -> (Currency<USD>, NominalYearThreader) {
    let member = earner();
    let mut ledger = NominalYearThreader::new_recording(
        BTreeMap::from([(member, CaLossCarryforward::new(amount("8000")))]),
        UsCapitalLossCarryover::zero(),
    )
    // Both 61 at the end of 2027.
    .with_household(couple(1966));
    let ca = BTreeMap::from([(
        member,
        annual::<CAD>(
            member,
            2027,
            Jurisdiction::Ca,
            &[
                (lines::CA_T1_LINE_12100_FOREIGN, 105000),
                (lines::CA_T1_LINE_34900, gift),
            ],
        ),
    )]);
    let result = ledger
        .settle(
            &annual(member, 2027, Jurisdiction::Us, &[]),
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::cad_to_usd_rate_from_level(Decimal::new(125, 2)),
            TableIndices {
                us: PriceLevel::BASE,
                ca: PriceLevel::new(Decimal::from(2)).unwrap(),
                bc: Some(PriceLevel::BASE),
            },
        )
        .unwrap();
    (result.as_nominal().ca_tax, ledger)
}

#[test]
fn frozen_bc_and_indexed_federal_tax_match_separate_nominal_worksheets() {
    let (ca_tax, ledger) = frozen_bc_year(0);
    // Federal: 105,000 is in the doubled first bracket (to 117,046), and the
    // doubled basic personal amount 32,904: (105,000 - 32,904) * 14%
    //   = 10,093.44.
    // BC: 50,363 * 5.6% + 50,365 * 7.7% + 4,272 * 10.5% - 13,216 * 5.6%
    //   = 2,820.328 + 3,878.105 + 448.56 - 740.096 = 6,406.897.
    // Total CAD 16,500.337, at USD 0.80 per CAD USD 13,200.2696. Provincial
    // indexing must NEVER change the units of Canadian income or carried
    // losses.
    within(ca_tax, "13200.2696", 2);
    assert_eq!(ledger.loss_state().0[&earner()].balance(), amount("8000"));
    // Annual archive restoration replays recorded inputs and verifies the
    // actual settlement; independent BC index must survive that boundary.
    let saved = serde_json::to_value(ledger.archive().unwrap()).unwrap();
    let archive: tax_optimize::threader::archive::Archive = serde_json::from_value(saved).unwrap();
    let restored = archive.restore().unwrap();
    assert_eq!(restored.loss_state(), ledger.loss_state());
}

#[test]
fn a_gift_s_first_200_canadian_dollars_are_credited_at_the_lowest_rate() {
    let (ca_tax, _) = frozen_bc_year(10200);
    // As above, CAD 16,500.337 before the gift. The gift of CAD 10,200 is
    // within s. 118.1(1)'s 75% of net income. s. 118.1(3): the first $200, a
    // figure the Act fixes and s. 117.1 does not index (converted, USD 160,
    // not doubled), at the lowest rate, the rest at 29%, taxable
    // income being far below the doubled 33% bracket: 200 * 14% + 10,000 *
    // 29% = 2,928. BC ITA s. 4.4: 200 * 5.6% + 10,000 * 16.8% = 1,691.2.
    // Credits CAD 4,619.2; tax CAD 16,500.337 - 4,619.2 = 11,881.137,
    // USD 9,504.9096.
    within(ca_tax, "9504.9096", 2);
}

#[test]
fn provincial_donation_top_tier_uses_its_own_index() {
    // Nominal income300000, donation10200; federal index2 means all excess
    // gifts get29%, BC index1 puts the whole excess gift into its20.5% tier.
    let index = PriceLevel::new(Decimal::from(2)).unwrap();
    let credit = tax::ca::charitable::donation_credit_at_indices(
        amount("5100"),
        amount("150000"),
        2026,
        index,
        PriceLevel::BASE,
    )
    .unwrap();
    assert_eq!(index.nominal(credit), amount("4989.2"));
}

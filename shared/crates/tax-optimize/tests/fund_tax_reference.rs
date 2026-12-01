//! Independent annual examples for the shared nominal settlement boundary.
//! Expected amounts are literal worksheet arithmetic, not calls back into the
//! production tax helpers. These do not certify acquisition history, FTCs,
//! fund-distribution classification, or future provincial indexing.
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
use rust_decimal::Decimal;
use std::{
    collections::{BTreeMap, BTreeSet},
    str::FromStr,
};
use tax::ca::CaLossCarryforward;
use tax::numeraire::{NominalAnnualReturn, PriceLevel, TableIndices};
use tax::us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover};
use tax::{AnnualReturn, Jurisdiction, TaxYear, lines};
use tax_optimize::threader::NominalYearThreader;

fn amount<C: CurrencyTag>(value: &str) -> Currency<C> {
    Currency::new(Decimal::from_str(value).unwrap())
}
fn annual<C: CurrencyTag>(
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
    NominalAnnualReturn::from_nominal(result)
}
fn us_settlement(
    threader: &mut NominalYearThreader,
    year: i32,
    items: &[(&str, i64)],
    index: PriceLevel,
) -> Currency<USD> {
    threader
        .settle(
            &annual(year, Jurisdiction::Us, items),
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

#[test]
fn mixed_distributions_and_realized_loss_match_the_2026_worksheet() {
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero());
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
    // Ordinary taxable = 120000 - 32200 = 87800.
    // Ordinary tax = 2480 + (87800 - 24800)*.12 = 10040.
    // Preferential = 10000 + (12000 - 7000) = 15000.
    // Of that, 98900 - 87800 = 11100 is at 0%; 3900*.15 = 585.
    // AGI135000: no NIIT. Capital loss was fully used against the distribution.
    assert_eq!(tax, amount("10625"));
    assert_eq!(ledger.loss_state().1, UsCapitalLossCarryover::zero());
}

#[test]
fn loss_deduction_reduces_niit_and_remaining_loss_survives_a_low_income_year() {
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero());
    let tax = us_settlement(
        &mut ledger,
        2026,
        &[
            (lines::US_1040_LINE_1A, 300_000),
            (lines::US_1040_LINE_3B_DOMESTIC, 5_000),
            (lines::US_1040_SCH_D_SHORT_TERM, -9_000),
            (lines::US_1040_SCH_D_LONG_TERM, 2_000),
        ],
        PriceLevel::BASE,
    );
    // Net loss7000: deduct3000, retain4000ST. Ordinary taxable269800.
    // Regular tax: 2480+9120+24332+14016=49948.
    // NII=5000-3000=2000; MAGI302000. NIIT2000*.038=76.
    assert_eq!(tax, amount("50024"));
    assert_eq!(ledger.loss_state().1.short_term(), amount("4000"));
    assert_eq!(ledger.loss_state().1.long_term(), amount("0"));
    let later = us_settlement(
        &mut ledger,
        2027,
        &[(lines::US_1040_SCH_D_LONG_TERM, 3500)],
        PriceLevel::BASE,
    );
    assert_eq!(later, amount("0"));
    // The unused ordinary deduction does not consume the remaining $500 loss.
    assert_eq!(ledger.loss_state().1.short_term(), amount("500"));
}

#[test]
fn indexed_preferential_brackets_do_not_index_the_niit_threshold() {
    let mut ledger = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero());
    let tax = us_settlement(
        &mut ledger,
        2035,
        &[(lines::US_1040_SCH_D_LONG_TERM, 280_000)],
        PriceLevel::new(Decimal::from(2)).unwrap(),
    );
    // Declared future-table assumption doubles deduction/brackets:
    // (280000-64400-197800)*.15 = 2670. NIIT stays at the nominal
    // $250000 MFJ threshold: (280000-250000)*.038 = 1140.
    assert_eq!(tax, amount("3810"));
}

#[test]
fn foreign_fund_cash_uses_full_canadian_income_and_preserves_capital_loss_bank() {
    let member = MemberId::from_path_local(0, 1);
    let mut ledger = NominalYearThreader::new(
        BTreeMap::from([(member, CaLossCarryforward::new(amount("8000")))]),
        UsCapitalLossCarryover::zero(),
    );
    // This tests the annual-return boundary after an explicitly supplied
    // foreign-income classification. It does not infer that classification
    // from a market return, or claim a Canada-US treaty credit.
    let ca = BTreeMap::from([(
        member,
        annual::<CAD>(
            2026,
            Jurisdiction::Ca,
            &[(lines::CA_T1_LINE_12100_FOREIGN, 52_500)],
        ),
    )]);
    let result = ledger
        .settle(
            &annual(2026, Jurisdiction::Us, &[]),
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::cad_to_usd_rate_from_level(Decimal::new(125, 2)),
            TableIndices::BASE,
        )
        .unwrap();
    // Federal: (52500-16452)*.14 = 5046.72.
    // BC: 50363*.056 + (52500-50363)*.077 - 13216*.056 = 2244.781.
    // Total CAD7291.501, converted once at USD0.80/CAD = USD5833.2008.
    assert_eq!(result.as_nominal().ca_tax, amount("5833.2008"));
    assert_eq!(result.as_nominal().total(), amount("5833.2008"));
    assert_eq!(ledger.loss_state().0[&member].balance(), amount("8000"));
}

#[test]
fn frozen_bc_and_indexed_federal_tax_match_separate_nominal_worksheets() {
    let member = MemberId::from_path_local(0, 0);
    // Federal tables doubled, BC remains at 2026 levels. Income is CAD105000.
    // Federal = (105000 - 32904)*.14 = 10093.44.
    // BC = 50363*.056 + 50365*.077 + 4272*.105 - 13216*.056 = 6406.897.
    // USD0.8/CAD conversion gives 13200.2696; provincial indexing must NEVER
    // change the units of Canadian income or carried losses.
    for gift in [0, 10200] {
        let mut ledger = NominalYearThreader::new_recording(
            BTreeMap::from([(member, CaLossCarryforward::new(amount("8000")))]),
            UsCapitalLossCarryover::zero(),
        );
        let ca = BTreeMap::from([(
            member,
            annual::<CAD>(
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
                &annual(2027, Jurisdiction::Us, &[]),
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
        // Donation credit: 200*(.14+.056)+10000*(.29+.168)=4619.2CAD.
        let expected = if gift == 0 { "13200.2696" } else { "9504.9096" };
        assert_eq!(result.as_nominal().ca_tax, amount(expected));
        assert_eq!(ledger.loss_state().0[&member].balance(), amount("8000"));
        // Annual archive restoration replays recorded inputs and verifies the
        // actual settlement; independent BC index must survive that boundary.
        let saved = serde_json::to_value(ledger.archive().unwrap()).unwrap();
        let archive: tax_optimize::threader::archive::Archive =
            serde_json::from_value(saved).unwrap();
        let restored = archive.restore().unwrap();
        assert_eq!(restored.loss_state(), ledger.loss_state());
    }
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

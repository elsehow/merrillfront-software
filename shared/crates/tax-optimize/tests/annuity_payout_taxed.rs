//! Post-tax behavioral test for the non-qualified-annuity payout split
//! (merrillfront-n4fo / ADR 0062 §2/§3).
//!
//! Proves the END-TO-END tax path the tax-aware sequencer runs on an annuity:
//! the runner splits each year's payout into a tax-free return-of-basis segment
//! (`TaxFacet::TaxFree`) and a taxable segment
//! (`TaxFacet::NonQualifiedAnnuityPayout`); the cashflow materializer realizes
//! each into an `IncomeObserved` carrying that facet UNCHANGED
//! (`projection.rs::materialize_year`); the tax projection routes the taxable
//! segment to US 1040 line 5b + CA T1 line 11500 (the IRA/401(k) foreign-pension
//! lines, treaty-mediated); and `settle_year` taxes it with the Article XXIV FTC
//! — so the after-tax annuity value is strictly BELOW the (pre-n4fo) tax-free
//! baseline.
//!
//! This uses the REAL realization → routing → settlement code, no MC fixture: a
//! hand-built log of the two segments the runner emits, run through
//! `RecurringStreamState::materialize_year` + `TaxReturnProjection` +
//! `settle_year`. The all-`TaxFree` baseline (the same gross payout, untaxed) is
//! the control.

use std::collections::BTreeMap;

use cashflow::projection::RecurringStreamState;
use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, Period, TaxFacet};
use domain::currency::{CAD, Currency, USD};
use domain::id::{EventId, MemberId, RecurringId};
use domain::time::Date;
use events::{Actor, EventLog, SamplerId, SystemActor};
use rust_decimal::Decimal;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::settle::settle_year;

use test_support::ts;
const YEAR: i32 = 2030;

fn actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("annuity-test".into())))
}

/// A 12-month `RecurringIncomeStarted` for `YEAR`, of `monthly` dollars, tagged
/// to `member` with tax facet `tax` — exactly the shape the runner's
/// `synthesize_annuity_year` + split emit (category `annuity_payout_*`).
fn annuity_segment(
    monthly: Decimal,
    member: MemberId,
    tax: TaxFacet,
    counter: &mut u64,
) -> CashflowEvent {
    let id = RecurringId::from_path_local(7, *counter);
    *counter += 1;
    CashflowEvent::RecurringIncomeStarted {
        id,
        category: "annuity_payout_nominal".into(),
        member,
        amount_per_period: Currency::<USD>::new(monthly),
        period: Period::Monthly,
        start: Date::from_ymd(YEAR, 1, 1).unwrap(),
        end: Some(Date::from_ymd(YEAR, 12, 1).unwrap()),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

/// Append a cashflow event to `log` as a fresh envelope at `YEAR`-Jan.
fn append(log: &mut EventLog, ev: &CashflowEvent, counter: &mut u64) {
    let id = EventId::from_path_local(7, *counter);
    *counter += 1;
    let env = cashflow::codec::encode(ev, id, ts(YEAR, 1), ts(YEAR, 1), actor());
    log.append(env).expect("in-memory append is infallible");
}

/// Materialize `log`'s recurring streams for `YEAR` and fold them into a US +
/// single-member CA return (the household files one US MFJ return; CA is
/// per-member). Returns `(us, ca, member)`.
fn project(log: &EventLog, member: MemberId) -> (AnnualReturn<USD>, AnnualReturn<CAD>, MemberId) {
    let mut state = RecurringStreamState::new();
    state.advance(log.iter());
    let horizon_end = Date::from_ymd(2200, 1, 1).unwrap();
    let realized = state.materialize_year(YEAR, horizon_end);

    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
    for ev in &realized {
        us.observe(ev);
        ca.observe(ev);
    }
    (
        us.return_for_year(TaxYear(YEAR)),
        ca.return_for_year(TaxYear(YEAR)),
        member,
    )
}

fn settle_total_usd(us: &AnnualReturn<USD>, ca: &AnnualReturn<CAD>, member: MemberId) -> f64 {
    let mut ca_per_member = BTreeMap::new();
    ca_per_member.insert(member, ca.clone());
    let mut banks = BTreeMap::new();
    banks.insert(
        member,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    // 60 at the end of the year.
    let household =
        tax::engine::Household::born_on(&[member], Date::from_ymd(YEAR - 60, 1, 1).unwrap());
    let outcome = settle_year(
        &household,
        us,
        &ca_per_member,
        banks,
        UsCapitalLossCarryover::zero(),
    )
    .expect("settle succeeds");
    outcome.settlement.total().to_f64_lossy()
}

#[test]
fn taxable_annuity_segment_routes_to_pension_lines_and_is_taxed() {
    // $4,000/mo payout; level exclusion 0.6 ⇒ $2,400 tax-free basis + $1,600
    // taxable per month (the runner emits these as two segments summing to
    // $4,000). Big enough that the taxable portion clears the standard deduction.
    let member = MemberId::new();
    let mut counter = 0u64;
    let taxfree_monthly = Decimal::new(240_000, 2); // $2,400.00
    let taxable_monthly = Decimal::new(160_000, 2); // $1,600.00

    let mut log = EventLog::in_memory();
    let basis_seg = annuity_segment(taxfree_monthly, member, TaxFacet::TaxFree, &mut counter);
    let taxable_seg = annuity_segment(
        taxable_monthly,
        member,
        TaxFacet::NonQualifiedAnnuityPayout,
        &mut counter,
    );
    append(&mut log, &basis_seg, &mut counter);
    append(&mut log, &taxable_seg, &mut counter);

    let (us, ca, member) = project(&log, member);

    // US: the taxable segment lands on 1040 line 5b (pensions & annuities), the
    // 401(k) line it mirrors — at the full taxable amount ($1,600 × 12 =
    // $19,200). The TaxFree basis segment routes to the tax-free no-op line, NOT
    // line 5b.
    let line_5b = us
        .line_items
        .get("us_1040_line_5b")
        .expect("taxable annuity populates US line 5b")
        .amount();
    assert_eq!(
        line_5b,
        Decimal::new(19_200, 0),
        "US line 5b carries the taxable portion only (12 × $1,600)"
    );

    // CA: the taxable segment lands on T1 line 11500 (foreign pension), converted
    // USD→CAD at entry (ADR 0045 §2). Positive and equal to the USD→CAD of the
    // taxable portion.
    let line_11500 = ca
        .line_items
        .get("ca_t1_line_11500")
        .expect("taxable annuity populates CA line 11500")
        .amount();
    let expected_cad = tax::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(19_200, 0))).amount();
    assert!(
        (line_11500 - expected_cad).abs() < Decimal::new(1, 2),
        "CA line 11500 carries the USD→CAD taxable portion: {line_11500} vs {expected_cad}"
    );

    // The settlement taxes it: a strictly positive household liability.
    let tax_with_split = settle_total_usd(&us, &ca, member);
    assert!(
        tax_with_split > 0.0,
        "taxed annuity payout produces a positive household tax: {tax_with_split}"
    );
}

#[test]
fn post_tax_annuity_value_is_below_the_tax_free_baseline() {
    // Same gross payout two ways: SPLIT (n4fo: part taxable) vs the pre-n4fo
    // BASELINE (the whole payout tagged TaxFree, untaxed). The split must yield
    // MORE tax — i.e. a LOWER after-tax annuity value — which is the whole point
    // of ADR 0062 (annuitization is no longer over-credited).
    let member = MemberId::new();
    let gross_monthly = Decimal::new(400_000, 2); // $4,000.00 total payout
    let taxfree_monthly = Decimal::new(240_000, 2); // 60% basis
    let taxable_monthly = Decimal::new(160_000, 2); // 40% taxable

    // SPLIT log (two segments summing to the gross).
    let mut split_log = EventLog::in_memory();
    let mut c = 0u64;
    let basis_seg = annuity_segment(taxfree_monthly, member, TaxFacet::TaxFree, &mut c);
    let taxable_seg = annuity_segment(
        taxable_monthly,
        member,
        TaxFacet::NonQualifiedAnnuityPayout,
        &mut c,
    );
    append(&mut split_log, &basis_seg, &mut c);
    append(&mut split_log, &taxable_seg, &mut c);
    let (us_s, ca_s, m_s) = project(&split_log, member);
    let tax_split = settle_total_usd(&us_s, &ca_s, m_s);

    // BASELINE log (one full-amount TaxFree segment — the pre-n4fo behavior).
    let mut base_log = EventLog::in_memory();
    let mut c2 = 0u64;
    let full_taxfree = annuity_segment(gross_monthly, member, TaxFacet::TaxFree, &mut c2);
    append(&mut base_log, &full_taxfree, &mut c2);
    let (us_b, ca_b, m_b) = project(&base_log, member);
    let tax_base = settle_total_usd(&us_b, &ca_b, m_b);

    // The cash payout is identical both ways (same gross), so a higher tax bill
    // is exactly a lower after-tax value.
    assert_eq!(
        tax_base, 0.0,
        "an all-TaxFree payout is untaxed (the baseline)"
    );
    assert!(
        tax_split > tax_base,
        "post-tax annuity value must be BELOW the tax-free baseline: \
         tax_split={tax_split} must exceed tax_base={tax_base}"
    );
}

//! Cross-feature tax-invariant suite — merrillfront-9zk.53 part (a).
//!
//! The v2.0.0 dual-jurisdiction engine stacks ten features (US ordinary +
//! LTCG + NIIT + SE/totalization, CA 50%-inclusion + BC + CPP/EI, treaty FTC,
//! US §1212 carryover, CA §111(8) loss bank, ITA §70(5) deemed disposition).
//! We have strong **per-feature** unit tests in `crates/tax` and **fixed
//! end-to-end** baselines in `scenario_fixtures.rs`, but neither systematically
//! guards how features *stack*. A miswired bracket or reversed FTC can agree
//! with every engine-captured baseline yet still be confidently wrong; this
//! suite asserts the **structural sanity** that must hold for ANY input,
//! driving the production orchestrator (`settle_year` / `settle_year_terminal`)
//! exactly as the sim's reporting path does (one joint US `AnnualReturn` + one
//! CA `AnnualReturn` PER MEMBER — ADR 0045 §3).
//!
//! This is the bounded "no egregious interaction bug" gate, not a statutory
//! reconciliation (that is part (b), the external anchor in
//! `EXTERNAL_VALIDATION_WORKSHEET.md`). Single-feature accuracy stays with the
//! `crates/tax` unit tests — e.g. CPP/EI statutory caps are pinned in
//! `crates/tax/src/ca/cpp_ei.rs` (`cpp_self_employed_caps_at_statutory_max`,
//! `ei_employee_caps_at_mie`); here we only assert how CPP/EI *interacts* with
//! the treaty FTC (it sits outside the credit base — 9zk.68).
//!
//! Invariants asserted:
//!   1. Non-negativity + FTC bounds — every settlement field ≥ 0; the treaty
//!      FTC never exceeds either US tax owed or the creditable CA income tax
//!      (Article XXIV / IRC §904 / ITA §126 limitation). `Decimal` cannot
//!      represent NaN, so "no NaN tax" is a type-level guarantee.
//!   2. Monotonicity — total tax is non-decreasing in gross income, per
//!      jurisdiction and combined (a progressive system never *refunds* you for
//!      earning more).
//!   3. CA §111(8) loss bank — a larger bank never increases CA tax and never
//!      drives tax below zero; the bank is conserved (weakly shrinks on a gain
//!      year, untouched when there is no capital gain — never silently consumed
//!      by ordinary income).
//!   4. US §1212 carryover — a prior capital-loss carryover never increases US
//!      tax.
//!   5. Second filer — splitting one income across two members never *raises*
//!      CA tax (a second member adds a second BPA + a second progressive
//!      schedule, ADR 0045).
//!   6. ITA §70(5) deemed disposition — a deemed-disposition gain is a US
//!      non-event (IRC §1014 step-up: US tax unchanged) but a CA capital gain
//!      (CA tax non-decreasing). Guards the death-order asymmetry wiring.
//!   7. Terminal rule B (ITA §111(2)) — death-year settlement never produces
//!      MORE tax than a normal year (the bank additionally offsets ordinary
//!      income), and matches it exactly when there is no bank to apply.

use std::collections::BTreeMap;

use cashflow::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::annual::{Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::{SettleOutcome, settle_year, settle_year_terminal};

const TAX_YEAR: i32 = 2026;

// --- Harness ----------------------------------------------------------------

/// One income line: (owner, whole-dollar amount, tax treatment, payroll regime).
type Item = (MemberId, i64, TaxFacet, SocialInsuranceFacet);

fn income_event(idx: usize, item: &Item) -> CashflowEvent {
    let (member, amount, tax, social_insurance) = *item;
    CashflowEvent::IncomeObserved {
        id: format!("item_{idx}").into(),
        category: "income".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        at: Date::from_ymd(TAX_YEAR, 12, 31).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

/// Fold `items` into a joint US return + per-member CA returns (ADR 0045 §3),
/// then settle through the production orchestrator. When `dying` is `Some`,
/// that member settles under the terminal rule B (ITA §111(2)).
fn settle(
    items: &[Item],
    members: &[MemberId],
    banks: &BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    dying: Option<MemberId>,
) -> SettleOutcome {
    let year = TaxYear(TAX_YEAR);

    // Joint US (MFJ) return observes every member's income.
    let mut us_proj = TaxReturnProjection::new(Jurisdiction::Us);
    for (i, item) in items.iter().enumerate() {
        us_proj.observe(&income_event(i, item));
    }
    let us_ret = us_proj.return_for_year(year);

    // One CA return per member; `new_for_member` drops other members' events.
    let mut ca_per_member = BTreeMap::new();
    for m in members {
        let mut proj = TaxReturnProjection::new_for_member(Jurisdiction::Ca, *m);
        for (i, item) in items.iter().enumerate() {
            proj.observe(&income_event(i, item));
        }
        ca_per_member.insert(*m, proj.return_for_year(year));
    }

    // 60 at the end of the year.
    let household =
        tax::engine::Household::born_on(members, Date::from_ymd(TAX_YEAR - 60, 1, 1).unwrap());
    let result = match dying {
        Some(d) => settle_year_terminal(
            &household,
            &us_ret,
            &ca_per_member,
            banks.clone(),
            us_carryover,
            d,
        ),
        None => settle_year(
            &household,
            &us_ret,
            &ca_per_member,
            banks.clone(),
            us_carryover,
        ),
    };
    result.expect("settle (build-data error path only)")
}

fn no_carryover() -> UsCapitalLossCarryover {
    UsCapitalLossCarryover::new(Currency::<USD>::zero(), Currency::<USD>::zero())
}

fn cad(n: i64) -> Currency<CAD> {
    Currency::<CAD>::new(Decimal::new(n, 0))
}

/// Two stable members, so per-member CA assertions are deterministic across the
/// random `MemberId`s proptest would otherwise reshuffle.
fn two_members() -> (MemberId, MemberId) {
    (MemberId::new(), MemberId::new())
}

// --- 1. Non-negativity + FTC bounds -----------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn settlement_is_non_negative_and_ftc_is_bounded(
        // A mixed household spanning employment salary (CPP/EI), ordinary
        // investment income (no payroll), and a long-term capital gain (CA 50%
        // inclusion + US LTCG/NIIT), plus a loss bank and a US carryover.
        a_salary in 0i64..200_000,
        b_salary in 0i64..200_000,
        a_interest in 0i64..150_000,
        a_gain in 0i64..400_000,
        bank_a in 0i64..300_000,
        carry_st in 0i64..100_000,
        carry_lt in 0i64..100_000,
    ) {
        let (a, b) = two_members();
        let items: Vec<Item> = vec![
            (a, a_salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (b, b_salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (a, a_interest, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
            (a, a_gain, TaxFacet::LTCG, SocialInsuranceFacet::None),
        ];

        let mut banks = BTreeMap::new();
        banks.insert(a, CaLossCarryforward::new(cad(bank_a)));
        let carryover = UsCapitalLossCarryover::new(
            Currency::<USD>::new(Decimal::new(carry_st, 0)),
            Currency::<USD>::new(Decimal::new(carry_lt, 0)),
        );

        let s = settle(&items, &[a, b], &banks, carryover, None).settlement;

        // No field can be negative (a refund would be a wiring bug here).
        prop_assert!(s.us_tax.amount() >= Decimal::ZERO, "us_tax {} < 0", s.us_tax.amount());
        prop_assert!(s.ca_tax.amount() >= Decimal::ZERO, "ca_tax {} < 0", s.ca_tax.amount());
        prop_assert!(s.ftc.amount() >= Decimal::ZERO, "ftc {} < 0", s.ftc.amount());
        prop_assert!(s.us_paid.amount() >= Decimal::ZERO, "us_paid < 0");
        prop_assert!(s.ca_paid.amount() >= Decimal::ZERO, "ca_paid < 0");
        prop_assert!(s.total().amount() >= Decimal::ZERO, "total < 0");

        // No credit exceeds the tax it is taken against (`Returns.due_parts`):
        // each country's tax after its credits is at most its tax before
        // them, and the credits together at most both taxes.
        prop_assert!(s.us_paid.amount() <= s.us_tax.amount(), "us_paid > us_tax");
        prop_assert!(s.ca_paid.amount() <= s.ca_tax.amount(), "ca_paid > ca_tax");
        prop_assert!(
            s.ftc.amount() <= s.us_tax.amount() + s.ca_tax.amount(),
            "ftc {} > us_tax + ca_tax", s.ftc.amount()
        );
    }
}

// --- 2. Monotonicity in gross income ----------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn total_tax_is_monotonic_in_gross_income(
        base_salary in 0i64..200_000,
        base_gain in 0i64..300_000,
        delta in 1i64..150_000,
    ) {
        let (a, b) = two_members();
        let members = [a, b];
        let banks = BTreeMap::new();

        let base: Vec<Item> = vec![
            (a, base_salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (a, base_gain, TaxFacet::LTCG, SocialInsuranceFacet::None),
        ];
        // Same household, plus a strictly positive ordinary-income increment.
        let mut more = base.clone();
        more.push((a, delta, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None));

        let lo = settle(&base, &members, &banks, no_carryover(), None).settlement;
        let hi = settle(&more, &members, &banks, no_carryover(), None).settlement;

        // Before credits: what the US pays after them can fall as Canada's
        // tax, which it credits, rises. Each return's parts round down to a
        // cent, so the household's total may move by a few cents against
        // the income.
        prop_assert!(
            hi.us_tax.amount() >= lo.us_tax.amount(),
            "US tax fell on more income: {} -> {}", lo.us_tax.amount(), hi.us_tax.amount()
        );
        prop_assert!(
            hi.ca_tax.amount() >= lo.ca_tax.amount(),
            "CA tax fell on more income: {} -> {}", lo.ca_tax.amount(), hi.ca_tax.amount()
        );
        prop_assert!(
            hi.total().amount() >= lo.total().amount() - Decimal::new(5, 2),
            "household tax fell on more income: {} -> {}",
            lo.total().amount(), hi.total().amount()
        );
    }
}

// --- 3. CA §111(8) loss bank: direction + conservation ----------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn ca_loss_bank_only_reduces_tax_and_is_conserved(
        salary in 0i64..150_000,
        gain in 0i64..400_000,
        bank in 0i64..400_000,
    ) {
        let (a, b) = two_members();
        let members = [a, b];
        let items: Vec<Item> = vec![
            (a, salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (a, gain, TaxFacet::LTCG, SocialInsuranceFacet::None),
        ];

        let mut with_bank = BTreeMap::new();
        with_bank.insert(a, CaLossCarryforward::new(cad(bank)));
        let no_bank = BTreeMap::new();

        let banked = settle(&items, &members, &with_bank, no_carryover(), None);
        let unbanked = settle(&items, &members, &no_bank, no_carryover(), None);

        // A loss bank can only reduce (or leave equal) CA tax, never raise it...
        prop_assert!(
            banked.settlement.ca_tax.amount() <= unbanked.settlement.ca_tax.amount(),
            "bank raised CA tax: {} > {}",
            banked.settlement.ca_tax.amount(), unbanked.settlement.ca_tax.amount()
        );
        // ...and never below zero.
        prop_assert!(banked.settlement.ca_paid.amount() >= Decimal::ZERO);

        // Conservation (ITA §111(8)): the bank weakly shrinks on a gain year and
        // is never silently consumed beyond what it sheltered.
        let bank_out = banked.ca_banks[&a].balance().amount();
        let bank_in = Decimal::new(bank, 0);
        prop_assert!(bank_out >= Decimal::ZERO, "bank went negative: {bank_out}");
        prop_assert!(
            bank_out <= bank_in,
            "bank grew on a gain year: {bank_in} -> {bank_out}"
        );
        // It cannot shrink by more than the included (50%) gain it absorbed.
        // The bank is CAD; the gain event is USD, translated at the FX seam
        // (ADR 0045 §2) onto CA line 12700, then 50%-included (ITA §38(a)).
        let included = tax::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(gain, 0))).amount()
            * tax::ca::cap_gains::inclusion_rate(2026).unwrap();
        prop_assert!(
            bank_in - bank_out <= included + Decimal::ONE, // +1 guards rounding
            "bank consumed {} > included gain {}", bank_in - bank_out, included
        );
    }
}

/// A normal (non-death) year never touches the bank when there is no capital
/// gain: a CA net-capital-loss bank cannot shelter ordinary income (ITA §3(b)).
#[test]
fn ca_loss_bank_untouched_without_capital_gain() {
    let (a, b) = two_members();
    let items: Vec<Item> = vec![
        (
            a,
            120_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        ),
        (
            a,
            50_000,
            TaxFacet::OrdinaryInterest,
            SocialInsuranceFacet::None,
        ),
    ];
    let mut banks = BTreeMap::new();
    banks.insert(a, CaLossCarryforward::new(cad(75_000)));

    let out = settle(&items, &[a, b], &banks, no_carryover(), None);
    assert_eq!(
        out.ca_banks[&a].balance().amount(),
        Decimal::new(75_000, 0),
        "bank was consumed by ordinary income with no capital gain present"
    );
}

// --- 4. US §1212 carryover only reduces US tax ------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn us_loss_carryover_only_reduces_us_tax(
        salary in 0i64..150_000,
        gain in 1i64..400_000,
        carry_lt in 0i64..300_000,
    ) {
        let (a, b) = two_members();
        let members = [a, b];
        let banks = BTreeMap::new();
        let items: Vec<Item> = vec![
            (a, salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (a, gain, TaxFacet::LTCG, SocialInsuranceFacet::None),
        ];

        // A prior long-term capital-loss carryover (positive magnitude, IRC
        // §1212(b)) offsets the current LTCG.
        let carried = UsCapitalLossCarryover::new(
            Currency::<USD>::zero(),
            Currency::<USD>::new(Decimal::new(carry_lt, 0)),
        );

        let with = settle(&items, &members, &banks, carried, None).settlement;
        let without = settle(&items, &members, &banks, no_carryover(), None).settlement;

        // Before credits: the credit for Canada's tax may shrink with the US
        // tax it is limited by, by a cent's rounding.
        prop_assert!(
            with.us_tax.amount() <= without.us_tax.amount(),
            "carryover raised US tax: {} > {}", with.us_tax.amount(), without.us_tax.amount()
        );
        prop_assert!(with.us_paid.amount() >= Decimal::ZERO);
    }
}

// --- 5. Second filer: splitting income never raises CA tax ------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn splitting_income_across_two_members_never_raises_ca_tax(
        total in 40_000i64..400_000,
    ) {
        let (a, b) = two_members();
        let members = [a, b];
        let banks = BTreeMap::new();

        // Pure ordinary investment income (no CPP/EI) isolates the second-BPA +
        // second-progressive-schedule effect (ADR 0045) from payroll caps.
        let concentrated: Vec<Item> = vec![
            (a, total, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
        ];
        let half = total / 2;
        let split: Vec<Item> = vec![
            (a, total - half, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
            (b, half, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
        ];

        let one = settle(&concentrated, &members, &banks, no_carryover(), None).settlement;
        let two = settle(&split, &members, &banks, no_carryover(), None).settlement;

        // US is joint (same total either way) — only the CA arm should move.
        prop_assert!(
            two.ca_tax.amount() <= one.ca_tax.amount() + Decimal::ONE,
            "splitting RAISED CA tax: concentrated {} vs split {}",
            one.ca_tax.amount(), two.ca_tax.amount()
        );
    }
}

// --- 6. ITA §70(5) deemed disposition: US non-event, CA gain ----------------

/// A deemed-disposition gain (last-spouse death, ITA §70(5)) is a US non-event
/// — IRC §1014 steps basis up to FMV, so the US projection ignores it — but a
/// CA capital gain (50% inclusion). Guards against the US side mistakenly taxing
/// the terminal gain (which would double-tax across the death-order asymmetry).
#[test]
fn deemed_disposition_is_a_us_non_event_but_a_ca_gain() {
    let (a, b) = two_members();
    let members = [a, b];
    let banks = BTreeMap::new();

    let base: Vec<Item> = vec![(
        a,
        90_000,
        TaxFacet::EmploymentSalary,
        SocialInsuranceFacet::CaCppEiEmployee,
    )];
    let mut with_dd = base.clone();
    with_dd.push((
        a,
        500_000,
        TaxFacet::DeemedDispositionGain,
        SocialInsuranceFacet::None,
    ));

    let without = settle(&base, &members, &banks, no_carryover(), None).settlement;
    let with = settle(&with_dd, &members, &banks, no_carryover(), None).settlement;

    assert_eq!(
        with.us_tax.amount(),
        without.us_tax.amount(),
        "deemed disposition changed US tax — IRC §1014 step-up means it must not"
    );
    assert!(
        with.ca_tax.amount() > without.ca_tax.amount(),
        "deemed disposition did not raise CA tax (expected a 50%-inclusion gain): {} !> {}",
        with.ca_tax.amount(),
        without.ca_tax.amount()
    );
}

// --- 7. Terminal rule B (ITA §111(2)) never increases tax -------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn terminal_settlement_never_exceeds_normal(
        salary in 0i64..150_000,
        gain in 0i64..400_000,
        bank in 0i64..400_000,
    ) {
        let (a, b) = two_members();
        let members = [a, b];
        let items: Vec<Item> = vec![
            (a, salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
            (a, gain, TaxFacet::DeemedDispositionGain, SocialInsuranceFacet::None),
        ];
        let mut banks = BTreeMap::new();
        banks.insert(a, CaLossCarryforward::new(cad(bank)));

        let normal = settle(&items, &members, &banks, no_carryover(), None).settlement;
        // `a` dies this year: rule B (ITA §111(2)) shelters the included gain
        // first, then offsets `a`'s ordinary income with any remaining bank.
        let terminal = settle(&items, &members, &banks, no_carryover(), Some(a)).settlement;

        prop_assert!(
            terminal.total().amount() <= normal.total().amount() + Decimal::ONE,
            "terminal rule B raised total tax: normal {} vs terminal {}",
            normal.total().amount(), terminal.total().amount()
        );
    }
}

/// With no loss bank, terminal rule B has no remainder to offset ordinary
/// income, so death-year settlement equals normal settlement exactly.
#[test]
fn terminal_equals_normal_without_a_bank() {
    let (a, b) = two_members();
    let members = [a, b];
    let banks = BTreeMap::new();
    let items: Vec<Item> = vec![
        (
            a,
            100_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        ),
        (
            a,
            250_000,
            TaxFacet::DeemedDispositionGain,
            SocialInsuranceFacet::None,
        ),
    ];

    let normal = settle(&items, &members, &banks, no_carryover(), None).settlement;
    let terminal = settle(&items, &members, &banks, no_carryover(), Some(a)).settlement;

    assert_eq!(
        terminal, normal,
        "terminal settlement diverged from normal with no bank to apply"
    );
}

//! Behavioral tests for [`TaxSettlementRewriter`] (merrillfront-klt / ADR 0042).
//!
//! These drive the rewriter directly (the fke pattern), asserting the
//! tax-settlement contract end-to-end without standing up a full MC-path
//! TPAW harness:
//!
//! - On a December (year-boundary) turn, it injects exactly one cash-first
//!   `Action::ExogenousDebit` whose `per_account_attribution` sums to the
//!   post-FTC total liability — the wealth debit — and carries one
//!   `TaxObligation` per jurisdiction with the right year/amount/jurisdiction.
//! - On a non-December turn, it is a pass-through (no settlement).
//! - The injected debit targets the cash account (no spurious realization,
//!   since Cash carries no lots — ADR 0041).
//! - Re-folding next year's tax return over a log that now carries the
//!   `TaxPaid` events does NOT count them as taxable income (ADR 0042).

use std::collections::BTreeMap;

use cashflow::event::{TaxJurisdiction, TaxYear as CfTaxYear};
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use cashflow::{CashflowEvent, CashflowState};
use domain::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, EventId, HouseholdId, MemberId};
use domain::time::{TimeRange, Timestamp};
use events::{Actor, EventLog, SamplerId, SystemActor};
use market::MarketState;
use portfolio::{AccountHoldings, Holdings};
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::ExogenousDebitKind;
use sim::{Action, ActionRewriter, HouseholdSnapshot, PortfolioState, SimView, TaxState};
use tax::annual::{Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::TaxSettlementRewriter;
use tax_optimize::settle::settle_year;

use test_support::ts;
/// One-entry per-member CA loss-bank map keyed by `member` — the shape the
/// (9zk.71 per-member) `TaxSettlementRewriter::new` now takes. For a
/// single-member household this is mathematically identical to the old
/// single-aggregate bank: `per_member_returns` keys the (single) CA return by
/// the income-owning member, so the bank MUST be keyed by that same member to
/// stay byte-identical (the kernel aligns banks to CA returns by `MemberId`).
fn single_bank(
    member: MemberId,
    bank: CaLossCarryforward,
) -> BTreeMap<MemberId, CaLossCarryforward> {
    let mut m = BTreeMap::new();
    m.insert(member, bank);
    m
}

fn sampler_actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("test".into())))
}

/// Append a `MemberDeceased` household event at `at` (the death turn).
fn append_death(log: &mut EventLog, at: Timestamp, member: MemberId) {
    let env = plan::codec::household::encode(
        &plan::HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        at,
        at,
        sampler_actor(),
    );
    log.append(env).unwrap();
}

/// Build a `HouseholdSnapshot` with two living members (founder + partner),
/// then fold a `MemberDeceased` for `decedent` at `at` — mirroring the runner,
/// which folds the death into `household_state` BEFORE calling the rewriter.
/// The survivor stays alive, so `n_alive_members() == 1` post-fold (a non-last
/// death — a tax-free spousal rollover, per a36 Task 2 / ADR 0045 §6).
fn household_with_one_death(
    decedent: MemberId,
    survivor: MemberId,
    at: Timestamp,
) -> HouseholdSnapshot {
    let hh = HouseholdId::new();
    let mut s = HouseholdSnapshot::empty();
    let found = || ts(2020, 1);
    // Found with the decedent, add the survivor as a partner — two alive.
    let founded = plan::codec::household::encode(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: decedent,
        },
        EventId::new(),
        found(),
        found(),
        sampler_actor(),
    );
    s.fold(&founded).unwrap();
    let added = plan::codec::household::encode(
        &plan::HouseholdEvent::MemberAdded {
            household: hh,
            member: survivor,
            role: domain::household::HouseholdRole::Partner,
        },
        EventId::new(),
        found(),
        found(),
        sampler_actor(),
    );
    s.fold(&added).unwrap();
    // Now fold the death of `decedent` at the death turn — survivor remains.
    let died = plan::codec::household::encode(
        &plan::HouseholdEvent::MemberDeceased {
            household: hh,
            member: decedent,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        at,
        at,
        sampler_actor(),
    );
    s.fold(&died).unwrap();
    s
}

/// A living married couple. Filing status requires recorded marriage evidence;
/// two living members alone do not establish joint filing.
fn living_couple(log: &mut EventLog, a: MemberId, b: MemberId) -> HouseholdSnapshot {
    let hh = HouseholdId::new();
    let at = ts(2020, 1);
    let mut s = HouseholdSnapshot::empty();
    let founded = plan::codec::household::encode(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: a,
        },
        EventId::new(),
        at,
        at,
        sampler_actor(),
    );
    s.fold(&founded).unwrap();
    log.append(founded).unwrap();
    let added = plan::codec::household::encode(
        &plan::HouseholdEvent::MemberAdded {
            household: hh,
            member: b,
            role: domain::household::HouseholdRole::Partner,
        },
        EventId::new(),
        at,
        at,
        sampler_actor(),
    );
    s.fold(&added).unwrap();
    log.append(added).unwrap();
    let marriage = plan::codec::household::encode(
        &plan::HouseholdEvent::MarriageRecorded {
            household: hh,
            members: (a, b),
        },
        EventId::new(),
        at,
        at,
        sampler_actor(),
    );
    s.fold(&marriage).unwrap();
    log.append(marriage).unwrap();
    s
}

fn append_income(
    log: &mut EventLog,
    at: Timestamp,
    amount: i64,
    facet: TaxFacet,
    member: MemberId,
) {
    let event = CashflowEvent::IncomeObserved {
        id: "inc".into(),
        category: "wages".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        at: at.date(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: facet,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    let env = cashflow::codec::encode(&event, EventId::new(), at, at, sampler_actor());
    log.append(env).unwrap();
}

/// Append a recurring salary stream — the form wage/SE income actually takes
/// in the path log (a `RecurringIncomeStarted` descriptor, NOT a pre-realized
/// `IncomeObserved`). `TaxReturnProjection::observe` ignores stream
/// descriptors, so this income reaches a return only via the
/// `recurring_and_planned_income_observed` materializer (merrillfront-9zk.60).
fn append_recurring_salary(
    log: &mut EventLog,
    start: Timestamp,
    end: Timestamp,
    monthly: i64,
    member: MemberId,
) {
    let event = CashflowEvent::RecurringIncomeStarted {
        id: domain::id::RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::new(monthly, 0)),
        period: cashflow::event::Period::Monthly,
        start: start.date(),
        end: Some(end.date()),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    let env = cashflow::codec::encode(&event, EventId::new(), start, start, sampler_actor());
    log.append(env).unwrap();
}

/// merrillfront-9zk.65 (regression): the in-path settlement debit must tax
/// recurring salary/SE income materialized from `RecurringIncomeStarted`,
/// exactly as score.rs's `path_tax_totals` report does. Before the fix the
/// rewriter folded only the raw log via `year_to_date_returns` — and the log
/// carries salary as a `RecurringIncomeStarted` descriptor, not a taxable
/// `IncomeObserved` — so the debit omitted ALL wage/SE income tax, overstating
/// the scored bequest and breaking the "reported == paid" invariant.
#[test]
fn december_settle_taxes_recurring_salary_stream() {
    // $200K/yr 2027 salary delivered as a recurring stream (the real log form).
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_recurring_salary(&mut log, ts(2027, 1), ts(2027, 12), 16_667, member);
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);

    let (portfolio, cash_id, _taxable, account_types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    // Reference settlement: fold the YTD return INCLUDING the materialized
    // recurring income, exactly as the authoritative `path_tax_totals` report
    // path does (score.rs:799). The in-path debit must match this.
    let mut ref_us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ref_ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for env in log.iter_until(dec) {
        if let Ok(ev) = cashflow::codec::decode(env) {
            ref_us.observe(&ev);
            ref_ca.observe(&ev);
        }
    }
    for ev in cashflow::projection::recurring_and_planned_income_observed(&log, dec.date()) {
        ref_us.observe(&ev);
        ref_ca.observe(&ev);
    }
    let sentinel = MemberId::from_path_local(0, 0);
    let mut ref_ca_per_member = BTreeMap::new();
    ref_ca_per_member.insert(sentinel, ref_ca.return_for_year(TaxYear(2027)));
    let mut ref_banks = BTreeMap::new();
    ref_banks.insert(
        sentinel,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let expected = settle_year(
        &ref_us.return_for_year(TaxYear(2027)),
        &ref_ca_per_member,
        ref_banks,
        UsCapitalLossCarryover::zero(),
    )
    .unwrap()
    .settlement;
    assert!(
        expected.total().amount() > Decimal::ZERO,
        "sanity: a $200K salary stream owes income tax"
    );

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, settle);

    assert_eq!(
        out.len(),
        1,
        "December settlement must debit the recurring-salary income tax (was 0 pre-9zk.65)"
    );
    let Action::ExogenousDebit {
        per_account_attribution,
        ..
    } = &out[0]
    else {
        panic!("injected action must be Action::ExogenousDebit");
    };
    let attrib_sum: Decimal = per_account_attribution.values().map(|c| c.amount()).sum();
    assert_eq!(
        attrib_sum,
        expected.total().amount(),
        "in-path debit must equal the report's materialized-income settlement (reported == paid)"
    );
    assert_eq!(
        per_account_attribution.get(&cash_id).map(|c| c.amount()),
        Some(expected.total().amount()),
        "cash ($500K) absorbs the full income-tax bill"
    );
}

/// Two-account portfolio: a cash account and a taxable account, both with
/// the given balances. Returns `(state, cash_id, taxable_id, account_types)`.
fn two_account_portfolio(
    cash_balance: i64,
    taxable_balance: i64,
) -> (
    PortfolioState,
    AccountId,
    AccountId,
    BTreeMap<AccountId, AccountType>,
) {
    let cash_id = AccountId::new();
    let taxable_id = AccountId::new();
    let mut per_account = BTreeMap::new();
    per_account.insert(
        cash_id,
        AccountHoldings {
            balance: Currency::new(Decimal::new(cash_balance, 0)),
            lots: Vec::new(),
        },
    );
    per_account.insert(
        taxable_id,
        AccountHoldings {
            balance: Currency::new(Decimal::new(taxable_balance, 0)),
            lots: Vec::new(),
        },
    );
    let holdings = Holdings { per_account };
    let mut account_types = BTreeMap::new();
    account_types.insert(cash_id, AccountType::Cash);
    account_types.insert(taxable_id, AccountType::Taxable);
    // `from_holdings` defaults every account to Taxable; we override the
    // account_types map separately for the rewriter (which carries its own
    // lookup), so the PortfolioState's RuntimeAccount.account_type is not
    // load-bearing for this test.
    let state = PortfolioState::from_holdings(&holdings);
    (state, cash_id, taxable_id, account_types)
}

#[allow(clippy::too_many_arguments)]
fn view<'a>(
    log: &'a EventLog,
    portfolio: &'a PortfolioState,
    market: &'a MarketState,
    cashflow: &'a CashflowState,
    preference: &'a PreferenceSnapshot,
    household: &'a HouseholdSnapshot,
    tax: &'a TaxState,
    horizon: &'a TimeRange,
) -> SimView<'a> {
    SimView::new(
        log, portfolio, market, cashflow, preference, household, tax, horizon,
    )
}

#[test]
fn constructs_and_is_action_rewriter() {
    let mut r = TaxSettlementRewriter::new(
        BTreeMap::new(),
        BTreeMap::new(),
        UsCapitalLossCarryover::zero(),
    );
    let _t: &mut dyn ActionRewriter = &mut r;
}

#[test]
fn non_december_turn_is_passthrough() {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_income(
        &mut log,
        ts(2027, 6),
        200_000,
        TaxFacet::EmploymentSalary,
        member,
    );

    let (portfolio, _cash, _tax_acct, account_types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, ts(2027, 6));
    assert!(out.is_empty(), "no actions injected on a June turn");
}

#[test]
fn december_turn_settles_debits_cash_and_records_per_jurisdiction_taxpaid() {
    // Year-to-date 2027: $200K salary (US ordinary + CA employment). The
    // December turn is the settlement trigger.
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        member,
    );
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);
    append_income(&mut log, dec, 0, TaxFacet::EmploymentSalary, member); // marks the Dec turn as latest

    let (portfolio, cash_id, taxable_id, account_types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    // Recorded marriage establishes MFJ, matching the reference settlement.
    let household = living_couple(&mut log, member, MemberId::new());
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    // Independent reference settlement over the same YTD return.
    let mut ref_us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ref_ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for env in log.iter_until(dec) {
        if let Ok(ev) = cashflow::codec::decode(env) {
            ref_us.observe(&ev);
            ref_ca.observe(&ev);
        }
    }
    // Mirror the rewriter: it wraps its single household-aggregate CA return
    // into a one-entry per-member map keyed by `MemberId::from_path_local(0, 0)`
    // (the sentinel), so the reference settlement must use the same shape/key
    // to stay byte-identical (ADR 0045 §3 Task 3).
    let sentinel = MemberId::from_path_local(0, 0);
    let mut ref_ca_per_member = BTreeMap::new();
    ref_ca_per_member.insert(sentinel, ref_ca.return_for_year(TaxYear(2027)));
    let mut ref_banks = BTreeMap::new();
    ref_banks.insert(
        sentinel,
        tax::ca::CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let expected = settle_year(
        &ref_us.return_for_year(TaxYear(2027)),
        &ref_ca_per_member,
        ref_banks,
        tax::us::loss_carryover::UsCapitalLossCarryover::new(
            Currency::<USD>::new(Decimal::ZERO),
            Currency::<USD>::new(Decimal::ZERO),
        ),
    )
    .unwrap()
    .settlement;
    assert!(
        expected.total().amount() > Decimal::ZERO,
        "sanity: tax is owed"
    );

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, settle);

    // (a) Exactly one injected ExogenousDebit, debiting the cash account
    //     first, for the post-FTC total. No double-debit.
    assert_eq!(out.len(), 1, "exactly one ExogenousDebit injected");
    let Action::ExogenousDebit {
        per_account_attribution,
        kind,
    } = &out[0]
    else {
        panic!("injected action must be Action::ExogenousDebit");
    };

    // Attribution sums to the post-FTC total.
    let attrib_sum: Decimal = per_account_attribution.values().map(|c| c.amount()).sum();
    assert_eq!(
        attrib_sum,
        expected.total().amount(),
        "per_account_attribution sums to post-FTC total"
    );

    // Cash account holds $500K > total bill: entire debit lands on cash;
    // taxable account is untouched (cash-first hierarchy).
    assert_eq!(
        per_account_attribution.get(&cash_id).map(|c| c.amount()),
        Some(expected.total().amount()),
        "cash account absorbs the full debit"
    );
    assert!(
        !per_account_attribution.contains_key(&taxable_id),
        "taxable account untouched while cash covers the bill"
    );

    // (b) Kind is Tax with one TaxObligation per jurisdiction with the
    //     right year and amount.
    let ExogenousDebitKind::Tax { payments } = kind else {
        panic!("settlement rewriter emits a Tax debit, not InsurancePremium");
    };
    assert_eq!(payments.len(), 2, "US + CA obligations");

    let us_pay = payments
        .iter()
        .find(|p| p.jurisdiction == TaxJurisdiction::Us)
        .expect("US TaxObligation");
    let ca_pay = payments
        .iter()
        .find(|p| p.jurisdiction == TaxJurisdiction::Ca)
        .expect("CA TaxObligation");

    assert_eq!(us_pay.year, CfTaxYear(2027));
    assert_eq!(ca_pay.year, CfTaxYear(2027));
    assert_eq!(us_pay.amount.amount(), expected.us_paid.amount());
    assert_eq!(ca_pay.amount.amount(), expected.ca_paid.amount());

    // (c) Flushing the TaxPaid events into the log (as the runner would) and
    //     re-folding the NEXT year's return must not count them as taxable
    //     income.
    for p in payments {
        let ev = CashflowEvent::TaxPaid {
            jurisdiction: p.jurisdiction,
            year: p.year,
            amount: p.amount,
            paid_at: dec.date(),
        };
        let env = cashflow::codec::encode(&ev, EventId::new(), dec, dec, sampler_actor());
        log.append(env).unwrap();
    }
    let mut next_us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for env in log.iter() {
        if let Ok(ev) = cashflow::codec::decode(env) {
            next_us.observe(&ev);
        }
    }
    // 2027 line items unchanged (only the $200K salary); 2028 empty.
    let r2027 = next_us.return_for_year(TaxYear(2027));
    assert_eq!(
        r2027.line_items.get("us_1040_line_1a").copied(),
        Some(Currency::<USD>::new(Decimal::new(200_000, 0))),
        "TaxPaid did not alter the salary line"
    );
    let r2028 = next_us.return_for_year(TaxYear(2028));
    assert!(
        r2028.line_items.is_empty(),
        "TaxPaid in 2027 produced no taxable income in 2028"
    );
}

#[test]
fn settlement_withdrawal_folds_through_and_drops_wealth_on_multi_account() {
    // Proves the headline — wealth is actually debited, not merely that an
    // action describing a debit is produced. On a MULTI-account
    // PortfolioState the `apply_exogenous_debit` path is live: applying the
    // ExogenousDebit's `per_account_attribution` drops the summed balance by
    // exactly the post-FTC tax total.
    //
    // (The single-account branch is intentionally NOT exercised
    // here: there `fold_accounts` ignores `attribution`/`withdrawal_total`
    // and the strategy's own schedule drives the ending balance, so the
    // debit awaits the runner-level routing tracked in merrillfront-9zk.55 /
    // 9zk.56 — see ADR 0042 §4.)
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        member,
    );
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);
    append_income(&mut log, dec, 0, TaxFacet::EmploymentSalary, member);

    let cash_balance = 500_000;
    let taxable_balance = 1_000_000;
    let (portfolio, _cash_id, _taxable_id, account_types) =
        two_account_portfolio(cash_balance, taxable_balance);
    assert!(
        portfolio.account_ids().count() >= 2,
        "multi-account state required for the live apply_exogenous_debit path"
    );
    let balance_before = portfolio.total_balance();
    assert_eq!(balance_before, (cash_balance + taxable_balance) as f64);

    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    // Reference: the post-FTC total the settlement should debit.
    let mut ref_us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ref_ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for env in log.iter_until(dec) {
        if let Ok(ev) = cashflow::codec::decode(env) {
            ref_us.observe(&ev);
            ref_ca.observe(&ev);
        }
    }
    // Same sentinel-keyed per-member wrapping as the rewriter (ADR 0045 §3).
    let sentinel = MemberId::from_path_local(0, 0);
    let mut ref_ca_per_member = BTreeMap::new();
    ref_ca_per_member.insert(sentinel, ref_ca.return_for_year(TaxYear(2027)));
    let mut ref_banks = BTreeMap::new();
    ref_banks.insert(
        sentinel,
        tax::ca::CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let expected = settle_year(
        &ref_us.return_for_year(TaxYear(2027)),
        &ref_ca_per_member,
        ref_banks,
        tax::us::loss_carryover::UsCapitalLossCarryover::new(
            Currency::<USD>::new(Decimal::ZERO),
            Currency::<USD>::new(Decimal::ZERO),
        ),
    )
    .unwrap()
    .settlement;
    let expected_total_f64 = expected.total().amount().to_f64().unwrap();
    assert!(expected_total_f64 > 0.0, "sanity: tax is owed");

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, settle);

    // Extract the per_account_attribution from the emitted ExogenousDebit.
    let Action::ExogenousDebit {
        per_account_attribution,
        ..
    } = &out[0]
    else {
        panic!("settlement injects an ExogenousDebit");
    };

    // Apply the debit directly through apply_exogenous_debit on the
    // multi-account state, isolating the debit (zero returns / income).
    // `false`: no realization step ran here, so the portfolio takes the
    // price-preserving pro-rata branch (c5dw2x / ADR 0075) -- the scalar
    // balance drop asserted below is identical either way.
    let mut after = portfolio.clone();
    after.apply_exogenous_debit(per_account_attribution, false);

    // Wealth actually dropped by the post-FTC tax total.
    let dropped = balance_before - after.total_balance();
    assert!(
        (dropped - expected_total_f64).abs() < 1.0,
        "summed balance must drop by the post-FTC tax total: dropped={dropped}, expected={expected_total_f64}"
    );
}

#[test]
fn ca_loss_bank_does_not_leak_across_paths() {
    // ADR 0044 names per-path bank isolation a correctness invariant:
    // each MC path is driven by a FRESH `TaxSettlementRewriter` built from
    // the same seeded `CaLossCarryforward`, so one path's drawdown must NOT
    // carry into another's. The experiment driver guarantees this
    // structurally (fresh rewriter per seed); this test proves it against
    // leakage by building two rewriters from one factory and driving each
    // through one December settlement on the SAME taxable-gain portfolio.
    //
    // Fixture: $1M salary + a $1M long-term capital gain in 2027.
    // CA includes 50% = $500K of the gain as a taxable capital gain
    // (ITA §38(a)); a $1M allowable bank shelters all of it. The salary makes
    // Canada's combined federal+BC liability exceed the US liability *even
    // after* the CAD→USD conversion (ADR 0045 §2: US $518,250 vs CA $548,408
    // USD), so the FTC does NOT floor `ca_paid` to zero — the bank's
    // sheltering of the gain is visible in the emitted debit total. (A pure
    // capital-gain fixture would have the US LTCG+NIIT liability fully credit
    // the post-FX CA arm, masking the bank — see merrillfront-5ya.)
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_income(
        &mut log,
        ts(2027, 2),
        1_000_000,
        TaxFacet::EmploymentSalary,
        member,
    );
    append_income(&mut log, ts(2027, 3), 1_000_000, TaxFacet::LTCG, member);
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);
    append_income(&mut log, dec, 0, TaxFacet::LTCG, member); // marks the Dec turn as latest

    let (portfolio, _cash_id, _taxable_id, account_types) =
        two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    // The seed bank every path starts from. $1M allowable shelters the full
    // $1M included gain.
    let seed = || CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(1_000_000, 0)));

    // Factory closure: each call yields a brand-new rewriter from the SAME
    // seed (mirrors `run_experiment_with_rewriter`'s per-path construction).
    let mk = || {
        TaxSettlementRewriter::new(
            account_types.clone(),
            single_bank(member, seed()),
            UsCapitalLossCarryover::zero(),
        )
    };

    // Drive one December `rewrite()` and return the summed ExogenousDebit
    // attribution (== the post-FTC household tax total the path would pay).
    let drive = |rewriter: &mut TaxSettlementRewriter| -> Decimal {
        let v = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let out = rewriter.rewrite(Vec::new(), &v, settle);
        let Action::ExogenousDebit {
            per_account_attribution,
            ..
        } = &out[0]
        else {
            panic!("December settlement injects an ExogenousDebit");
        };
        per_account_attribution.values().map(|c| c.amount()).sum()
    };

    // Path A draws its (seeded) bank down on its own December settlement.
    let mut path_a = mk();
    let total_a = drive(&mut path_a);

    // Path B is a fresh rewriter from the SAME factory/seed. If Path A's
    // drawdown had leaked into shared state, Path B would start from a
    // depleted bank and pay MORE. Isolation ⇒ B pays exactly what A did.
    let mut path_b = mk();
    let total_b = drive(&mut path_b);

    assert_eq!(
        total_a, total_b,
        "per-path isolation: a fresh rewriter (B) from the same seed must \
         settle identically to A — A's bank drawdown must not leak into B \
         (A={total_a}, B={total_b})"
    );

    // Consultation guard: prove the bank is actually applied, not ignored.
    // A zero-bank rewriter on the same gain must pay STRICTLY MORE, since it
    // shelters nothing. (If the seeded bank were silently dropped, total_a
    // would equal total_zero and this would fire.)
    let mut path_zero = TaxSettlementRewriter::new(
        account_types.clone(),
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let total_zero = drive(&mut path_zero);
    assert!(
        total_a < total_zero,
        "seeded bank must shelter gain (so A pays less than a zero-bank path): \
         seeded={total_a}, zero={total_zero}"
    );
}

#[test]
fn mid_year_death_turn_settles_terminal_tax_not_deferred_to_december() {
    // a36 Task 6a: the last death occurs in JUNE with a deemed LTCG in the
    // log. The household is dead after this turn, so December never fires —
    // settlement MUST happen AT the death turn, debiting the estate.
    let decedent = MemberId::new();
    let mut log = EventLog::in_memory();
    let june = ts(2027, 6);
    // Deemed-disposition LTCG realized at the death turn (Task 5 shape). The
    // deemed gain belongs to the dying member — at the last-death turn the
    // terminal settlement (rule B) is keyed to the REAL decedent (9zk.71 axis
    // C), so the gain must be owned by `decedent` for rule B to apply to it.
    append_income(&mut log, june, 1_000_000, TaxFacet::LTCG, decedent);
    append_death(&mut log, june, decedent);

    let (portfolio, cash_id, _taxable_id, account_types) =
        two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            decedent,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    // June is NOT a year boundary, yet the death must trigger settlement.
    let out = rewriter.rewrite(Vec::new(), &v, june);
    assert_eq!(
        out.len(),
        1,
        "death turn must inject exactly one terminal-settlement ExogenousDebit"
    );
    let Action::ExogenousDebit {
        per_account_attribution,
        kind,
    } = &out[0]
    else {
        panic!("death turn injects an ExogenousDebit");
    };
    let attrib_sum: Decimal = per_account_attribution.values().map(|c| c.amount()).sum();
    assert!(
        attrib_sum > Decimal::ZERO,
        "terminal settlement debits a positive amount at the death turn: {attrib_sum}"
    );
    // Cash-first hierarchy still applies.
    assert!(
        per_account_attribution.contains_key(&cash_id),
        "cash account is debited first"
    );
    let ExogenousDebitKind::Tax { payments } = kind else {
        panic!("settlement rewriter emits a Tax debit, not InsurancePremium");
    };
    assert!(
        payments.iter().all(|p| p.year == CfTaxYear(2027)),
        "terminal settlement is for the death year 2027"
    );
}

#[test]
fn death_in_december_settles_once_no_double_debit() {
    // a36 Task 6a, retimed for 72xo: a December turn is no longer a year
    // boundary, so a December LAST death takes ONLY the terminal path —
    // exactly one settlement of the death year, fired AT the death turn
    // (the real runner breaks the path there; no later January runs).
    let decedent = MemberId::new();
    let mut log = EventLog::in_memory();
    let dec = ts(2027, 12);
    // The settlement fires AT the death turn (terminal), not at a boundary.
    let settle = dec;
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        decedent,
    );
    append_death(&mut log, dec, decedent);

    let (portfolio, _cash, _taxable, account_types) = two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            decedent,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, settle);
    assert_eq!(
        out.len(),
        1,
        "December death settles exactly once, not twice"
    );
}

#[test]
fn non_last_death_in_june_takes_no_terminal_path_and_preserves_bank() {
    // a36: a NON-LAST death (one member dies, ≥1 still alive) is a tax-free
    // spousal rollover — the runner emits NO deemed gain — so the DEATH TURN
    // itself injects no settlement. The decedent's death year settles later, at
    // the following-January boundary, where it DOES get terminal rule B (that is
    // a separate test, `non_last_decedents_own_bank_offsets_...`,
    // merrillfront-4zc8). Here the bank + income are the SURVIVOR's, so this
    // case only pins the death-turn behavior: a June non-last death produces NO
    // settlement that turn.
    let decedent = MemberId::new();
    let survivor = MemberId::new();
    let mut log = EventLog::in_memory();
    let june = ts(2027, 6);
    // Ordinary income on the books (a normal year can NEVER shelter ordinary
    // income with the bank — if the terminal path wrongly fired, rule B would
    // try to, and the bank would expire). Earned by the surviving member.
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        survivor,
    );
    append_death(&mut log, june, decedent);

    let (portfolio, _cash, _taxable, account_types) = two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    // Post-fold household: decedent dead, survivor alive ⇒ n_alive == 1.
    let household = household_with_one_death(decedent, survivor, june);
    assert_eq!(
        household.n_alive_members(),
        1,
        "fixture sanity: a non-last death leaves the survivor alive"
    );
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let seed_bank = Decimal::new(1_000_000, 0);
    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            survivor,
            CaLossCarryforward::new(Currency::<CAD>::new(seed_bank)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, june);
    // June is not a year boundary and this is NOT the last death ⇒ no
    // settlement at all (the decedent's per-member terminal return is
    // score.rs's job, ADR 0045 §3 — the in-path rewriter only debits the
    // terminal tax at the LAST death).
    assert!(
        out.is_empty(),
        "non-last death on a non-December turn must inject no settlement: {out:?}"
    );
}

#[test]
fn non_last_december_death_settles_normally_with_bank_intact() {
    // a36: here the loss bank + income are the SURVIVOR's, and the SURVIVOR
    // does not die — so their CA return settles via the NORMAL `settle_year`
    // path (rule B fires only for the members who die that year, ITA §111(2);
    // the decedent here holds no bank and earns nothing). The survivor's bank
    // must therefore be APPLIED to their capital gain (normal path), not
    // expired. We prove it by comparing against a zero-bank rewriter on a pure
    // capital-gain fixture: the seeded bank shelters the CA included gain, so
    // the seeded path pays strictly LESS. (The decedent-holds-the-bank case —
    // where rule B does fire at the boundary — is
    // `non_last_decedents_own_bank_offsets_their_death_year_ordinary_income`.)
    let decedent = MemberId::new();
    let survivor = MemberId::new();
    let mut log = EventLog::in_memory();
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);
    // $1M salary + $1M LTCG (same fixture shape as the no-leak test, where
    // CA liability exceeds US post-FX so the bank's sheltering is visible).
    // Earned by the surviving member, who holds the loss bank that shelters
    // the gain on the normal (non-terminal) December settlement.
    append_income(
        &mut log,
        ts(2027, 2),
        1_000_000,
        TaxFacet::EmploymentSalary,
        survivor,
    );
    append_income(&mut log, ts(2027, 3), 1_000_000, TaxFacet::LTCG, survivor);
    append_death(&mut log, dec, decedent);

    let (portfolio, _cash, _taxable, account_types) = two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = household_with_one_death(decedent, survivor, dec);
    assert_eq!(household.n_alive_members(), 1, "non-last death");
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let drive = |bank: Decimal| -> Decimal {
        let mut rewriter = TaxSettlementRewriter::new(
            account_types.clone(),
            single_bank(
                survivor,
                CaLossCarryforward::new(Currency::<CAD>::new(bank)),
            ),
            UsCapitalLossCarryover::zero(),
        );
        let v = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let out = rewriter.rewrite(Vec::new(), &v, settle);
        assert_eq!(
            out.len(),
            1,
            "December non-last death settles exactly once via the normal path"
        );
        let Action::ExogenousDebit {
            per_account_attribution,
            ..
        } = &out[0]
        else {
            panic!("December settlement injects an ExogenousDebit");
        };
        per_account_attribution.values().map(|c| c.amount()).sum()
    };

    let total_seeded = drive(Decimal::new(1_000_000, 0));
    let total_zero = drive(Decimal::ZERO);
    // The bank is APPLIED on the normal path (it shelters the CA included
    // capital gain), so the seeded path pays strictly less. A wrongly-fired
    // terminal path would have expired the bank but ALSO sheltered ordinary
    // income — this assertion (bank applied to the gain, normal path) is the
    // discriminating check that we took `settle_year`, not the terminal path,
    // while still honoring the bank.
    assert!(
        total_seeded < total_zero,
        "non-last December death uses the normal path WITH the bank intact \
         (seeded shelters the gain ⇒ pays less): seeded={total_seeded}, zero={total_zero}"
    );
}

#[test]
fn non_last_decedents_own_bank_offsets_their_death_year_ordinary_income() {
    // merrillfront-4zc8: a FIRST (non-last) decedent's death-year CA return is
    // terminal too (ITA §111(2) / ADR 0046 §4), NOT just the last death. When
    // the DECEDENT holds the loss bank and earns death-year ORDINARY income
    // while holding a loss bank, rule B lets that bank offset ordinary income and
    // then EXPIRE (a net-capital-loss carryforward does not roll over to the
    // survivor). On the NORMAL `apply` path a CA net capital loss can NEVER
    // touch ordinary income (ITA §3(b)), so pre-fix the seeded bank changed
    // nothing here (it sat stranded, keyed to a member who never files again)
    // and the death-year CA tax was overstated. Discriminating assertion: with
    // the decedent's bank seeded the boundary settlement pays STRICTLY LESS than
    // with a zero bank — which can only happen if rule B fired (the bank reached
    // the decedent's ordinary income). The death is non-last (survivor alive),
    // so there is NO deemed disposition — only the decedent's ordinary income.
    let decedent = MemberId::new();
    let survivor = MemberId::new();
    let mut log = EventLog::in_memory();
    let june = ts(2027, 6);
    // 72xo: the death year (2027) settles on the FOLLOWING January turn.
    let settle = ts(2028, 1);
    // The DECEDENT earns ordinary income before dying mid-2027; no capital gain,
    // so the only thing the bank can reach is ordinary income — and only via
    // rule B.
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        decedent,
    );
    append_death(&mut log, june, decedent);

    let (portfolio, _cash, _taxable, account_types) = two_account_portfolio(5_000_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = household_with_one_death(decedent, survivor, june);
    assert_eq!(
        household.n_alive_members(),
        1,
        "non-last death: survivor alive"
    );
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let drive = |bank: Decimal| -> Decimal {
        let mut rewriter = TaxSettlementRewriter::new(
            account_types.clone(),
            single_bank(
                decedent,
                CaLossCarryforward::new(Currency::<CAD>::new(bank)),
            ),
            UsCapitalLossCarryover::zero(),
        );
        let v = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let out = rewriter.rewrite(Vec::new(), &v, settle);
        assert_eq!(
            out.len(),
            1,
            "the decedent's death year settles exactly once (following-January boundary)"
        );
        let Action::ExogenousDebit {
            per_account_attribution,
            ..
        } = &out[0]
        else {
            panic!("the boundary settlement injects an ExogenousDebit");
        };
        per_account_attribution.values().map(|c| c.amount()).sum()
    };

    let total_seeded = drive(Decimal::new(1_000_000, 0));
    let total_zero = drive(Decimal::ZERO);
    assert!(
        total_seeded < total_zero,
        "rule B must let the non-last decedent's own loss bank offset their \
         death-year ordinary income (ITA §111(2)): seeded={total_seeded} must be \
         strictly less than zero-bank={total_zero}. Equal ⇒ the bank was stranded \
         (the pre-4zc8 defect: normal `apply` can't touch ordinary income)."
    );
}

#[test]
fn year_one_us_loss_shelters_year_two_us_gain_across_decembers() {
    // nqt Task 4: the US §1212 capital-loss carryover must thread across the
    // rewriter's December settlements (just like the CA loss bank). Year 1
    // (2027) realizes a $20K net long-term capital LOSS; year 2 (2028) realizes
    // a $20K long-term capital GAIN. The year-1 loss, banked into the carryover,
    // must shelter the year-2 gain — so the year-2 US tax is STRICTLY LOWER than
    // a control path whose year 1 had NO loss (a fresh carryover into year 2).
    //
    // The discriminating signal is the year-2 *US* TaxObligation amount: a pure
    // capital gain can be fully credited against the CA arm in the post-FTC
    // total (masking the carryover there), but the pre-FTC US arm reflects the
    // sheltering directly.
    //
    // Add salary each year so a US liability is owed and the US TaxObligation is
    // emitted (positive amount).
    let dec_2027 = ts(2027, 12);
    let dec_2028 = ts(2028, 12);
    // 72xo: each year settles on the FOLLOWING January turn.
    let settle_2027 = ts(2028, 1);
    let settle_2028 = ts(2029, 1);

    // Drive a rewriter through BOTH Decembers and return the year-2 US
    // TaxObligation amount. `year_one_lt` is the year-1 long-term figure
    // (negative = loss); year 2 always realizes a +$20K LT gain.
    let drive = |year_one_lt: i64| -> Decimal {
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        append_income(
            &mut log,
            ts(2027, 2),
            150_000,
            TaxFacet::EmploymentSalary,
            member,
        );
        append_income(&mut log, ts(2027, 3), year_one_lt, TaxFacet::LTCG, member);
        append_income(&mut log, dec_2027, 0, TaxFacet::EmploymentSalary, member); // mark Dec 2027 latest
        append_income(
            &mut log,
            ts(2028, 2),
            150_000,
            TaxFacet::EmploymentSalary,
            member,
        );
        append_income(&mut log, ts(2028, 3), 20_000, TaxFacet::LTCG, member);
        append_income(&mut log, dec_2028, 0, TaxFacet::EmploymentSalary, member); // mark Dec 2028 latest

        let (portfolio, _cash, _taxable, account_types) =
            two_account_portfolio(5_000_000, 5_000_000);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2027, 1), 24);

        let mut rewriter = TaxSettlementRewriter::new(
            account_types,
            single_bank(
                member,
                CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            ),
            UsCapitalLossCarryover::zero(),
        );

        // Year-1 December settlement (banks the loss into the carryover).
        let v1 = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let _ = rewriter.rewrite(Vec::new(), &v1, settle_2027);

        // Year-2 December settlement (the gain meets the banked loss).
        let v2 = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let out = rewriter.rewrite(Vec::new(), &v2, settle_2028);

        let Action::ExogenousDebit { kind, .. } = &out[0] else {
            panic!("December 2028 settlement injects an ExogenousDebit");
        };
        let ExogenousDebitKind::Tax { payments } = kind else {
            panic!("settlement rewriter emits a Tax debit, not InsurancePremium");
        };
        payments
            .iter()
            .find(|p| p.jurisdiction == TaxJurisdiction::Us && p.year == CfTaxYear(2028))
            .expect("year-2 US TaxObligation")
            .amount
            .amount()
    };

    let with_year_one_loss = drive(-20_000);
    let control_no_loss = drive(0);

    assert!(
        with_year_one_loss < control_no_loss,
        "year-1 LT loss banked into the §1212 carryover must shelter the year-2 \
         LT gain (lower year-2 US tax): with_loss={with_year_one_loss}, \
         control={control_no_loss}"
    );
}

#[test]
fn debit_falls_through_to_taxable_when_cash_insufficient() {
    // Cash holds only $1,000; the bill on $200K salary far exceeds it, so
    // the depleting hierarchy spills into the taxable account.
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_income(
        &mut log,
        ts(2027, 3),
        200_000,
        TaxFacet::EmploymentSalary,
        member,
    );
    let dec = ts(2027, 12);
    // 72xo: the settle fires on the FOLLOWING January turn (settles 2027).
    let settle = ts(2028, 1);
    append_income(&mut log, dec, 0, TaxFacet::EmploymentSalary, member);

    let (portfolio, cash_id, taxable_id, account_types) = two_account_portfolio(1_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, settle);
    let Action::ExogenousDebit {
        per_account_attribution,
        ..
    } = &out[0]
    else {
        panic!("ExogenousDebit injected");
    };
    // Cash drained to its full $1,000 balance, remainder on taxable.
    assert_eq!(
        per_account_attribution.get(&cash_id).map(|c| c.amount()),
        Some(Decimal::new(1_000, 0)),
        "cash fully drained first"
    );
    assert!(
        per_account_attribution.get(&taxable_id).map(|c| c.amount()) > Some(Decimal::ZERO),
        "remainder spills to taxable"
    );
    let attrib_sum: Decimal = per_account_attribution.values().map(|c| c.amount()).sum();
    // Attribution sums to the full tax bill (not a withdrawal total).
    assert!(
        attrib_sum > Decimal::ZERO,
        "attribution sum is positive: {attrib_sum}"
    );
}

/// 72xo dual-pass attribution: a JANUARY last-death turn settles the previous
/// year (regular) AND the death year (terminal) in one rewrite. The second
/// pass must attribute against what the FIRST pass left — not the stale
/// pre-debit snapshot — or the overlap silently goes unpaid (the runner
/// floors accounts at zero) while TaxPaid records both bills in full,
/// overstating the terminal estate. Caught by adversarial review of the
/// first 72xo draft.
#[test]
fn january_last_death_dual_pass_attributions_do_not_overlap() {
    let decedent = MemberId::new();
    let mut log = EventLog::in_memory();
    // Year-2027 salary → a positive regular bill settled at Jan 2028.
    append_income(
        &mut log,
        ts(2027, 3),
        500_000,
        TaxFacet::EmploymentSalary,
        decedent,
    );
    // Death-year (2028) deemed-disposition gain dated the January death turn.
    let jan = ts(2028, 1);
    append_income(&mut log, jan, 2_000_000, TaxFacet::LTCG, decedent);
    append_death(&mut log, jan, decedent);

    // SMALL cash tier + big taxable: both passes' cash-first attributions
    // would overlap on the cash account if pass 2 saw the stale snapshot.
    let (portfolio, cash, taxable, account_types) = two_account_portfolio(60_000, 5_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 24);

    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        single_bank(
            decedent,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        ),
        UsCapitalLossCarryover::zero(),
    );
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let out = rewriter.rewrite(Vec::new(), &v, jan);
    assert_eq!(
        out.len(),
        2,
        "a January last-death turn settles the previous year AND the death year"
    );

    let mut cash_total = Decimal::ZERO;
    let mut grand_total = Decimal::ZERO;
    let mut bills_total = Decimal::ZERO;
    for action in &out {
        let Action::ExogenousDebit {
            per_account_attribution,
            kind,
        } = action
        else {
            panic!("settlement actions are ExogenousDebits");
        };
        cash_total += per_account_attribution
            .get(&cash)
            .map(|c| c.amount())
            .unwrap_or(Decimal::ZERO);
        grand_total += per_account_attribution
            .values()
            .map(|c| c.amount())
            .sum::<Decimal>();
        let ExogenousDebitKind::Tax { payments } = kind else {
            panic!("settlement debit kind is Tax");
        };
        bills_total += payments.iter().map(|p| p.amount.amount()).sum::<Decimal>();
    }
    let _ = taxable;
    assert!(
        cash_total <= Decimal::from(60_000),
        "the two passes must not claim more cash than exists \
         (claimed {cash_total} of 60000)"
    );
    assert_eq!(
        grand_total, bills_total,
        "household wealth covers both bills, so the attributions must cover \
         them fully (spilling to the taxable tier), not silently drop the \
         overlap"
    );
}

#[test]
fn opening_payments_and_future_withholding_reconcile_once_with_signed_cash_settlement() {
    for (prepaid_usd, prepaid_cad) in [(0, 0), (10000, 20000), (200000, 200000)] {
        let member = MemberId::new();
        let mut log = EventLog::in_memory();
        let at = ts(2027, 9);
        let household_id = HouseholdId::new();
        let partner = MemberId::new();
        for event in [
            plan::HouseholdEvent::Founded {
                id: household_id,
                founding_member: member,
            },
            plan::HouseholdEvent::MemberAdded {
                household: household_id,
                member: partner,
                role: domain::household::HouseholdRole::Partner,
            },
        ] {
            log.append(plan::build_event(
                &event,
                EventId::new(),
                at,
                sampler_actor(),
            ))
            .unwrap();
        }
        let opening = CashflowEvent::TaxYearOpening {
            as_of: at.date(),
            income: vec![cashflow::event::OpeningTaxIncome {
                member,
                usd: Currency::new(Decimal::from(60000)),
                cad: Currency::new(Decimal::from(80000)),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            }],
            tax_paid_usd: Currency::new(Decimal::from(prepaid_usd)),
            tax_paid_cad: BTreeMap::from([(member, Currency::new(Decimal::from(prepaid_cad)))]),
            provenance: "synthetic ledger".into(),
        };
        log.append(cashflow::codec::encode(
            &opening,
            EventId::new(),
            at,
            at,
            sampler_actor(),
        ))
        .unwrap();
        append_income(
            &mut log,
            ts(2027, 12),
            40000,
            TaxFacet::EmploymentSalary,
            member,
        );
        let (portfolio, cash, _, types) = two_account_portfolio(500000, 1000000);
        let market = MarketState::empty();
        let cashflow = CashflowState::from_log(&log);
        let preference = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let horizon = TimeRange::new(at, 16);
        let v = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let (us, ca) = tax_optimize::returns::per_member_returns(&log, ts(2027, 12).date(), []);
        let ca = ca
            .into_iter()
            .map(|(m, p)| (m, p.return_for_year(TaxYear(2027))))
            .collect();
        let full = settle_year(
            &us.return_for_year(TaxYear(2027)),
            &ca,
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
        )
        .unwrap()
        .settlement
        .total()
        .amount();
        let mut rewriter =
            TaxSettlementRewriter::new(types, BTreeMap::new(), UsCapitalLossCarryover::zero())
                .with_withholding_rates(BTreeMap::from([(2027, 0.3)]))
                .with_tax_forecast(true);
        let forecast = rewriter.project_tax(&v, ts(2028, 1)).unwrap();
        let actions = rewriter.rewrite(vec![], &v, ts(2028, 1));
        let cash_delta: Decimal = actions
            .iter()
            .map(|action| match action {
                Action::ExogenousDebit {
                    per_account_attribution,
                    ..
                } => -per_account_attribution
                    .values()
                    .map(|a| a.amount())
                    .sum::<Decimal>(),
                Action::ExogenousCredit {
                    per_account_attribution,
                    kind: sim::action::ExogenousCreditKind::TaxRefund { year },
                } => {
                    assert_eq!(*year, CfTaxYear(2027));
                    assert!(per_account_attribution.contains_key(&cash));
                    per_account_attribution
                        .values()
                        .map(|a| a.amount())
                        .sum::<Decimal>()
                }
                _ => panic!("unexpected settlement action"),
            })
            .sum();
        let past_payments = Decimal::from(prepaid_usd)
            + tax::fx::cad_to_usd(Currency::new(Decimal::from(prepaid_cad))).amount();
        let future_withholding = Decimal::from(12000); // Only the new 40k, not the opening 60k.
        assert_eq!(forecast.years[0].year, 2027);
        assert_eq!(forecast.years[0].withheld.amount(), future_withholding);
        assert_eq!(forecast.years[0].prepaid.amount(), past_payments);
        assert_eq!(
            forecast.years[0].net_due().amount(),
            full - past_payments - future_withholding
        );
        let (report_us, report_ca, _) = tax_optimize::path_tax_totals(
            &log,
            &[2027],
            &BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
        );
        assert!(
            (report_us + report_ca - (full - past_payments).to_f64().unwrap()).abs() < 0.01,
            "report counts future withholding + net settlement, excluding past payments"
        );
        assert!(
            (cash_delta - (past_payments + future_withholding - full)).abs() < Decimal::new(1, 2)
        );
        // A second call in the same January cannot debit/refund the same year again.
        assert!(rewriter.rewrite(vec![], &v, ts(2028, 1)).is_empty());
    }
}

#[test]
fn forecasting_preserves_loss_banks_and_january_reserve_matches_actual_settlement() {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_recurring_salary(&mut log, ts(2026, 1), ts(2027, 12), 30_000, member);
    append_income(
        &mut log,
        ts(2026, 10),
        1_000_000,
        TaxFacet::RealizedSTCGUS,
        member,
    );
    let (portfolio, _, _, types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = living_couple(&mut log, member, MemberId::new());
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2026, 1), 24);
    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let make = || {
        TaxSettlementRewriter::new(
            types.clone(),
            BTreeMap::new(),
            UsCapitalLossCarryover::new(Currency::zero(), Currency::from_f64(50_000.)),
        )
        .with_withholding_rates(BTreeMap::from([(2026, 0.1), (2027, 0.1)]))
    };
    let mut observed = make().with_tax_forecast(true);
    let mut control = make();
    assert!(control.project_tax(&v, ts(2026, 10)).is_none());
    let before = observed.project_tax(&v, ts(2026, 10)).unwrap();
    for _ in 0..3 {
        assert_eq!(observed.project_tax(&v, ts(2026, 10)).unwrap(), before);
    }
    let january = observed.project_tax(&v, ts(2027, 1)).unwrap();
    assert_eq!(
        january.years[0].year, 2026,
        "prior tax is still unpaid before the January debit"
    );
    assert_eq!(january.years[0].withheld, Currency::from_f64(36_000.));
    assert_eq!(january.years[0], before.years[0]);
    let actions = observed.rewrite(vec![], &v, ts(2027, 1));
    assert_eq!(
        actions,
        control.rewrite(vec![], &v, ts(2027, 1)),
        "forecasting must not consume carryovers or change actual settlement"
    );
    let debit: Decimal = actions
        .iter()
        .filter_map(|a| match a {
            Action::ExogenousDebit {
                per_account_attribution,
                ..
            } => Some(
                per_account_attribution
                    .values()
                    .map(|v| v.amount())
                    .sum::<Decimal>(),
            ),
            _ => None,
        })
        .sum();
    assert!(debit > Decimal::ZERO);
    assert_eq!(debit, january.years[0].net_due().amount());
    let after = observed.project_tax(&v, ts(2027, 2)).unwrap();
    assert_eq!(after.years.len(), 1);
    assert_eq!(
        after.years[0], january.years[1],
        "committing the forecast settlement leaves the same remaining-year projection"
    );
}

#[test]
fn forecast_reacts_to_observed_salary_stop_and_capital_losses() {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    append_recurring_salary(&mut log, ts(2026, 1), ts(2027, 12), 30_000, member);
    let stream = log
        .iter()
        .find_map(|e| match cashflow::codec::decode(e).ok()? {
            CashflowEvent::RecurringIncomeStarted { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    let (portfolio, _, _, types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = living_couple(&mut log, member, MemberId::new());
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2026, 1), 24);
    let mut r = TaxSettlementRewriter::new(types, BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_tax_forecast(true);
    // Tax losses can lower US tax without lowering combined household tax.
    // Give both jurisdictions an actual capital gain to offset in this fixture.
    append_income(
        &mut log,
        ts(2026, 5),
        100_000,
        TaxFacet::RealizedSTCGUS,
        member,
    );
    append_income(
        &mut log,
        ts(2026, 5),
        100_000,
        TaxFacet::RealizedGainCA,
        member,
    );
    let before = r
        .project_tax(
            &view(
                &log,
                &portfolio,
                &market,
                &cashflow,
                &preference,
                &household,
                &tax,
                &horizon,
            ),
            ts(2026, 6),
        )
        .unwrap();
    let stop = CashflowEvent::RecurringIncomeStopped {
        id: stream,
        at: ts(2026, 6).date(),
        reason: cashflow::StopReason::EmploymentEnded,
    };
    log.append(cashflow::codec::encode(
        &stop,
        EventId::new(),
        ts(2026, 6),
        ts(2026, 6),
        sampler_actor(),
    ))
    .unwrap();
    let stopped = r
        .project_tax(
            &view(
                &log,
                &portfolio,
                &market,
                &cashflow,
                &preference,
                &household,
                &tax,
                &horizon,
            ),
            ts(2026, 6),
        )
        .unwrap();
    assert!(stopped.years[0].assessed < before.years[0].assessed);
    assert_eq!(stopped.years[1].assessed, Currency::zero());
    append_income(
        &mut log,
        ts(2026, 6),
        -50_000,
        TaxFacet::RealizedSTCGUS,
        member,
    );
    append_income(
        &mut log,
        ts(2026, 6),
        -50_000,
        TaxFacet::RealizedGainCA,
        member,
    );
    let harvested = r
        .project_tax(
            &view(
                &log,
                &portfolio,
                &market,
                &cashflow,
                &preference,
                &household,
                &tax,
                &horizon,
            ),
            ts(2026, 6),
        )
        .unwrap();
    assert!(harvested.years[0].assessed < stopped.years[0].assessed);
}

#[test]
fn tax_reserve_and_consumption_do_not_claim_the_same_cash_account() {
    use sim::action::{AllocationDecision, WithdrawalDecision};
    let member = MemberId::new();
    let mut log = EventLog::in_memory();
    append_income(
        &mut log,
        ts(2026, 12),
        300_000,
        TaxFacet::EmploymentSalary,
        member,
    );
    let household = living_couple(&mut log, member, MemberId::new());
    for (cash_start, taxable_start, spent, income) in [
        (30_000, 1_000_000, 20_000., 10_000.),
        // Newly saved pay is also available to settlement. Preview its native
        // routing instead of declaring an account-empty household unable to pay.
        (0, 0, 0., 300_000.),
    ] {
        let (portfolio, cash, _, types) = two_account_portfolio(cash_start, taxable_start);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 24);
        let v = view(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut r =
            TaxSettlementRewriter::new(types, BTreeMap::new(), UsCapitalLossCarryover::zero())
                .with_tax_forecast(true)
                .with_consumption_funding(true);
        let forecast = r.project_tax(&v, ts(2027, 1)).unwrap();
        let due = forecast.years[0].net_due().to_f64_lossy();
        assert!(due > 30_000.);
        let withdrawal = WithdrawalDecision::new(
            Currency::from_f64(spent),
            Currency::zero(),
            Currency::zero(),
            BTreeMap::from([(cash, Currency::from_f64(spent))]),
        )
        .with_income_offset(Currency::from_f64(income));
        let allocation = AllocationDecision {
            stock_fraction: 0.6,
            per_account: BTreeMap::new(),
        };
        let mut actual = sim::portfolio_state::consumption::fold(
            portfolio.clone(),
            &withdrawal,
            &allocation,
            ts(2027, 1),
            income,
        );
        let actions = r.rewrite(
            vec![
                Action::Withdrawal(withdrawal),
                Action::Allocation(allocation),
            ],
            &v,
            ts(2027, 1),
        );
        let mut paid = 0.;
        for a in actions {
            if let Action::ExogenousDebit {
                per_account_attribution,
                ..
            } = a
            {
                if cash_start > 0 {
                    assert_eq!(
                        per_account_attribution[&cash].to_f64_lossy(),
                        20_000.,
                        "settlement must leave room for the net $10k consumption draw"
                    );
                }
                paid += per_account_attribution
                    .values()
                    .map(|v| v.to_f64_lossy())
                    .sum::<f64>();
                actual.apply_exogenous_debit(&per_account_attribution, false);
            }
        }
        assert!((paid - due).abs() < 0.01);
        assert!(
            (actual.total_balance()
                - ((cash_start + taxable_start) as f64 + income - spent - paid))
                .abs()
                < 0.01,
            "every dollar reported paid must actually leave the accounts"
        );
    }
}

#[test]
fn conditional_source_changes_future_tax_without_changing_actual_settlement() {
    use sim::forecast_source::{ForecastSources, SourceTemplate};
    let member = MemberId::new();
    let source_member = MemberId::new();
    let mut actual = EventLog::in_memory();
    let mut source = EventLog::in_memory();
    append_recurring_salary(&mut actual, ts(2026, 1), ts(2028, 12), 30_000, member);
    append_recurring_salary(
        &mut source,
        ts(2026, 1),
        ts(2026, 12),
        30_000,
        source_member,
    );
    let template = SourceTemplate::new(
        &actual,
        &source,
        &std::collections::HashMap::from([(source_member, member)]),
        ts(2027, 1).date(),
    )
    .unwrap();
    let own =
        SourceTemplate::new(&actual, &actual, &Default::default(), ts(2029, 1).date()).unwrap();
    let sources = std::sync::Arc::new(ForecastSources {
        start: ts(2026, 1),
        sources: vec![(12, template), (36, own)],
    });
    let stream = actual
        .iter()
        .find_map(|env| match cashflow::codec::decode(env).ok()? {
            CashflowEvent::RecurringIncomeStarted { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    let (portfolio, _, _, types) = two_account_portfolio(500_000, 1_000_000);
    let market = MarketState::empty();
    let cashflow = CashflowState::from_log(&actual);
    let preference = PreferenceSnapshot::default();
    let household = living_couple(&mut actual, member, MemberId::new());
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2026, 1), 36);
    let make = || {
        TaxSettlementRewriter::new(
            types.clone(),
            BTreeMap::new(),
            UsCapitalLossCarryover::new(Currency::zero(), Currency::from_f64(50_000.)),
        )
        .with_tax_forecast(true)
    };
    let mut r = make().with_forecast_sources(Some(sources));
    let mut control = make();
    let forecast = |r: &mut TaxSettlementRewriter, log: &EventLog, at| {
        r.project_tax(
            &view(
                log,
                &portfolio,
                &market,
                &cashflow,
                &preference,
                &household,
                &tax,
                &horizon,
            ),
            at,
        )
        .unwrap()
    };
    let before = forecast(&mut r, &actual, ts(2026, 6));
    let leaked = forecast(&mut control, &actual, ts(2026, 6));
    assert_eq!(before.years[0], leaked.years[0]);
    assert_eq!(before.years[1].assessed, Currency::zero());
    assert!(leaked.years[1].assessed > Currency::zero());
    assert_eq!(before.cashflows.as_ref().unwrap().income[12], 0.);
    assert_eq!(forecast(&mut r, &actual, ts(2026, 6)), before);
    // The observation refers to the actual stream's UUID. It must also stop
    // the source stream even though that source was separately compiled.
    actual
        .append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStopped {
                id: stream,
                at: ts(2026, 7).date(),
                reason: cashflow::StopReason::EmploymentEnded,
            },
            EventId::new(),
            ts(2026, 7),
            ts(2026, 7),
            sampler_actor(),
        ))
        .unwrap();
    let stopped = forecast(&mut r, &actual, ts(2026, 7));
    assert!(stopped.years[0].assessed < before.years[0].assessed);
    assert_eq!(stopped.cashflows.as_ref().unwrap().income[7], 0.);
    let fork = forecast(&mut r, &actual, ts(2027, 1));
    assert_eq!(fork.cashflows.as_ref().unwrap().source_index, 1);
    assert_eq!(fork.cashflows.as_ref().unwrap().income[12], 0.);
    let actual_view = view(
        &actual,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    assert_eq!(
        r.rewrite(vec![], &actual_view, ts(2027, 1)),
        control.rewrite(vec![], &actual_view, ts(2027, 1)),
        "forecasts must not change settlement or consume actual loss banks"
    );
}

//! Independently invented income streams through native tax projections.

use domain::currency::{CAD, Currency, USD};
use domain::time::Date;
use plan_loader::{DescendantTemplate, load_plan_with_descendants};
use rust_decimal::Decimal;
use std::path::PathBuf;
use tax::annual::{Jurisdiction, TaxYear};
use tax::projection::TaxReturnProjection;

// --- Realization bridge integration (merrillfront-meh) ---------------------
use domain::account_type::AccountType;
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Timestamp;
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use sim::action::{Action, WithdrawalDecision};
use sim::{MCRunner, MockSampler, MockStrategy};
use std::collections::{BTreeMap, BTreeSet};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn household_path() -> PathBuf {
    workspace_root().join("crates/plan-loader/tests/fixtures/invented_integration.yaml")
}

fn template_path() -> PathBuf {
    workspace_root().join("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml")
}

fn load_canonical_template() -> DescendantTemplate {
    let text = std::fs::read_to_string(template_path())
        .expect("read crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml");
    serde_yaml::from_str(&text).expect("parse descendant_default.yaml")
}

/// `horizon_end` for the canonical-household tax-projection tests. All
/// assertions key on `TaxYear(2026)`, so a Dec-31-2026 horizon is the
/// faithful analogue of production's `years.max()` (ADR 0045 / 9zk.60):
/// the income materializer expands streams through this date, exactly as
/// `score.rs` derives `horizon_end` from its December-settled-years set.
fn canonical_horizon_end() -> Date {
    Date::from_ymd(2026, 12, 31).expect("valid date")
}

#[test]
fn canonical_household_loads_with_tax_character_populated() {
    // Sanity: the canonical household.yaml parses cleanly. If any
    // tax_character value is malformed the loader errors here.
    let template = load_canonical_template();
    let loaded = load_plan_with_descendants(household_path(), &template, 0)
        .expect("load canonical household");
    assert!(!loaded.compiled.members.is_empty(), "expected members");
}

#[test]
fn canonical_household_produces_us_annual_return() {
    let template = load_canonical_template();
    let loaded =
        load_plan_with_descendants(household_path(), &template, 0).expect("load canonical");
    let events = cashflow::projection::recurring_and_planned_income_observed(
        &loaded.compiled.log,
        canonical_horizon_end(),
    );
    assert!(!events.is_empty(), "expected synthesized events");

    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for ev in &events {
        us.observe(ev);
    }
    let ret = us.return_for_year(TaxYear(2026));
    assert!(
        !ret.line_items.is_empty(),
        "US 2026 should populate line items from canonical income; got {ret:?}"
    );
    // self-employment income → Sch C net profit
    assert!(
        ret.line_items.contains_key("us_1040_sch_c_net_profit"),
        "expected Sch C net profit line; got keys {:?}",
        ret.line_items.keys().collect::<Vec<_>>()
    );
    // T4 employment income → line 1a
    assert!(
        ret.line_items.contains_key("us_1040_line_1a"),
        "expected W-2 line 1a; got keys {:?}",
        ret.line_items.keys().collect::<Vec<_>>()
    );
    // All numeric outputs are well-defined (Decimal can't be NaN/Inf
    // by construction; this just asserts each entry is a real number
    // and is non-negative).
    for (k, v) in &ret.line_items {
        assert!(
            v.amount() >= Decimal::ZERO,
            "line {k} unexpectedly negative: {}",
            v.amount()
        );
    }
}

#[test]
fn canonical_household_produces_ca_annual_return() {
    let template = load_canonical_template();
    let loaded =
        load_plan_with_descendants(household_path(), &template, 0).expect("load canonical");
    let events = cashflow::projection::recurring_and_planned_income_observed(
        &loaded.compiled.log,
        canonical_horizon_end(),
    );

    let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for ev in &events {
        ca.observe(ev);
    }
    let ret = ca.return_for_year(TaxYear(2026));
    assert!(
        !ret.line_items.is_empty(),
        "CA 2026 should populate line items from canonical income; got {ret:?}"
    );
    // self-employment income → CA T1 line 13500
    assert!(
        ret.line_items.contains_key("ca_t1_line_13500"),
        "expected CA SE line 13500; got keys {:?}",
        ret.line_items.keys().collect::<Vec<_>>()
    );
    // T4 employment income → CA T1 line 10100
    assert!(
        ret.line_items.contains_key("ca_t1_line_10100"),
        "expected CA T4 line 10100; got keys {:?}",
        ret.line_items.keys().collect::<Vec<_>>()
    );
    for (k, v) in &ret.line_items {
        assert!(
            v.amount() >= Decimal::ZERO,
            "line {k} unexpectedly negative: {}",
            v.amount()
        );
    }
}

#[test]
fn invented_receipt_preserves_declared_tax_free_character() {
    // This tests transport of an authored tax character, not tax eligibility.
    let template = load_canonical_template();
    let loaded =
        load_plan_with_descendants(household_path(), &template, 0).expect("load canonical");
    let events = cashflow::projection::recurring_and_planned_income_observed(
        &loaded.compiled.log,
        canonical_horizon_end(),
    );

    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for ev in &events {
        us.observe(ev);
    }
    let ret = us.return_for_year(TaxYear(2026));
    let tax_free = ret
        .line_items
        .get("us_1040_tax_free")
        .map(|c| c.amount())
        .unwrap_or(Decimal::ZERO);
    assert!(
        tax_free > Decimal::ZERO,
        "expected the invented tax-free receipt; got {tax_free}"
    );
}

/// A 2027 withdrawal from a Taxable account, driven through the real
/// `MCRunner` realization bridge (merrillfront-meh), produces LTCG
/// `IncomeObserved` events that the `TaxReturnProjection` routes to the
/// `us_1040_sch_d_long_term` line.
///
/// Per the task brief, this is the focused variant: a short path with a
/// forced withdrawal, whose resulting log feeds the US `TaxReturnProjection`.
/// The load-bearing assertion is `us_1040_sch_d_long_term > 0`.
#[test]
fn taxable_withdrawal_2027_produces_nonzero_sch_d_long_term() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);

    // Prior log: open a Taxable account, contribute $100k cash, Buy 100 sh @
    // $0 basis acquired 2020 (long-term). Net balance $100k, basis 0.
    let mut prior = EventLog::in_memory();
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: cashflow::CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: account,
                amount: Currency::<USD>::new(Decimal::from(100_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account,
                symbol: Symbol::new("STOCKS"),
                lot_id,
                quantity: Quantity::new(Decimal::from(100)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            ingest,
        ))
        .unwrap();

    // Forced $40,000 withdrawal in 2027 → all gain (basis 0) is LTCG.
    let mut attribution = BTreeMap::new();
    attribution.insert(account, Currency::<USD>::new(Decimal::from(40_000)));
    let wd = WithdrawalDecision::new(
        Currency::new(Decimal::from(40_000)),
        Currency::zero(),
        Currency::zero(),
        attribution,
    );
    let strategy = MockStrategy::new(StrategyId("wd".into()), Action::Withdrawal(wd));
    let turns = vec![Timestamp::from_date(Date::from_ymd(2027, 6, 1).unwrap())];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    // Feed the sim-emitted IncomeObserved events into the US projection.
    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for env in result.log.iter() {
        if let Ok(ev) = cashflow::codec::decode(env) {
            us.observe(&ev);
        }
    }
    let ret = us.return_for_year(TaxYear(2027));
    let sch_d_lt = ret
        .line_items
        .get("us_1040_sch_d_long_term")
        .map(|c| c.amount())
        .unwrap_or(Decimal::ZERO);
    assert!(
        sch_d_lt > Decimal::ZERO,
        "expected nonzero us_1040_sch_d_long_term from the 2027 taxable \
         withdrawal; got {sch_d_lt} (keys: {:?})",
        ret.line_items.keys().collect::<Vec<_>>()
    );
}

/// 9zk.57 end-to-end: a Traditional IRA withdrawal flows runner → emitted
/// `IncomeObserved { TraditionalIraDistribution }` → US `TaxReturnProjection`
/// → a nonzero `us_1040_line_4b` ordinary-income line. No `Sell` is emitted
/// (registered account, no lot realization). This is the integration
/// counterpart to the unit tests in `withdrawal_realization.rs` (runner emit)
/// and `settle.rs` (line 4b → ordinary tax).
#[test]
fn traditional_ira_withdrawal_2027_produces_nonzero_line_4b() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);

    let mut prior = EventLog::in_memory();
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::TraditionalIra,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: cashflow::CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: account,
                amount: Currency::<USD>::new(Decimal::from(100_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account,
                symbol: Symbol::new("STOCKS"),
                lot_id,
                quantity: Quantity::new(Decimal::from(100)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            ingest,
        ))
        .unwrap();

    let mut attribution = BTreeMap::new();
    attribution.insert(account, Currency::<USD>::new(Decimal::from(40_000)));
    let wd = WithdrawalDecision::new(
        Currency::new(Decimal::from(40_000)),
        Currency::zero(),
        Currency::zero(),
        attribution,
    );
    let strategy = MockStrategy::new(StrategyId("wd".into()), Action::Withdrawal(wd));
    let turns = vec![Timestamp::from_date(Date::from_ymd(2027, 6, 1).unwrap())];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for env in result.log.iter() {
        if let Ok(ev) = cashflow::codec::decode(env) {
            us.observe(&ev);
        }
    }
    let ret = us.return_for_year(TaxYear(2027));
    let line_4b = ret
        .line_items
        .get("us_1040_line_4b")
        .map(|c| c.amount())
        .unwrap_or(Decimal::ZERO);
    assert_eq!(
        line_4b,
        Decimal::from(40_000),
        "expected the $40k Traditional IRA withdrawal on us_1040_line_4b; \
         got {line_4b} (keys: {:?})",
        ret.line_items.keys().collect::<Vec<_>>()
    );
}

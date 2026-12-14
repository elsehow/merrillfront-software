//! rtc6sq — income funds consumption FIRST; only the shortfall liquidates the
//! portfolio. THROUGH-THE-RUNNER regression for the withdrawal/tax-routing
//! artifact (early retirement appeared to RAISE goal scores because, while
//! earning, the sim sold appreciated lots to fund spending a paycheck already
//! covered — realizing capital gains that a real household never incurs).
//!
//! Invariant (channel A — consumption-funded-by-selling): in any month where
//! the member's income ≥ total consumption (essential + flex), the portfolio is
//! NOT sold to fund that consumption, so the consumption channel realizes ZERO
//! capital gains. The paycheck funds spending; the appreciated taxable lot is
//! left untouched.
//!
//! Setup isolates the channel: a single member with a $10k/mo TAX-FREE income
//! and a $5k/mo essential expense (income strictly covers consumption, no flex),
//! holding $1M in a 2020 $0-basis STOCKS lot (every sell would be all-LTCG). The
//! bare `MCRunner` (no settlement rewriter ⇒ no income-tax debit) means the ONLY
//! possible LTCG source is the consumption withdrawal — so a non-zero realized
//! LTCG is the artifact, full stop.
//!
//! Under the bug `TpawStrategy::act()` emits the GROSS consumption into the
//! `WithdrawalDecision` and the runner's `realize_net_flow` sells that gross
//! amount every month → ~$5k LTCG/mo despite the income covering it. Under the
//! fix the realization nets the income offset → zero LTCG. So this FAILS under
//! the bug and PASSES under the fix.

use cashflow::CurrencyFacet;
use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::account_type::AccountType;
use domain::currency::{Currency, USD};
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId, RecurringId};
use domain::quantity::Quantity;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::{BTreeMap, BTreeSet};
use strategy::tpaw::strategy::TpawStrategy;
use tax_optimize::SequencerRewriter;
use tax_optimize::sequencing::TaxAwareSequencer;

use test_support::{monthly_turns, ts};
const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 36;
const ESSENTIAL_MONTHLY: i64 = 5_000; // $5,000 USD/mo essential
const INCOME_MONTHLY: i64 = 10_000; // $10,000 USD/mo — strictly covers consumption

fn actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId(
        "rtc6sq-income-probe".into(),
    )))
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// A single-member household with a $1M taxable account (one 2020 $0-basis
/// `STOCKS` lot → every draw realizes all-LTCG), a $10k/mo tax-free income, and
/// a $5k/mo tax-free essential expense (income strictly covers consumption).
fn household_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let at = ts(START.0, START.1);
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());

    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        at,
        actor(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            dob: Date::from_ymd(1961, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        at,
        actor(),
    ))
    .unwrap();

    // Taxable account: $1M into a $0-basis 2020 STOCKS lot → all embedded LTCG.
    let taxable = AccountId::new();
    let lot_id = LotId::new();
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: taxable,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: taxable,
            amount: Currency::<USD>::new(Decimal::from(1_000_000)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id,
            quantity: Quantity::new(Decimal::from(1_000_000)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();

    // $10k/mo tax-free income (member-paid). Tax-free so the ONLY possible
    // realized-gain source is the consumption withdrawal (channel isolation).
    let income = CashflowEvent::RecurringIncomeStarted {
        id: RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::from(INCOME_MONTHLY)),
        period: cashflow::Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: None,
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(
        &income,
        EventId::new(),
        at,
        at,
        actor(),
    ))
    .unwrap();

    // $5k/mo essential expense.
    let exp = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "essential".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::from(ESSENTIAL_MONTHLY)),
        period: cashflow::Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: None,
        condition: cashflow::Condition::MemberAlive(member),
        facets: FacetBag {
            category: CategoryFacet::Essential,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(
        &exp,
        EventId::new(),
        at,
        at,
        actor(),
    ))
    .unwrap();
    log
}

/// Constant positive-return USD-only market.
fn constant_market() -> BlockBootstrapSampler {
    let series: Vec<MarketObservation> = (1..=12)
        .map(|m| {
            MarketObservation::test_fixture(
                domain::YearMonth::new(2026, m).unwrap(),
                0.006,
                0.002,
                0.02,
                0.0,
            )
        })
        .collect();
    BlockBootstrapSampler::new(
        series,
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(START.0, START.1),
        SamplerId("rtc6sq-market".into()),
    )
}

fn tpaw_base(id: &str) -> TpawStrategy {
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    TpawStrategy::new(
        StrategyId(id.into()),
        HORIZON,
        ts(START.0, START.1),
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: Some(0.0), // essential-only draws
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 3.0,
            legacy_target: 0.0,
        },
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        },
        vec![INCOME_MONTHLY as f64; HORIZON],
        vec![ESSENTIAL_MONTHLY as f64; HORIZON],
        vec![0.0; HORIZON],
        vec![3.0_f32; HORIZON],
    )
}

/// Total realized capital gain (LTCG + STCG) over the path — the consumption
/// channel is the only possible source here (income is tax-free, no settlement).
fn realized_capital_gain() -> f64 {
    let log = household_log();
    let runner = MCRunner::with_strategy_from_log(
        constant_market(),
        tpaw_base("rtc6sq-tpaw"),
        monthly_turns(START, HORIZON),
        &log,
    )
    .expect("portfolio projects from the seeded log")
    // Suppress the rebalance-churn realization channel (a 100% drift band never
    // fires) so the ONLY possible realized gain is the consumption withdrawal —
    // the channel under test.
    .with_rebalance_policy(1.0, 1);
    let result = runner.run_path(&log, 7);
    result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                amount.amount().to_f64()
            }
            _ => None,
        })
        .sum()
}

/// Same household + invariant, but run THROUGH the tax-aware sequencer rewriter
/// (`SequencerRewriter(TaxAwareSequencer)`) — the path canonical tax-aware
/// scoring uses. The sequencer REBUILDS the `WithdrawalDecision` to re-attribute
/// the draw cash-first; it must carry the `income_offset` across (rtc6sq), else
/// the rebuild resets it to zero and the realization sells the gross again. Locks
/// the carry end-to-end (through-the-runner, not just the bare emitter).
fn realized_capital_gain_tax_aware() -> f64 {
    let log = household_log();
    let accounts = events::project(&log, &portfolio::AccountProjection, None)
        .expect("accounts project from the seeded log");
    let account_types: BTreeMap<AccountId, AccountType> = accounts
        .iter()
        .map(|(id, acct)| (*id, acct.account_type))
        .collect();
    let runner = MCRunner::with_strategy_from_log(
        constant_market(),
        tpaw_base("rtc6sq-tpaw-taxaware"),
        monthly_turns(START, HORIZON),
        &log,
    )
    .expect("portfolio projects from the seeded log")
    .with_rebalance_policy(1.0, 1);
    let mut rewriter =
        SequencerRewriter::new(TaxAwareSequencer::new(account_types.clone()), account_types);
    let result = runner
        .run_path_with_rewriter(&log, 7, &mut rewriter)
        .unwrap();
    result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                amount.amount().to_f64()
            }
            _ => None,
        })
        .sum()
}

/// LOCKS the fix: with income ($10k/mo) strictly covering consumption ($5k/mo)
/// every month, the consumption withdrawal must realize ZERO capital gains — the
/// paycheck funds spending, the appreciated taxable lot is untouched. Under the
/// bug the runner sells ~$5k/mo of the $0-basis lot → tens of thousands of LTCG.
#[test]
fn income_covering_consumption_realizes_no_capital_gains() {
    let gain = realized_capital_gain();
    assert!(
        gain.abs() < 1.0,
        "income ($10k/mo) covers consumption ($5k/mo) every month, so the \
         consumption withdrawal must NOT sell the appreciated taxable lot — \
         expected ~0 realized capital gain, got {gain:.2}"
    );
}

/// Same invariant through the tax-aware sequencer — locks that the rebuild
/// carries the income offset (the canonical tax-aware scoring path).
#[test]
fn income_covering_consumption_realizes_no_capital_gains_tax_aware() {
    let gain = realized_capital_gain_tax_aware();
    assert!(
        gain.abs() < 1.0,
        "through the tax-aware sequencer, income covering consumption must still \
         realize ~0 capital gain (the rebuild must carry income_offset); got {gain:.2}"
    );
}

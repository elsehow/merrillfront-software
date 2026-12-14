//! rtc6sq channel B — the annual tax settlement is paid from a funded CASH
//! BUFFER, not by selling appreciated lots. THROUGH-THE-RUNNER regression for
//! the avoidable-realization artifact (ADR 0087): while earning, the household's
//! after-tax income is reinvested (no cash position exists), so the January tax
//! settlement drains an empty cash tier, falls to the Taxable tier, and SELLS
//! appreciated lots to pay the salary's tax — realizing avoidable LTCG that a
//! real household (which pays tax from accrued cash) never incurs.
//!
//! Invariant (channel B — tax-settlement-funded-by-selling): when a cash buffer
//! is funded (income credits it up to target), the annual settlement pays the
//! tax from the buffer's Cash tier (tier 0, no lots, no realization) — so the
//! settlement realizes ZERO capital gains. With the buffer OFF (the N=0 default)
//! the same settlement sells the appreciated lot — the artifact, demonstrated by
//! the contrast arm below.
//!
//! Setup isolates channel B from channel A (consumption): a single member with a
//! $10k/mo TAXABLE `EmploymentSalary` and a $5k/mo essential expense (income
//! strictly covers consumption, so the channel-A income-offset patch already
//! zeroes the *consumption* realization), holding $1M in a 2020 $0-basis STOCKS
//! lot (every sell is all-LTCG). Run through the full tax-aware chain
//! (`SequencerRewriter(TaxAwareSequencer)` → `TaxSettlementRewriter`) so the
//! January settlement fires on the prior year's salary tax. The ONLY possible
//! LTCG source is therefore the tax settlement — so a non-zero realized LTCG is
//! the channel-B artifact, full stop.

use cashflow::CurrencyFacet;
use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, USD};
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
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::sequencing::TaxAwareSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::{monthly_turns, ts};
const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 36;
const ESSENTIAL_MONTHLY: i64 = 5_000; // $5,000 USD/mo essential
const INCOME_MONTHLY: i64 = 10_000; // $10,000 USD/mo TAXABLE — strictly covers consumption
// Buffer target: 12 months of essential spend = $60k. The annual salary tax on
// $120k of `EmploymentSalary` is well under this, so a buffer filled from the
// monthly income surplus covers each January settlement with room to spare.
const BUFFER_TARGET_USD: f64 = 60_000.0;

fn actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("rtc6sq-chanB-probe".into())))
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// A single-member household with a $1M taxable account (one 2020 $0-basis
/// `STOCKS` lot → every draw realizes all-LTCG), a $10k/mo TAXABLE
/// `EmploymentSalary`, and a $5k/mo essential expense (income strictly covers
/// consumption). Returns the member so the loss banks can be keyed to it.
fn household_log() -> (EventLog, MemberId) {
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

    // $10k/mo TAXABLE employment salary (member-paid). EmploymentSalary so each
    // January settlement owes ordinary income tax; SocialInsurance::None to keep
    // the bill a clean income-tax lump (no CPP/EI cross-checks — see rtc6sq).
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
            tax: TaxFacet::EmploymentSalary,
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
    (log, member)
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
        SamplerId("rtc6sq-chanB-market".into()),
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

/// Total realized capital gain (LTCG + STCG) over the path, run through the full
/// tax-aware chain (`SequencerRewriter(TaxAwareSequencer)` → `TaxSettlementRewriter`)
/// — the canonical tax-aware scoring path, which fires the January settlement.
/// `buffer` toggles the cash buffer: `Some(target)` funds it; `None` is the N=0
/// default.
fn realized_capital_gain(buffer: Option<f64>) -> f64 {
    let (log, member) = household_log();
    let accounts = events::project(&log, &portfolio::AccountProjection, None)
        .expect("accounts project from the seeded log");
    let account_types: BTreeMap<AccountId, AccountType> = accounts
        .iter()
        .map(|(id, acct)| (*id, acct.account_type))
        .collect();
    let mut runner = MCRunner::with_strategy_from_log(
        constant_market(),
        tpaw_base("rtc6sq-chanB-tpaw"),
        monthly_turns(START, HORIZON),
        &log,
    )
    .expect("portfolio projects from the seeded log")
    // Suppress the rebalance-churn realization channel (a 100% drift band never
    // fires) so the ONLY possible realized gain is the tax settlement.
    .with_rebalance_policy(1.0, 1);
    if let Some(target) = buffer {
        runner = runner.with_cash_buffer(target, CurrencyFacet::Usd);
    }

    // Full tax-aware chain: re-attribute the draw cash-first (sequencer), then
    // inject the January `ExogenousDebit` for the prior year's tax (settlement).
    let ca_banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::from([(
        member,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    )]);
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(
            TaxAwareSequencer::new(account_types.clone()),
            account_types.clone(),
        ),
        TaxSettlementRewriter::new(account_types, ca_banks, UsCapitalLossCarryover::zero()),
    );
    let result = runner
        .run_path_with_rewriter(&log, 7, &mut rewriter)
        .unwrap();
    // Sum SETTLEMENT-driven realized gain only: skip the establishment month
    // (the first month, START). ADR 0087 amendment funds the buffer at t0 by
    // selling from the investable side — in THIS all-equity synthetic portfolio
    // (no bond sleeve) that one-time establishment realizes ~$50k of LTCG, which is
    // a correct cost of holding the recommended portfolio at t0, NOT the channel-B
    // artifact this test locks. Here we isolate the recurring January
    // SETTLEMENT (2027-01, 2028-01, …) — that, and only that, is what must realize
    // zero when the buffer is funded. The unbuffered arm has no t0 realization
    // (band-1.0 never rebalances, income nets consumption), so the cutoff drops
    // nothing from it.
    // First day AFTER the establishment month (START is 2026-01 ⇒ 2026-02-01).
    let after_establishment = Date::from_ymd(START.0, START.1 + 1, 1).unwrap();
    result
        .log
        .iter()
        .filter(|env| env.occurred_at.date() >= after_establishment)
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

/// LOCKS the channel-B fix: with a funded cash buffer, the annual tax settlement
/// is paid from the buffer's Cash tier, so it realizes ZERO capital gains — the
/// appreciated taxable lot is left untouched.
#[test]
fn funded_buffer_pays_settlement_without_realizing_gains() {
    let gain = realized_capital_gain(Some(BUFFER_TARGET_USD));
    assert!(
        gain.abs() < 1.0,
        "with a funded cash buffer the January settlement must pay the salary's \
         tax from cash, NOT by selling the appreciated taxable lot — expected ~0 \
         realized capital gain, got {gain:.2}"
    );
}

/// The contrast arm — demonstrates the artifact the buffer fixes. With the
/// buffer OFF (the N=0 default), the same settlement drains an empty cash tier,
/// falls to the Taxable tier, and sells the $0-basis lot: a strictly positive
/// realized capital gain. (Guards against the fix becoming vacuous — e.g. the
/// settlement silently ceasing to fire.)
#[test]
fn unbuffered_settlement_realizes_avoidable_gains() {
    let gain = realized_capital_gain(None);
    assert!(
        gain > 100.0,
        "with no buffer the January settlement must sell the appreciated lot to \
         pay the salary's tax (the artifact) — expected a clearly positive \
         realized capital gain, got {gain:.2}"
    );
}

/// N=0 IDENTITY (ADR 0087 migration-safe default): a non-positive buffer target
/// installs no buffer, so the path is identical to never configuring one. Locks
/// the `target <= 0 ⇒ disabled` contract at the API level — callers can thread an
/// unconditional `with_cash_buffer` through and let `0` mean "off" (the genuine
/// no-buffer byte-identity is additionally proved by the unchanged golden +
/// Layer-1 parity suites). The artifact (≈$60k) must be reproduced unchanged.
#[test]
fn zero_target_buffer_is_identical_to_no_buffer() {
    let off = realized_capital_gain(None);
    let zero = realized_capital_gain(Some(0.0));
    assert_eq!(
        off, zero,
        "a zero-target buffer must not be installed: realized gain with \
         `with_cash_buffer(0.0)` ({zero:.2}) must equal the no-buffer path \
         ({off:.2})"
    );
}

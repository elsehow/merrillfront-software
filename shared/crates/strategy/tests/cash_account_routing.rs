//! Non-hedge cash routing regression on independently invented balances.
//!
//! A blanket Cash-account exclusion incorrectly leaves ordinary cash unspent
//! and realizes extra taxable gains. Only the dedicated FX-hedge bucket should
//! be excluded. This paired fixture checks cash drawdown, no taxable cash
//! realization, and lower realized gains than a comparison that invests the
//! same starting wealth entirely in zero-basis taxable shares.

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
use std::collections::BTreeSet;
use strategy::tpaw::strategy::TpawStrategy;

use test_support::{monthly_turns, ts};
const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 36;
const ESSENTIAL_MONTHLY: i64 = 5_000; // $5,000 USD/mo essential (no FX)
// Independent geometric-size cash accounts exercise unequal withdrawal weights.
const CASH_BALANCES: [i64; 5] = [1_000, 2_000, 4_000, 8_000, 16_000];

fn actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("cash-routing-probe".into())))
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// A single-member household + a USD essential expense + a Taxable account
/// (SoleOwner) holding a 2020 (long-term) $0-basis `STOCKS` lot — its draws
/// realize LTCG. Both cases start with $1M total. When `with_cash`, part of that
/// wealth instead funds five independently invented
/// `type: cash` accounts (USD), each funded + held as cash (no lot → no
/// realization). Returns the log + the cash account ids (for balance probes).
fn household_log(with_cash: bool) -> (EventLog, Vec<AccountId>) {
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

    let taxable_opening = 1_000_000
        - if with_cash {
            CASH_BALANCES.iter().sum::<i64>()
        } else {
            0
        };
    // Zero-basis shares: all realized proceeds are embedded LTCG.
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
            amount: Currency::<USD>::new(Decimal::from(taxable_opening)),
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
            quantity: Quantity::new(Decimal::from(taxable_opening)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();

    // The genuine USD cash buffer (Opened + Contributed, NO lot → pure cash).
    let mut cash_ids = Vec::new();
    if with_cash {
        for bal in CASH_BALANCES {
            let cash = AccountId::new();
            log.append(build_account_event(
                &AccountEvent::Opened {
                    id: cash,
                    legal_owners: BTreeSet::from([member]),
                    tax_attribution: TaxAttribution::SoleOwner(member),
                    account_type: AccountType::Cash,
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
                    id: cash,
                    amount: Currency::<USD>::new(Decimal::from(bal)),
                    source: None,
                },
                EventId::new(),
                opened,
                ingest(),
            ))
            .unwrap();
            cash_ids.push(cash);
        }
    }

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
    (log, cash_ids)
}

/// Constant positive-return USD-only market (no FX leg needed — USD essential).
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
        SamplerId("cash-routing-market".into()),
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
        vec![0.0; HORIZON],
        vec![ESSENTIAL_MONTHLY as f64; HORIZON],
        vec![0.0; HORIZON],
        vec![3.0_f32; HORIZON],
    )
}

struct RunOut {
    total_ltcg: f64,
    /// Final balances of the cash accounts (by the same order as the ids).
    cash_finals: Vec<f64>,
}

fn run(with_cash: bool) -> RunOut {
    let (log, cash_ids) = household_log(with_cash);
    let runner = MCRunner::with_strategy_from_log(
        constant_market(),
        tpaw_base("probe-tpaw"),
        monthly_turns(START, HORIZON),
        &log,
    )
    .expect("portfolio projects from the seeded log");
    let result = runner.run_path(&log, 7);
    let total_ltcg: f64 = result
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
        .sum();
    let cash_finals = cash_ids
        .iter()
        .map(|id| {
            result
                .portfolio_state
                .account(id)
                .map(|a| a.balance())
                .unwrap_or(0.0)
        })
        .collect();
    RunOut {
        total_ltcg,
        cash_finals,
    }
}

/// LOCKS the fix: a genuine USD `Cash` account IS in the non-hedge realization
/// split (it draws down), emits NO taxable realization, and so REDUCES the
/// taxable account's realized LTCG vs the same household with no cash buffer.
/// Under blanket cash exclusion the cash balances remain untouched, so the
/// first assertion detects the bug independently of the gain comparison.
#[test]
fn genuine_cash_accounts_fund_withdrawals_and_reduce_taxable_realization() {
    let with_cash = run(true);
    let no_cash = run(false);

    // (1) The cash buffer is DRAWN DOWN — at least one cash account ends below its
    // opening balance (it funded part of the withdrawals). Under the bug all five
    // would be untouched (their full opening balance intact).
    let opening: f64 = CASH_BALANCES.iter().map(|b| *b as f64).sum();
    let cash_final_total: f64 = with_cash.cash_finals.iter().sum();
    assert!(
        cash_final_total < opening - 1.0,
        "genuine cash accounts MUST be drawn down by withdrawals \
         (blanket-Cash-exclusion would leave them at the full {opening}); \
         final total = {cash_final_total}"
    );

    // (2) Including the (tax-free) cash buffer in the split STRICTLY LOWERS the
    // taxable account's realized LTCG vs the no-cash household — the economic
    // effect the fix restores (the cash absorbs part of each draw, so less hits
    // the zero-basis taxable lot). Starting household wealth is equal; adding
    // cash wealth would also change the policy's spending decisions.
    assert!(
        with_cash.total_ltcg < no_cash.total_ltcg - 1.0,
        "the tax-free cash buffer must reduce realized LTCG: \
         with_cash={:.2} no_cash={:.2}",
        with_cash.total_ltcg,
        no_cash.total_ltcg
    );
}

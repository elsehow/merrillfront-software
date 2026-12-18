//! zk8k: the pre-fold `Action::Trade` (step 3b) on the LAST-DEATH turn.
//!
//! Pre-zk8k, `apply_pre_fold_trades` was ungated on the last-death turn while
//! steps 4a/4b were suppressed (9zk.70): the terminal settlement ran at 2b,
//! the step-1 deemed disposition realized every taxable lot at FMV — and then
//! 3b realized the funding sale AGAIN (Sells + LTCG `IncomeObserved`),
//! invisible to the debit but folded into the log, so the settled tax and the
//! logged income disagreed whenever an annuity `t*` or an FX-hedge replenishment
//! month coincided with the last death. zk8k then suppressed the sale's realization on that turn.
//!
//! The sale is now part of the month's basket, at its opening, as the step
//! orders: before the month is drawn, so before its deaths. It is realized
//! on every turn, the last death's included; the deemed disposition then
//! covers what is left, and the terminal settlement, made after the deaths,
//! reads both. The DOLLAR debit applies as always — a component fold
//! crediting the sale's destination this turn (the hedge bucket top-up) must
//! stay conservation-consistent.

use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::StrategyView;
use sim::action::{Action, ActionKind, TradeDecision, TradeSide};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::{MCRunner, MockSampler};
use std::collections::{BTreeMap, BTreeSet};

use test_support::ts;
fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Prior log: a single-member household (so the pinned death IS the last
/// death) owning one Taxable account with an appreciated (zero-basis) equity
/// lot — 100,000 sh @ $0 basis, balance $100,000, synthetic price $1.00.
fn prior_log(account: AccountId) -> (EventLog, MemberId, HouseholdId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let at = ts(2026, 1);
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            dob: Date::from_ymd(1960, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: account,
            amount: Currency::new(Decimal::from(100_000)),
            source: None,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account,
            symbol: Symbol::new("SYNTH_STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(100_000)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    (log, member, hh)
}

/// Sells 10,000 SYNTH_STOCKS shares EVERY turn (so one sale necessarily lands
/// on the death turn — the annuity-`t*`-at-last-death / replenishment-month
/// shape) and folds flat (zero returns, no withdrawal/income): the only
/// balance movement is the pre-fold sale debit.
struct SellEveryTurn {
    account: AccountId,
    emits: Vec<ActionKind>,
}

impl Strategy for SellEveryTurn {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("sell-every-turn".into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        vec![Action::Trade(TradeDecision {
            account: self.account,
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Sell,
            quantity: 10_000.0,
            lot_id: None,
        })]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        mut prior: PortfolioState,
        _state: &(),
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        let aggregate = prior.total_balance();
        prior.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance: aggregate,
            stock_fraction: 1.0,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });
        prior
    }
}

fn sells_at(log: &EventLog, t: Timestamp) -> usize {
    log.iter()
        .filter(|e| e.variant == "TradeEvent::Sell" && e.occurred_at == t)
        .count()
}

#[test]
fn last_death_turn_pre_fold_sale_is_realized_before_the_death() {
    let account = AccountId::new();
    let (prior, member, hh) = prior_log(account);

    // Death pinned at month 2 — the LAST death (single member), coinciding
    // with that turn's pre-fold sale.
    let death_turn = ts(2026, 3);
    let sampler = MockSampler::new(vec![build_event(
        &HouseholdEvent::MemberDeceased {
            household: hh,
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        death_turn,
        Actor::System(SystemActor::Sampler(events::SamplerId("mortality".into()))),
    )]);
    let strategy = SellEveryTurn {
        account,
        emits: vec![ActionKind::Trade],
    };
    let turns: Vec<Timestamp> = (1..=5u32).map(|m| ts(2026, m)).collect();
    let runner =
        MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior).expect("runner");
    let result = runner.run_path(&prior, 0);

    // The seam works on LIVING turns: each pre-death turn realized its sale.
    assert_eq!(
        sells_at(&result.log, ts(2026, 1)),
        1,
        "living turn realizes the funding sale"
    );
    assert_eq!(sells_at(&result.log, ts(2026, 2)), 1);

    // The death-turn sale is the month's basket, at its opening, before the
    // death: it is realized like any other, and the deemed disposition then
    // covers only what is left. (zk8k suppressed it while the death came
    // first.)
    assert_eq!(
        sells_at(&result.log, death_turn),
        1,
        "the last-death turn's sale comes before the death and is realized"
    );

    // The DOLLAR debit applies on every turn (conservation: a component fold
    // crediting the sale's destination — the hedge top-up — must not mint).
    // 3 turns × $10,000 sold at price $1.00, flat returns: 100k → 70k.
    let final_balance = result.portfolio_state.total_balance();
    assert!(
        (final_balance - 70_000.0).abs() < 1e-6,
        "death-turn sale debit still applies: got {final_balance}"
    );
}

#[test]
fn terminal_opening_estate_does_not_receive_another_months_dividends() {
    let account = AccountId::new();
    let (prior, member, household) = prior_log(account);
    let terminal = ts(2026, 3);
    let mut observations = vec![];
    for month in 1..=3 {
        let at = ts(2026, month);
        for (symbol, rate) in [
            ("SYNTH_DIV_FGN_ORD", 0.01),
            ("SYNTH_DIV_WHT_ORD", 0.0015),
            ("SYNTH_CADUSD", 1.),
        ] {
            observations.push(market::codec::encode(
                &market::MarketEvent::ReturnsObserved {
                    symbol: Symbol::new(symbol),
                    return_: domain::rate::ReturnRate::new(Decimal::from_f64_retain(rate).unwrap()),
                },
                EventId::new(),
                at,
                at,
                ingest(),
            ));
        }
    }
    observations.push(build_event(
        &HouseholdEvent::MemberDeceased {
            household,
            member,
            wealth_at_death: Currency::zero(),
        },
        EventId::new(),
        terminal,
        ingest(),
    ));
    let result = MCRunner::with_strategy_from_log(
        MockSampler::new(observations),
        SellEveryTurn {
            account,
            emits: vec![ActionKind::Trade],
        },
        (1..=5).map(|m| ts(2026, m)).collect(),
        &prior,
    )
    .unwrap()
    .with_foreign_dividend_emission()
    .run_path(&prior, 0);
    let dividend_months = result
        .log
        .iter()
        .filter_map(|e| {
            let cashflow::CashflowEvent::IncomeObserved { category, .. } =
                cashflow::codec::decode(e).ok()?
            else {
                return None;
            };
            (category == "dividends").then_some(e.occurred_at)
        })
        .collect::<Vec<_>>();
    assert!(dividend_months.contains(&ts(2026, 1)));
    assert!(dividend_months.contains(&ts(2026, 2)));
    assert!(!dividend_months.iter().any(|t| *t >= terminal));
}

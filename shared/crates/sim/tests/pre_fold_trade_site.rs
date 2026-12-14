//! Integration test for merrillfront-i4ug: the pre-fold `Action::Trade`
//! application site (ADR 0051 step 4a).
//!
//! ADR 0051 commits us to a NEW portfolio-mutation surface: a component-emitted
//! `Action::Trade` (the annuity premium at `t*`, the L2 seam) must reduce the
//! investable balance BEFORE the income/withdrawal/return fold, so the
//! strategy's frictionless wealth math at this turn and every LATER turn is
//! computed on the post-conversion balance. The new surface must also be a
//! **byte-identical no-op when no `Trade` is present** — the golden-safety bar
//! that `realize_net_flow` / `apply_exogenous_debits` already meet.
//!
//! Both properties are asserted here with a synthetic Trade-emitting
//! test-double strategy (no real annuity machinery — n7b is the first real
//! consumer).

use domain::YearMonth;
use domain::currency::{Currency, CurrencyFacet};
use domain::id::AccountId;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{EventLog, SamplerId, StrategyId};
use market::MarketObservation;
use portfolio::{AccountHoldings, Holdings};
use rust_decimal::Decimal;
use sim::action::{Action, ActionKind, AllocationDecision, TradeDecision, TradeSide};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::{BTreeMap, BTreeSet};

/// FLAT positive equity return every month. The block-bootstrap resamples
/// months (block size 1), so a heterogeneous series would realize an
/// unpredictable per-turn order — degenerate draws (all growth in one turn)
/// then break the "later reduction foregoes less growth" comparison. A flat
/// series makes every turn's realized growth identical and positive
/// regardless of which months are drawn, so the per-turn-position invariants
/// hold deterministically.
const FLAT_EQUITY_RETURN: f64 = 0.03;
fn series() -> Vec<MarketObservation> {
    (1..=3)
        .map(|m| {
            MarketObservation::test_fixture(
                YearMonth::new(2026, m).unwrap(),
                FLAT_EQUITY_RETURN,
                0.001,
                0.0,
                0.0,
            )
        })
        .collect()
}

/// Test-double strategy modelling a one-time pre-fold conversion. On the
/// configured `premium_turn` (month offset from start) it emits an
/// `Action::Trade { Sell }` selling `premium_shares` of SYNTH_STOCKS — the
/// runner applies this PRE-fold (step 4a), reducing the balance the fold then
/// grows. Every turn it also emits a 100%-stocks Allocation and folds the
/// portfolio forward (per-sleeve growth, no withdrawal/income), so a balance
/// reduction at the premium turn propagates (compounds) into the final balance.
///
/// `emit_trade = false` is the control arm: identical in every other respect,
/// but it never emits the Trade — used to assert byte-identity-when-absent.
struct PremiumStrategy {
    account: AccountId,
    premium_turn: u32,
    premium_shares: f64,
    emit_trade: bool,
    start_at: Timestamp,
    emits: Vec<ActionKind>,
}

impl PremiumStrategy {
    fn new(account: AccountId, premium_turn: u32, premium_shares: f64, emit_trade: bool) -> Self {
        // Declares Allocation + Trade (the union an annuity-composed base
        // would surface); Trade is non-exclusive so this is well-formed.
        let emits = vec![ActionKind::Allocation, ActionKind::Trade];
        Self {
            account,
            premium_turn,
            premium_shares,
            emit_trade,
            start_at: ts(2026, 1),
            emits,
        }
    }
}

impl Strategy for PremiumStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("premium-test-double".into())
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = t.months_since(self.start_at);
        let mut actions = vec![Action::Allocation(AllocationDecision {
            stock_fraction: 1.0,
            per_account: BTreeMap::new(),
        })];
        if self.emit_trade && m == self.premium_turn {
            actions.push(Action::Trade(TradeDecision {
                account: self.account,
                symbol: Symbol::new("SYNTH_STOCKS"),
                side: TradeSide::Sell,
                quantity: self.premium_shares,
                lot_id: None,
            }));
        }
        actions
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[Action],
        view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        let stock_fraction = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some(d.stock_fraction),
                _ => None,
            })
            .unwrap_or(prior.aggregate_stock_fraction());
        let market = view.market();
        let returns_a = market
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .expect("SYNTH_STOCKS return at turn t");
        let returns_b = market
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .expect("SYNTH_BONDS return at turn t");
        let empty = BTreeMap::new();
        let empty_pa = BTreeMap::new();
        let mut next = prior;
        // Compute the strategy's monolithic ending balance the way a real
        // strategy does (TPAW/SPAW compute the grown scalar and hand it to
        // fold_accounts; the single-account path then carries it VERBATIM into
        // the cache — ADR 0043 §5). Crucially the starting balance is
        // `next.total_balance()` AFTER the runner's step-4a pre-fold Trade has
        // already reduced it — so a premium at this turn lowers the base the
        // growth compounds on. This is precisely what proves the pre-fold
        // reduction is visible to the fold's wealth math.
        let sf = stock_fraction as f64;
        let blended = 1.0 + sf * returns_a + (1.0 - sf) * returns_b;
        let aggregate_ending_balance = next.total_balance() * blended;
        next.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance,
            stock_fraction,
            per_account_stock_fraction: &empty_pa,
            returns_a,
            returns_b,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });
        next
    }
}

impl sim::runner::checkpoint::CheckpointStrategy for PremiumStrategy {
    type Archive = ();
    fn capture(
        &self,
        _: &(),
        _: &PortfolioState,
        _: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        Ok(())
    }
    fn restore(
        &self,
        _: &(),
        _: &PortfolioState,
        _: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        Ok(())
    }
}

/// Single all-equity account holding one SYNTH_STOCKS lot of 100,000 shares
/// @ basis 1.0 → value $100,000, synthetic price 1.0 (so `premium_shares`
/// shares == that many dollars of proceeds). Crucially the account id is the
/// SAME one the strategy's `Action::Trade` targets — otherwise the pre-fold
/// step would (correctly) no-op on an unknown account.
fn single_equity_holdings(account: AccountId) -> Holdings {
    use domain::id::LotId;
    use domain::quantity::Quantity;
    use domain::time::Date;
    use portfolio::state::Lot;
    let lot = Lot {
        id: LotId::new(),
        symbol: Symbol::new("SYNTH_STOCKS"),
        quantity: Quantity::new(Decimal::new(100_000, 0)),
        us_basis: Currency::new(Decimal::new(100_000, 0)),
        ca_cost: Currency::new(Decimal::new(100_000, 0) / domain::currency::REFERENCE_CAD_USD),
        market_unit_price: Currency::new(Decimal::new(1, 0)),
        acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
        purchased_at: None,
    };
    let mut per_account = BTreeMap::new();
    per_account.insert(
        account,
        AccountHoldings {
            cash: Currency::zero(),
            lots: vec![lot],
        },
    );
    Holdings { per_account }
}

fn run(
    account: AccountId,
    emit_trade: bool,
    premium_turn: u32,
    premium_shares: f64,
) -> sim::runner::PathResult {
    let strategy = PremiumStrategy::new(account, premium_turn, premium_shares, emit_trade);
    let sampler = BlockBootstrapSampler::new(
        series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("pre-fold-trade-test".into()),
    );
    let turns = monthly_turns((2026, 1), 3);
    let initial = PortfolioState::from_holdings(&single_equity_holdings(account));
    let runner = MCRunner::with_strategy_and_portfolio(sampler, strategy, turns, initial);
    runner.run_path(&EventLog::in_memory(), 42)
}

#[test]
fn compact_log_preserves_many_lot_trades_and_later_world_event_identities() {
    use domain::{id::LotId, quantity::Quantity};
    use std::time::Instant;
    let account = AccountId::new();
    let mut holdings = single_equity_holdings(account);
    let h = holdings.per_account.get_mut(&account).unwrap();
    let source = h.lots[0].clone();
    h.lots = (0..5_000)
        .map(|i| {
            let mut lot = source.clone();
            lot.id = LotId::from_path_local(7, i);
            lot.quantity = Quantity::new(Decimal::from(20));
            let us = Decimal::new(5_000 + i as i64, 4) * Decimal::from(20);
            lot.us_basis = Currency::new(us);
            lot.ca_cost = Currency::new(us / domain::currency::REFERENCE_CAD_USD);
            lot
        })
        .collect();
    let sampler = BlockBootstrapSampler::new(
        series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("compact-parity".into()),
    );
    let runner = MCRunner::with_strategy_and_portfolio(
        sampler,
        PremiumStrategy::new(account, 0, 20_000., true),
        monthly_turns((2026, 1), 3),
        PortfolioState::from_holdings(&holdings),
    );
    let prior = EventLog::in_memory();
    let started = Instant::now();
    let full = runner.run_path(&prior, 42);
    let full_time = started.elapsed();
    let started = Instant::now();
    let compact_runner = runner.with_compact_trade_log();
    let compact = compact_runner.run_path(&prior, 42);
    let compact_time = started.elapsed();
    assert_eq!(compact.portfolio_state, full.portfolio_state);
    let retained = full
        .log
        .iter()
        .filter(|env| {
            !matches!(
                portfolio::codec::trade::decode(env),
                Ok(portfolio::TradeEvent::Sell { .. })
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(compact.log.iter().collect::<Vec<_>>(), retained);
    assert_eq!(full.log.len() - compact.log.len(), 5_000);
    assert_eq!(
        compact
            .portfolio_state
            .account(&account)
            .unwrap()
            .equity
            .lots
            .len(),
        5_000
    );
    let mut rewriter = sim::IdentityRewriter;
    let mut session = compact_runner.begin_path_with_rewriter(&prior, 42, &mut rewriter);
    session.advance(1).unwrap();
    let binding = "c".repeat(64);
    let checkpoint = session.checkpoint(&binding).unwrap();
    drop(session);
    let resumed = compact_runner
        .restore_path_with_rewriter(
            checkpoint.bytes(),
            checkpoint.sha256(),
            &binding,
            &mut rewriter,
        )
        .unwrap()
        .finish()
        .unwrap()
        .0;
    assert!(!resumed.forensic_sales);
    assert_eq!(resumed.portfolio_state, compact.portfolio_state);
    assert_eq!(
        resumed.log.iter().collect::<Vec<_>>(),
        compact.log.iter().collect::<Vec<_>>()
    );
    eprintln!(
        "bounded 3-month / 5,000-lot parity: full={full_time:?}, compact={compact_time:?}, events={} -> {}",
        full.log.len(),
        compact.log.len()
    );
}

#[test]
fn pre_fold_trade_reduces_balance_visible_to_fold() {
    // A $20,000 premium (20,000 shares @ price 1.0) on turn 0 (the FIRST turn,
    // before ANY growth). Because the Trade is applied PRE-fold, the reduction
    // lands on the starting $100,000 before the first turn's growth — so the
    // premium arm is exactly the no-premium arm scaled by 80,000/100,000 = 0.8,
    // INDEPENDENT of the realized return sequence (the block-bootstrap shuffles
    // the months, so we must NOT hardcode the per-turn returns). This ratio
    // identity is the cleanest proof the premium reduced the base the fold's
    // wealth math compounds on, at turn 0.
    let account = AccountId::new();
    let with_premium = run(account, true, 0, 20_000.0);
    let without = run(account, false, 0, 20_000.0);

    let bal_with = with_premium.portfolio_state.total_balance();
    let bal_without = without.portfolio_state.total_balance();

    assert!(
        bal_with < bal_without,
        "pre-fold premium must lower the final balance: with={bal_with} without={bal_without}"
    );
    // Ratio identity: reducing the starting base by 20% before all growth
    // scales the entire compounded path by 0.8.
    let ratio = bal_with / bal_without;
    assert!(
        (ratio - 0.8).abs() < 1e-9,
        "turn-0 premium of 20% must scale the whole compounded path by 0.8 \
         (proving it landed PRE-fold, before any growth): ratio={ratio}"
    );
}

#[test]
fn no_trade_is_byte_identical_to_trade_free_path() {
    // The golden-safety bar: a path whose strategy COULD emit a Trade but does
    // not (emit_trade=false) must be byte-identical to one that structurally
    // never has the Trade branch. We assert it against the control arm of the
    // SAME strategy with the premium suppressed — the pre-fold step must be a
    // pure no-op. Compare the full materialized log envelope-by-envelope plus
    // the final portfolio state bits.
    let account = AccountId::new();
    let a = run(account, false, 0, 20_000.0);
    // A second run with emit_trade=false but a DIFFERENT (irrelevant) premium
    // config — since the Trade is suppressed, the premium params can't matter:
    // identical output proves the pre-fold site never fires when no Trade is
    // emitted.
    let b = run(account, false, 2, 999_999.0);

    // Final state bit-identical.
    assert_eq!(
        a.portfolio_state.total_balance().to_bits(),
        b.portfolio_state.total_balance().to_bits(),
        "no-Trade paths must have byte-identical final balance"
    );
    assert_eq!(
        a.portfolio_state.aggregate_stock_fraction().to_bits(),
        b.portfolio_state.aggregate_stock_fraction().to_bits(),
    );

    // Full log identical: same number of envelopes, same variant + payload at
    // every position (the pre-fold step emits NO events, so the logs match).
    let a_log: Vec<_> = a.log.iter().collect();
    let b_log: Vec<_> = b.log.iter().collect();
    assert_eq!(a_log.len(), b_log.len(), "log lengths differ");
    for (i, (ea, eb)) in a_log.iter().zip(b_log.iter()).enumerate() {
        assert_eq!(ea.variant, eb.variant, "variant mismatch at envelope {i}");
        assert_eq!(ea.payload, eb.payload, "payload mismatch at envelope {i}");
    }
}

#[test]
fn pre_fold_trade_drains_live_lots_persisting_to_later_turns() {
    // Beyond reducing the balance, the pre-fold conversion must DRAIN the live
    // lot shares (mirrors `apply_exogenous_debit`'s lot-aware behaviour), so a
    // later turn sees genuine depletion rather than a phantom-value account.
    // Sell 40,000 of the 100,000 starting shares at turn 0; after the full
    // 3-turn run the equity sleeve's surviving share count must be ~60,000
    // (40% drained), independent of how the sleeve VALUE grew.
    let account = AccountId::new();
    let result = run(account, true, 0, 40_000.0);
    let acct = result
        .portfolio_state
        .account(&account)
        .expect("account present");
    let surviving_shares: f64 = acct.equity.lots.iter().map(|l| l.quantity).sum();
    assert!(
        (surviving_shares - 60_000.0).abs() < 1e-3,
        "pre-fold sale of 40,000/100,000 shares must drain lots to ~60,000 \
         surviving shares; got {surviving_shares}"
    );

    // And the no-Trade control leaves all 100,000 shares intact (the drain is
    // the Trade's effect, not the fold's — the fold grows value, not shares).
    let control = run(account, false, 0, 40_000.0);
    let ctrl_acct = control
        .portfolio_state
        .account(&account)
        .expect("account present");
    let ctrl_shares: f64 = ctrl_acct.equity.lots.iter().map(|l| l.quantity).sum();
    assert!(
        (ctrl_shares - 100_000.0).abs() < 1e-3,
        "no-Trade path must leave all 100,000 shares intact; got {ctrl_shares}"
    );
}

// ----------------------------------------------------------------------------
// n4fo / ADR 0062 §1 — funding-sale capital-gain realization.
//
// The premium `Sell` must realize a taxable capital gain (LTCG/STCG
// `IncomeObserved`) exactly like an in-fold rebalance/withdrawal sale, instead
// of the prior balance-only lot-drain that emitted NO gain. To attribute the
// gain we need an account with a resolvable owner in `account_state`, so this
// arm drives the runner from a prior log that OPENS a SoleOwner taxable account
// holding one appreciated (low-basis) equity lot — unlike the `from_holdings`
// helper above (empty prior log ⇒ no owner ⇒ no income line).
// ----------------------------------------------------------------------------

use domain::account_type::AccountType;
use domain::id::{EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::tax_attribution::TaxAttribution;
use events::{Actor, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use sim::StrategyView;

use test_support::{monthly_turns, ts};
fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Prior log: open a Taxable account (SoleOwner = `member`), contribute
/// `balance` cash, then Buy `shares` of SYNTH_STOCKS at $0 basis acquired in
/// 2020 (long-term). A zero-cost Buy keeps the balance == the contribution, so
/// the equity sleeve seeds at `balance` with synthetic price `balance/shares`
/// and a full embedded LTCG (mirrors `rebalance_realization.rs`).
fn prior_log_appreciated_equity(
    account: AccountId,
    member: MemberId,
    lot_id: LotId,
    balance: i64,
    shares: i64,
) -> EventLog {
    let mut log = EventLog::in_memory();
    let opened = ts(2020, 1);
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
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: account,
            amount: Currency::new(Decimal::from(balance)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account,
            symbol: Symbol::new("SYNTH_STOCKS"),
            lot_id,
            quantity: Quantity::new(Decimal::from(shares)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log
}

/// Run `PremiumStrategy` over `prior` via `with_strategy_from_log` (so the
/// initial `PortfolioState` AND `account_state` are projected from `prior` —
/// the latter carries the owner needed for gain attribution). `emit_trade`
/// selects the premium arm vs the no-premium control. Flat positive market.
fn run_from_prior(
    prior: &EventLog,
    account: AccountId,
    emit_trade: bool,
    premium_turn: u32,
    premium_shares: f64,
) -> sim::runner::PathResult {
    let strategy = PremiumStrategy::new(account, premium_turn, premium_shares, emit_trade);
    let sampler = BlockBootstrapSampler::new(
        series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("pre-fold-gain-test".into()),
    );
    let turns = monthly_turns((2026, 1), 3);
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, prior).unwrap();
    runner.run_path(prior, 42)
}

fn ltcg_lines(log: &EventLog) -> Vec<(MemberId, f64)> {
    use cashflow::{CashflowEvent, TaxFacet};
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::IncomeObserved {
                member,
                amount,
                facets,
                ..
            }) if facets.tax == TaxFacet::RealizedLTCGUS => Some((member, amount.to_f64_lossy())),
            _ => None,
        })
        .collect()
}

#[test]
fn pre_fold_premium_from_appreciated_lots_realizes_capital_gain() {
    // Account seeded $100,000 / 100,000 sh @ $0 basis ⇒ synthetic price $1.00,
    // each share a $1.00 embedded LTCG (acquired 2020, long-term). The premium
    // sells 20,000 shares at turn 0 (pre-fold, before any growth) ⇒ proceeds
    // $20,000, realized gain 20,000 · ($1.00 − $0) = $20,000 LTCG.
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let prior = prior_log_appreciated_equity(account, member, lot_id, 100_000, 100_000);

    let with_premium = run_from_prior(&prior, account, true, 0, 20_000.0);
    let control = run_from_prior(&prior, account, false, 0, 20_000.0);

    // RED before n4fo: the premium arm emitted ZERO capital-gain lines (the
    // balance-only lot-drain realized nothing). GREEN: exactly one LTCG line,
    // $20,000, attributed to the account owner.
    let gains = ltcg_lines(&with_premium.log);
    assert_eq!(
        gains.len(),
        1,
        "premium funded from appreciated lots must emit exactly one LTCG line; got {gains:?}"
    );
    let (gain_member, gain_amount) = gains[0];
    assert_eq!(gain_member, member, "gain attributed to the account owner");
    assert!(
        (gain_amount - 20_000.0).abs() < 1e-3,
        "realized LTCG must be $20,000 (20,000 sh · $1.00 embedded gain); got {gain_amount}"
    );

    // The no-premium control emits NO capital-gain line — the gain is the
    // premium sale's effect, not the fold's (the fold only grows value).
    assert!(
        ltcg_lines(&control.log).is_empty(),
        "no-premium control must realize no capital gain"
    );

    // A `TradeEvent::Sell` for the funding sale was appended too (the realized
    // disposition the tax projection reads), absent in the control.
    let n_sell = |log: &EventLog| {
        log.iter()
            .filter(|e| e.variant == "TradeEvent::Sell")
            .count()
    };
    assert!(
        n_sell(&with_premium.log) >= 1,
        "premium sale must append a TradeEvent::Sell"
    );
    assert_eq!(
        n_sell(&control.log),
        0,
        "no-premium control appends no Sell"
    );
}

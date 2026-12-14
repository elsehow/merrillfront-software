//! Estrada T1 withdrawal sourcing, END-TO-END through `MCRunner` (tk mj9r9k).
//!
//! The unit tests in `sim::withdrawal_sourcing` and `sim::portfolio_state`
//! cover the trigger and the sleeve math in isolation. This file covers the
//! claim that actually matters: driving a real runner turn loop, the arm
//! changes the path, and the REBALANCE SUPPRESSION is contingent on the
//! drawdown trigger rather than unconditional (the kptq3a placebo bar).
//!
//! ## The twist is NOT "pro-rata plus a drawdown rule"
//!
//! Worth stating plainly, because it is easy to assume otherwise: Estrada T1
//! changes BOTH legs. Pro-rata scales the two sleeves together; T1 sources
//! from equity in a non-down year and from bonds in a down one. So the arms
//! differ in EVERY market state, not just drawdowns — in a flat market the
//! equity-first leg pulls the account off its target every turn, and the
//! band-0 monthly rebalancer trades it straight back, which is MORE turnover
//! than pro-rata's no-drift path, not less.
//!
//! That is the spec as written ("if non-negative, fund from equities and
//! rebalance back to W"), and it is faithful to Estrada, whose setting has no
//! monthly rebalance to fight. It does mean the up/flat-year leg costs
//! turnover here that it would not cost annually — a real interaction between
//! this rule and ADR 0043 §6's cadence, worth a look before the arm is
//! adopted as policy-of-record.
//!
//! So the control below asserts what is actually invariant — that SUPPRESSION
//! is off outside a drawdown — and not the stronger "inert", which is false.
//!
//! Lives in `scoring/` rather than `sim/` because it needs `testkit`'s
//! folding strategy, and `testkit` depends on `sim` (a dev-dep there would
//! be a cycle); `scoring` already has both.

use std::collections::BTreeMap;

use domain::id::EventId;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope, EventLog, SamplerId, SystemActor};
use market::MarketEvent;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::runner::MCRunner;
use sim::withdrawal_sourcing::{TRAILING_MONTHS, WithdrawalSourcing};
use sim::{MockSampler, PortfolioState};
use test_support::monthly_turns;
use testkit::START;
use testkit::strategies::StaticWithdrawalStrategy;

const TURNS: usize = 30;
const BALANCE: f64 = 1_000_000.0;
const STOCK_FRACTION: f32 = 0.90;
const MONTHLY_WITHDRAWAL: f64 = 4_000.0;

fn sampler_actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("estrada-probe".into())))
}

/// One `ReturnsObserved` per (symbol, turn), pre-tagged to the turn — the
/// shape `MockSampler` replays.
fn market_events(turns: &[Timestamp], equity_monthly: Decimal) -> Vec<EventEnvelope> {
    let mut out = Vec::new();
    for &t in turns {
        for (sym, r) in [
            ("SYNTH_STOCKS", equity_monthly),
            ("SYNTH_BONDS", Decimal::ZERO),
        ] {
            let payload = MarketEvent::ReturnsObserved {
                symbol: Symbol::new(sym),
                return_: ReturnRate::new(r),
            };
            out.push(market::codec::encode(
                &payload,
                EventId::new(),
                t,
                t,
                sampler_actor(),
            ));
        }
    }
    out
}

struct Outcome {
    rebalance_months: usize,
    rebalance_turnover: f64,
    /// Sleeve values are the observable that MATTERS here. On the
    /// single-account path the aggregate cache carries the strategy's
    /// monolithic scalar VERBATIM (ADR 0043 §5), so `total_balance()` is the
    /// strategy's own arithmetic and is blind to which sleeve funded the draw.
    /// Sourcing lives entirely in the sleeve split — and it reaches wealth only
    /// through realization/tax, which this fixture has no rewriter for.
    final_equity: f64,
    final_bond: f64,
}

/// Run one path under `sourcing` with a constant monthly equity return.
fn run(sourcing: WithdrawalSourcing, equity_monthly: Decimal) -> Outcome {
    let turns = monthly_turns(START, TURNS);
    let sampler = MockSampler::new(market_events(&turns, equity_monthly));
    let strategy =
        StaticWithdrawalStrategy::with_config("estrada-probe", STOCK_FRACTION, MONTHLY_WITHDRAWAL);
    let runner = MCRunner::with_strategy_and_portfolio(
        sampler,
        strategy,
        turns,
        PortfolioState::new(BALANCE, STOCK_FRACTION),
    )
    .with_withdrawal_sourcing(sourcing);

    let prior = EventLog::in_memory();
    let result = runner.run_path(&prior, 0);
    let ids: Vec<_> = result.portfolio_state.account_ids().copied().collect();
    let acct = result
        .portfolio_state
        .account(&ids[0])
        .expect("single auto-created account");
    // A Sell is per LOT and includes consumption. Counting Sell envelopes
    // confounds rebalancing with lot fragmentation (qgvdaq). This fully funded,
    // no-tax fixture spends exactly MONTHLY_WITHDRAWAL each turn; proceeds
    // above that amount measure actual rebalance turnover.
    let mut proceeds_by_month = BTreeMap::<Timestamp, f64>::new();
    for event in result
        .log
        .iter()
        .filter(|e| e.variant == "TradeEvent::Sell")
    {
        let portfolio::TradeEvent::Sell {
            quantity,
            unit_proceeds,
            ..
        } = portfolio::codec::trade::decode(event).unwrap()
        else {
            unreachable!()
        };
        *proceeds_by_month.entry(event.occurred_at).or_default() +=
            quantity.amount().to_f64().unwrap() * unit_proceeds.to_f64_lossy();
    }
    let turnover: Vec<f64> = proceeds_by_month
        .values()
        .map(|proceeds| (proceeds - MONTHLY_WITHDRAWAL).max(0.0))
        .collect();
    Outcome {
        rebalance_months: turnover.iter().filter(|dollars| **dollars > 1e-6).count(),
        rebalance_turnover: turnover.iter().sum(),
        final_equity: acct.equity.value(),
        final_bond: acct.bond.value(),
    }
}

/// A sustained drawdown: the twist must fire and visibly change the path.
#[test]
fn down_year_estrada_suppresses_rebalancing_and_moves_the_path() {
    let down = Decimal::new(-1, 2); // -1%/mo
    let base = run(WithdrawalSourcing::ProRata, down);
    let twist = run(WithdrawalSourcing::EstradaT1, down);

    assert!(
        base.rebalance_months > 0,
        "control arm must rebalance at all (else the comparison is vacuous); got {}",
        base.rebalance_months
    );
    assert!(
        twist.rebalance_months < base.rebalance_months,
        "Estrada must SUPPRESS rebalancing in a drawdown: estrada {} vs pro-rata {}",
        twist.rebalance_months,
        base.rebalance_months
    );
    // The suppression can only begin once a full trailing year exists, so the
    // twist must still rebalance over the opening months — a zero here would
    // mean the trigger fired from turn 1 (window not respected).
    assert!(
        twist.rebalance_months > 0,
        "the first {TRAILING_MONTHS} months have no trailing year, so the twist \
         must still rebalance there; got 0"
    );
    assert!(
        (twist.final_equity - base.final_equity).abs() > 1e-6
            || (twist.final_bond - base.final_bond).abs() > 1e-6,
        "the arms must not land on an identical sleeve split (eq {} vs {}, bd {} vs {})",
        twist.final_equity,
        base.final_equity,
        twist.final_bond,
        base.final_bond
    );
    // Bond-funded draws + suppressed rebalancing leave MORE in equity than
    // pro-rata scaling does — the "let equities recover" intent, made concrete.
    assert!(
        twist.final_equity > base.final_equity,
        "a drawdown path must end with more equity under the twist: {} vs {}",
        twist.final_equity,
        base.final_equity
    );
}

/// The PLACEBO CONTROL: suppression must be CONTINGENT on the drawdown
/// trigger. An unconditional bond-first-and-never-rebalance rule would also
/// beat the null in the drawdown test above; what separates Estrada's rule
/// from that placebo is that a positive trailing year still rebalances. (It
/// does NOT mean the arms agree — see the module doc.)
#[test]
fn up_year_does_not_suppress_rebalancing() {
    let up = Decimal::new(1, 2); // +1%/mo
    let base = run(WithdrawalSourcing::ProRata, up);
    let twist = run(WithdrawalSourcing::EstradaT1, up);

    // The month's basket comes at its opening: the first month opens at
    // target, and each later one opens drifted by the month before.
    assert_eq!(
        base.rebalance_months,
        TURNS - 1,
        "growth drifts the control every month"
    );
    assert_eq!(
        twist.rebalance_months,
        TURNS - 1,
        "a positive trailing year must never suppress rebalancing"
    );
    // The last month opened at target, with the bonds a tenth of the
    // balance `b`; equity-first sourcing then drew its spending from equity,
    // which grew by the month's return. (The sleeves are reconciled to the
    // strategy's scalar balance, to within a millionth.)
    let b = twist.final_bond / (1.0 - f64::from(STOCK_FRACTION));
    let equity = (f64::from(STOCK_FRACTION) * b - MONTHLY_WITHDRAWAL) * 1.01;
    assert!(
        (twist.final_equity / equity - 1.0).abs() < 1e-6,
        "rebalancing must restore the target allocation at the last opening: \
         equity {} vs {equity}",
        twist.final_equity
    );
}

/// A flat year is not a down year (the trigger is strictly negative), so
/// suppression stays off at the boundary.
///
/// This is also where the two legs separate most visibly: with no growth
/// drift, equity-first sourcing is the ONLY thing moving the account off
/// target, so the twist rebalances every turn while pro-rata barely rebalances
/// at all. Asserted as a strict inequality precisely because the naive
/// expectation ("flat ⇒ identical") is wrong.
#[test]
fn flat_market_does_not_suppress_and_costs_turnover() {
    let flat = Decimal::ZERO;
    let base = run(WithdrawalSourcing::ProRata, flat);
    let twist = run(WithdrawalSourcing::EstradaT1, flat);

    assert!(
        twist.rebalance_turnover > base.rebalance_turnover,
        "flat market: equity-first sourcing must pull the account off target \
         every turn, so the twist rebalances MORE than pro-rata (estrada {} vs \
         pro-rata {})",
        twist.rebalance_turnover,
        base.rebalance_turnover
    );
    // ...and yet each month OPENS IN THE SAME PLACE. This is the crispest
    // statement of what the twist is outside a drawdown: with band 0 and
    // monthly cadence the rebalancer restores the exact target at each
    // month's opening, so equity-first sourcing cannot move the allocation a
    // month is decided and grown at — it only changes WHICH lots are sold.
    // Outside a drawdown the twist changes realization and tax timing without
    // changing the allocation. The arms end apart by the last month's draw
    // alone: equity-first takes all of it from equity, pro-rata 90%.
    let last_draw = (1.0 - f64::from(STOCK_FRACTION)) * MONTHLY_WITHDRAWAL;
    assert!(
        (base.final_equity - twist.final_equity - last_draw).abs() < 1e-6
            && (twist.final_bond - base.final_bond - last_draw).abs() < 1e-6,
        "flat market: the rebalancer restores target at each opening, so the \
         arms differ by the last month's draw alone (equity {} vs {}, bonds \
         {} vs {})",
        twist.final_equity,
        base.final_equity,
        twist.final_bond,
        base.final_bond
    );
}

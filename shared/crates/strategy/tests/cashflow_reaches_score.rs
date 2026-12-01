//! Inverse-probe integration test (v3.0.0 cashflow→score seam, PASS 2).
//!
//! This is the **inverse of the Pass-1 byte-identical probe**. Pass 1 proved
//! that on a hazard-free log the live `net_income_at_mfn` accessor returns the
//! exact f64 the frozen `income_by_mfn` array held — so swapping the strategy
//! onto the live accessor is byte-identical on hazard-free paths.
//!
//! Here we prove the *behavior change*: when an in-employment income loss fires
//! mid-path (a sampler-emitted `RecurringIncomeStopped` / `…Modified`), the
//! sampler-emitted income now actually MOVES the score. Concretely:
//!
//! - **terminal wealth** in the LOSS arm is strictly LOWER than a no-loss
//!   CONTROL arm — the opposite of today's byte-identical finding. Income now
//!   reaches the realized-wealth ledger.
//! - holds under **TPAW AND SPAW** (parameterized).
//! - holds under a **test-double strategy** (`StaticWithdrawalStrategy`) that
//!   reads `view.cashflow().net_income_at_mfn(...)` and drives
//!   `AccountFold.income` with NO strategy-specific income plumbing — proving a
//!   NEW strategy inherits income-reactivity through the shared accessor alone
//!   (the strategy-agnostic invariant).
//! - the **withdrawal reacts** after onset (the path-aware NPV precompute
//!   reshaped the decision, not just the ledger).
//! - **no double-count / no double-tax**: gross income lands in wealth through
//!   exactly one channel (`AccountFold.income`, fed live); there is no
//!   runner-side income credit.
//!
//! See ADR 0055 (`docs/architecture/decisions/0055-cashflow-reaches-the-score.md`).

use cashflow::{CashflowEvent, StopReason};
use domain::id::{EventId, MemberId, RecurringId};
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId};
use rust_decimal::prelude::ToPrimitive;
use sim::MCRunner;
use sim::action::Action;
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;
use testkit::{
    MonthlyExpense, MonthlyIncome, StaticWithdrawalStrategy, append_recurring_expense,
    append_recurring_income, block1_sampler, essential_usd_facets, flat_series,
    income_by_mfn_from_log, income_facets, monthly_turns, sampler_actor, spaw_with, tpaw_with, ts,
};

// ----------------------------------------------------------------------------
// Plan fixtures
// ----------------------------------------------------------------------------

const HORIZON: usize = 60;
const START: (i32, u32) = (2026, 1);
const SALARY: i64 = 5_000;
const ONSET_MONTH: usize = 24; // income loss fires here in the LOSS arm
const INITIAL_BALANCE: f64 = 300_000.0;
const EXPENSE: f64 = 500.0; // small fixed essential per month (frozen under the seam)

fn actor() -> Actor {
    sampler_actor("inverse-probe")
}

/// A prior log carrying ONE recurring salary stream (`SALARY`/mo) for the whole
/// horizon. The CONTROL arm runs against this log untouched. Returns the log,
/// the member id, and the salary stream's `RecurringId`.
fn salary_prior_log() -> (EventLog, MemberId, RecurringId) {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    let salary_id = RecurringId::new();
    let start = Date::from_ymd(START.0, START.1, 1).unwrap();
    let st = Timestamp::from_date(start);
    append_recurring_income(
        &mut log,
        MonthlyIncome {
            id: salary_id,
            member,
            amount: SALARY,
            category: "salary",
            start,
            // End past the horizon so the control salary runs every month.
            end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
            facets: income_facets(),
        },
        st,
        &actor(),
    );
    (log, member, salary_id)
}

/// The LOSS arm's prior log: the same salary stream, plus a `RecurringIncomeStopped`
/// at `ONSET_MONTH` (an in-employment income loss — a job separation with no
/// backstop). Mirrors what the unemployment sampler emits for a self-employed
/// earner (income → $0, no EI).
fn loss_prior_log() -> EventLog {
    let (mut log, _member, salary_id) = salary_prior_log();
    let onset = monthly_turns(START, ONSET_MONTH + 1)[ONSET_MONTH];
    let stopped = CashflowEvent::RecurringIncomeStopped {
        id: salary_id,
        at: onset.date(),
        reason: StopReason::EmploymentEnded,
    };
    log.append(cashflow::codec::encode(
        &stopped,
        EventId::new(),
        onset,
        onset,
        actor(),
    ))
    .unwrap();
    log
}

/// The frozen `income_by_mfn` array that matches the CONTROL (no-loss) salary
/// schedule, projected from the control log. Built the way production builds it
/// (predicate-sum over the realized schedule), so on the control arm the live
/// read equals this frozen array (Pass-1 parity) and the strategy goldens are
/// untouched.
fn control_income_by_mfn() -> Vec<f64> {
    let (log, member, _sid) = salary_prior_log();
    income_by_mfn_from_log(
        &log,
        member,
        START,
        HORIZON,
        Date::from_ymd(2061, 1, 1).unwrap(),
    )
}

fn flat_market(stock_ret: f64) -> sim::BlockBootstrapSampler {
    // (Rate legs are zero and unread here; block1_sampler registers them under
    // the canonical SYNTH_REAL_RATE/SYNTH_INFLATION symbols — the pasted copy's
    // bare REAL_RATE/INFLATION names were inert.)
    block1_sampler(
        flat_series(stock_ret, 0.0, 0.0, 0.0),
        ts(START.0, START.1),
        "inverse-probe-market",
    )
}

// ----------------------------------------------------------------------------
// Strategy builders — frozen income == control schedule
// ----------------------------------------------------------------------------

fn build_tpaw() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "inverse-probe-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            // Accumulation phase for the whole horizon (retirement starts at the
            // horizon end): the discretionary bucket stays 0, so income
            // accumulates into wealth and terminal wealth is a monotone function
            // of cumulative income. A mid-path income loss therefore strictly
            // LOWERS terminal wealth — the signal the inverse-probe asserts.
            // (Legacy=0 + an in-retirement start would pin terminal wealth at the
            // legacy goal and reshape *consumption* instead — see ADR 0055.)
            withdrawal_start_month: HORIZON,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        control_income_by_mfn(),
        // ZERO essential + ZERO flexible: this income-reactivity probe carries no
        // expense stream in the prior log, so under expenses-live (ADR 0063) the
        // frozen expense arrays MUST be 0 to match the live cashflow on the
        // hazard-free control arm (a non-zero frozen essential would diverge from
        // the empty log and spuriously fire the expense recompute). Income still
        // accumulates cleanly into wealth — the signal this probe asserts.
        vec![0.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

fn build_spaw() -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "inverse-probe-spaw",
        HORIZON,
        START,
        SpawRunParams {
            // Accumulation for the whole horizon (mirrors `build_tpaw`): income
            // accumulates into wealth so terminal wealth moves with cumulative
            // income. See the TPAW builder note.
            withdrawal_start_month: HORIZON,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![0.6_f32; HORIZON],
        },
        control_income_by_mfn(),
        // Small FIXED essential, ZERO flexible (see TPAW builder note).
        vec![EXPENSE; HORIZON],
        vec![0.0; HORIZON],
    )
}

/// A RETIRED TPAW (withdrawal from month 0). Here the discretionary draw is
/// sized by `wealth + NPV(future income)`, so a mid-path income loss reshapes
/// the DECISION (lower NPV-of-future-income → lower discretionary withdrawal) —
/// the reaction the path-aware precompute exists to produce. Used by the
/// reaction test (terminal wealth → ~0 both arms under a retired legacy-0 plan,
/// so the *decision* divergence, not terminal wealth, is the signal here).
fn build_tpaw_retired() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "inverse-probe-tpaw-retired",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        control_income_by_mfn(),
        // ZERO essential + ZERO flexible: the prior log carries no expense stream,
        // so under expenses-live (ADR 0063) the frozen arrays must be 0 to match
        // the live cashflow (a non-zero frozen essential/flex would diverge from
        // the empty log and spuriously fire the expense recompute at m=0). The
        // retired discretionary draw is still income-sensitive, so the reaction
        // signal is unchanged.
        vec![0.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

// ----------------------------------------------------------------------------
// Test-double strategy — reads ONLY the shared live accessor for income
// ----------------------------------------------------------------------------

/// `testkit::StaticWithdrawalStrategy` — a minimal strategy with NO
/// strategy-specific income plumbing. It withdraws a FIXED dollar amount each
/// turn and reads its income exclusively from the shared live accessor
/// `view.cashflow().net_income_at_mfn(...)`, driving `AccountFold.income`. If a
/// brand-new strategy like this one shows the same directional wealth drop
/// under an income loss, income-reactivity is inherited through the shared
/// runner/fold ledger alone — non-negotiable strategy-agnostic
/// invariant.
fn static_withdrawal(monthly_withdrawal: f64) -> StaticWithdrawalStrategy {
    StaticWithdrawalStrategy::with_config("inverse-probe-static", 0.6, monthly_withdrawal)
}

// ----------------------------------------------------------------------------
// Runners
// ----------------------------------------------------------------------------

/// One arm's outcome: terminal wealth + the per-turn total withdrawal sequence
/// (read back from the materialized log) so the post-onset reaction is testable.
struct ArmResult {
    terminal_wealth: f64,
    withdrawals: Vec<f64>,
}

fn run_arm<St: Strategy>(strategy: St, prior: &EventLog, seed: u64, stock_ret: f64) -> ArmResult {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(stock_ret),
        strategy,
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    let result = runner.run_path(prior, seed);
    let withdrawals: Vec<f64> = result
        .log
        .iter()
        .filter_map(|env| {
            if !env.variant.starts_with("Action::Withdrawal") {
                return None;
            }
            match sim::action::codec::decode(env) {
                Ok(Action::Withdrawal(wd)) => wd.total().amount().to_f64(),
                _ => None,
            }
        })
        .collect();
    ArmResult {
        terminal_wealth: result.portfolio_state.total_balance(),
        withdrawals,
    }
}

fn run_terminal_wealth<St: Strategy>(strategy: St, prior: &EventLog, seed: u64) -> f64 {
    run_arm(strategy, prior, seed, 0.004).terminal_wealth
}

// ----------------------------------------------------------------------------
// Tests
// ----------------------------------------------------------------------------

/// TPAW: terminal wealth in the LOSS arm is strictly below the CONTROL arm —
/// the inverse of the Pass-1 byte-identical seal. Income now reaches the score.
#[test]
fn tpaw_income_loss_lowers_terminal_wealth() {
    let control_log = salary_prior_log().0;
    let loss_log = loss_prior_log();
    let seed = 7;

    let control = run_terminal_wealth(build_tpaw(), &control_log, seed);
    let loss = run_terminal_wealth(build_tpaw(), &loss_log, seed);

    println!(
        "TPAW: control={control}, loss={loss}, delta={}",
        control - loss
    );
    assert!(
        loss < control,
        "TPAW: income loss must LOWER terminal wealth (the inverse of the \
         byte-identical seal). control={control}, loss={loss}"
    );
}

/// SPAW: same directional result — income reaches the score under SPAW too
/// (parameterized parity with TPAW; the seam is strategy-agnostic).
#[test]
fn spaw_income_loss_lowers_terminal_wealth() {
    let control_log = salary_prior_log().0;
    let loss_log = loss_prior_log();
    let seed = 7;

    let control = run_terminal_wealth(build_spaw(), &control_log, seed);
    let loss = run_terminal_wealth(build_spaw(), &loss_log, seed);

    println!(
        "SPAW: control={control}, loss={loss}, delta={}",
        control - loss
    );
    assert!(
        loss < control,
        "SPAW: income loss must LOWER terminal wealth. control={control}, loss={loss}"
    );
}

/// STRATEGY-AGNOSTIC INVARIANT (non-negotiable): a brand-new strategy
/// with NO strategy-specific income plumbing inherits income-reactivity purely
/// through the shared live accessor + `AccountFold.income` ledger. The test
/// double `StaticWithdrawalStrategy` reads `net_income_at_mfn` and drives
/// `AccountFold.income`; under an income loss it shows the SAME directional drop.
#[test]
fn test_double_income_loss_lowers_terminal_wealth() {
    let control_log = salary_prior_log().0;
    let loss_log = loss_prior_log();
    let seed = 7;

    let control = run_terminal_wealth(static_withdrawal(2_000.0), &control_log, seed);
    let loss = run_terminal_wealth(static_withdrawal(2_000.0), &loss_log, seed);

    println!(
        "test-double: control={control}, loss={loss}, delta={}",
        control - loss
    );
    assert!(
        loss < control,
        "test-double strategy (no per-strategy income plumbing) must inherit \
         income-reactivity through the shared accessor alone. \
         control={control}, loss={loss}"
    );
}

/// REACTION (the path-aware precompute, not just the ledger): TPAW's withdrawal
/// in the LOSS arm differs from CONTROL in the months AFTER onset — the income
/// loss reshaped the DECISION (the NPV-of-future-income suffix recompute), not
/// merely the wealth ledger. Pre-onset the two arms are bit-identical (the seal
/// hadn't fired yet); from onset onward they diverge.
#[test]
fn tpaw_withdrawal_reacts_after_onset() {
    let control_log = salary_prior_log().0;
    let loss_log = loss_prior_log();
    let seed = 7;

    // RETIRED regime: the discretionary draw is income-sensitive, so the income
    // loss reshapes the decision (not so for the accumulation regime, where the
    // draw is the fixed essential).
    let control = run_arm(build_tpaw_retired(), &control_log, seed, 0.004);
    let loss = run_arm(build_tpaw_retired(), &loss_log, seed, 0.004);

    assert_eq!(
        control.withdrawals.len(),
        loss.withdrawals.len(),
        "both arms run the full horizon"
    );

    // Pre-onset: identical decisions (income unchanged → live read == frozen).
    for m in 0..ONSET_MONTH {
        assert_eq!(
            control.withdrawals[m].to_bits(),
            loss.withdrawals[m].to_bits(),
            "pre-onset withdrawals must match bit-for-bit at m={m}"
        );
    }
    // Post-onset: the decision reacts (at least one month differs).
    let reacted = (ONSET_MONTH..control.withdrawals.len())
        .any(|m| control.withdrawals[m].to_bits() != loss.withdrawals[m].to_bits());
    assert!(
        reacted,
        "TPAW withdrawal must REACT after onset (income reshaped the decision via \
         the path-aware NPV recompute, not just the ledger)"
    );
}

/// NO DOUBLE-COUNT / NO DOUBLE-TAX (the single most likely bug): income must
/// land in wealth through EXACTLY ONE channel (`AccountFold.income`, fed live);
/// there is no runner-side income credit, and with no settlement rewriter
/// attached no tax is debited. With ZERO market returns + a fixed withdrawal,
/// terminal wealth must equal `INITIAL + Σincome − Σwithdrawal` EXACTLY. If
/// income were double-counted it would be off by one full `Σincome`; if a
/// phantom tax were debited it would be lower. The test double makes the
/// accounting auditable end-to-end (no strategy-internal income smoothing).
#[test]
fn no_double_count_income_lands_exactly_once() {
    let control_log = salary_prior_log().0;
    let seed = 7;
    let monthly_withdrawal = 1_500.0;

    // Zero returns so wealth is pure cashflow arithmetic.
    let arm = run_arm(
        static_withdrawal(monthly_withdrawal),
        &control_log,
        seed,
        0.0,
    );

    let gross_income: f64 = control_income_by_mfn().iter().sum();
    let total_withdrawn: f64 = arm.withdrawals.iter().sum();
    let expected = INITIAL_BALANCE + gross_income - total_withdrawn;

    println!(
        "no-double-count: terminal={}, expected={}, gross_income={}, withdrawn={}",
        arm.terminal_wealth, expected, gross_income, total_withdrawn
    );
    // Tight tolerance: f64 cashflow arithmetic, whole-dollar amounts. A
    // double-count would miss by `gross_income` (~$180k); a double-tax by the
    // tax amount. The tolerance is for benign f64 summation order only.
    assert!(
        (arm.terminal_wealth - expected).abs() < 1.0,
        "income must be credited ONCE and no phantom tax debited: \
         terminal={}, expected={} (gross_income={gross_income}, withdrawn={total_withdrawn})",
        arm.terminal_wealth,
        expected
    );
    // Guard against the test being vacuous: income must be material.
    assert!(
        gross_income > 100_000.0,
        "income must be material for the check"
    );
}

/// DETERMINISM: a hazard path recomputes deterministically — same seed →
/// byte-identical terminal wealth (the suffix recompute is the same f64 math).
#[test]
fn loss_arm_is_deterministic() {
    let loss_log = loss_prior_log();
    let a = run_terminal_wealth(build_tpaw(), &loss_log, 7);
    let b = run_terminal_wealth(build_tpaw(), &loss_log, 7);
    assert_eq!(
        a.to_bits(),
        b.to_bits(),
        "loss arm must be seed-deterministic"
    );
}

// ============================================================================
// (we4w / ADR 0063) EXPENSES reach the withdrawal decision (Pass 3)
// ============================================================================
//
// The symmetric twin of the income-live proof above, for the EXPENSE side. A
// mid-path essential expense the strategy did NOT plan for at construction (the
// disability sampler's care-expense stream is the production case) must be
// FUNDED: the strategy's essential withdrawal rises to cover the live need,
// drawing it from the portfolio. On the frozen seam the essential withdrawal
// stayed pinned to the construction-time target, so the surprise expense was
// unfunded and surfaced as phantom essential-shortfall (ADR 0063 / part 1).

const CARE: f64 = 1_200.0; // mid-path essential care expense (NOT in the frozen plan)
const RETIRED_BALANCE: f64 = 10_000_000.0; // ample, so essentials are never wealth-capped

/// Prior log: a baseline essential expense (`EXPENSE`/mo, whole horizon, so the
/// live read equals the strategy's frozen `vec![EXPENSE; HORIZON]` PRE-onset —
/// byte-parity) PLUS a surprise essential `CARE` expense from `ONSET_MONTH`
/// onward (what the disability sampler injects mid-path).
fn care_expense_prior_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let payer = MemberId::new();
    let start = Date::from_ymd(START.0, START.1, 1).unwrap();
    let st = Timestamp::from_date(start);
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer,
            amount: EXPENSE as i64,
            category: "baseline_essential",
            start,
            end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
            facets: essential_usd_facets(),
        },
        st,
        &actor(),
    );
    let onset = monthly_turns(START, ONSET_MONTH + 1)[ONSET_MONTH];
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer,
            amount: CARE as i64,
            category: "care",
            start: onset.date(),
            end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
            facets: essential_usd_facets(),
        },
        onset,
        &actor(),
    );
    log
}

/// A RETIRED TPAW (withdrawal from month 0) with frozen essential =
/// `vec![EXPENSE; HORIZON]`, zero income, zero flexible. Essentials are
/// withdrawn each month, so the essential withdrawal directly reflects whichever
/// schedule (frozen vs live) the strategy reads.
fn build_tpaw_retired_essential() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "expenses-live-probe-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON], // zero income (no salary in the prior log → live == frozen)
        vec![EXPENSE; HORIZON], // frozen essential = baseline (the surprise CARE is NOT here)
        vec![0.0; HORIZON], // zero flexible
    )
}

/// Like [`build_tpaw_retired_essential`] but with a LEGACY target equal to the
/// starting balance — "preserve the estate". The strategy reserves wealth for
/// bequest (discretionary ≈ 0) and withdraws only the essential floor, so
/// terminal wealth stays positive and a funded care expense shows up as a
/// REDUCTION in that bequest. Used by the bequest invariant.
fn build_tpaw_retired_bequest() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    use strategy::tpaw::strategy::TpawStrategy;

    TpawStrategy::new(
        StrategyId("expenses-live-probe-tpaw-bequest".into()),
        HORIZON,
        ts(START.0, START.1),
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 3.0,
            legacy_target: RETIRED_BALANCE,
        },
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        },
        vec![0.0; HORIZON],
        vec![EXPENSE; HORIZON],
        vec![0.0; HORIZON],
        vec![3.0_f32; HORIZON],
    )
}

/// Run the strategy and read back the per-turn ESSENTIAL withdrawal component.
fn run_essential_withdrawals<St: Strategy>(
    strategy: St,
    prior: &EventLog,
    seed: u64,
    balance: f64,
) -> Vec<f64> {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.003),
        strategy,
        turns,
        PortfolioState::new(balance, 0.6),
    );
    let result = runner.run_path(prior, seed);
    result
        .log
        .iter()
        .filter_map(|env| {
            if !env.variant.starts_with("Action::Withdrawal") {
                return None;
            }
            match sim::action::codec::decode(env) {
                Ok(Action::Withdrawal(wd)) => wd.essential.amount().to_f64(),
                _ => None,
            }
        })
        .collect()
}

/// Terminal wealth after running `strategy` over `prior` from `balance`.
fn run_terminal_at<St: Strategy>(strategy: St, prior: &EventLog, seed: u64, balance: f64) -> f64 {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.003),
        strategy,
        turns,
        PortfolioState::new(balance, 0.6),
    );
    runner.run_path(prior, seed).portfolio_state.total_balance()
}

/// Like [`care_expense_prior_log`] but WITHOUT the surprise CARE stream — only
/// the baseline `EXPENSE` essential. The no-shock control for the bequest probe.
fn baseline_essential_prior_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let payer = MemberId::new();
    let start = Date::from_ymd(START.0, START.1, 1).unwrap();
    let st = Timestamp::from_date(start);
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer,
            amount: EXPENSE as i64,
            category: "baseline_essential",
            start,
            end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
            facets: essential_usd_facets(),
        },
        st,
        &actor(),
    );
    log
}

#[test]
fn tpaw_essential_withdrawal_funds_a_mid_path_care_expense() {
    let ess = run_essential_withdrawals(
        build_tpaw_retired_essential(),
        &care_expense_prior_log(),
        7,
        RETIRED_BALANCE,
    );

    // PRE-onset: live essential == frozen EXPENSE, so the essential withdrawal is
    // the baseline on BOTH the frozen and live seam (byte-parity sanity).
    let pre = ess[6];
    assert!(
        (pre - EXPENSE).abs() < 1.0,
        "pre-onset essential withdrawal should be the baseline ${EXPENSE}: got ${pre}"
    );

    // POST-onset: the strategy must FUND the live care expense (EXPENSE + CARE),
    // drawing it from the portfolio — not stay pinned to the frozen target.
    // FAILS on the frozen seam (essential withdrawal stays at ${EXPENSE}).
    let post = ess[ONSET_MONTH + 6];
    assert!(
        (post - (EXPENSE + CARE)).abs() < 1.0,
        "we4w: post-onset essential withdrawal must fund the LIVE care expense \
         ${} (EXPENSE ${EXPENSE} + CARE ${CARE}), got ${post} — the strategy is \
         still reading the FROZEN essential target",
        EXPENSE + CARE
    );
}

/// A RETIRED SPAW (withdrawal from month 0) with frozen essential =
/// `vec![EXPENSE; HORIZON]`, zero income, zero flexible — the SPAW analogue of
/// `build_tpaw_retired_essential`.
fn build_spaw_retired_essential() -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "expenses-live-probe-spaw",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![0.6_f32; HORIZON],
        },
        vec![0.0; HORIZON],     // zero income (no salary in the prior log)
        vec![EXPENSE; HORIZON], // frozen essential = baseline (the surprise CARE is NOT here)
        vec![0.0; HORIZON],     // zero flexible
    )
}

#[test]
fn spaw_essential_withdrawal_funds_a_mid_path_care_expense() {
    let ess = run_essential_withdrawals(
        build_spaw_retired_essential(),
        &care_expense_prior_log(),
        7,
        RETIRED_BALANCE,
    );

    let pre = ess[6];
    assert!(
        (pre - EXPENSE).abs() < 1.0,
        "pre-onset essential withdrawal should be the baseline ${EXPENSE}: got ${pre}"
    );

    let post = ess[ONSET_MONTH + 6];
    assert!(
        (post - (EXPENSE + CARE)).abs() < 1.0,
        "we4w: SPAW post-onset essential withdrawal must fund the LIVE care \
         expense ${} (EXPENSE ${EXPENSE} + CARE ${CARE}), got ${post}",
        EXPENSE + CARE
    );
}

// ----------------------------------------------------------------------------
// (178j) Expenses-live invariants — the funding is HONEST in both regimes
// ----------------------------------------------------------------------------

/// CAPPED → SHORTFALL (marginal household). When wealth cannot cover the live
/// essential need, the strategy funds only what it has — the essential
/// withdrawal CAPS at available wealth rather than conjuring phantom money. This
/// is the honest counterpart to the asset-rich "funds in full" tests above: on
/// an underfunded household the gap is a genuine shortfall, exactly what
/// disability insurance / a floor would hedge.
#[test]
fn tpaw_essential_withdrawal_caps_at_wealth_when_underfunded() {
    // Tiny balance (< the baseline EXPENSE need), no income. At m=0 the essential
    // need is ${EXPENSE} but only $200 exists.
    let tiny = 200.0;
    let ess = run_essential_withdrawals(
        build_tpaw_retired_essential(),
        &care_expense_prior_log(),
        7,
        tiny,
    );
    let m0 = ess[0];
    assert!(
        m0 <= tiny + 1.0,
        "essential withdrawal cannot exceed available wealth (capped): ${m0} vs balance ${tiny}"
    );
    assert!(
        m0 < EXPENSE - 1.0,
        "an underfunded essential is a GENUINE shortfall (withdrawal ${m0} < need ${EXPENSE})"
    );
}

/// CARE SHOCK → BEQUEST REDUCTION. A funded mid-path care expense draws from the
/// portfolio, so it lands on terminal wealth (bequest), not on a phantom
/// essential-shortfall metric. Compare the care arm against a no-care control on
/// an asset-rich household: the care arm must end strictly poorer.
#[test]
fn tpaw_mid_path_care_expense_reduces_terminal_wealth() {
    let w_care = run_terminal_at(
        build_tpaw_retired_bequest(),
        &care_expense_prior_log(),
        7,
        RETIRED_BALANCE,
    );
    let w_none = run_terminal_at(
        build_tpaw_retired_bequest(),
        &baseline_essential_prior_log(),
        7,
        RETIRED_BALANCE,
    );
    assert!(
        w_care < w_none,
        "a funded mid-path care expense must reduce terminal wealth (cost lands on \
         bequest, not phantom shortfall): care ${w_care:.0} must be < no-care ${w_none:.0}"
    );
}

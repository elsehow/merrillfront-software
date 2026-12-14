//! Flex-defense-sleeve mechanics tests (kptq3a): the drawdown-contingent
//! USD-cash sleeve's gate, sizing, draw, refill, scorer-visibility bump, and
//! N=0 byte-identity — driven through the REAL `WithFlexDefenseSleeve` compose
//! `act`/`fold_portfolio` over hand-built `SimView`s, with a `MockStrategy`
//! base (identity fold) so the tests isolate exactly what the OVERLAY does.
//!
//! Asserts:
//!   (a) N=0 (no overlay) ⇒ id, actions, and fold are byte-identical to the
//!       bare base (the machinery-matched control bar, vgthrv rule);
//!   (b) the initial fill sizes the sleeve to `N` years of the flex plan and
//!       holds it as a `Cash`+`Usd` overlay bucket;
//!   (c) a drawdown turn (risk-sleeve return index below its HWM) DRAWS the
//!       month's flex from the sleeve and credits the released USD back to the
//!       investable account — and plans NO refill;
//!   (d) a recovery that stays below the HWM still draws (no refill); only a
//!       NEW HIGH closes the draw gate and refills to target;
//!   (e) the Unconditional control draws AND refills every turn;
//!   (f) the act-time rewrite bumps `wd.flexible` toward the month's flex
//!       target by the sleeve's coverage and routes the covered slice to the
//!       bucket in the attribution (scorer visibility, z4e3 transposed);
//!   (g) the overlay fold never mints wealth on draw turns (prn2 transposed).

use cashflow::condition::Condition;
use cashflow::event::{CashflowEvent, Period};
use cashflow::facet::{
    CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::Currency;
use domain::id::{AccountId, EventId, MemberId, RecurringId};
use domain::time::Timestamp;
use events::{Actor, EventLog, StrategyId};
use rust_decimal::Decimal;
use sim::PortfolioState;
use sim::action::{Action, ActionKind, AllocationDecision, TradeSide, WithdrawalDecision};
use sim::strategy::Strategy;
use std::collections::BTreeMap;
use strategy::flex_sleeve::policy::{FlexSleevePolicy, SleeveGate};
use strategy::flex_sleeve::{FlexSleevePathState, WithFlexDefenseSleeve};
use testkit::{ViewParts, append_returns_observed, sampler_actor, ts};

const START: (i32, u32) = (2026, 1);
const HORIZON: u32 = 360;
/// Monthly flex plan in the probe log.
const FLEX_USD: i64 = 4_000;

fn actor() -> Actor {
    sampler_actor("flex-sleeve-probe")
}

/// A cashflow log with a RECURRING monthly USD flex (Discretionary-tagged)
/// expense — the plan the sleeve defends — starting at the probe start.
fn flex_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let at = ts(START.0, START.1);
    let exp = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "travel".into(),
        payer: MemberId::new(),
        amount_per_period: Currency::new(Decimal::from(FLEX_USD)),
        period: Period::Monthly,
        start: at.date(),
        end: None,
        facets: FacetBag {
            category: CategoryFacet::Discretionary,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Usd,
        },
        condition: Condition::Always,
    };
    log.append(cashflow::codec::encode(
        &exp,
        EventId::new(),
        at,
        at,
        actor().clone(),
    ))
    .unwrap();
    log
}

/// Append one month's SYNTH_STOCKS + SYNTH_BONDS returns at `t`.
fn append_market_month(log: &mut EventLog, r_eq: f64, r_bd: f64, t: Timestamp) {
    let a = actor();
    append_returns_observed(log, "SYNTH_STOCKS", r_eq, t, &a);
    append_returns_observed(log, "SYNTH_BONDS", r_bd, t, &a);
}

/// A `MockStrategy` base emitting a benign Allocation each turn — its default
/// identity `fold_portfolio` leaves the portfolio untouched, isolating the
/// overlay's sleeve mechanics.
fn mock_base() -> sim::MockStrategy {
    sim::MockStrategy::new(
        StrategyId("base".into()),
        Action::Allocation(AllocationDecision {
            stock_fraction: 0.6,
            per_account: BTreeMap::new(),
        }),
    )
}

type Overlay = WithFlexDefenseSleeve<sim::MockStrategy>;
type OverlayState = (
    <sim::MockStrategy as Strategy>::PathState,
    Vec<FlexSleevePathState>,
);

fn overlay(years: f64, gate: SleeveGate) -> Overlay {
    WithFlexDefenseSleeve::new(mock_base(), Some(FlexSleevePolicy::new(years, gate)))
}

fn init_overlay(o: &Overlay, log: &EventLog) -> (OverlayState, Option<AccountId>) {
    let prior = PortfolioState::default();
    let parts = ViewParts::from_log(log, ts(START.0, START.1), HORIZON);
    let view = parts.view(log, &prior);
    let state = o.init_path(&view, 7);
    let bucket = state.1.first().map(|ss| ss.bucket_id);
    (state, bucket)
}

/// Drive one turn: `act` over the turn-start state, emulate the runner's
/// pre-fold-trade seam (debit each `Sell`'s dollars from its account — the
/// tax realization is out of scope here), then `fold_portfolio`. Returns the
/// post-fold portfolio + the actions the turn emitted.
fn run_turn(
    o: &Overlay,
    state: &OverlayState,
    prior: PortfolioState,
    log: &EventLog,
    t: Timestamp,
) -> (PortfolioState, Vec<Action>) {
    let parts = ViewParts::from_log(log, ts(START.0, START.1), HORIZON);
    let act_view_state = prior.clone();
    let view = parts.view(log, &act_view_state);
    let actions = o.act(&view, state, t, 7);
    // Emulate `apply_pre_fold_trades`: debit each Sell's dollar value from
    // its account so the funding leg lands before the fold (as in the runner).
    let mut pre = prior;
    for action in &actions {
        let Action::Trade(td) = action else { continue };
        if td.side != TradeSide::Sell {
            continue;
        }
        let Some(acct) = pre.account(&td.account) else {
            continue;
        };
        let sleeve = if td.symbol.as_str() == "SYNTH_STOCKS" {
            &acct.equity
        } else {
            &acct.bond
        };
        // The executor's price (`pre_fold_sale_plan`): value over pricing
        // units, each lot's shares weighted by its price.
        let shares: f64 = sleeve.pricing_units();
        if shares <= 0.0 || sleeve.value() <= 0.0 {
            continue;
        }
        let dollars = td.quantity * (sleeve.value() / shares);
        pre.apply_pre_fold_sale_debit(
            &td.account,
            if td.symbol.as_str() == "SYNTH_STOCKS" {
                domain::asset_class::AssetClass::Equity
            } else {
                domain::asset_class::AssetClass::Bond
            },
            dollars,
        );
    }
    let fold_view_state = pre.clone();
    let view = parts.view(log, &fold_view_state);
    let next = o.fold_portfolio(pre, state, &actions, &view, t);
    (next, actions)
}

// ---- (a) N=0 byte-identity ---------------------------------------------------

#[test]
fn n_zero_overlay_is_byte_identical_to_bare_base() {
    let log = flex_log();
    let bare = mock_base();
    let composed: WithFlexDefenseSleeve<sim::MockStrategy> =
        WithFlexDefenseSleeve::new(mock_base(), None);
    assert_eq!(composed.id(), bare.id(), "N=0 keeps the bare base's id");
    assert_eq!(composed.emits(), bare.emits(), "N=0 adds no action kinds");

    let (state, bucket) = init_overlay(&composed, &log);
    assert!(bucket.is_none(), "N=0 mints no bucket id");

    let prior = PortfolioState::new(1_000_000.0, 0.6);
    let t = ts(START.0, START.1);
    let (next, actions) = run_turn(&composed, &state, prior.clone(), &log, t);
    assert_eq!(
        actions.len(),
        1,
        "N=0 emits exactly the base's one Allocation"
    );
    assert!(matches!(actions[0], Action::Allocation(_)));
    assert_eq!(
        next.total_balance(),
        prior.total_balance(),
        "N=0 fold is the bare base's identity fold"
    );
    assert_eq!(next.account_ids().count(), 1, "no bucket created at N=0");
}

// ---- (b) initial fill sizes to N years of the flex plan ----------------------

#[test]
fn initial_fill_sizes_sleeve_to_n_years_of_flex_plan() {
    let mut log = flex_log();
    // Turn-0 market observation (flat) — the index sits AT its HWM, so the
    // refill leg opens and the initial fill fires.
    append_market_month(&mut log, 0.0, 0.0, ts(START.0, START.1));
    let years = 2.0;
    let o = overlay(years, SleeveGate::DrawdownContingent);
    let (state, bucket) = init_overlay(&o, &log);
    let bucket = bucket.expect("sleeve mints a bucket id");

    let prior = PortfolioState::new(1_000_000.0, 0.6);
    let (next, actions) = run_turn(&o, &state, prior, &log, ts(START.0, START.1));

    let target = years * 12.0 * FLEX_USD as f64; // 96k
    let sells: Vec<_> = actions
        .iter()
        .filter(|a| matches!(a, Action::Trade(_)))
        .collect();
    assert!(!sells.is_empty(), "initial fill emits funding Sell trades");
    let b = next.account(&bucket).expect("bucket created");
    assert_eq!(b.account_type, domain::account_type::AccountType::Cash);
    assert_eq!(b.currency, domain::currency::CurrencyFacet::Usd);
    assert!(b.overlay_managed, "the sleeve is an overlay-managed bucket");
    assert!(
        (next.hedge_bucket_native_balance(&bucket) - target).abs() < 1.0,
        "sleeve filled to N×12×flex = {target}: got {}",
        next.hedge_bucket_native_balance(&bucket)
    );
    // The fill is a within-portfolio swap: funding debited what the bucket
    // gained (the pre-fold debit emulation + the fold credit).
    assert!(
        (next.total_balance() - 1_000_000.0).abs() < 1.0,
        "fill is value-neutral: got {}",
        next.total_balance()
    );
}

// ---- (c) drawdown turn: draw, credit back, no refill --------------------------

/// Run the standard two-turn prologue: turn 0 flat (fills the sleeve), turn 1
/// crash (−20% equity). Returns (overlay, state, bucket, post-turn-1
/// portfolio, turn-1 actions, the log).
fn fill_then_crash(
    gate: SleeveGate,
) -> (
    Overlay,
    OverlayState,
    AccountId,
    PortfolioState,
    Vec<Action>,
    EventLog,
) {
    let mut log = flex_log();
    append_market_month(&mut log, 0.0, 0.0, ts(START.0, START.1));
    let o = overlay(2.0, gate);
    let (state, bucket) = init_overlay(&o, &log);
    let bucket = bucket.expect("bucket id");
    let prior = PortfolioState::new(1_000_000.0, 0.6);
    let (after_fill, _) = run_turn(&o, &state, prior, &log, ts(START.0, START.1));

    // Turn 1: equity −20% ⇒ weighted growth 1 + 0.6·(−0.2) = 0.88 < HWM.
    append_market_month(&mut log, -0.20, 0.0, ts(START.0, 2));
    let (next, actions) = run_turn(&o, &state, after_fill, &log, ts(START.0, 2));
    (o, state, bucket, next, actions, log)
}

#[test]
fn drawdown_turn_draws_flex_from_sleeve_and_plans_no_refill() {
    let (_o, state, bucket, next, actions, _log) = fill_then_crash(SleeveGate::DrawdownContingent);
    let ss = state.1.first().unwrap();
    assert!(ss.draw_gate_open.get(), "crash turn opens the draw gate");
    assert!(
        !actions.iter().any(|a| matches!(a, Action::Trade(_))),
        "no refill funding sale while in drawdown"
    );
    // Sleeve paid the month's flex: 96k − 4k = 92k.
    assert!(
        (next.hedge_bucket_native_balance(&bucket) - 92_000.0).abs() < 1.0,
        "sleeve debited the month's flex: got {}",
        next.hedge_bucket_native_balance(&bucket)
    );
    // The released USD was credited back to the investable account (the
    // identity base fold spent nothing, so the credit shows up as +4k over
    // the post-fill balance 904k).
    let invested: f64 = next
        .accounts()
        .filter(|(id, _)| **id != bucket)
        .map(|(_, a)| a.balance())
        .sum();
    assert!(
        (invested - 908_000.0).abs() < 1.0,
        "released flex credited back to the investable account: got {invested}"
    );
}

// ---- (d) below-HWM recovery still draws; a new high refills -------------------

#[test]
fn recovery_below_hwm_still_draws_and_only_new_high_refills() {
    let (o, state, bucket, after_crash, _actions, mut log) =
        fill_then_crash(SleeveGate::DrawdownContingent);
    let ss = state.1.first().unwrap();

    // Turn 2: +5% equity — index 0.88 → ~0.906, still < HWM 1.0 ⇒ draw again,
    // no refill.
    append_market_month(&mut log, 0.05, 0.0, ts(START.0, 3));
    let (after_recovery, actions) = run_turn(&o, &state, after_crash, &log, ts(START.0, 3));
    assert!(ss.draw_gate_open.get(), "below-HWM recovery keeps drawing");
    assert!(
        !actions.iter().any(|a| matches!(a, Action::Trade(_))),
        "no refill below the HWM"
    );
    assert!(
        (after_recovery.hedge_bucket_native_balance(&bucket) - 88_000.0).abs() < 1.0,
        "second draw: got {}",
        after_recovery.hedge_bucket_native_balance(&bucket)
    );

    // Turn 3: +30% equity — index ~0.906 → ~1.077 > HWM 1.0 ⇒ NEW HIGH: the
    // draw gate closes and the sleeve refills to target.
    append_market_month(&mut log, 0.30, 0.0, ts(START.0, 4));
    let (after_newhigh, actions) = run_turn(&o, &state, after_recovery, &log, ts(START.0, 4));
    assert!(!ss.draw_gate_open.get(), "new high closes the draw gate");
    assert!(
        actions.iter().any(|a| matches!(a, Action::Trade(_))),
        "new high triggers the refill funding sale"
    );
    assert!(
        (after_newhigh.hedge_bucket_native_balance(&bucket) - 96_000.0).abs() < 1.0,
        "sleeve refilled to target at the new high: got {}",
        after_newhigh.hedge_bucket_native_balance(&bucket)
    );
}

// ---- (e) unconditional control: draw + refill every turn ----------------------

#[test]
fn unconditional_gate_draws_and_refills_every_turn() {
    let (_o, state, bucket, next, actions, _log) = fill_then_crash(SleeveGate::Unconditional);
    let ss = state.1.first().unwrap();
    assert!(ss.draw_gate_open.get(), "unconditional gate always draws");
    assert!(
        actions.iter().any(|a| matches!(a, Action::Trade(_))),
        "unconditional gate refills every turn"
    );
    // Draw 4k + refill back to target ⇒ the sleeve is value-stationary.
    assert!(
        (next.hedge_bucket_native_balance(&bucket) - 96_000.0).abs() < 1.0,
        "unconditional sleeve stays at target: got {}",
        next.hedge_bucket_native_balance(&bucket)
    );
}

// ---- (f) scorer visibility: the bump + bucket attribution ---------------------

#[test]
fn drawdown_rewrite_bumps_flexible_toward_target_and_routes_covered_to_bucket() {
    // A base whose withdrawal CLAMPS flex to zero (the depleted-drawdown
    // shape the sleeve defends against): essential 1k, flexible 0.
    let base = sim::MockStrategy::new(
        StrategyId("clamped".into()),
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::new(Decimal::from(1_000)),
            Currency::new(Decimal::ZERO),
            Currency::new(Decimal::ZERO),
        )),
    );
    let o = WithFlexDefenseSleeve::new(
        base,
        Some(FlexSleevePolicy::new(2.0, SleeveGate::DrawdownContingent)),
    );

    let mut log = flex_log();
    append_market_month(&mut log, 0.0, 0.0, ts(START.0, START.1));
    let prior0 = PortfolioState::default();
    let parts = ViewParts::from_log(&log, ts(START.0, START.1), HORIZON);
    let view0 = parts.view(&log, &prior0);
    let state = o.init_path(&view0, 7);
    let ss = state.1.first().expect("sleeve state");
    let bucket = ss.bucket_id;

    // Pre-fill the sleeve directly (the act-time rewrite reads the CURRENT
    // bucket balance) and put the portfolio in drawdown on turn 1.
    let mut prior = PortfolioState::new(1_000_000.0, 0.6);
    prior.credit_cad_cash_bucket(bucket, 96_000.0, domain::currency::CurrencyFacet::Usd);
    // Turn 0 (flat): establishes the HWM.
    let parts0 = ViewParts::from_log(&log, ts(START.0, START.1), HORIZON);
    let v = parts0.view(&log, &prior);
    let _ = o.act(&v, &state, ts(START.0, START.1), 7);
    // Turn 1 (crash): the gate opens; the rewrite fires.
    append_market_month(&mut log, -0.20, 0.0, ts(START.0, 2));
    let parts1 = ViewParts::from_log(&log, ts(START.0, START.1), HORIZON);
    let v = parts1.view(&log, &prior);
    let actions = o.act(&v, &state, ts(START.0, 2), 7);

    let wd = actions
        .iter()
        .find_map(|a| match a {
            Action::Withdrawal(wd) => Some(wd),
            _ => None,
        })
        .expect("base emits a withdrawal");
    // z4e3 transposed: flexible bumped 0 → the month's 4k flex target (the
    // sleeve covers it in full).
    assert!(
        (wd.flexible.to_f64_lossy() - 4_000.0).abs() < 1e-6,
        "flexible bumped to the flex target: got {}",
        wd.flexible.to_f64_lossy()
    );
    // The covered slice is routed to the bucket (Cash ⇒ no step-4a
    // realization); the attribution still sums to the bumped total.
    let bucket_slice = wd
        .per_account_attribution
        .get(&bucket)
        .map(|c| c.to_f64_lossy())
        .unwrap_or(0.0);
    assert!(
        (bucket_slice - 4_000.0).abs() < 1e-6,
        "covered flex routed to the bucket: got {bucket_slice}"
    );
    let attribution_sum: f64 = wd
        .per_account_attribution
        .values()
        .map(|c| c.to_f64_lossy())
        .sum();
    assert!(
        (attribution_sum - wd.total().to_f64_lossy()).abs() < 1e-6,
        "attribution sums to the bumped total"
    );
}

// ---- (g) conservation: draw turns never mint wealth ---------------------------

#[test]
fn drawdown_fold_never_mints_wealth() {
    for usd_balance in [0.0, 1_000.0, 5_000.0, 100_000.0, 1_000_000.0] {
        let mut log = flex_log();
        append_market_month(&mut log, 0.0, 0.0, ts(START.0, START.1));
        let o = overlay(2.0, SleeveGate::DrawdownContingent);
        let (state, bucket) = init_overlay(&o, &log);
        let bucket = bucket.expect("bucket id");

        let mut prior = PortfolioState::new(usd_balance, 0.6);
        prior.credit_cad_cash_bucket(bucket, 96_000.0, domain::currency::CurrencyFacet::Usd);
        // Establish the HWM on turn 0, crash on turn 1.
        {
            let parts = ViewParts::from_log(&log, ts(START.0, START.1), HORIZON);
            let v = parts.view(&log, &prior);
            let _ = o.act(&v, &state, ts(START.0, START.1), 7);
        }
        append_market_month(&mut log, -0.20, 0.0, ts(START.0, 2));
        let wealth_before = prior.total_balance();
        let (next, _) = run_turn(&o, &state, prior, &log, ts(START.0, 2));
        assert!(
            next.total_balance() <= wealth_before + 1e-6,
            "draw turn minted wealth at usd_balance={usd_balance}: \
             before={wealth_before}, after={}",
            next.total_balance()
        );
    }
}

// ---- emits: the sleeve adds the Trade channel --------------------------------

#[test]
fn sleeve_adds_trade_to_emits() {
    let o = overlay(1.0, SleeveGate::DrawdownContingent);
    assert!(o.emits().contains(&ActionKind::Trade));
    let bare: WithFlexDefenseSleeve<sim::MockStrategy> =
        WithFlexDefenseSleeve::new(mock_base(), None);
    assert!(!bare.emits().contains(&ActionKind::Trade));
}

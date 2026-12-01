//! Captured-driver path executor ([ADR 0073](../../../docs/architecture/decisions/0073-dual-backend-execution-strategy-view.md)).
//!
//! Executes a path with the SAME single-source strategies as `MCRunner`
//! (generic over [`StrategyView`]) against a pre-captured [`FrozenDriver`],
//! maintaining live projections for strategy reads and replaying captured
//! exogenous events instead of sampling them. Action and accounting events
//! use the shared native helpers. `MCRunner` remains the semantic spec; kernel
//! parity is gated on **`PathScore` equality** against an oracle run of the
//! same `(prior, driver-equivalent chain, strategy, seed)` in
//! `crates/scoring/tests/kernel_parity.rs`.
//!
//! ## Shared accounting execution
//!
//! Both public entries run one loop. `run_path` supplies `IdentityRewriter`;
//! `run_path_with_rewriter` supplies the caller's action interceptor. Both
//! retain custody and call the oracle's shared realization, rebalance, owner
//! transition and cash-flow helpers. Tax settlement occurs only when requested
//! by the rewriter, not merely because custody is retained.
//!
//! The former pre-tax shortcut erased lots after each turn and mirrored only
//! sleeve movements. That was not bitwise equivalent once purchases and
//! withdrawals preserve property prices. It has been removed; a performance
//! shortcut must establish equivalence before replacing shared accounting.
//!
//! ## v2d scope (overlays): `with_overlay_seams()`
//!
//! The same loop with the overlay action vocabulary live: component-emitted
//! `Trade` / `ExogenousCredit` / `RegisterCashflowStream` actions route
//! through the SAME shared pre-fold helpers the oracle calls
//! (`apply_pre_fold_trades` / `apply_cashflow_registrations` /
//! `register_and_emit_annuity_segments`, steps 3b–3d), the annuity π̄ tail +
//! nwn7 mid-turn series re-check + J&S survivor re-registration are
//! mirrored, and the act/fold views carry FULL lots-bearing snapshots (the
//! annuity / cad-hedge premium sizing reads lot quantities) plus the
//! declared salary-feature reads (`live_salary` / `member_salary_streams`,
//! the DI seam) over the synthesized log. Parity arms per overlay family in
//! `kernel_tax_parity.rs`.
//!
//! **Perf note (measured at v2 landing):** in tax mode BOTH backends are
//! dominated by the per-lot machinery itself (pro-rata drains touch every
//! lot every turn; band-0/cadence-1 rebalancing mints a stepped-up lot per
//! account per turn → O(turns²) lot ops + Sell encodes), which is shared
//! by design — so the kernel's interpreter savings yield only ~1.1x here.
//! The lot model's aggregation grain is the next lever (see bead v9qj).
//!
//! ## Scoring
//!
//! Both entries return the oracle's `PathResult` shape with a synthesized
//! log and retained portfolio. Per-lot sale envelopes are omitted by default
//! (`SellEmission::Skip`), while custody and tax observations still advance;
//! `with_forensic_sells` retains them for event-level comparison. The remaining
//! optimization is replaying captured exogenous events and using live projection
//! views instead of sampling and reconstructing every view from the full log.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::CashflowState;
use cashflow::schedule::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::AccountId;
use domain::time::{TimeRange, Timestamp};
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use plan::HouseholdEvent;
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;

use crate::action::{Action, materialize};
use crate::frozen_driver::FrozenDriver;
use crate::household_state::HouseholdSnapshot;
use crate::portfolio_state::PortfolioState;
use crate::runner::{
    EmitCtx, PathResult, RebalanceState, emit_net_worth_snapshot, realized_cad_to_usd_rate,
    realized_monthly_inflation, recheck_turn_price_level_series, turn_price_level_series,
};
use crate::strategy::Strategy;
use crate::strategy_view::StrategyView;
use crate::view::{CashflowView, MarketView, PortfolioView, PreferenceView, SimView};
use market::MarketState;

/// Captured-driver executor with shared native accounting. Configuration
/// defaults match `MCRunner` (`band 0.0`, `cadence 1`, no snapshots).
pub struct KernelRunner<St: Strategy> {
    strategy: St,
    turns: Vec<Timestamp>,
    initial_portfolio_state: PortfolioState,
    rebalance_band: f64,
    rebalance_cadence_months: u32,
    snapshot_months: BTreeSet<u32>,
    /// Per-lot `TradeEvent::Sell` emission in `run_path_with_rewriter`.
    /// Default `Skip` (score-complete log — see `SellEmission`); the parity
    /// gate's forensic arm flips it to compare full Sell sequences.
    sell_emission: crate::runner::SellEmission,
    /// Kernel v2d: accept overlay-emitted `Trade` / `ExogenousCredit` /
    /// `RegisterCashflowStream` actions in `run_path_with_rewriter` (the
    /// shared 3b/3c/3d pre-fold seams + annuity machinery), and hand the
    /// act/fold views FULL lots-bearing portfolio clones — the annuity and
    /// cad-hedge components size their funding sales from lot quantities
    /// via `PortfolioView::state()`. Default `false`: base strategies keep
    /// the cheap lots-stripped view snapshot and any overlay action panics
    /// loudly (misconfiguration, not silence).
    overlay_seams: bool,
    /// Earned-income withholding-rate table (ADR 0079) — mirror of
    /// `MCRunner::withholding_rates`. The kernel's per-turn views must net
    /// income identically to the oracle, else the strategy decisions diverge
    /// and the kernel↔oracle score parity gate breaks. The settlement side is
    /// already covered: the shared `run_path_with_rewriter` rewriter carries the
    /// same table. `None` ⇒ byte-identical (frictionless).
    withholding_rates: Option<std::collections::BTreeMap<i32, f64>>,
}

impl<St: Strategy> KernelRunner<St> {
    pub fn new(strategy: St, turns: Vec<Timestamp>, initial_portfolio: PortfolioState) -> Self {
        Self {
            strategy,
            turns,
            initial_portfolio_state: initial_portfolio,
            rebalance_band: 0.0,
            rebalance_cadence_months: 1,
            snapshot_months: BTreeSet::new(),
            sell_emission: crate::runner::SellEmission::Skip,
            overlay_seams: false,
            withholding_rates: None,
        }
    }

    /// Attach the earned-income withholding-rate table (ADR 0079). Mirror of
    /// `MCRunner::with_withholding_rates`; set by the tax-aware caller so the
    /// kernel's per-turn views net income exactly as the oracle does. Default
    /// `None` ⇒ no withholding (byte-identical).
    #[must_use]
    pub fn with_withholding_rates(mut self, rates: std::collections::BTreeMap<i32, f64>) -> Self {
        self.withholding_rates = Some(rates);
        self
    }

    /// Enable the kernel v2d overlay action seams in
    /// [`Self::run_path_with_rewriter`]: `Trade` / `ExogenousCredit` /
    /// `RegisterCashflowStream` actions route through the SAME shared
    /// pre-fold helpers the oracle calls (steps 3b/3c/3d + the annuity
    /// anniversary/survivor machinery), and the act/fold views carry full
    /// lots-bearing portfolio snapshots (the annuity / cad-hedge premium
    /// sizing reads lot quantities). Costs the oracle's per-turn O(lots)
    /// clone — leave off for base strategies (Withdrawal/Allocation only).
    pub fn with_overlay_seams(mut self) -> Self {
        self.overlay_seams = true;
        self
    }

    /// Emit the full per-lot `TradeEvent::Sell` audit trail in
    /// `run_path_with_rewriter`, matching the oracle's forensic log
    /// byte-for-payload. Used by the parity gate; scoring runs keep the
    /// default score-complete log (`Sell`s skipped — nothing reads them).
    pub fn with_forensic_sells(mut self) -> Self {
        self.sell_emission = crate::runner::SellEmission::Forensic;
        self
    }

    pub fn with_snapshot_months(mut self, months: impl IntoIterator<Item = u32>) -> Self {
        self.snapshot_months = months.into_iter().collect();
        self
    }

    /// Mirror of `MCRunner::with_rebalance_policy` (same defaults).
    pub fn with_rebalance_policy(mut self, band: f64, cadence_months: u32) -> Self {
        self.rebalance_band = band;
        self.rebalance_cadence_months = cadence_months;
        self
    }

    /// Pin tax FX while leaving spending and asset valuation exposed to FX.
    pub fn with_tax_fx_pinned(mut self, pinned: bool) -> Self {
        self.initial_portfolio_state.set_tax_fx_pinned(pinned);
        self
    }

    pub fn with_lot_selection(
        mut self,
        policy: crate::lot_selection::LotSelection,
    ) -> Result<Self, &'static str> {
        self.initial_portfolio_state.install_lot_selection(policy)?;
        Ok(self)
    }

    /// Mirror of [`crate::MCRunner::with_cash_buffer`] (ADR 0087). Installs the
    /// runner-owned cash buffer into the kernel's initial portfolio state; the
    /// per-path clone carries it forward. The buffer mechanism (income→buffer in
    /// `fold_accounts`, the rebalance reserve in `realize_net_flow`, and the
    /// settlement's cash-first drain) is the SAME shared code the oracle uses, so
    /// this builder is the only kernel-side surface needed. A non-positive target
    /// installs nothing ⇒ byte-identical `N=0` default (kernel↔oracle parity).
    #[must_use]
    pub fn with_cash_buffer(
        mut self,
        target: f64,
        currency: domain::currency::CurrencyFacet,
    ) -> Self {
        if target > 0.0 {
            self.initial_portfolio_state
                .install_cash_buffer(target, currency);
        }
        self
    }

    pub fn horizon(&self) -> TimeRange {
        TimeRange::new(self.turns[0], self.turns.len() as u32)
    }

    /// The attached earned-income withholding table, if any (ADR 0079). The
    /// kernel scoring seam attaches it to its `completed_path_view` so the
    /// scorer reads net income exactly as the oracle's `view_for_completed_path`
    /// does (kernel↔oracle parity).
    pub fn withholding_rates(&self) -> Option<&std::collections::BTreeMap<i32, f64>> {
        self.withholding_rates.as_ref()
    }

    /// Execute one path against a captured driver. The driver's seed is the
    /// path seed; the driver must have been captured for the SAME
    /// `(prior, turns, chain config)` (see `frozen_driver` scope guard).
    pub fn run_path(&self, prior: &EventLog, driver: &FrozenDriver) -> PathResult {
        self.run_path_with_rewriter(prior, driver, &mut crate::action_rewriter::IdentityRewriter)
    }

    /// Execute one path at FULL event fidelity — lots kept, realization /
    /// rollover / deemed-disposition / exogenous-debit machinery live — with
    /// an [`crate::ActionRewriter`] applied between strategy emission and
    /// materialization, exactly as `MCRunner::run_path_with_rewriter` does
    /// (kernel v2, bead ntk4/wjur). This is the kernel's tax-aware entry:
    /// the synthesized log carries every event family the oracle's log does
    /// (`TradeEvent::Sell`, LTCG/STCG `IncomeObserved`, `Retitled`,
    /// deemed-disposition lines, `TaxPaid`), so the tax rewriters and the
    /// downstream `path_tax_totals` report fold run on it verbatim.
    ///
    /// Every per-turn step calls the SAME module-level helpers as the oracle
    /// (`runner.rs` shared turn-step machinery) — nothing tax- or
    /// lot-shaped is reimplemented here. What the kernel still avoids is the
    /// oracle's per-turn sampler `fire` + whole-batch every-state folds.
    ///
    /// The rewrite step builds a real [`SimView`] over the synthesized log +
    /// live projections (rewriters take `&SimView`; the settlement
    /// rewriter's incremental cache consumes `view.log()`). Strategy act /
    /// fold stay on the log-free [`KernelView`].
    ///
    /// Overlay-emitted `Trade` / `ExogenousCredit` /
    /// `RegisterCashflowStream` actions require
    /// [`Self::with_overlay_seams`] (kernel v2d) — without it they panic
    /// loudly. With the seams on, steps 3b–3d, the annuity machinery and
    /// the salary-feature view reads run through the same shared helpers
    /// the oracle calls.
    pub fn run_path_with_rewriter<R: crate::ActionRewriter>(
        &self,
        prior: &EventLog,
        driver: &FrozenDriver,
        rewriter: &mut R,
    ) -> PathResult {
        use crate::runner::{
            ActiveAnnuity, SimStates, apply_cashflow_registrations, apply_cashflow_stops,
            apply_exogenous_credits, apply_exogenous_debits, apply_pre_fold_trades,
            handle_deaths_at_turn, realize_net_flow, register_and_emit_annuity_segments,
            resolve_owner,
        };

        let seed = driver.seed;
        let horizon = self.horizon();
        let preference_snapshot = PreferenceSnapshot::default();

        // Live projections from the prior log — the same inits the oracle
        // performs (runner.rs init block), INCLUDING the account-structure
        // projection (a36) the rollover / deemed-disposition / owner-
        // attribution reads, and the per-path incremental salary index
        // (9q74) the oracle's act/rewrite views carry.
        let mut market_state = MarketState::from_log(prior);
        let mut household_state =
            HouseholdSnapshot::from_log(prior).expect("household projection on prior log");
        let tax_state = crate::tax_state::TaxState::default();
        // Lots are KEPT: realization, deemed disposition (FMV − ACB over
        // live lots) and the report's gain lines all read them.
        let mut states = SimStates {
            accounts: events::project(prior, &portfolio::AccountProjection, None)
                .expect("account projection on prior log"),
            portfolio: self.initial_portfolio_state.clone(),
            cashflow: CashflowState::from_log(prior),
        };
        states
            .portfolio
            .set_funding_policy(self.strategy.funding_policy());
        let live_salary_index =
            std::cell::RefCell::new(crate::income_seam::LiveSalaryIndex::default());

        // Score/tax-complete log: prior + everything the turn loop emits.
        let mut log = EventLog::in_memory();
        for env in prior.iter() {
            log.append(env.clone()).expect("in-memory append");
        }

        let mut event_id_counter: u64 = 0;
        crate::runner::initialize_opening_acquisition_reversals(
            &mut states,
            &mut log,
            self.turns.first().copied(),
            seed,
            &mut event_id_counter,
        );

        // Strategy per-path state: init through a real SimView over the
        // prior log, exactly as the oracle does (init is once per path).
        let strategy_state = {
            let view = SimView::new(
                &log,
                &states.portfolio,
                &market_state,
                &states.cashflow,
                &preference_snapshot,
                &household_state,
                &tax_state,
                &horizon,
            )
            .with_live_salary_index(&live_salary_index)
            .with_withholding_rates(self.withholding_rates.as_ref());
            self.strategy.init_path(&view, seed)
        };

        let strategy_actor = Actor::System(SystemActor::Strategy(self.strategy.id()));
        let runner_actor = Actor::System(SystemActor::Other("spousal-rollover".into()));
        let snapshot_actor = Actor::System(SystemActor::Other("net-worth-snapshot".into()));

        let mut price_level = 1.0f64;
        let mut realized_price_levels: BTreeMap<YearMonth, Decimal> = BTreeMap::new();
        let mut rebalance = RebalanceState::new(self.rebalance_band, self.rebalance_cadence_months);
        // Active path-realized annuities (ADR 0061 part 1) — populated by the
        // step-3d registration seam, read by the π̄ tail + the J&S survivor
        // re-registration at a non-last death. Always empty without overlay
        // seams (annuity registrations are vocabulary-blocked).
        let mut active_annuities: Vec<ActiveAnnuity> = Vec::new();

        for (i, &t) in self.turns.iter().enumerate() {
            if i >= driver.turn_timestamps.len() {
                break; // capture ended exactly at the path's last death
            }
            debug_assert_eq!(
                driver.turn_timestamps[i], t,
                "driver/turns misalignment — wrong driver for this config"
            );

            crate::runner::close_canadian_windows_before_turn(
                &mut states.portfolio,
                rewriter.canadian_loss_policy(),
                &mut EmitCtx {
                    log: &mut log,
                    t,
                    actor: &runner_actor,
                    seed,
                    event_id_counter: &mut event_id_counter,
                },
            );

            // 1. Driver emissions stand in for chain.fire — see
            //    `fold_driver_emissions` — folded into the live projections
            //    INCLUDING the account projection.
            let deceased_this_turn = fold_driver_emissions(
                &driver.emissions[i],
                &states.portfolio,
                &mut market_state,
                &mut states.cashflow,
                &mut household_state,
                &mut states.accounts,
                &mut log,
            );

            // 0b. Cumulative price level + numéraire FX (runner.rs mirrored).
            let level = crate::inflation::advance_price_level(
                &mut price_level,
                realized_monthly_inflation(&market_state),
            );
            realized_price_levels.insert(YearMonth::from_date(t.date()), level);
            states
                .portfolio
                .set_cad_to_usd(realized_cad_to_usd_rate(&market_state));

            // Death handling (a36): spousal rollover at a non-last death,
            // deemed disposition at the last — the SAME shared helper the
            // oracle calls, including the ADR 0057 J&S-100 survivor
            // re-registration when the decedent was an active annuity's
            // tagged annuitant (a no-op while `active_annuities` is empty —
            // every base-strategy path).
            {
                let mut ctx = EmitCtx {
                    log: &mut log,
                    t,
                    actor: &runner_actor,
                    seed,
                    event_id_counter: &mut event_id_counter,
                };
                handle_deaths_at_turn(
                    &deceased_this_turn,
                    &household_state,
                    &active_annuities,
                    &mut states,
                    &mut ctx,
                );
            }

            // 2-pre. Price-level series (nwn7-gated, see
            //    `turn_price_level_series`): π̄ is any active nominal
            //    annuity's registration `expected_inflation_annual`, captured
            //    at TURN START (an annuity purchased THIS turn must not
            //    retroactively change this turn's tail — nwn7); 0.0 with no
            //    annuity active.
            let pi_annual_turn_start = active_annuities
                .first()
                .map(|a| a.reg.expected_inflation_annual)
                .unwrap_or(0.0);
            let (price_level_series, series_gated_empty) = turn_price_level_series(
                &realized_price_levels,
                &states.cashflow,
                pi_annual_turn_start,
                &horizon,
                rewriter.needs_cashflow_prices(),
            );

            // Per-turn portfolio snapshot for the act view. Base strategies
            // (no overlay seams or pooled book): lots-stripped (O(accounts)) —
            // the lot ledger is unreachable through their reads, and the
            // full clone the oracle pays grows with every rebalance-minted
            // lot (O(turns) lots -> O(turns^2) per path). Overlay seams ON:
            // the FULL clone — the annuity / cad-hedge components size their
            // funding sales from lot quantities via `PortfolioView::state()`.
            // Installed pooled accounting also retains complete custody/book in
            // its read snapshot; optimize copy ownership separately from fidelity.
            let view_portfolio = if self.overlay_seams {
                states.portfolio.clone()
            } else {
                states.portfolio.strategy_snapshot()
            };

            // 2. Strategy act through the kernel view (log-free reads; the
            //    declared salary-feature reads go through the synthesized
            //    log + the shared incremental index).
            let view = KernelView {
                portfolio: &view_portfolio,
                market: &market_state,
                cashflow: &states.cashflow,
                preference: &preference_snapshot,
                household: &household_state,
                horizon: &horizon,
                price_level_series: price_level_series.as_ref(),
                log: &log,
                live_salary_index: &live_salary_index,
                withholding_rates: self.withholding_rates.as_ref(),
            };
            let actions = self.strategy.act(&view, &strategy_state, t, seed);
            if !self.overlay_seams {
                for a in &actions {
                    assert!(
                        matches!(
                            a,
                            Action::Withdrawal(_)
                                | Action::Allocation(_)
                                | Action::AllocationByWeights(_)
                        ),
                        "kernel: strategy emitted an overlay action {a:?} — construct the \
                         runner with `with_overlay_seams()` (kernel v2d)"
                    );
                }
            }

            // 2b. Action rewriter over a REAL SimView (synthesized log + live
            //     projections) — the same view shape the oracle hands it.
            let actions = {
                let view = SimView::new(
                    &log,
                    &states.portfolio,
                    &market_state,
                    &states.cashflow,
                    &preference_snapshot,
                    &household_state,
                    &tax_state,
                    &horizon,
                )
                .with_live_salary_index(&live_salary_index)
                .with_price_level_series(price_level_series.clone())
                .with_withholding_rates(self.withholding_rates.as_ref());
                rewriter.rewrite(actions, &view, t)
            };
            if !self.overlay_seams {
                for a in &actions {
                    // Tax refunds are part of the base settlement contract,
                    // and use the credit fold shared by both execution backends.
                    if matches!(
                        a,
                        Action::ExogenousCredit {
                            kind: crate::action::ExogenousCreditKind::TaxRefund { .. }
                                | crate::action::ExogenousCreditKind::NominalTaxRefund { .. },
                            ..
                        }
                    ) {
                        continue;
                    }
                    assert!(
                        !matches!(
                            a,
                            Action::Trade(_)
                                | Action::ExogenousCredit { .. }
                                | Action::RegisterCashflowStream(_)
                                | Action::StopCashflowStream(_)
                        ),
                        "kernel: rewriter emitted an overlay-only action {a:?} — construct \
                         the runner with `with_overlay_seams()` (kernel v2d)"
                    );
                }
            }

            // 3. Materialize ALL post-rewrite actions into the log (the
            //    oracle materializes the ExogenousDebit envelope too).
            for action in &actions {
                let env = materialize(
                    action,
                    t,
                    strategy_actor.clone(),
                    seed,
                    &mut event_id_counter,
                );
                log.append(env).expect("in-memory append");
            }

            let is_last_death_turn =
                !deceased_this_turn.is_empty() && household_state.n_alive_members() == 0;

            // 3b. Component-emitted pre-fold `Trade`s (ADR 0051 step 4a) —
            //     the SHARED helper: funding-sale realization (n4fo) + the
            //     dollar debit, realization suppressed on the last-death
            //     turn (zk8k). No-op without overlay actions.
            let mut ctx = EmitCtx {
                log: &mut log,
                t,
                actor: &strategy_actor,
                seed,
                event_id_counter: &mut event_id_counter,
            };
            apply_pre_fold_trades(
                !is_last_death_turn,
                self.sell_emission,
                &actions,
                &mut states,
                &mut ctx,
            );

            // 3c. Component-emitted cashflow-stream registrations (ADR 0057):
            //     synthesize + fold into the LIVE schedule + append — the DI
            //     benefit/premium streams. No-op without overlay actions.
            apply_cashflow_registrations(&actions, &mut states.cashflow, &mut ctx);

            // 3c-stop. Component-emitted on-schedule cashflow-stream stops
            //     (mlmh / ADR 0095): the DI benefit's recovery stop — synthesize
            //     `Recurring*Stopped`, fold the truncation into the LIVE schedule
            //     + append, AFTER the registrations for the turn (so a same-turn
            //     start-then-stop is well-ordered). No-op without a stop action,
            //     so every golden score stays byte-identical.
            apply_cashflow_stops(&actions, &mut states.cashflow, &mut ctx);

            // 3d. Path-realized annuity registration (ADR 0061/0064): record
            //     the active annuity + lay down the full-life nominal stream
            //     with the exclusion-ratio tax split. No-op without overlay
            //     actions.
            register_and_emit_annuity_segments(
                &actions,
                &mut active_annuities,
                &household_state,
                &mut states.cashflow,
                &mut ctx,
            );

            // nwn7 gate re-check: the fold view below must carry the REAL
            // series if step 3d registered an annuity this turn.
            let price_level_series = recheck_turn_price_level_series(
                price_level_series,
                series_gated_empty,
                &realized_price_levels,
                &states.cashflow,
                pi_annual_turn_start,
                &horizon,
            );

            // 4. Strategy folds the portfolio. Without overlay seams the fold
            //    view reuses the pre-act lots-stripped snapshot (nothing
            //    between act and fold can mutate the portfolio — overlay
            //    actions are vocabulary-blocked), so the REAL state — lots
            //    and all — moves into the fold WITHOUT the oracle's O(lots)
            //    clone-before-fold. With overlay seams the snapshot is
            //    re-taken HERE: step 3b just debited the funding sale, and
            //    the oracle's fold view reads the post-3b state.
            states.portfolio.begin_consumption_fold(&actions);
            let fold_view_portfolio = if self.overlay_seams {
                states.portfolio.clone()
            } else {
                view_portfolio
            };
            states.portfolio = {
                let fold_view = KernelView {
                    portfolio: &fold_view_portfolio,
                    market: &market_state,
                    cashflow: &states.cashflow,
                    preference: &preference_snapshot,
                    household: &household_state,
                    horizon: &horizon,
                    price_level_series: price_level_series.as_ref(),
                    log: &log,
                    live_salary_index: &live_salary_index,
                    withholding_rates: self.withholding_rates.as_ref(),
                };
                // Move the live portfolio into the fold (the oracle clones; the
                // kernel keeps the move-based fast path) — `take` swaps in an
                // empty default that the assignment immediately overwrites.
                let prior_portfolio = std::mem::take(&mut states.portfolio);
                self.strategy.fold_portfolio(
                    prior_portfolio,
                    &strategy_state,
                    &actions,
                    &fold_view,
                    t,
                )
            };

            // Live per-account owner map (9zk.67) — resolved from the CURRENT
            // account state, exactly as the oracle builds it each turn.
            let live_owners: BTreeMap<AccountId, domain::id::MemberId> = states
                .accounts
                .iter()
                .filter_map(|(id, acct)| resolve_owner(acct).map(|o| (*id, o)))
                .collect();

            // 4a. Net-flow realization (ADR 0043 §4) — the SHARED helper:
            //     withdrawal-channel Sells/income/drains + rebalance turnover
            //     (both halves). Suppressed on the last-death turn (9zk.70).
            let mut ctx = EmitCtx {
                log: &mut log,
                t,
                actor: &strategy_actor,
                seed,
                event_id_counter: &mut event_id_counter,
            };
            crate::runner::emit_investment_income(&mut states.portfolio, &mut ctx, &live_owners);
            if !is_last_death_turn {
                realize_net_flow(
                    &mut rebalance,
                    // The kernel is the log-free fast path and carries no
                    // withdrawal-sourcing policy: every kernel-eligible
                    // strategy runs pro-rata, which never suppresses the
                    // rebalance (tk mj9r9k). Guarded in `MCRunner` — see the
                    // Estrada/kernel-exclusion test.
                    /*skip_rebalance*/
                    false,
                    self.sell_emission,
                    &actions,
                    &mut states.portfolio,
                    &mut ctx,
                    &live_owners,
                    i == 0,
                );
            }

            // 4b-pre / 4b. Exogenous credits then debits (shared helpers):
            // the life-insurance death-benefit credit (zrxu) and the tax /
            // insurance-premium debits.
            apply_exogenous_credits(&actions, &mut states.portfolio, &mut ctx);
            apply_exogenous_debits(
                !is_last_death_turn,
                self.sell_emission,
                &actions,
                &mut states.portfolio,
                &mut ctx,
                &live_owners,
            );

            // 4c. Net-worth snapshot (ADR 0061), post-debit.
            let mut snapshot_ctx = EmitCtx {
                log: &mut log,
                t,
                actor: &snapshot_actor,
                seed,
                event_id_counter: &mut event_id_counter,
            };
            emit_net_worth_snapshot(
                &self.snapshot_months,
                &states.portfolio,
                horizon.start_at,
                &mut snapshot_ctx,
            );

            // 5. Path ends at the last death.
            if is_last_death_turn {
                break;
            }

            // 4d. Lot-ledger housekeeping (gnkw2b): merge each sleeve's
            //     provably-long-term lots into one accumulator so the ledger
            //     stays bounded (state-layer only — values/balances/events
            //     untouched; see the design note). The IDENTICAL turn-end
            //     position as the oracle loop (runner.rs), after the
            //     last-death break, so kernel↔oracle parity holds by
            //     construction. Both public entries retain this same custody.
            states.portfolio.coalesce_long_term_lots(t.date());
        }

        PathResult {
            forensic_sales: self.sell_emission == crate::runner::SellEmission::Forensic,
            currency: None,
            log,
            portfolio_state: states.portfolio,
            realized_price_level_by_month: realized_price_levels,
        }
    }
}

/// Step 1 of the shared kernel loop: this turn's driver emissions stand in for
/// `chain.fire`. Death envelopes get their wealth re-read from the live
/// portfolio (what `mortality.rs` would have emitted on THIS strategy's
/// path) before anything consumes them; every envelope is folded into the
/// live projections and appended to the score-log. Returns the members who
/// died this turn.
///
/// Fold routing: each projection ignores the other families (a no-op fold
/// still pays a decode attempt inside the state), so dispatch by variant —
/// the oracle folds everything into everything, which is
/// correctness-equivalent but pays ~7 dead fold calls per turn.
///
/// The account projection always advances, including with an identity action
/// rewriter, so ownership and rollover read the same observed account state.
fn fold_driver_emissions(
    emissions: &[EventEnvelope],
    portfolio_state: &PortfolioState,
    market_state: &mut MarketState,
    cashflow_state: &mut CashflowState,
    household_state: &mut HouseholdSnapshot,
    account_state: &mut BTreeMap<AccountId, portfolio::Account>,
    log: &mut EventLog,
) -> Vec<domain::id::MemberId> {
    let mut deceased_this_turn: Vec<domain::id::MemberId> = Vec::new();
    for captured in emissions {
        let env = if captured.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
            patch_death_wealth(captured, portfolio_state)
        } else {
            captured.clone()
        };
        let is_death = env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT;
        if env.variant.starts_with("MarketEvent::") {
            market_state.fold(&env);
        }
        if env.variant.starts_with("CashflowEvent::") || is_death {
            cashflow_state.fold(&env);
        }
        if env.variant.starts_with("AccountEvent::") {
            events::Projection::apply(&portfolio::AccountProjection, account_state, &env)
                .expect("account projection on sampler-emitted envelope");
        }
        if is_death {
            if let Ok(HouseholdEvent::MemberDeceased { member, .. }) =
                plan::codec::household::decode(&env)
            {
                deceased_this_turn.push(member);
            }
            household_state
                .fold(&env)
                .expect("household projection on sampler-emitted envelope");
        }
        log.append(env).expect("in-memory append");
    }
    deceased_this_turn
}

/// Re-read `wealth_at_death` from the live portfolio — what `mortality.rs`
/// would have emitted on THIS strategy's path (the captured value is the
/// capture run's). Envelope id is kept (kernel-log ids are score-inert).
fn patch_death_wealth(captured: &EventEnvelope, portfolio: &PortfolioState) -> EventEnvelope {
    let ev =
        plan::codec::household::decode(captured).expect("captured MemberDeceased envelope decodes");
    let HouseholdEvent::MemberDeceased {
        household, member, ..
    } = ev
    else {
        unreachable!("MemberDeceased variant decoded to a different event")
    };
    let wealth = Currency::<USD>::new(
        Decimal::from_f64_retain(portfolio.total_balance()).unwrap_or(Decimal::ZERO),
    );
    plan::codec::household::encode(
        &HouseholdEvent::MemberDeceased {
            household,
            member,
            wealth_at_death: wealth,
        },
        captured.id,
        captured.occurred_at,
        captured.recorded_at,
        captured.actor.clone(),
    )
}

/// The kernel's [`StrategyView`]: borrows the live projections directly —
/// no `EventLog`. Sub-view construction mirrors `SimView`'s accessors
/// byte-for-byte (`cashflow()` reproduces `SimView::cashflow`'s FX +
/// price-level wiring, minus the log-fold fallback the prebuilt series
/// makes unreachable).
pub struct KernelView<'a> {
    portfolio: &'a PortfolioState,
    market: &'a MarketState,
    cashflow: &'a CashflowState,
    preference: &'a PreferenceSnapshot,
    household: &'a HouseholdSnapshot,
    horizon: &'a TimeRange,
    price_level_series: Option<&'a (BTreeMap<YearMonth, Decimal>, Decimal)>,
    /// The synthesized path log + the shared per-path incremental salary
    /// index (9q74) backing the declared salary-feature reads
    /// (`live_salary` / `member_salary_streams` — the DI overlay's seam).
    /// Both public execution entries provide the same observed history.
    log: &'a EventLog,
    live_salary_index: &'a std::cell::RefCell<crate::income_seam::LiveSalaryIndex>,
    /// Earned-income withholding-rate table (ADR 0079). MUST be attached to the
    /// `cashflow()` view so the strategy's `act` decisions and `fold_portfolio`
    /// income credit read NET income exactly as the oracle's `SimView` does —
    /// else the kernel fast path diverges from the oracle on earning members
    /// (the `score_batch` tax-aware parity gate). `None` ⇒ no withholding.
    withholding_rates: Option<&'a std::collections::BTreeMap<i32, f64>>,
}

impl StrategyView for KernelView<'_> {
    type Shadowed<'b>
        = KernelView<'b>
    where
        Self: 'b;

    fn with_portfolio<'b>(&'b self, portfolio_override: &'b PortfolioState) -> KernelView<'b> {
        KernelView {
            portfolio: portfolio_override,
            market: self.market,
            cashflow: self.cashflow,
            preference: self.preference,
            household: self.household,
            horizon: self.horizon,
            price_level_series: self.price_level_series,
            log: self.log,
            live_salary_index: self.live_salary_index,
            withholding_rates: self.withholding_rates,
        }
    }

    fn portfolio(&self) -> PortfolioView<'_> {
        PortfolioView::new(self.portfolio)
    }

    fn market(&self) -> MarketView<'_> {
        MarketView::new(&self.market.projection)
    }

    fn cashflow(&self) -> CashflowView<'_> {
        // Mirror of SimView::cashflow() (view.rs): same FX read, same
        // price-level arms. The kernel always supplies the prebuilt series
        // when realized inflation exists, so SimView's log-fold fallback is
        // unreachable here by construction.
        let fx_symbol = domain::symbol::Symbol::new("SYNTH_CADUSD");
        let fx = self.market.projection.latest(&fx_symbol).map(|level| {
            let observed_at = self
                .market
                .projection
                .latest_at(&fx_symbol)
                .unwrap_or(self.horizon.start_at);
            (level.value(), observed_at)
        });
        let price = self
            .price_level_series
            .map(|(map, fallback)| (std::borrow::Cow::Borrowed(map), *fallback));
        let cv = match (fx, price) {
            (Some((fx_level, observed_at)), Some((pl_map, pl_fallback))) => {
                let fx_map = BTreeMap::new();
                CashflowView::with_fx_and_price_level_per_month(
                    self.cashflow,
                    &fx_map,
                    fx_level,
                    observed_at,
                    pl_map,
                    pl_fallback,
                )
            }
            (Some((fx_level, observed_at)), None) => {
                CashflowView::with_fx(self.cashflow, fx_level, observed_at)
            }
            (None, Some((pl_map, pl_fallback))) => {
                CashflowView::with_price_level_per_month(self.cashflow, pl_map, pl_fallback)
            }
            (None, None) => CashflowView::new(self.cashflow),
        };
        // ADR 0079: net earned income exactly as SimView::cashflow() does, so
        // the strategy's act() + fold_portfolio() (income credit) match the
        // oracle. None ⇒ byte-identical (no withholding).
        match self.withholding_rates {
            Some(rates) => cv.with_withholding_rates(rates),
            None => cv,
        }
    }

    fn preference(&self) -> PreferenceView<'_> {
        PreferenceView::new(self.preference)
    }

    fn household(&self) -> &HouseholdSnapshot {
        self.household
    }

    fn horizon(&self) -> &TimeRange {
        self.horizon
    }

    fn live_salary(
        &self,
        member: domain::id::MemberId,
        now: domain::time::Date,
    ) -> Option<crate::income_seam::LiveSalaryRead> {
        // The declared salary-feature read (9q74 pattern): advance the shared
        // per-path index over the synthesized log, then fold the member's
        // records — exactly `income_seam::live_salary_read` over a `SimView`.
        let mut index = self.live_salary_index.borrow_mut();
        index.advance(self.log);
        index.read(member, now)
    }

    fn member_salary_streams(
        &self,
    ) -> BTreeMap<domain::id::MemberId, crate::income_seam::SalaryStream> {
        crate::income_seam::member_salary_streams_from_log(self.log)
    }
}

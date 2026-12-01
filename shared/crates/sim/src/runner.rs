//! `MCRunner` — runs a `SamplerChain` + `Strategy` across a horizon to
//! materialize sampled paths.
//!
//! Per turn:
//!   1. `chain.fire(&mut log, ...)` advances the log with stochastic
//!      emissions (returns, hazards, …).
//!   2. `strategy.act(&view, ...)` reads the accumulated log (including
//!      this turn's sampler emissions) and emits typed decisions; the
//!      runner materializes each `Action` into an `EventEnvelope` and
//!      appends.
//!   3. `fold_portfolio` grows the portfolio per sleeve and reconciles the
//!      single-account aggregate to the strategy's monolithic scalar (ADR
//!      0043 §5); the dollar-level cashflow lands on the sleeves here.
//!   4. Net-flow realization (ADR 0043 §4): POST-fold, the single realization
//!      site per account emits the per-account `TradeEvent::Sell`s +
//!      realized-gain `IncomeObserved` (LTCG/STCG) the tax engine consumes,
//!      reading the GROWN sleeves (which now carry embedded gain). Then
//!      exogenous debits settle any tax owed.
//!
//! ## Realization phase map (the per-turn money-movement ordering)
//!
//! Step 3's portfolio fold is bracketed by a sequence of *realization*
//! sub-phases, ordered to avoid double-counting money. The ordering is the
//! most correctness-critical thing in this file; it is justified across four
//! ADRs and explained inline at each call site. This table is the at-a-glance
//! summary — see the inline comment at each step for the full rationale.
//!
//! | Sub-phase | Where  | Purpose                                                                                                                                              | Governing ADR(s)            |
//! |-----------|--------|------------------------------------------------------------------------------------------------------------------------------------------------------|-----------------------------|
//! | **3b**    | PRE-fold | Component-emitted `Action::Trade`s — portfolio conversions that move realized wealth OUT of the investable portfolio before the fold (first consumer: the annuity premium at `t*`), so the strategy's wealth math this turn and onward sees the reduced balance. Realizes a taxable gain on the funding sale. | 0051 §4a (turn order); 0062 §1 (funding-sale gain) |
//! | **3c**    | PRE-fold | Component-emitted `Action::RegisterCashflowStream`s — the L1 mirror of the 3b `Trade` seam. Synthesizes run-time-decided, path-dependent income/expense streams (annuity payout level, disability benefit/premium) that can't be pre-baked into the plan log, folding them into the live `cashflow_state` this turn so the withdrawal decision + income credit + scorer/tax re-projection all see them. | 0057 (+ b4su amendment)     |
//! | **3d**    | PRE-fold | Path-realized annuity emission. Registers any annuity bought this turn (anchoring `P(t*)`, emitting year 0) and lays down each active annuity's anniversary year-segment, deflated by the PATH-REALIZED cumulative price level `P` (not the registration's mean π̄ — the bug 0061 fixes). Folds into `cashflow_state` like 3c so the income credits this turn's fold. | 0061 part 1                 |
//! | **3 (fold)** | —    | `fold_portfolio` grows the sleeves and applies income/withdrawal/return; the dollar-level cashflow lands on the sleeves here (NOT a realization sub-phase, listed for ordering context). | 0043 §5                     |
//! | **4a**    | POST-fold | Net-flow realization — the SINGLE per-account-per-turn realization site, reading the grown sleeves (which now carry embedded gain). Nets the turn's withdrawal against the rebalance target and realizes the residual on the sold sleeve; emits `Sell` + LTCG/STCG `IncomeObserved` + drains lots. Replaces the old pre-fold `realize_withdrawals` so the two channels can't double-count. SKIPPED on the last-death turn (9zk.70: the deemed disposition is the sole terminal realization, keeping debit == report). | 0043 §4 (+ §6 band/cadence) |
//! | **4b-pre**| POST-fold | Exogenous CREDITS (life-insurance death benefit). A pure dollar inflow (tax-free cash, no embedded gain → no lot op), run BEFORE the tax debit for determinism (commutative on the scalar balance). Correct on the last-death turn where lot-sell is suppressed. | 0058 (+ 0051 §4 credit-before-debit) |
//! | **4b**    | POST-fold | Exogenous DEBITS — settle any tax owed (TaxPaid + balance debit + lot-sell drain). Runs AFTER the fold so the strategy's frictionless wealth math is unaffected. Lot-sell re-realization is suppressed on the last-death turn (9zk.70) so the report can't double-count against the deemed disposition. | 0051 §4                     |
//!
//! Every realization sub-phase is a NO-OP on a frictionless path (no `Trade`,
//! no registration, no annuity, no exogenous debit/credit), so the goldens
//! and Layer-1 parity fixtures stay byte-identical.
//!
//! Two constructors:
//!   - `MCRunner::new(chain, turns)` for `MCRunner<C, NoStrategy>` —
//!     backwards-compatible with single-sampler use; emits no actions.
//!   - `MCRunner::with_strategy(chain, strategy, turns)` for arbitrary
//!     `Strategy` impls.
//!
//! A `SamplerChain` may be a single `Sampler` (via the blanket impl in
//! `sampler_chain.rs`) or a hand-written named struct composing multiple
//! samplers (see ADR 0005 + `sampler_chain.rs`).

pub mod checkpoint;
mod session;
mod tax_payments;
pub use session::PathSession;

use crate::action::materialize;
use crate::action_rewriter::{ActionRewriter, IdentityRewriter};
use crate::household_state::HouseholdSnapshot;
use crate::portfolio_state::PortfolioState;
use crate::sampler_chain::SamplerChain;
use crate::strategy::{NoStrategy, Strategy};
use crate::tax_state::TaxState;
use crate::view::{PriceLevelSeries, SimView, extend_price_level_with_expected_tail};
use crate::withdrawal_sourcing::{TrailingEquityWindow, WithdrawalSourcing};
use cashflow::CashflowState;
use cashflow::schedule::YearMonth;
use domain::id::{AccountId, EventId, MemberId};
use domain::time::{TimeRange, Timestamp};
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use market::MarketState;
use preference::PreferenceSnapshot;
use std::collections::BTreeMap;

/// Mint a per-path-deterministic [`EventId`] and bump the path's event
/// counter. Shared by the realization / distribution / debit emitters (each
/// previously defined an identical copy as a local fn).
fn next_event_id(seed: u64, counter: &mut u64) -> EventId {
    let id = EventId::from_path_local(seed, *counter);
    *counter += 1;
    id
}

/// Result of `MCRunner::run_path` — the materialized path log plus the
/// final portfolio state at the end of the path. Scoring reads both: current
/// custody and tax journals belong to the live state, while cashflow and
/// household observations remain in the log. `forensic_sales` declares whether
/// the log also contains each simulated per-lot sale.
#[derive(Debug)]
pub struct PathResult {
    /// False when simulated per-lot sales were omitted from the event log.
    /// Live custody and tax journals remain authoritative in that mode; the
    /// event log must not be used as a complete transaction audit.
    pub forensic_sales: bool,
    pub currency: Option<crate::currency_accounting::CurrencyPath>,
    pub log: EventLog,
    pub portfolio_state: PortfolioState,
    /// Per-month realized cumulative price level `P(m)` accumulated over the
    /// lived path (`P(0)=1`, compounding each turn's realized inflation; see
    /// `runner.rs` ~L376). This is purely ADDITIVE — it exposes internal state
    /// the runner already builds for the strategy/scoring views (ADR 0064), so
    /// no behavior changes and goldens stay byte-identical. Consumers that read
    /// This is the CLOSING asset-price history. Cashflow occurs before growth:
    /// nominal income in month m is deflated by the preceding month's closing
    /// level (one at the horizon opening), as in `CashflowView`. Transaction
    /// receipts retain their own source valuation and need no month lookup.
    pub realized_price_level_by_month: BTreeMap<YearMonth, rust_decimal::Decimal>,
}

/// A runner-owned cash buffer sleeve (ADR 0087). A currency-tagged cash position
/// that income credits up to `target`, that consumption and the annual tax
/// settlement draw from before any portfolio sale, and that the rebalancer
/// reserves off the top. `None` (the default) ⇒ no cash position is held: income
/// reconciles straight into equity/bond exactly as before, so goldens + Layer-1
/// parity stay byte-identical (the migration-safe `N=0` identity).
#[derive(Debug, Clone, Copy, serde::Serialize)]
pub struct CashBufferConfig {
    /// Buffer target in USD numéraire. Resolved by the caller from the config's
    /// `N months × monthly essential spend` (the blunt static form, ADR 0087).
    pub target: f64,
    /// Holding currency of the buffer. Always `Usd` (the numéraire) — the scorer
    /// rejects a `Cad` buffer (ADR 0087 / fy0eem: liability-currency matching was
    /// tested and deprecated, USD dominated CAD 8/0).
    pub currency: domain::currency::CurrencyFacet,
}

pub struct MCRunner<C: SamplerChain, St: Strategy> {
    sell_emission: SellEmission,
    currency_policy: Option<crate::currency_accounting::CurrencyPolicy>,
    chain: C,
    strategy: St,
    turns: Vec<Timestamp>,
    initial_portfolio_state: PortfolioState,
    /// Runner-owned cash buffer sleeve (ADR 0087, tk 2hywhh). `None` ⇒ no buffer
    /// (byte-identical to the pre-buffer model); `Some` ⇒ income credits the
    /// buffer up to its target and the tax settlement is paid from it instead of
    /// by selling appreciated lots (rtc6sq channel B).
    cash_buffer: Option<CashBufferConfig>,
    /// Rebalance tolerance band (ADR 0043 §6) — drift below this fraction of
    /// post-flow account value is NOT realized. Default `0.0` =
    /// continuous-to-target (the golden/frictionless default; realize on any
    /// drift, preserving Phase-3 + byte-identical goldens). ~0.05 is the
    /// realistic planning setting.
    rebalance_band: f64,
    /// Rebalance cadence in months (ADR 0043 §6) — the net-flow REBALANCE
    /// realization fires at most once per this many months per account.
    /// Default `1` = monthly (every turn), preserving Phase-3 + goldens; `12`
    /// = annual (the "5/25"-style real-practice setting). Does NOT gate the
    /// withdrawal realization or the dollar debit, only the rebalance turnover.
    rebalance_cadence_months: u32,
    /// Which sleeve funds each turn's net draw, and whether the post-fold
    /// rebalance fires (tk mj9r9k). The default
    /// [`WithdrawalSourcing::ProRata`] is the pre-Estrada model, so every
    /// golden / Layer-1 parity fixture stays byte-identical.
    withdrawal_sourcing: WithdrawalSourcing,
    /// Months-from-`horizon.start_at` at which to emit a
    /// `PortfolioEvent::BalanceObserved` net-worth snapshot (ADR 0061).
    /// DEFAULT empty ⇒ no snapshot event is ever emitted ⇒ logs and goldens
    /// are byte-identical. Configured (e.g. `{month(Oct 2040)}`) so scoring
    /// can read net worth at a fixed calendar checkpoint without
    /// reconstructing it from the log (market-return compounding is not
    /// event-sourced).
    snapshot_months: std::collections::BTreeSet<u32>,
    /// Turn-end long-term lot coalescing (gnkw2b step 4d). DEFAULT `true` —
    /// every production path coalesces. `false` exists ONLY as the
    /// uncoalesced CONTROL ARM for the through-the-runner invariance gate
    /// (`crates/tax-optimize/tests/lot_coalescing_invariance.rs`); it is not
    /// a planning feature and nothing in production clears it. See
    /// [`Self::without_lot_coalescing`].
    coalesce_lots: bool,
    /// Per-year earned-income withholding-rate table (ADR 0079; tk `nqm89s`).
    /// `Some` ⇒ the per-turn and scoring cashflow views read income NET of
    /// earned-income tax (take-home pay), and the tax-aware settlement debits
    /// only `full_tax − withheld`. Built once by the TAX-AWARE caller from the
    /// plan's deterministic earned-income streams (path-independent) and
    /// attached via [`Self::with_withholding_rates`]. `None` (the default) ⇒ no
    /// withholding: frictionless / pre-tax runs stay byte-identical (the tax
    /// layer is opt-in, `project_frictionless_baseline_tax_as_layer`).
    withholding_rates: Option<std::collections::BTreeMap<i32, f64>>,
    /// Emit the tax-aware foreign-dividend layer (ADR 0098 inc3). `false` (the
    /// default) ⇒ the runner emits no `SYNTH_DIV_*` dividends and applies no
    /// holding-return reduction, so `V7Historical` and every pre-tax / tax-off
    /// run is byte-identical. Set ONLY by the tax-aware caller running the
    /// `MarketSpec::GlobalDeveloped` deck (the deck whose columns carry the six
    /// `SYNTH_DIV_*` legs); on any other deck those observations are absent and
    /// the per-turn emission is a no-op even when the flag is on.
    emit_foreign_dividends: bool,
    security_risk: Option<std::sync::Arc<crate::security_risk::SecurityRiskModel>>,
}

/// Constructor reserved for `MCRunner<C, NoStrategy>` — backwards-
/// compatible with single-sampler call sites that don't yet need a
/// strategy. Existing code calling `MCRunner::new(chain, turns)` resolves
/// to `MCRunner<C, NoStrategy>` and continues to work. Initial portfolio
/// state defaults to zero balance.
impl<C: SamplerChain> MCRunner<C, NoStrategy> {
    pub fn new(chain: C, turns: Vec<Timestamp>) -> Self {
        Self {
            chain,
            strategy: NoStrategy,
            sell_emission: SellEmission::Forensic,
            turns,
            initial_portfolio_state: PortfolioState::default(),
            rebalance_band: 0.0,
            rebalance_cadence_months: 1,
            withdrawal_sourcing: WithdrawalSourcing::default(),
            snapshot_months: std::collections::BTreeSet::new(),
            coalesce_lots: true,
            withholding_rates: None,
            cash_buffer: None,
            emit_foreign_dividends: false,
            security_risk: None,
            currency_policy: None,
        }
    }
}

impl<C: SamplerChain, St: Strategy> MCRunner<C, St> {
    /// Construct a runner with a strategy + zero initial portfolio state.
    /// Strategies that need a non-zero initial balance should use
    /// `with_strategy_and_portfolio` instead.
    pub fn with_strategy(chain: C, strategy: St, turns: Vec<Timestamp>) -> Self {
        Self::with_strategy_and_portfolio(chain, strategy, turns, PortfolioState::default())
    }

    /// Construct a runner with a strategy and an explicit initial
    /// portfolio state (balance + stock_fraction). Used by TpawStrategy
    /// runs that depend on a non-zero starting balance.
    pub fn with_strategy_and_portfolio(
        chain: C,
        strategy: St,
        turns: Vec<Timestamp>,
        initial_portfolio_state: PortfolioState,
    ) -> Self {
        Self {
            chain,
            strategy,
            sell_emission: SellEmission::Forensic,
            turns,
            initial_portfolio_state,
            rebalance_band: 0.0,
            rebalance_cadence_months: 1,
            withdrawal_sourcing: WithdrawalSourcing::default(),
            snapshot_months: std::collections::BTreeSet::new(),
            coalesce_lots: true,
            withholding_rates: None,
            cash_buffer: None,
            emit_foreign_dividends: false,
            security_risk: None,
            currency_policy: None,
        }
    }

    /// Opt in to the explicit nominal-FX / local-CAD budget contract. Requires
    /// contemporaneous US and CA contract CPI legs from the same market row.
    #[must_use]
    pub fn with_currency_policy(
        mut self,
        policy: crate::currency_accounting::CurrencyPolicy,
    ) -> Self {
        assert!(policy.valid(), "invalid currency policy");
        self.currency_policy = Some(policy);
        self
    }

    /// Omit simulated per-lot sale envelopes, retaining exact live custody,
    /// tax journals, income observations and every other event. Reserve the
    /// omitted event IDs so later actions, acquisitions and sampled worlds
    /// retain their forensic-run identities. Callers must not replay holdings
    /// from this incomplete trade log or supply components that read sale
    /// envelopes. The default remains the full forensic log.
    #[must_use]
    pub fn with_compact_trade_log(mut self) -> Self {
        self.sell_emission = SellEmission::Compact;
        self
    }

    /// Attach a validated paired security-return panel. The baseline and every
    /// candidate use the same model, seed, monthly row and subsequent policy.
    #[must_use]
    pub fn with_security_risk(
        mut self,
        model: std::sync::Arc<crate::security_risk::SecurityRiskModel>,
    ) -> Self {
        model.validate().expect("invalid security risk model");
        for account in self.initial_portfolio_state.accounts() {
            for lot in &account.1.equity.lots {
                assert!(
                    model.securities.contains_key(lot.symbol.as_str()),
                    "unmapped opening security"
                );
            }
            for symbol in account.1.equity.unheld_quotes.keys() {
                assert!(
                    model.securities.contains_key(symbol.as_str()),
                    "unmapped future purchase security"
                );
            }
        }
        self.security_risk = Some(model);
        self
    }

    /// Install explicit purchase instruments before any path/view is built.
    pub fn with_purchase_policies(
        mut self,
        policies: &std::collections::BTreeMap<
            AccountId,
            crate::portfolio_state::purchases::PurchasePolicy,
        >,
    ) -> Result<Self, &'static str> {
        if let Some(model) = &self.security_risk
            && policies
                .values()
                .flat_map(|p| p.equity.keys())
                .any(|s| !model.securities.contains_key(s.as_str()))
        {
            return Err("security risk lacks a declared future purchase instrument");
        }
        self.initial_portfolio_state
            .install_purchase_policies(policies)?;
        Ok(self)
    }

    /// Enable the tax-aware foreign-dividend layer (ADR 0098 inc3). Set ONLY by
    /// the tax-aware caller running the `MarketSpec::GlobalDeveloped` deck: each
    /// month the runner reads the deck's six `SYNTH_DIV_*` legs, emits the four
    /// dividend `IncomeObserved` taxable-income legs, reduces the equity holding
    /// by the gross dividend (no double-count, ADR 0098 §4), and routes the net
    /// cash to the buffer. The DEFAULT (`false`) emits nothing and reduces
    /// nothing, so `V7Historical` / pre-tax goldens are byte-identical.
    #[must_use]
    pub fn with_foreign_dividend_emission(mut self) -> Self {
        self.emit_foreign_dividends = true;
        self
    }

    /// Attach the per-year earned-income withholding-rate table (ADR 0079).
    /// Set by the tax-aware caller (the scorer): the per-turn and scoring
    /// cashflow views then read income net of earned-income tax, and the
    /// settlement rewriter is given the same table to debit only the
    /// investment-tax remainder. Frictionless / pre-tax runs leave it `None`
    /// (the default) and stay byte-identical.
    #[must_use]
    pub fn with_withholding_rates(mut self, rates: std::collections::BTreeMap<i32, f64>) -> Self {
        self.withholding_rates = Some(rates);
        self
    }

    /// TEST-ONLY CONTROL ARM (gnkw2b): disable the turn-end long-term lot
    /// coalescing (step 4d) so the through-the-runner invariance gate can
    /// compare a coalesced run against an uncoalesced run of the SAME path
    /// (same seed, same chain, same rewriter config). Production code must
    /// never call this — the uncoalesced ledger grows ~1–2 lots/account/turn
    /// and restores the O(turns²) tax-aware regression this design removes.
    /// Not a planning feature; deliberately not mirrored on `KernelRunner`
    /// (kernel↔oracle parity at default settings is the production gate).
    #[doc(hidden)]
    pub fn without_lot_coalescing(mut self) -> Self {
        self.coalesce_lots = false;
        self
    }

    /// Configure the months-from-horizon-start at which to emit a
    /// `PortfolioEvent::BalanceObserved` net-worth snapshot (ADR 0061). The
    /// DEFAULT (empty set) emits NO snapshot event, so logs/goldens stay
    /// byte-identical; pass `[month(Oct 2040)]` to record net worth at the
    /// `nw_cvar_oct_2040` checkpoint.
    pub fn with_snapshot_months(mut self, snapshot_months: impl IntoIterator<Item = u32>) -> Self {
        self.snapshot_months = snapshot_months.into_iter().collect();
        self
    }

    /// Set the net-flow rebalance policy (ADR 0043 §6): the tolerance `band`
    /// (fraction of post-flow account value below which drift is not realized)
    /// and the `cadence_months` (the rebalance realization fires at most once
    /// per this many months per account). The DEFAULT (band `0.0`, cadence `1`
    /// = monthly) reproduces Phase-3 continuous-to-target behavior so
    /// frictionless goldens stay byte-identical; `with_rebalance_policy(0.05,
    /// 12)` is the realistic planning-mode ("5/25"-style annual) calibration.
    ///
    /// A `cadence_months` of `0` is treated as `1` (monthly) so the policy is
    /// always well-defined.
    pub fn with_rebalance_policy(mut self, band: f64, cadence_months: u32) -> Self {
        self.rebalance_band = band;
        self.rebalance_cadence_months = cadence_months.max(1);
        self
    }

    /// Configure withdrawal sourcing (tk mj9r9k). The default
    /// [`WithdrawalSourcing::ProRata`] is the pre-Estrada model — both sleeves
    /// scale by the same factor and the rebalance gate is untouched — so every
    /// golden stays byte-identical unless a caller opts in.
    ///
    /// [`WithdrawalSourcing::EstradaT1`] additionally SUPPRESSES the post-fold
    /// rebalance realization on down-equity-year turns; that suppression is
    /// half the rule (see the module doc on
    /// [`crate::withdrawal_sourcing`]), not an optimization.
    pub fn with_withdrawal_sourcing(mut self, sourcing: WithdrawalSourcing) -> Self {
        self.withdrawal_sourcing = sourcing;
        self
    }

    pub fn with_lot_selection(
        mut self,
        policy: crate::lot_selection::LotSelection,
    ) -> Result<Self, &'static str> {
        self.initial_portfolio_state.install_lot_selection(policy)?;
        Ok(self)
    }

    /// Pin tax FX while leaving spending and asset valuation exposed to FX.
    pub fn with_tax_fx_pinned(mut self, pinned: bool) -> Self {
        self.initial_portfolio_state.set_tax_fx_pinned(pinned);
        self
    }

    /// Configure the runner-owned cash buffer sleeve (ADR 0087). `target` is the
    /// buffer size in USD numéraire (the caller resolves `N months × monthly
    /// essential spend`); `currency` is the holding currency. A `target <= 0`
    /// leaves the buffer off (the byte-identical `N=0` default), so callers can
    /// thread an unconditional config through and let `0` disable it.
    #[must_use]
    pub fn with_cash_buffer(
        mut self,
        target: f64,
        currency: domain::currency::CurrencyFacet,
    ) -> Self {
        self.cash_buffer = (target > 0.0).then_some(CashBufferConfig { target, currency });
        // Install the buffer's dedicated `Cash` account into the initial state
        // now (chained after `with_strategy_from_log`, so the state exists). The
        // per-path clone in `run_path_with_rewriter` carries it forward. A
        // non-positive target installs nothing ⇒ byte-identical `N=0` default.
        if let Some(cfg) = self.cash_buffer {
            self.initial_portfolio_state
                .install_cash_buffer(cfg.target, cfg.currency);
        }
        self
    }

    /// Construct a runner that derives its initial portfolio state from
    /// `prior_log` via the canonical [`portfolio::HoldingsProjection`].
    /// This is the v2.0.0-target sim-start path — production code should
    /// reach this once initial state lives in the event log alongside
    /// everything else (`AccountEvent::Opened` + `TradeEvent::Buy`
    /// bootstrap synthesized by `plan-loader` for canonical-household
    /// YAMLs; multi-account YAMLs supply their own opening events).
    ///
    /// The [`Self::with_strategy_and_portfolio`] constructor is retained
    /// as a back-compat shim for the migration window — strategy migrations
    /// (v2.0.0 Tasks 15-17) and existing CLI callers continue to use that
    /// path while this one is exercised and de-risked.
    pub fn with_strategy_from_log(
        chain: C,
        strategy: St,
        turns: Vec<Timestamp>,
        prior_log: &EventLog,
    ) -> Result<Self, portfolio::PortfolioError> {
        let initial = crate::opening_sales::initial_state(
            prior_log,
            turns.first().map(|at| at.date()),
            None,
        )?;
        Ok(Self::with_strategy_and_portfolio(
            chain, strategy, turns, initial,
        ))
    }

    /// Bind the executed pooled source book and history through the same
    /// initializer exposed to KernelRunner, before building any path/view.
    pub fn with_strategy_from_pooled_log(
        chain: C,
        strategy: St,
        turns: Vec<Timestamp>,
        prior_log: &EventLog,
        accounting: crate::opening_sales::PooledOpening,
    ) -> Result<Self, portfolio::PortfolioError> {
        let initial = crate::opening_sales::initial_state(
            prior_log,
            turns.first().map(|at| at.date()),
            Some(accounting),
        )?;
        Ok(Self::with_strategy_and_portfolio(
            chain, strategy, turns, initial,
        ))
    }

    /// Run one path. Returns the materialized log + final portfolio
    /// state. Deterministic in `(prior, seed)` given fixed
    /// `chain + strategy + turns + initial_portfolio_state`.
    ///
    /// Thin wrapper over [`Self::run_path_with_rewriter`] that supplies
    /// the no-op [`IdentityRewriter`] — preserves byte-identical output
    /// versus the pre-task-42 implementation (verified by all golden
    /// suites).
    pub fn run_path(&self, prior: &EventLog, seed: u64) -> PathResult {
        let mut rewriter = IdentityRewriter;
        self.run_path_with_rewriter(prior, seed, &mut rewriter)
    }

    /// Run one path, applying `rewriter` between strategy emissions
    /// and event-log materialization. Stateful rewriters (e.g. ones
    /// that fold prior-turn outputs into their internal state) take
    /// `&mut R` so they can mutate across turns of the same path.
    ///
    /// Sim is rewriter-agnostic; semantics (e.g. preserving a
    /// withdrawal's total dollar amount) are the rewriter's contract.
    /// Concrete tax-aware rewriters live in `tax-optimize`; sim never
    /// gains a dependency on `tax` or `tax-optimize`.
    pub fn run_path_with_rewriter<R: ActionRewriter>(
        &self,
        prior: &EventLog,
        seed: u64,
        rewriter: &mut R,
    ) -> PathResult {
        self.run_path_with_rewriter_and_state(prior, seed, rewriter)
            .0
    }

    /// Run the same accounting loop and retain the completed strategy state.
    /// Reference construction uses this to recover its observed decision
    /// inputs without a second simulation loop or process-global collectors.
    pub fn run_path_with_rewriter_and_state<R: ActionRewriter>(
        &self,
        prior: &EventLog,
        seed: u64,
        rewriter: &mut R,
    ) -> (PathResult, St::PathState) {
        self.begin_path_with_rewriter(prior, seed, rewriter)
            .finish()
    }

    /// Build the per-path mutable state (see [`PathCtx`]): the in-memory log
    /// clone, the live projections walked once from the prior log, the id /
    /// price-level / rebalance clocks, and the chain + strategy per-path
    /// states initialized through a full `SimView` — exactly the init block
    /// the loop always ran, extracted verbatim.
    fn init_path_ctx<'r>(
        &'r self,
        prior: &EventLog,
        seed: u64,
    ) -> PathCtx<'r, C::PathState, St::PathState> {
        let mut log = clone_in_memory(prior);
        // Per-path monotonic counter for cheap EventId stamping. Threaded
        // through samplers and `materialize` so the hot path avoids UUID v7's
        // entropy syscall (~4.5% of v1.0.4 profile per b6p task brief).
        // Local-path uniqueness suffices because path logs never merge.
        let mut event_id_counter: u64 = 0;

        // Rebalance policy + per-account months-since-last-rebalance clock
        // (ADR 0043 §6). The clock tracks how many turns have elapsed since
        // each account last realized rebalance turnover, so the realization
        // fires at most once per `cadence_months`. Local to the path (paths
        // never merge). Seeded lazily in `realize_net_flow` (start eligible:
        // an account's first eligible turn realizes immediately under any
        // cadence).
        let rebalance = RebalanceState::new(self.rebalance_band, self.rebalance_cadence_months);

        // Per-path cumulative price level `P` and active-annuity tracking (ADR
        // 0061 part 1). `P` starts at 1.0 and is multiplied by
        // `(1 + realized_monthly_inflation)` each turn (read from `market_state`
        // after the step-1 market fold), so it is the absolute price level from
        // sim start. `active_annuities` records each path-realized annuity payout
        // at its purchase turn (anchoring `P(t*)`) and the runner emits one
        // year-segment per anniversary, deflated by the PATH-REALIZED `P` rather
        // than the registration's mean π̄. With no annuity on the path
        // `active_annuities` stays empty — the lazy emission is never entered and
        // goldens stay byte-identical (the price level moves no events).
        let price_level: f64 = 1.0;
        // Per-month realized price level `P(m)` accumulated alongside `price_level`
        // (merrillfront-ia0j / ADR 0064). The runner hands the per-turn strategy
        // view a price-level series built from THIS map (realized behind) extended
        // with an expected-ahead tail — supplying it prebuilt keeps the strategy's
        // repeated per-month `cashflow()` calls O(1). Inserted once per turn from
        // the post-fold `price_level`; empty + unused on inflation-free fixtures
        // (no annuity, no SYNTH_INFLATION leg) so goldens stay byte-identical.
        let realized_price_levels: BTreeMap<YearMonth, rust_decimal::Decimal> = BTreeMap::new();
        let active_annuities: Vec<ActiveAnnuity> = Vec::new();

        // Live states maintained per path. Event-sourced states walk the
        // prior log once at path init; per-turn `fold` is O(1) per envelope.
        // Preferences aren't event-sourced — `PreferenceSnapshot::default()`
        // is empty until v1.1 wires a real producer. See Phase 2a design
        // D6 + ADR 0004 amendment, plus the Phase 3 task 5.5 amendment
        // adding `household_state` + `horizon`.
        let market_state = MarketState::from_log(&log);
        // The live per-path states the turn-step helpers mutate together
        // (see [`SimStates`]):
        // - `portfolio`: `PortfolioState` is no longer `Copy`
        //   post-merrillfront-3tw (it now owns a per-account `BTreeMap`);
        //   clone the initial state once per path. Cheap when accounts is
        //   small.
        // - `cashflow`: mutable now (v3.0.0) — the hazard samplers emit
        //   IN-PATH cashflow events (a stopped salary, a started EI / CPP-D
        //   stream) that `states.cashflow.fold` folds into the live schedule
        //   each turn, so `view.cashflow()` reflects mid-path income changes,
        //   not just the construction-time plan.
        // - `accounts`: account structure live state (a36 Task 2). Projected
        //   from the prior log so the runner can read each account's
        //   `tax_attribution` to find `SoleOwner(decedent)` accounts at a
        //   death, and folded forward as the runner emits
        //   `AccountEvent::Retitled` for spousal rollover. This is the
        //   least-invasive source for per-account attribution:
        //   `RuntimeAccount` on the portfolio carries `account_type` but NOT
        //   attribution, so a dedicated `AccountProjection` is maintained
        //   alongside it. Empty for the migration-shim constructors (no prior
        //   account events).
        let mut states = SimStates {
            accounts: events::project(&log, &portfolio::AccountProjection, None)
                .expect("account projection on prior log"),
            portfolio: self.initial_portfolio_state.clone(),
            cashflow: CashflowState::from_log(&log),
        };
        initialize_opening_acquisition_reversals(
            &mut states,
            &mut log,
            self.turns.first().copied(),
            seed,
            &mut event_id_counter,
        );
        states
            .portfolio
            .set_funding_policy(self.strategy.funding_policy());
        let preference_snapshot = PreferenceSnapshot::default();
        let household_state =
            HouseholdSnapshot::from_log(&log).expect("household projection on prior log");
        // Tax live state — stub for the v2.0.0 multi-account refactor
        // (merrillfront-3tw task 14). Empty until the v2.0.0 tax crate
        // lands and starts folding TaxableEvent envelopes.
        let tax_state = TaxState::default();
        let horizon = self.horizon();
        let currency = self
            .currency_policy
            .map(|policy| crate::currency_accounting::CurrencyClock::new(policy, &horizon));

        // Strategy actor stamped once per path — id() is stable for the
        // strategy instance, so we don't re-query each turn.
        let strategy_actor = Actor::System(SystemActor::Strategy(self.strategy.id()));
        // Runner-emitted system events (spousal rollover, a36 Task 2) are not
        // strategy decisions nor sampler facts — they're the runner reacting to
        // a mortality fact. Tag them with a stable system identifier.
        let runner_actor = Actor::System(SystemActor::Other("spousal-rollover".into()));
        // Net-worth snapshot events (ADR 0061) are a runner-emitted observation,
        // not a strategy decision nor a sampler fact. Tag with a stable id.
        let snapshot_actor = Actor::System(SystemActor::Other("net-worth-snapshot".into()));

        // 9q74: per-path incremental salary index. `live_salary_read` (the
        // disability/unemployment samplers' and DI policy's income seam)
        // advances its cursor lazily at read time, paying each envelope's
        // variant match + decode once per path instead of once per turn —
        // the per-call whole-log re-walk was 72.7% of tax-aware score CPU.
        let live_salary_index =
            std::cell::RefCell::new(crate::income_seam::LiveSalaryIndex::default());

        // chain state: init from full SimView (prior log + initial states).
        let chain_state = {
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
            .with_occurrence_prices(currency.as_ref().map(|clock| &clock.forecast))
            .with_live_salary_index(&live_salary_index)
            .with_withholding_rates(self.withholding_rates.as_ref());
            self.chain.init_path(&view, seed)
        };
        // strategy state: init from full SimView (TpawStrategy reads
        // initial balance + preferences + cashflow from view).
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
            .with_occurrence_prices(currency.as_ref().map(|clock| &clock.forecast))
            .with_live_salary_index(&live_salary_index)
            .with_withholding_rates(self.withholding_rates.as_ref());
            self.strategy.init_path(&view, seed)
        };

        PathCtx {
            currency,
            seed,
            security_rows: self.security_risk.as_ref().map(|model| {
                let months = self
                    .turns
                    .last()
                    .map_or(0, |last| last.months_since(horizon.start_at) + 1);
                model.sampled_rows(seed, months)
            }),
            log,
            states,
            market: market_state,
            household: household_state,
            tax: tax_state,
            preferences: preference_snapshot,
            horizon,
            event_id_counter,
            rebalance,
            trailing_equity: TrailingEquityWindow::new(),
            price_level,
            realized_price_levels,
            active_annuities,
            live_salary_index,
            chain_state,
            strategy_state,
            strategy_actor,
            runner_actor,
            snapshot_actor,
            withholding_rates: self.withholding_rates.as_ref(),
        }
    }

    /// Execute ONE turn of the oracle loop over the per-path context: sampler
    /// fire + world-fact folds, death handling, strategy act/rewrite/
    /// materialize, the pre-fold seams, the portfolio fold, and the post-fold
    /// settlement — the same phases, in the same order, the monolithic loop
    /// body always ran (see the realization phase map in the module docs).
    /// Returns `Break` when the path ends at the last death (step 5).
    fn step_turn<R: ActionRewriter>(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        rewriter: &mut R,
        t: Timestamp,
    ) -> std::ops::ControlFlow<()> {
        close_canadian_windows_before_turn(
            &mut p.states.portfolio,
            rewriter.canadian_loss_policy(),
            &mut EmitCtx {
                log: &mut p.log,
                t,
                actor: &p.runner_actor,
                seed: p.seed,
                event_id_counter: &mut p.event_id_counter,
            },
        );
        // 1. Sampler chain emits world facts; fold them into the live states
        //    (+ the per-turn price-level / FX accrual).
        p.states.portfolio.advance_funding_date(t.date());
        let deceased_this_turn = self.fire_and_fold_samplers(p, t);

        // Death handling at this turn (a36): spousal rollover + J&S-100
        // survivor re-registration at a non-last death, deemed
        // disposition at the last — see `handle_deaths_at_turn`.
        {
            let mut ctx = EmitCtx {
                log: &mut p.log,
                t,
                actor: &p.runner_actor,
                seed: p.seed,
                event_id_counter: &mut p.event_id_counter,
            };
            handle_deaths_at_turn(
                &deceased_this_turn,
                &p.household,
                &p.active_annuities,
                &mut p.states,
                &mut ctx,
            );
        }

        // Price-level series the strategy view receives this turn
        // (merrillfront-ia0j / ADR 0064, nwn7-gated — see
        // `turn_price_level_series`). π̄ is any active nominal annuity's
        // registration `expected_inflation_annual` — the policy's expected
        // inflation, stamped from the bootstrap's
        // `historical_mean_inflation` SSOT at purchase; `0.0` (flat tail)
        // until an annuity registers (step 3d) and on inflation-free
        // fixtures. The annuities share the calibration π̄, so the first
        // active one suffices. π̄ captured at TURN START
        // (pre-materialization): an annuity purchased THIS turn (step 3d)
        // must not retroactively change the tail this turn's views
        // compound at — the pre-nwn7 code built the series once here, so
        // both the act and fold views saw the turn-start π̄.
        let pi_annual_turn_start = p
            .active_annuities
            .first()
            .map(|a| a.reg.expected_inflation_annual)
            .unwrap_or(0.0);
        let (price_level_series, series_gated_empty) = turn_price_level_series(
            &p.realized_price_levels,
            &p.states.cashflow,
            pi_annual_turn_start,
            &p.horizon,
            rewriter.needs_cashflow_prices(),
        );

        // 2/2b/2c. Strategy act + action rewrite + charitable-gift tag.
        let actions = self.decide_actions(p, rewriter, &price_level_series, t);

        // 3. Materialize actions into the log.
        for action in &actions {
            let env = materialize(
                action,
                t,
                p.strategy_actor.clone(),
                p.seed,
                &mut p.event_id_counter,
            );
            p.log.append(env).expect("in-memory append is infallible");
        }

        // Is THIS the last-death turn (someone died this turn AND the
        // household is now fully deceased)? `deceased_this_turn` is
        // collected at step 1 and the death is already folded into
        // `p.household`. Computed HERE — before step 3b — because 3b
        // gates its realization on it (zk8k); steps 4a/4b and the
        // step-5 break reuse the same binding below.
        let is_last_death_turn =
            !deceased_this_turn.is_empty() && p.household.n_alive_members() == 0;

        // 3b–3d. The pre-fold action seams (component trades, cashflow
        // registrations / stops / modifications, annuity registration).
        self.apply_pre_fold_actions(p, &actions, is_last_death_turn, t);

        // nwn7 gate re-check: the fold view below must carry the REAL
        // series if step 3d registered an annuity this turn.
        let price_level_series = recheck_turn_price_level_series(
            price_level_series,
            series_gated_empty,
            &p.realized_price_levels,
            &p.states.cashflow,
            pi_annual_turn_start,
            &p.horizon,
        );

        // 4. Strategy folds its emissions into the portfolio state.
        self.fold_strategy_portfolio(p, &actions, &price_level_series, t);

        // `is_last_death_turn` was computed above (before step 3b — zk8k);
        // it gates step 4a below, `realize_drains` at 4b, and the step-5
        // break.

        // 4a–4c. Post-fold settlement: net-flow realization, exogenous
        // credits/debits, the dividend / housing layers, and the net-worth
        // snapshot.
        self.apply_post_fold_settlement(p, &actions, is_last_death_turn, t);

        // 5. ADR 0048: death is the first hazard — the cashflow projection
        //    gates consumption on member-state. When the LAST death lands
        //    this turn (someone died this turn AND the household is now fully
        //    deceased) there is no member left to drive any flow, so the path
        //    ends HERE — after this turn's full processing (the death turn's
        //    a36 deemed-disposition realization + terminal-tax settlement
        //    have already fired above). Breaking here means no phantom
        //    post-death consumption drains the estate and no post-death
        //    market growth inflates it: terminal wealth == the death-turn
        //    (post-tax) estate, which the scorer reads directly.
        //    Disability/unemployment (v3.0.0) slot into the same
        //    member-state seam without re-touching this loop.
        //
        //    Gated on a death-THIS-turn so a sampler-only path over a
        //    household that was never populated (no `Founded`/`Birthed`,
        //    `n_alive == 0` from the start — Phase 1d.3 / market-scrape
        //    runs) iterates its full horizon as before.
        if is_last_death_turn {
            return std::ops::ControlFlow::Break(());
        }

        // 4d. Lot-ledger housekeeping: merge adjacent equivalent tax cohorts
        //     outside the replacement window. Distinct costs, ownership and
        //     holding histories remain distinct; this does not bound lot count.
        //     Values/balances/events are untouched. Placed AFTER the
        //     last-death break — the terminal turn never pays for a merge
        //     nothing will read — and at the IDENTICAL position in the
        //     kernel loop, so parity holds by construction: between this
        //     turn's last lot write (`apply_exogenous_debits`) and turn
        //     t+1's first lot read, nothing touches lots.
        //     `coalesce_lots` is true on every production path; false
        //     only in the invariance gate's control arm (see the field).
        if self.coalesce_lots {
            p.states.portfolio.coalesce_long_term_lots(t.date());
        }
        std::ops::ControlFlow::Continue(())
    }

    /// Step 1 of the turn: the sampler chain fires over a full `SimView`;
    /// this turn's emissions are appended to the log and folded into the
    /// live states (market / cashflow / household / accounts). Also accrues
    /// the per-path cumulative price level from THIS turn's realized
    /// inflation (ADR 0061 part 1 — `realized_monthly_inflation` returns 0.0
    /// when no `SYNTH_INFLATION` leg is present, so `P` holds flat on
    /// inflation-free fixtures) and drives the numéraire FX valuation (ADR
    /// 0068 §2/§3, sa3m): `set_cad_to_usd` from THIS turn's realized
    /// `SYNTH_CADUSD` level, set BEFORE `fold_portfolio` so the strategy
    /// reads `total_balance()` in the correct numéraire this turn (parity /
    /// USD-only ⇒ no-op ⇒ byte-identical). Returns the members who died
    /// this turn (collected before the household fold below lands the
    /// death's effect on `n_alive_members()`).
    fn fire_and_fold_samplers(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        t: Timestamp,
    ) -> Vec<MemberId> {
        // Scoped block releases the view's borrow on the log before we
        // mutate it.
        let prev_len = p.log.len();
        let events = {
            let view = SimView::new(
                &p.log,
                &p.states.portfolio,
                &p.market,
                &p.states.cashflow,
                &p.preferences,
                &p.household,
                &p.tax,
                &p.horizon,
            )
            .with_occurrence_prices(p.currency.as_ref().map(|clock| &clock.forecast))
            .with_live_salary_index(&p.live_salary_index)
            .with_withholding_rates(p.withholding_rates);
            self.chain.fire(
                &view,
                &mut p.chain_state,
                t,
                p.seed,
                &mut p.event_id_counter,
            )
        };
        for env in events {
            p.log.append(env).expect("in-memory append is infallible");
        }

        // Fold this turn's sampler emissions into the live states.
        // `states.cashflow.fold` (v3.0.0) keeps the live cashflow schedule
        // current with in-path emissions — a hazard sampler's stopped
        // salary / started EI / CPP-D stream — so `view.cashflow()` reads
        // the post-emission schedule, not just the construction-time plan.
        // `household.fold` drops a deceased member from
        // `n_alive_members()` mid-path. Preferences are not event-sourced
        // (see preference crate docs).
        let mut deceased_this_turn: Vec<MemberId> = Vec::new();
        for env in p.log.iter().skip(prev_len) {
            p.market.fold(env);
            p.states.cashflow.fold(env);
            if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                if let Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) =
                    plan::codec::household::decode(env)
                {
                    deceased_this_turn.push(member);
                }
            }
            p.household
                .fold(env)
                .expect("household projection on sampler-emitted envelope");
            events::Projection::apply(&portfolio::AccountProjection, &mut p.states.accounts, env)
                .expect("account projection on sampler-emitted envelope");
        }

        // Accumulate the per-path cumulative price level from THIS turn's
        // realized inflation, then record this turn's realized P(m) for the
        // price-level series the strategy view receives (ADR 0064). `t` is
        // this turn's month. Always cheap, emits no events.
        let opening_us_price = p.price_level;
        let level = crate::inflation::advance_price_level(
            &mut p.price_level,
            realized_monthly_inflation(&p.market),
        );
        p.realized_price_levels
            .insert(YearMonth::from_date(t.date()), level);
        if let Some(clock) = &mut p.currency {
            assert_eq!(
                p.states.portfolio.basis_price_level(),
                opening_us_price,
                "currency and portfolio opening clocks differ"
            );
            clock
                .observe(
                    &p.market.projection,
                    t,
                    &p.horizon,
                    opening_us_price,
                    p.price_level,
                )
                .expect("invalid nominal currency observations");
        }

        // Numéraire-aware portfolio valuation (see fn docs).
        p.states
            .portfolio
            .set_cad_to_usd(realized_cad_to_usd_rate(&p.market));

        // Withdrawal sourcing (tk mj9r9k). Record THIS turn's equity-leg
        // return, then install the sleeve priority the fold will use. Ordered
        // here, alongside `set_cad_to_usd`, because both are runner-supplied
        // live state the strategy's `fold_portfolio` reads immediately after.
        // Under the default `ProRata` the pushed window is never consulted and
        // the priority is always `ProRata`, so this whole block is a no-op on
        // every existing arm.
        p.trailing_equity
            .push(realized_monthly_equity_return(&p.market));
        p.states
            .portfolio
            .set_sleeve_priority(self.withdrawal_sourcing.priority(&p.trailing_equity));

        deceased_this_turn
    }

    /// Steps 2/2b/2c of the turn.
    ///
    /// 2. Strategy reads accumulated log + live states; emits Actions.
    ///
    /// 2b. Apply the caller-supplied action rewriter. With the default
    ///     `IdentityRewriter` this is a pass-through — the original `actions`
    ///     vec is returned unchanged and downstream materialization is
    ///     byte-identical (verified by all golden suites). Non-identity
    ///     rewriters (e.g. `tax-optimize`'s `SequencerRewriter`) may rewrite
    ///     per-account attribution on `Action::Withdrawal` between strategy
    ///     emission and materialization. NB the rewrite view deliberately
    ///     carries NO price-level series (as before).
    ///
    /// 2c (ADR 0094). Tag the funded in-kind charitable gift on the
    ///     withdrawal. Donations are flexible expense streams marked
    ///     `TaxFacet::CharitableContribution` and sit at the BOTTOM of the
    ///     flex priority order, so the funded gift is the residual of this
    ///     turn's `flexible` spend after non-charitable flex demand:
    ///     `clamp(flexible − non_charitable_flex_demand, 0, charitable_demand)`.
    ///     Parameter-free; reads the LIVE schedule. Set AFTER the rewriter
    ///     so a decision-rebuilding sequencer can't clobber it. With no
    ///     charitable-tagged stream this is 0 → byte-identical realization.
    fn decide_actions<R: ActionRewriter>(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        rewriter: &mut R,
        price_level_series: &Option<PriceLevelSeries>,
        t: Timestamp,
    ) -> Vec<crate::action::Action> {
        // The downstream tax authority projects before spending is decided.
        // Clear an absent observation rather than retaining a stale reserve.
        p.tax.forecast = rewriter.project_tax(
            &p.view().with_price_level_series(price_level_series.clone()),
            t,
        );
        // 2. Strategy act.
        let actions = {
            let view = p.view().with_price_level_series(price_level_series.clone());
            self.strategy.act(&view, &p.strategy_state, t, p.seed)
        };

        // 2b. Action rewriter.
        let mut actions = {
            let view = p.view().with_price_level_series(price_level_series.clone());
            rewriter.rewrite(actions, &view, t)
        };

        // 2c. Charitable-gift tag.
        {
            let view = p.view().with_price_level_series(price_level_series.clone());
            let cf = view.cashflow();
            let win = cashflow::MfnWindow::from_origin(YearMonth::from_date(t.date()), 1);
            let charitable_demand = cf.sum_by_mfn(win, |f| f.is_charitable_inkind())[0];
            if charitable_demand > 0.0 {
                let total_flex = cf.flex_per_month(win)[0];
                let non_charitable = (total_flex - charitable_demand).max(0.0);
                for action in &mut actions {
                    if let crate::action::Action::Withdrawal(wd) = action {
                        let funded_flex = wd.flexible.to_f64_lossy();
                        let funded_charitable =
                            (funded_flex - non_charitable).clamp(0.0, charitable_demand);
                        wd.charitable_inkind =
                            domain::currency::Currency::from_f64(funded_charitable);
                    }
                }
            }
        }
        actions
    }

    /// Steps 3b–3d of the turn — the PRE-fold action seams, all stamped with
    /// the strategy actor.
    ///
    /// 3b (ADR 0051 step 4a). Component-emitted pre-fold `Action::Trade`s —
    ///    portfolio conversions that move realized wealth OUT of the
    ///    investable portfolio BEFORE the income/withdrawal/return fold, so
    ///    the strategy's wealth math at THIS turn (the fold reads
    ///    `prior.total_balance()`) and every later turn sees the reduced
    ///    balance. First consumer: the annuity premium at `t*`
    ///    (merrillfront-n7b). n4fo / ADR 0062 §1: the funding sale realizes a
    ///    taxable capital gain like any in-fold rebalance/withdrawal sale.
    ///    zk8k: on the LAST-DEATH turn the realization is SUPPRESSED,
    ///    mirroring steps 4a/4b (9zk.70) — the step-1 deemed disposition
    ///    already realized every taxable lot at FMV and the terminal
    ///    settlement ran at 2b, so a 3b realization would be invisible to the
    ///    debit but re-folded by `path_tax_totals` (report > debit). The
    ///    DOLLAR debit still applies, so a component fold that credits the
    ///    sale's destination this turn stays conservation-consistent —
    ///    skipping the whole step would MINT the credited leg.
    ///
    /// 3c (ADR 0057 + b4su). Component-emitted
    ///    `Action::RegisterCashflowStream`s — the L1 mirror of the 3b `Trade`
    ///    seam. A path-dependent L1 stream (the annuity payout, the DI
    ///    benefit/premium) cannot be pre-baked into the plan log; the runner
    ///    synthesizes the `Recurring{Income,Expense}Started` events, folds
    ///    them into the LIVE cashflow state THIS turn (so
    ///    `net_income_at_mfn` / `essential_per_month` reflect the stream —
    ///    both the withdrawal decision and the `AccountFold.income` credit),
    ///    AND appends them to the log (so the scorer's re-projection + the
    ///    tax projection see them).
    ///
    /// 3c-stop (mlmh / ADR 0095). `Action::StopCashflowStream`s — the
    ///    on-schedule stop verb, AFTER the registrations for THIS turn so a
    ///    degenerate same-turn start-then-stop is well-ordered (start lays
    ///    the stream down, stop truncates it to a net-zero forward window).
    ///    The DI benefit fires this on the actual recovery turn (the
    ///    recovery date never enters the forward registration — no
    ///    clairvoyance).
    ///
    /// 3c.2 (ADR 0074 inc6). Re-strike verb: the housing overlay's
    ///    imputed-rent dividend mirrors the (forced-move re-struck)
    ///    universal-rent debit so the owner stays net-hedged. After
    ///    registrations/stops so a same-turn register-then-modify is
    ///    well-ordered.
    ///
    /// 3d (ADR 0061 part 1). Path-realized annuity emission: registers any
    ///    annuity bought THIS turn (anchoring `P(t*)`, emitting year 0) and
    ///    lays down the year-segment for any active annuity hitting its
    ///    anniversary, deflated by the PATH-REALIZED cumulative price level
    ///    `P` rather than the registration's mean π̄ (the bug ADR 0061
    ///    fixes). Folds into the live cashflow state + appends to the log,
    ///    exactly like 3c, so the income credits this turn's fold.
    ///
    /// Every seam is a no-op without its action, so goldens stay
    /// byte-identical (the same golden-safety bar `realize_net_flow` /
    /// `apply_exogenous_debits` meet).
    fn apply_pre_fold_actions(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        actions: &[crate::action::Action],
        is_last_death_turn: bool,
        t: Timestamp,
    ) {
        let mut ctx = EmitCtx {
            log: &mut p.log,
            t,
            actor: &p.strategy_actor,
            seed: p.seed,
            event_id_counter: &mut p.event_id_counter,
        };
        // 3b. Pre-fold trades (realization suppressed on the last-death turn).
        apply_pre_fold_trades(
            !is_last_death_turn,
            self.sell_emission,
            actions,
            &mut p.states,
            &mut ctx,
        );
        // 3c. Cashflow-stream registrations.
        apply_cashflow_registrations(actions, &mut p.states.cashflow, &mut ctx);
        // 3c-stop. On-schedule stream stops.
        apply_cashflow_stops(actions, &mut p.states.cashflow, &mut ctx);
        // 3c.2. Stream re-strikes.
        apply_cashflow_modifications(actions, &mut p.states.cashflow, &mut ctx);
        // 3d. Path-realized annuity registration + eager nominal stream.
        register_and_emit_annuity_segments(
            actions,
            &mut p.active_annuities,
            &p.household,
            &mut p.states.cashflow,
            &mut ctx,
        );
    }

    /// Step 4 of the turn: the strategy folds its emissions into the
    /// portfolio state. `PortfolioState` is not `Copy` (BTreeMap inside), and
    /// the `SimView` holds a `&` to it for the strategy to read, so we clone
    /// the prior before handing ownership to `fold_portfolio`. The fold view
    /// carries the SAME price-level series as the strategy-act view (ADR
    /// 0064): the realized-balance income credit reads the SAME
    /// `net_income_at_mfn` accessor, so its view must carry the same series
    /// (the "one read" invariant).
    fn fold_strategy_portfolio(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        actions: &[crate::action::Action],
        price_level_series: &Option<PriceLevelSeries>,
        t: Timestamp,
    ) {
        p.states.portfolio = {
            p.states.portfolio.begin_consumption_fold(actions);
            let prior = p.states.portfolio.clone();
            let view = p.view().with_price_level_series(price_level_series.clone());
            self.strategy
                .fold_portfolio(prior, &p.strategy_state, actions, &view, t)
        };
        if let Some(model) = &self.security_risk {
            let first = YearMonth::from_date(p.horizon.start_at.date());
            let now = YearMonth::from_date(t.date());
            let month = (now.year() - first.year()) as usize * 12 + now.month() as usize
                - first.month() as usize;
            let factors =
                model.factors_at(p.security_rows.as_ref().expect("bound residual rows")[month]);
            p.states.portfolio.apply_security_returns(&factors);
        }
    }

    /// Steps 4a–4c of the turn — the POST-fold settlement.
    ///
    /// 4a. Net-flow realization (ADR 0043 §4) — the SINGLE realization site
    ///     per account per turn. Emits the fold's pre-debit consumption-sale
    ///     receipts, then reads the remaining grown sleeves for rebalance
    ///     turnover (ADR 0041); the rebalance leg is balance-neutral. 9zk.70: SKIPPED on the last-death turn — the
    ///     step-1 deemed disposition is the sole terminal realization, so
    ///     debit == report STRUCTURALLY (any 4a/4b lot re-realization would
    ///     be invisible to the settlement debit but re-folded by
    ///     `path_tax_totals` and taxed a second time). The step-4b TaxPaid
    ///     obligation + dollar debit still fire; terminal wealth (the
    ///     post-fold `total_balance()`) is unaffected.
    ///
    /// 4b-pre. Exogenous CREDITS (zrxu, ADR 0058) — the life-insurance death
    ///     benefit, BEFORE the tax debit (ADR 0051 §4, for determinism;
    ///     commutative on the scalar balance). A PURE dollar inflow, no lot
    ///     realization, so it is correct on the last-death turn.
    ///
    /// 4b. Exogenous DEBITS (merrillfront-0me) — the tax settlement. After
    ///     the fold so the strategy's frictionless wealth math is unaffected;
    ///     lot re-realization suppressed on the last-death turn (9zk.70).
    ///
    /// 4b.7. Foreign-dividend layer (ADR 0098 inc3) — tax-aware
    ///     `GlobalDeveloped` deck only (`emit_foreign_dividends`, default
    ///     off ⇒ strict no-op elsewhere).
    ///
    /// 4b.5 / 4b.6. Housing position (ADR 0074 Decision 3) + US §121-net
    ///     principal-residence sale gain (ADR 0074 inc5).
    ///
    /// 4c. Net-worth snapshot (ADR 0061), post-debit, stamped with the
    ///     snapshot actor.
    fn apply_post_fold_settlement(
        &self,
        p: &mut PathCtx<'_, C::PathState, St::PathState>,
        actions: &[crate::action::Action],
        is_last_death_turn: bool,
        t: Timestamp,
    ) {
        // Live per-account owner map (9zk.67): resolve owners from the
        // CURRENT account state so a retitled (rolled-over) account
        // attributes its realized gains to the surviving owner, not the
        // deceased. The frozen construction-time map would mis-attribute
        // every survivor-phase realization back to the dead member.
        let live_owners: BTreeMap<AccountId, MemberId> = p
            .states
            .accounts
            .iter()
            .filter_map(|(id, acct)| resolve_owner(acct).map(|o| (*id, o)))
            .collect();
        let mut ctx = EmitCtx {
            log: &mut p.log,
            t,
            actor: &p.strategy_actor,
            seed: p.seed,
            event_id_counter: &mut p.event_id_counter,
        };
        emit_investment_income(&mut p.states.portfolio, &mut ctx, &live_owners);
        // 4a. Net-flow realization (skipped on the last-death turn, 9zk.70).
        if !is_last_death_turn {
            realize_net_flow(
                &mut p.rebalance,
                self.withdrawal_sourcing.skips_rebalance(&p.trailing_equity),
                self.sell_emission,
                actions,
                &mut p.states.portfolio,
                &mut ctx,
                &live_owners,
                self.turns.first() == Some(&t),
            );
        }

        // Only the completed account fold can supply a housing receipt. It
        // classifies cash already funded; recording it performs no cash move.
        if let Some(receipt) = p.states.portfolio.housing_receipt.take() {
            assert!(
                !actions.iter().any(|a| matches!(
                    a,
                    crate::action::Action::SetHousingPosition { .. }
                        | crate::action::Action::ExogenousCredit {
                            kind: crate::action::ExogenousCreditKind::HomeSaleProceeds,
                            ..
                        }
                )),
                "native housing cannot also use legacy position/sale actions"
            );
            for assessed in &receipt.sale_tax {
                append_home_sale_tax(
                    assessed.member,
                    domain::currency::Currency::from_f64(assessed.us_long_term_usd),
                    cashflow::TaxFacet::PrincipalResidenceGainUS,
                    receipt.valuation.map(|v| v.opening.accounting()),
                    &mut ctx,
                );
                // Existing US-only short-term facet: CA principal-residence
                // treatment stays exempt and this remains a tax-only observation.
                append_home_sale_tax(
                    assessed.member,
                    domain::currency::Currency::from_f64(assessed.us_short_term_usd),
                    cashflow::TaxFacet::RealizedSTCGUS,
                    receipt.valuation.map(|v| v.opening.accounting()),
                    &mut ctx,
                );
            }
            let id = ctx.next_event_id();
            let env = crate::housing_accounting::encode(&receipt, id, ctx.t, ctx.actor.clone());
            ctx.append(env);
        }

        // 4b-pre. Exogenous credits (proceeds land in the live portfolio,
        // which the scorer reads as the post-everything estate).
        apply_exogenous_credits(actions, &mut p.states.portfolio, &mut ctx);

        // 4b. Exogenous debits (TaxPaid + balance debit always fire; only
        // the lot-sell re-realization is gated).
        apply_exogenous_debits(
            !is_last_death_turn,
            self.sell_emission,
            actions,
            &mut p.states.portfolio,
            &mut ctx,
            &live_owners,
        );

        // Dividends belong to the monthly return step. The terminal turn
        // values the estate at its opening and skips that growth; posting a
        // dividend afterward would add income after the final tax assessment.
        if self.emit_foreign_dividends && !is_last_death_turn {
            emit_foreign_dividends(&p.market, &mut p.states.portfolio, &mut ctx, &live_owners);
        }

        // 4b.5. Housing position — BEFORE the snapshot + terminal-wealth
        // read so both count owned-home equity.
        apply_housing_position(actions, &mut p.states.portfolio);

        // 4b.6. Principal-residence sale gain.
        apply_home_sale_gain(actions, &mut ctx);

        // 4c. Net-worth snapshot, post-debit.
        let mut snapshot_ctx = EmitCtx {
            log: &mut p.log,
            t,
            actor: &p.snapshot_actor,
            seed: p.seed,
            event_id_counter: &mut p.event_id_counter,
        };
        emit_net_worth_snapshot(
            &self.snapshot_months,
            &p.states.portfolio,
            p.horizon.start_at,
            &mut snapshot_ctx,
        );
    }
}

/// Per-path mutable state for the oracle loop (`run_path_with_rewriter`),
/// grouped so [`MCRunner::step_turn`] and its phase methods take one `&mut`
/// instead of a dozen loop locals. Built once per path by
/// [`MCRunner::init_path_ctx`]; consumed into the [`PathResult`] at path end.
/// `CS` / `SS` are the chain's / strategy's per-path state types
/// (`SamplerChain::PathState` / `Strategy::PathState`).
struct PathCtx<'r, CS, SS> {
    /// Path seed (deterministic id minting + sampler draws).
    seed: u64,
    /// Same core bootstrap rows retained across all chunks of this path.
    security_rows: Option<Vec<u32>>,
    /// The materialized path log — an in-memory fork of the prior log.
    log: EventLog,
    /// The live account/portfolio/cashflow states (see [`SimStates`]).
    states: SimStates,
    /// Live market projection.
    market: MarketState,
    /// Live household snapshot.
    household: HouseholdSnapshot,
    /// Optional pre-decision projection supplied by the native tax authority.
    tax: TaxState,
    /// Preferences aren't event-sourced — empty until v1.1 wires a producer.
    preferences: PreferenceSnapshot,
    /// The run horizon (see [`MCRunner::horizon`]).
    horizon: TimeRange,
    /// Per-path monotonic counter for cheap `EventId` stamping. Threaded
    /// through samplers and `materialize` so the hot path avoids UUID v7's
    /// entropy syscall (~4.5% of v1.0.4 profile per b6p task brief).
    /// Local-path uniqueness suffices because path logs never merge.
    event_id_counter: u64,
    /// Rebalance policy + per-account cadence clock (ADR 0043 §6). Local to
    /// the path (paths never merge); seeded lazily in `realize_net_flow`
    /// (start eligible: an account's first eligible turn realizes
    /// immediately under any cadence).
    rebalance: RebalanceState,
    /// Rolling 12-month window of the equity leg's realized returns (tk
    /// mj9r9k). Local to the path, like every other clock here. Fed each turn
    /// AFTER the market fold, so the "trailing year" the sourcing rule tests
    /// includes the month being spent from — the household observes this
    /// month's return before it decides which sleeve to sell.
    trailing_equity: TrailingEquityWindow,
    /// Per-path cumulative price level `P` (ADR 0061 part 1): starts at 1.0,
    /// multiplied by `(1 + realized_monthly_inflation)` each turn, so it is
    /// the absolute price level from sim start.
    price_level: f64,
    currency: Option<crate::currency_accounting::CurrencyClock>,
    /// Per-month realized price level `P(m)` accumulated alongside
    /// `price_level` (merrillfront-ia0j / ADR 0064). The runner hands the
    /// per-turn strategy view a price-level series built from THIS map
    /// (realized behind) extended with an expected-ahead tail — supplying it
    /// prebuilt keeps the strategy's repeated per-month `cashflow()` calls
    /// O(1). Empty + unused on inflation-free fixtures so goldens stay
    /// byte-identical.
    realized_price_levels: BTreeMap<YearMonth, rust_decimal::Decimal>,
    /// Active-annuity tracking (ADR 0061 part 1): each path-realized annuity
    /// payout recorded at its purchase turn (anchoring `P(t*)`). With no
    /// annuity on the path this stays empty — the lazy emission is never
    /// entered and goldens stay byte-identical.
    active_annuities: Vec<ActiveAnnuity>,
    /// 9q74: per-path incremental salary index. `live_salary_read` (the
    /// disability/unemployment samplers' and DI policy's income seam)
    /// advances its cursor lazily at read time, paying each envelope's
    /// variant match + decode once per path instead of once per turn — the
    /// per-call whole-log re-walk was 72.7% of tax-aware score CPU.
    live_salary_index: std::cell::RefCell<crate::income_seam::LiveSalaryIndex>,
    /// Sampler-chain per-path state.
    chain_state: CS,
    /// Strategy per-path state (read-only after init).
    strategy_state: SS,
    /// Strategy actor stamped once per path — `id()` is stable for the
    /// strategy instance, so we don't re-query each turn.
    strategy_actor: Actor,
    /// Runner-emitted system events (spousal rollover, a36 Task 2) are not
    /// strategy decisions nor sampler facts — they're the runner reacting to
    /// a mortality fact. Tagged with a stable system identifier.
    runner_actor: Actor,
    /// Net-worth snapshot events (ADR 0061) are a runner-emitted
    /// observation. Tagged with a stable id.
    snapshot_actor: Actor,
    /// The runner's per-year earned-income withholding table (ADR 0079),
    /// attached to every view built from this context.
    withholding_rates: Option<&'r std::collections::BTreeMap<i32, f64>>,
}

impl<CS, SS> PathCtx<'_, CS, SS> {
    /// Full `SimView` over the path log + live states — the oracle's
    /// canonical per-turn read surface (strategy act, rewriter, charitable
    /// tag, portfolio fold). The sampler-fire site builds its view inline
    /// instead: it must borrow `chain_state` / `event_id_counter` mutably
    /// alongside the view, which a whole-struct `&self` borrow would forbid.
    fn view(&self) -> SimView<'_> {
        SimView::new(
            &self.log,
            &self.states.portfolio,
            &self.market,
            &self.states.cashflow,
            &self.preferences,
            &self.household,
            &self.tax,
            &self.horizon,
        )
        .with_occurrence_prices(self.currency.as_ref().map(|clock| &clock.forecast))
        .with_live_salary_index(&self.live_salary_index)
        .with_withholding_rates(self.withholding_rates)
    }
}

// ---------------------------------------------------------------------------
// Shared turn-step machinery (ADR 0073, kernel v2). The per-turn step helpers
// below are module-level functions so BOTH backends — `MCRunner`'s
// event-sourced loop and `KernelRunner`'s log-free loop — execute the SAME
// realization / debit / rollover / deemed-disposition code. `&self` only
// supplied `rebalance_band` / `rebalance_cadence_months`, now explicit
// parameters.
// ---------------------------------------------------------------------------

/// Whether taxable realizations encode per-lot `TradeEvent::Sell` envelopes.
///
/// `Forensic` — the oracle's contract: the log is the full audit trail, one
/// `Sell` per lot per realization. `Skip` — the kernel's score-complete log
/// (ADR 0073): every lot drain, basis move and LTCG/STCG `IncomeObserved`
/// line stays bit-exact, but the per-lot `Sell` encodes are skipped — nothing
/// on the scoring/tax read path consumes them (`path_tax_totals`, the
/// settlement cache, `score_path` and every live projection fold only
/// `CashflowEvent`/`AccountEvent`/`HouseholdEvent`/market families), and they
/// measured ~95% of canonical tax-aware log volume (~260k of ~275k envelopes
/// per path).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub(crate) enum SellEmission {
    Forensic,
    Skip,
    /// Like Skip, but reserve the forensic IDs to preserve path identity.
    Compact,
}

/// Event-emission context threaded through the shared turn-step helpers: the
/// path log, this turn's timestamp, the actor stamped on emitted envelopes,
/// and the per-path deterministic id mint. Replaces the five-parameter
/// `(log, t, actor, seed, event_id_counter)` tail every helper used to take.
/// One `EmitCtx` is built per emission phase (the actor differs between the
/// runner's death-handling, strategy-attributed realization, and snapshot
/// phases); construction is free (three borrows + two copies).
pub(crate) struct EmitCtx<'a> {
    /// The materialized path log emitted envelopes are appended to.
    pub(crate) log: &'a mut EventLog,
    /// This turn's timestamp (stamped as both `occurred_at` and `recorded_at`).
    pub(crate) t: Timestamp,
    /// Actor stamped on emitted envelopes.
    pub(crate) actor: &'a Actor,
    /// Path seed — one half of the deterministic id mint.
    pub(crate) seed: u64,
    /// Per-path monotonic counter — the other half of the id mint. Borrowed,
    /// not owned: the loop's other minting sites (`chain.fire`, `materialize`,
    /// `apply_rebalance`'s lot ids, `synthesize_cashflow_segments`'s
    /// `RecurringId`s) share the same counter, so the per-path id cadence is
    /// unchanged.
    pub(crate) event_id_counter: &'a mut u64,
}

impl EmitCtx<'_> {
    /// Mint the next per-path-deterministic [`EventId`] and bump the counter.
    pub(crate) fn next_event_id(&mut self) -> EventId {
        next_event_id(self.seed, self.event_id_counter)
    }

    /// Append one envelope to the path log.
    pub(crate) fn append(&mut self, env: EventEnvelope) {
        self.log
            .append(env)
            .expect("in-memory append is infallible");
    }

    /// Both sale sites share the same event/identity contract. Compact mode
    /// only avoids serialization; its omitted IDs remain reserved.
    fn emit_sales(
        &mut self,
        mode: SellEmission,
        account: AccountId,
        sales: &[crate::realization::SellLine],
    ) {
        match mode {
            SellEmission::Skip => return,
            SellEmission::Compact => {
                *self.event_id_counter = self
                    .event_id_counter
                    .checked_add(u64::try_from(sales.len()).expect("sale count fits u64"))
                    .expect("path event counter overflow");
                return;
            }
            SellEmission::Forensic => {}
        }
        for sale in sales {
            let event = portfolio::TradeEvent::Sell {
                account,
                lot_id: sale.lot_id,
                quantity: sale.native_quantity(),
                unit_proceeds: domain::currency::Currency::from_f64(sale.unit_proceeds),
            };
            let envelope = portfolio::build_trade_event(
                &event,
                self.next_event_id(),
                self.t,
                self.actor.clone(),
            );
            self.append(envelope);
        }
    }

    /// Encode one [`cashflow::CashflowEvent`] at this turn's timestamp with a
    /// freshly minted id — the ubiquitous emission shape. Returned (not
    /// appended) so callers that fold the envelope into a live state first
    /// (`cashflow_state.fold(&env)` before `append`) keep their ordering.
    pub(crate) fn encode_cashflow(&mut self, ev: &cashflow::CashflowEvent) -> EventEnvelope {
        let id = self.next_event_id();
        cashflow::codec::encode(ev, id, self.t, self.t, self.actor.clone())
    }

    /// Record a tax base or payment whose cash movement is accounted for
    /// separately. The explicit category also keeps full-log replay correct.
    pub(crate) fn append_tax_observation(&mut self, ev: &cashflow::CashflowEvent) {
        self.append_tax_observation_at(ev, None);
    }

    pub(crate) fn append_valued_tax_observation(
        &mut self,
        ev: &cashflow::CashflowEvent,
        valuation: cashflow::accounting::AccountingValuation,
    ) {
        self.append_tax_observation_at(ev, Some(valuation));
    }

    fn append_tax_observation_at(
        &mut self,
        ev: &cashflow::CashflowEvent,
        valuation: Option<cashflow::accounting::AccountingValuation>,
    ) {
        let mut ev = ev.clone();
        if let cashflow::CashflowEvent::IncomeObserved { facets, .. } = &mut ev {
            facets.category = cashflow::CategoryFacet::TaxObservation;
        }
        let env = if let Some(valuation) = valuation {
            cashflow::codec::encode_accounted(
                &ev,
                valuation,
                self.next_event_id(),
                self.t,
                self.t,
                self.actor.clone(),
            )
        } else {
            self.encode_cashflow(&ev)
        };
        self.append(env);
    }
}

/// The live per-path states the turn-step helpers mutate together: the
/// account-structure projection (per-account type + tax attribution, folded
/// forward as the runner emits `AccountEvent::Retitled`), the portfolio
/// (balances / sleeves / lots / buffer / housing), and the cashflow schedule
/// (folded with in-path emissions). Grouped so the death-handling and
/// pre-fold helpers take one `&mut` instead of three.
pub(crate) struct SimStates {
    /// Account structure live state (a36 Task 2) — see the projection init in
    /// `run_path_with_rewriter`.
    pub(crate) accounts: BTreeMap<AccountId, portfolio::Account>,
    /// Live portfolio state.
    pub(crate) portfolio: PortfolioState,
    /// Live cashflow schedule.
    pub(crate) cashflow: CashflowState,
}

/// Rebalance policy plus its per-path cadence clock (ADR 0043 §6): the
/// tolerance band, the cadence, and the per-account months-since-last-
/// rebalance counters advanced by shared `realize_net_flow` in both runners.
/// One per path; the counters are seeded lazily
/// (start-eligible) exactly as before.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct RebalanceState {
    /// Tolerance band — drift below this fraction of post-flow account value
    /// is not realized. `0.0` = continuous-to-target.
    pub(crate) band: f64,
    /// Cadence in months — the rebalance realization fires at most once per
    /// this many months per account. `1` = monthly.
    pub(crate) cadence_months: u32,
    /// Per-account months-since-last-rebalance counters.
    pub(crate) months_since: BTreeMap<AccountId, u32>,
}

impl RebalanceState {
    pub(crate) fn new(band: f64, cadence_months: u32) -> Self {
        Self {
            band,
            cadence_months,
            months_since: BTreeMap::new(),
        }
    }
}

/// Scale a withdrawal's per-account realization attribution down by the income
/// available to fund consumption this turn (rtc6sq). Income funds consumption
/// before any portfolio sale, so only the shortfall `max(0, gross − income)`
/// liquidates the portfolio; the realization (lot sells + capital-gain lines)
/// must reflect that net draw, not the gross consumption.
///
/// Uniform scaling by `net / gross` — exact for the single-taxable-account
/// canonical case. Returns the attribution unchanged when there is no offset (or
/// no gross withdrawal), and an empty map when income fully covers consumption
/// (no sale at all). Does NOT touch the balance debit (`fold_accounts` credits
/// income separately); only the realized lots/gains move.
fn net_attribution_against_income(
    attribution: BTreeMap<AccountId, domain::currency::Currency<domain::currency::USD>>,
    gross_total: domain::currency::Currency<domain::currency::USD>,
    income_offset: domain::currency::Currency<domain::currency::USD>,
) -> BTreeMap<AccountId, domain::currency::Currency<domain::currency::USD>> {
    use domain::currency::{Currency, USD};
    use rust_decimal::Decimal;

    let gross = gross_total.amount();
    let offset = income_offset.amount();
    if gross <= Decimal::ZERO || offset <= Decimal::ZERO {
        return attribution;
    }
    let net = (gross - offset).max(Decimal::ZERO);
    if net >= gross {
        return attribution;
    }
    if net.is_zero() {
        // Income fully covers consumption — nothing is sold.
        return BTreeMap::new();
    }
    let ratio = net / gross;
    attribution
        .into_iter()
        .map(|(id, amt)| (id, Currency::<USD>::new(amt.amount() * ratio)))
        .collect()
}

/// ADR 0043 §4 unified net-flow realization for one turn — the single
/// realization site per account, run POST-fold. For 3.3a this realizes the
/// withdrawal channel only (behavior-preserving vs the prior pre-fold
/// `realize_withdrawals`); 3.3b adds the rebalance turnover that closes
/// merrillfront-cgr.
///
/// Emit the fold's actual consumption-sale receipts, then realize rebalance
/// turnover against the remaining holdings. Strategies without an account fold
/// use the legacy live-holdings attribution. Dispatch on each `AccountType`:
///
/// - `Taxable` / `CaNonRegistered`: pro-rata lot realization (ADR 0041) →
///   `TradeEvent::Sell`s + LTCG/STCG `IncomeObserved`.
/// - `Plan457b` / `Ucrp` / `Rrsp` / `TraditionalIra` / `Plan401k`:
///   full-`amount` ordinary `IncomeObserved` with the appropriate
///   distribution facet (9zk.57).
/// - `RothIra` / `Tfsa` / `Hsa` / `Cash` / `Plan529`: no event. A
///   qualified HSA distribution is tax-free (9zk.57); the non-qualified +
///   20%-penalty path is deferred.
///
/// Consumption dollars and shares were already debited atomically by
/// `fold_accounts`; only their tax events are emitted here. Rebalancing then
/// updates the remaining sleeves and realizes its own turnover.
// One more arg than clippy's default limit after tk mj9r9k added the Estrada
// rebalance-suppression flag. Bundling these into a struct would be churn for
// its own sake — every one is an independent per-turn input the caller already
// holds separately.
#[allow(clippy::too_many_arguments)]
pub(crate) fn realize_net_flow(
    rebalance: &mut RebalanceState,
    // Estrada T1's "let equities recover" half (tk mj9r9k): when set, the
    // step-(2) rebalance turnover below is SUPPRESSED for this turn, so the
    // drawdown-year drift persists instead of being traded back to target.
    // Always `false` under the default pro-rata sourcing.
    skip_rebalance: bool,
    sell_emission: SellEmission,
    actions: &[crate::action::Action],
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
    // ADR 0087 amendment: the buffer is ESTABLISHED (funded to target from the
    // investable side) once, at the first turn — "the recommended portfolio today
    // includes the buffer". After establishment the existing income-credit /
    // consumption-draw dynamics maintain it (income tops it up, a shortfall sells
    // for the gap), so re-running the establishment top-up every turn would churn
    // equity sales while income leaks past a full buffer. `false` every turn but the
    // first ⇒ no top-up. No buffer ⇒ inert regardless.
    establishment_turn: bool,
) {
    use crate::account_routing::proportional_by_balance;
    use crate::action::Action;
    use domain::account_type::AccountType;

    // merrillfront-gvf: drop wash-sale loss records that fell out of the ±30-day
    // window before this turn's loss sales are recorded. This turn's sales are
    // added AFTER (inside the channels), so same-turn matching still fires.
    portfolio_state.prune_recent_loss_sales(ctx.t.date());

    // (1) The fold priced and applied consumption at the sale point, reducing
    // dollars and shares together. Emit its receipts once, without touching
    // holdings again. This also works when the fold emptied every account.
    if let Some(withdrawals) = portfolio_state.take_consumption_withdrawals() {
        emit_account_withdrawals(
            sell_emission,
            withdrawals,
            portfolio_state,
            ctx,
            owners,
            false,
        );
    } else {
        // Legacy/mock strategies with no account fold still price live holdings.
        for action in actions {
            let Action::Withdrawal(wd) = action else {
                continue;
            };
            let attribution = if wd.per_account_attribution.is_empty() {
                proportional_by_balance(portfolio_state, wd.total())
            } else {
                wd.per_account_attribution.clone()
            };

            // Legacy no-fold strategies still net consumed income before
            // pricing their withdrawal against unchanged holdings.
            let attribution =
                net_attribution_against_income(attribution, wd.total(), wd.income_offset);

            realize_attribution(
                sell_emission,
                &attribution,
                portfolio_state,
                ctx,
                owners,
                wd.charitable_inkind.to_f64_lossy(),
            );
        }
    }

    // Estrada T1 down-year leg (tk mj9r9k): skip the whole rebalance step so
    // the equity sleeve keeps the drift the bond-funded draw left it with.
    // Returns BEFORE the cadence clock is touched, so a suppressed turn does
    // not consume an account's cadence slot.
    if skip_rebalance {
        return;
    }

    // (2) Rebalance turnover (ADR 0043 §4) — move each account from its
    // post-fold EMERGENT allocation toward the strategy's TARGET. Reads the
    // grown sleeves (embedded gain), so de-risking the appreciated taxable
    // equity sleeve realizes a real gain (subsumes merrillfront-cgr). The
    // withdrawal already debited the account in fold, so `plan_rebalance`
    // is called with `withdrawal = 0` and the runner's `rebalance_band`
    // (band 0 = continuous-to-target, the golden/frictionless default —
    // ADR 0043 §6).
    //
    // Cadence gate (§6): the realization fires only when at least
    // `rebalance_cadence_months` turns have elapsed since this account last
    // rebalanced AND `plan_rebalance` returns non-zero turnover (drift
    // beyond the band). Default cadence 1 = every turn, reproducing
    // Phase-3. The per-account counter increments each turn and resets to 0
    // when the realization fires. Withdrawal realization (section 1) and
    // the dollar debit (in `fold_accounts`) are unaffected — only the
    // rebalance turnover is gated.
    let sale_date = ctx.t.date();
    // No Allocation emitted this turn → nothing to rebalance toward.
    let Some(allocation) = actions.iter().find_map(|a| match a {
        Action::Allocation(d) => Some(d),
        _ => None,
    }) else {
        return;
    };
    let global_sf = allocation.stock_fraction;
    let per_account_sf = &allocation.per_account;

    // ADR 0087 amendment: when a cash buffer is installed it is counted WITHIN the
    // non-equity sleeve — it displaces BONDS, not equity. The non-buffer accounts
    // must therefore realize `global_sf · W` of equity even though they hold only
    // `W − B_held`, so scale each account's equity target by `W / (W − B_held)`,
    // capped at 1.0 (the 100%-equity edge, where the buffer must instead displace
    // equity — handled by the top-up below selling equity once bonds run out). No
    // buffer ⇒ scale = 1.0 ⇒ byte-identical to the pre-amendment model.
    let equity_scale = buffer_equity_scale(portfolio_state);

    let account_ids: Vec<AccountId> = portfolio_state.account_ids().copied().collect();
    for account_id in account_ids {
        if !portfolio_state.can_rebalance(&account_id) {
            continue;
        }
        let Some(account) = portfolio_state.account(&account_id) else {
            continue;
        };
        // ADR 0068 §4 (sa3m): a `Cad`-denominated `Cash` account is the
        // FX-hedge CAD-cash bucket — a FIXED CAD-cash sleeve EXCLUDED from
        // the equity/bond reconciliation. The rebalancer must NOT move its
        // value into equity/bonds; its size is governed by the hedge overlay
        // (yearly replenishment to N years of CAD essentials), not the Merton
        // stock-fraction target. Skipping it here is what makes the bucket a
        // fixed sleeve whose cost is endogenous to γ (within the safe budget
        // it displaces bonds; beyond it, equity) rather than a rebalanced
        // asset. No current golden has a `Cad`-`Cash` account, so this is
        // byte-identical for every USD-only household. NB: a USD `Cash`
        // account is still rebalanced as before (unchanged) — only the
        // CAD-cash hedge sleeve is fixed.
        // ADR 0087: the runner-owned cash buffer is an overlay-managed `Cash`
        // account, reserved OFF THE TOP — the rebalancer must not reconcile it
        // into equity/bond regardless of its holding currency (the buffer is the
        // generalization of the CAD-cash hedge sleeve above). `overlay_managed`
        // is set only for these reserved cash sleeves, so a plain household
        // `Cash` account is still rebalanced as before (byte-identical).
        if account.account_type == domain::account_type::AccountType::Cash
            && (account.currency == domain::currency::CurrencyFacet::Cad || account.overlay_managed)
        {
            continue;
        }
        // Advance the per-account cadence clock for this rebalance turn.
        // Seeded eligible (cadence threshold) so an account's first
        // eligible turn realizes immediately under any cadence.
        let counter = rebalance
            .months_since
            .entry(account_id)
            .or_insert(rebalance.cadence_months);
        *counter = counter.saturating_add(1);
        let cadence_ok = *counter >= rebalance.cadence_months;

        let target_sf = ((per_account_sf
            .get(&account_id)
            .copied()
            .unwrap_or(global_sf) as f64)
            * equity_scale)
            .min(1.0);
        let eq = account.equity.value();
        let bd = account.bond.value();
        let plan = crate::rebalance::plan_rebalance(
            eq,
            bd,
            target_sf,
            /*withdrawal*/ 0.0,
            rebalance.band,
        );
        if !cadence_ok || (plan.equity_sell <= 0.0 && plan.bond_sell <= 0.0) {
            // Either cadence not yet due, or already at target (within
            // band). Don't reset the counter — drift accumulates until the
            // next eligible+over-band turn realizes it.
            continue;
        }
        // Realization fires this turn → reset the cadence clock.
        *counter = 0;
        let owner = owners.get(&account_id).copied();
        let account_type = account.account_type;
        if let Some(book) = portfolio_state.pooled_book()
            && (matches!(
                account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) || book.custody_owner(account_id).is_ok())
        {
            assert_eq!(
                owner,
                Some(
                    book.custody_owner(account_id)
                        .expect("bound rebalance owner")
                )
            );
            let result = portfolio_state
                .rebalance_bound_automatically(
                    account_id,
                    plan,
                    sale_date,
                    ctx.seed,
                    ctx.event_id_counter,
                )
                .expect("pooled rebalance");
            if matches!(
                account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) {
                emit_applied_taxable_realization(
                    sell_emission,
                    &account_id,
                    owner,
                    &result.sale,
                    portfolio_state.accounting_valuation(),
                    ctx,
                );
            }
            // A sheltered acquisition can reverse another account's taxable
            // loss. Receipts identify the original taxpayer and tax facet.
            emit_acquisition_reversals(portfolio_state, ctx);
            continue;
        }
        // Quantity disposal is the same in every wrapper. Only posting its
        // gains to personal tax differs. Compute once, before either shares
        // or sleeve values move; leaving sheltered sold shares behind would
        // lower their inferred price and mis-size later acquisitions.
        let realization = if plan.equity_sell > 0.0 {
            account.realize_withdrawal_at_fx(
                &account.equity,
                plan.equity_sell,
                sale_date,
                portfolio_state.tax_cad_to_usd(),
            )
        } else {
            account.realize_withdrawal_at_fx(
                &account.bond,
                plan.bond_sell,
                sale_date,
                portfolio_state.tax_cad_to_usd(),
            )
        };

        match account_type {
                AccountType::Taxable | AccountType::CaNonRegistered => {
                    use domain::asset_class::AssetClass;
                    // Realize the SOLD sleeve at its current synthetic price
                    // (embedded gain → real LTCG/STCG), emit + drain, then move
                    // value to the bought sleeve with a stepped-up-basis lot.
                    let bought_class = if plan.equity_sell > 0.0 {
                        AssetClass::Bond
                    } else {
                        AssetClass::Equity
                    };
                    emit_taxable_realization(
                        sell_emission,
                        &account_id,
                        owner,
                        &realization,
                        portfolio_state,
                        ctx,
                    );
                    // Preserve individual losing lots even if bucket netting
                    // cancels them against gains from another sold property.
                    if let Some(member) = owner {
                        portfolio_state.record_sales(
                            account_id, member, &realization.sells, sale_date, portfolio_state.accounting_valuation(),
                        );
                    }
                    let acquired = portfolio_state.apply_rebalance_with_acquisitions(
                        &account_id,
                        plan.equity_sell,
                        plan.bond_sell,
                        sale_date,
                        ctx.seed,
                        ctx.event_id_counter,
                    );
                    // Match the newly acquired lot's property and share
                    // capacity. Household/history eligibility remains an
                    // explicit validation gap in the shared journal.
                    for lot_id in acquired {
                    let (reversals, total_deferred) = portfolio_state.match_wash_acquisition(
                        account_id,
                        bought_class,
                        lot_id,
                        sale_date,
                    );
                    for (member, facet, amount) in reversals {
                        emit_wash_reversal(ctx, member, facet, amount, portfolio_state.accounting_valuation());
                    }
                    portfolio_state.apply_wash_replacement(
                        &account_id,
                        bought_class,
                        total_deferred,
                        ctx.seed,
                        ctx.event_id_counter,
                    );
                    }
                }
                // Tax-advantaged: rebalancing is free — move value between
                // sleeves (+ stepped-up bought lot), emit NO realization.
                AccountType::RothIra
                | AccountType::Plan457b
                | AccountType::Ucrp
                | AccountType::TraditionalIra
                | AccountType::Plan401k
                | AccountType::Rrsp
                | AccountType::Tfsa
                | AccountType::Hsa
                | AccountType::Cash
                // Non-market: cash value isn't a market sleeve and is never
                // rebalanced (merrillfront-7iky). Treated as free-rebalance —
                // emits no realization.
                | AccountType::InsuranceCashValue
                | AccountType::Plan529 { .. } => {
                    portfolio_state.drain_lots(&account_id, &realization.decrements);
                    portfolio_state.apply_rebalance(
                        &account_id,
                        plan.equity_sell,
                        plan.bond_sell,
                        sale_date,
                        ctx.seed,
                        ctx.event_id_counter,
                    );
                }
            }
    }

    // (3) ADR 0087 amendment: ESTABLISH the cash buffer at the first turn — top it
    // up to target from the investable remainder, BOND sleeve first (≈ no embedded
    // gain), equity only once bonds are exhausted. Ordered AFTER the de-risk above
    // (which creates bonds at t0), the canonical case funds the buffer with NO
    // realization beyond the de-risk that already happens; at the 100%-equity edge
    // there are no bonds, so the buffer sells equity, correctly pulling realized
    // equity down to `W − B`. After establishment, income/consumption maintain it
    // (no per-turn equity churn). No buffer ⇒ `plan_buffer_topup` is empty ⇒
    // byte-identical.
    if establishment_turn {
        top_up_cash_buffer(sell_emission, portfolio_state, ctx, owners);
    }
}

/// The equity-target scale that makes the non-buffer accounts realize `global_sf · W`
/// of equity when a cash buffer holds `B_held` off the investable side (ADR 0087
/// amendment). `W / (W − B_held)`, or `1.0` when no buffer is installed (or the
/// non-buffer remainder is empty). Both runners use this through shared
/// [`realize_net_flow`], retaining custody and the same sleeve movements.
pub(crate) fn buffer_equity_scale(portfolio_state: &PortfolioState) -> f64 {
    let Some(_) = portfolio_state.cash_buffer() else {
        return 1.0;
    };
    let w = portfolio_state.total_balance();
    let held = portfolio_state.cash_buffer_held_usd();
    let nonbuffer = w - held;
    if nonbuffer > 0.0 { w / nonbuffer } else { 1.0 }
}

/// Plan the buffer top-up (ADR 0087 amendment): the list of `(account, sleeve,
/// amount)` sales needed to bring the buffer from its current balance up to
/// `min(target, W)`, drawing from non-buffer accounts in `AccountId` order, BOND
/// sleeve before equity. Pure read of the post-rebalance state. Both runners
/// apply this plan through shared realization and custody accounting. Empty
/// when no buffer is installed or the buffer is already at target.
pub(crate) fn plan_buffer_topup(
    portfolio_state: &PortfolioState,
) -> Vec<(AccountId, domain::asset_class::AssetClass, f64)> {
    use domain::account_type::AccountType;
    use domain::asset_class::AssetClass;
    let mut out = Vec::new();
    let Some(buffer) = portfolio_state.cash_buffer() else {
        return out;
    };
    let w = portfolio_state.total_balance();
    let held = portfolio_state.cash_buffer_held_usd();
    let mut deficit = buffer.target.min(w) - held;
    if deficit <= 1e-9 {
        return out;
    }
    let mut account_ids: Vec<AccountId> = portfolio_state.account_ids().copied().collect();
    let reserve_accounts = portfolio_state.cash_reserve_accounts();
    if let Some(book) = portfolio_state.usd_cash_book() {
        // Transfer existing same-owner currency before realizing securities.
        account_ids.sort_by_key(|id| (book.custody(*id).is_err(), *id));
    }
    for account_id in account_ids {
        if deficit <= 1e-9 {
            break;
        }
        if account_id == buffer.account_id
            || (buffer.coverage
                == crate::portfolio_state::CashReserveCoverage::EligibleHouseholdCash
                && reserve_accounts.contains(&account_id))
        {
            continue;
        }
        // Establishing a reserve is an allocation operation, not a pension
        // distribution. Accessible retirement assets must use the ordinary
        // withdrawal/tax path; whole funds cannot sell a notional bond sleeve.
        let native_cash = portfolio_state
            .usd_cash_book()
            .is_some_and(|book| book.custody(account_id).is_ok());
        if !portfolio_state.same_buffer_owner(account_id)
            || !(portfolio_state.can_rebalance(&account_id)
                || (native_cash && portfolio_state.can_fund(&account_id)))
        {
            continue;
        }
        let Some(account) = portfolio_state.account(&account_id) else {
            continue;
        };
        // Skip the FX-hedge CAD-cash bucket and any other reserved overlay sleeve —
        // they are not a funding source (mirrors the rebalance skip above).
        if account.account_type == AccountType::Cash
            && (account.currency == domain::currency::CurrencyFacet::Cad || account.overlay_managed)
        {
            continue;
        }
        for (sold_class, sleeve_val) in [
            (AssetClass::Bond, account.bond.value()),
            (AssetClass::Equity, account.equity.value()),
        ] {
            if deficit <= 1e-9 {
                break;
            }
            let sell = deficit.min(sleeve_val);
            if sell <= 1e-9 {
                continue;
            }
            out.push((account_id, sold_class, sell));
            deficit -= sell;
        }
    }
    out
}

/// Apply the buffer top-up on the oracle path (ADR 0087 amendment): for each planned
/// sale, TAXABLE/CaNonRegistered accounts realize through the SAME machinery the
/// rebalance uses (`realize_taxable_withdrawal_at_fx` + `emit_taxable_realization` + loss
/// banking), then drain the sold lots; tax-advantaged accounts move value tax-free.
/// Both execution backends call this same operation.
fn top_up_cash_buffer(
    sell_emission: SellEmission,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
) {
    use domain::account_type::AccountType;
    if portfolio_state.pooled_book().is_some() {
        let receipts = portfolio_state
            .fund_bound_cash_buffer(ctx.t.date())
            .expect("pooled cash buffer funding");
        emit_account_withdrawals(sell_emission, receipts, portfolio_state, ctx, owners, false);
        return;
    }
    let Some(buffer) = portfolio_state.cash_buffer() else {
        return;
    };
    let buffer_id = buffer.account_id;
    let sale_date = ctx.t.date();
    for (account_id, sold_class, sell) in plan_buffer_topup(portfolio_state) {
        let Some(account_type) = portfolio_state.account(&account_id).map(|a| a.account_type)
        else {
            continue;
        };
        let owner = owners.get(&account_id).copied();
        match account_type {
            AccountType::Taxable | AccountType::CaNonRegistered => {
                let realization = {
                    let account = portfolio_state
                        .account(&account_id)
                        .expect("planned account exists");
                    let sleeve = match sold_class {
                        domain::asset_class::AssetClass::Equity => &account.equity,
                        // Bond (and defensively any non-equity class): only
                        // Equity/Bond are ever planned (`plan_buffer_topup`).
                        _ => &account.bond,
                    };
                    account.realize_withdrawal_at_fx(
                        sleeve,
                        sell,
                        sale_date,
                        portfolio_state.tax_cad_to_usd(),
                    )
                };
                emit_taxable_realization(
                    sell_emission,
                    &account_id,
                    owner,
                    &realization,
                    portfolio_state,
                    ctx,
                );
                if let Some(member) = owner {
                    portfolio_state.record_sales(
                        account_id,
                        member,
                        &realization.sells,
                        sale_date,
                        portfolio_state.accounting_valuation(),
                    );
                }
                // emit_taxable_realization already drains these shares. A
                // second drain destroys basis without removing more value.
                portfolio_state.move_sleeve_value_to_buffer(
                    &account_id,
                    sold_class,
                    sell,
                    &buffer_id,
                );
            }
            // Tax-advantaged / cash: rebalancing/selling is free — move value with
            // no realization (mirrors the rebalance's free-move branch).
            _ => {
                portfolio_state.move_sleeve_value_to_buffer(
                    &account_id,
                    sold_class,
                    sell,
                    &buffer_id,
                );
            }
        }
    }
}

/// Realize one already-resolved per-account attribution (lot drains +
/// `TradeEvent::Sell` + per-account-type `IncomeObserved`). Shared by the
/// endogenous withdrawal path (`realize_withdrawals`) and the exogenous
/// debit stage (a later task). Mutates live lot quantities and appends
/// emitted envelopes; does NOT touch account balances.
pub(crate) fn realize_attribution(
    sell_emission: SellEmission,
    attribution: &BTreeMap<AccountId, domain::currency::Currency<domain::currency::USD>>,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
    // ADR 0094: FMV to gift IN-KIND from a taxable equity sleeve's highest-gain
    // lots (no realized gain) instead of selling. Consumed by the first taxable
    // account(s) encountered; 0.0 = the pre-0094 all-cash path (byte-identical).
    mut charitable_inkind: f64,
) {
    let mut withdrawals = Vec::new();
    for (id, amount) in attribution {
        if let Some(account) = portfolio_state.account(id) {
            let receipt = crate::realization::plan_account_withdrawal(
                account,
                amount.to_f64_lossy(),
                crate::withdrawal_sourcing::SleevePriority::ProRata,
                ctx.t.date(),
                portfolio_state.accounting_valuation(),
                charitable_inkind,
            );
            charitable_inkind = (charitable_inkind - receipt.charitable_fmv).max(0.0);
            withdrawals.push((*id, receipt));
        }
    }
    emit_account_withdrawals(
        sell_emission,
        withdrawals,
        portfolio_state,
        ctx,
        owners,
        true,
    );
}

/// Apply a tax payment once, then emit its already-applied realization. The
/// terminal-death path still debits holdings but suppresses duplicate gains.
fn withdraw_tax_attribution(
    realize_drains: bool,
    sell_emission: SellEmission,
    attribution: &BTreeMap<AccountId, domain::currency::Currency<domain::currency::USD>>,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
) {
    let receipts = portfolio_state.withdraw_tax_attribution(attribution, ctx.t.date());
    if realize_drains {
        emit_account_withdrawals(sell_emission, receipts, portfolio_state, ctx, owners, false);
    }
}

fn emit_account_withdrawals(
    sell_emission: SellEmission,
    withdrawals: Vec<(AccountId, crate::realization::AccountWithdrawal)>,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
    drain_lots: bool,
) {
    use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::account_type::AccountType;
    use domain::currency::{Currency, USD};

    let sale_date = ctx.t.date();

    // f64 → Currency<USD>; lossy at the last decimal place but this is the
    // event-emission boundary (ADR 0006). NaN/Inf → zero.
    let to_usd = Currency::<USD>::from_f64;

    for (account_id, receipt) in withdrawals {
        let account_id = &account_id;
        let amount = receipt.amount;
        let valuation = receipt.valuation;
        if amount <= 0.0 {
            continue;
        }
        let owner = owners.get(account_id).copied();
        match receipt.account_type {
            AccountType::Taxable | AccountType::CaNonRegistered => {
                if let Some(book) = portfolio_state.pooled_book() {
                    assert_eq!(
                        owner,
                        Some(book.tax_owner(*account_id).expect("bound withdrawal owner"))
                    );
                }
                let eq_real = receipt.equity;
                let bd_real = receipt.bond;
                let charitable_fmv = receipt.charitable_fmv;
                // Combine the two sleeves' emitted events. Sells +
                // decrements concatenate (disjoint lot sets); income lines
                // merge per facet so we emit at most one LTCG + one STCG
                // line for the account.
                let mut realization = eq_real;
                realization.sells.extend(bd_real.sells);
                realization.decrements.extend(bd_real.decrements);
                for line in bd_real.income {
                    if let Some(existing) = realization
                        .income
                        .iter_mut()
                        .find(|l| l.facet == line.facet)
                    {
                        existing.amount += line.amount;
                    } else {
                        realization.income.push(line);
                    }
                }
                ctx.emit_sales(sell_emission, *account_id, &realization.sells);
                // Emit LTCG/STCG income lines (attributed to owner).
                if let Some(member) = owner {
                    for line in &realization.income {
                        let ev =
                            income_observed(line.facet, member, to_usd(line.amount), sale_date);
                        ctx.append_valued_tax_observation(&ev, valuation);
                    }
                    // ADR 0094: emit the in-kind charitable contribution at FMV —
                    // the §170 / §118.1 deduction base. Routed by the projection
                    // to the charitable lines (no gain — the gift was not sold).
                    if charitable_fmv > 0.0 {
                        let ev = income_observed(
                            TaxFacet::CharitableContribution,
                            member,
                            to_usd(charitable_fmv),
                            sale_date,
                        );
                        ctx.append_valued_tax_observation(&ev, valuation);
                    }
                }
                // Drain live lot quantities so later turns see depletion (gift +
                // sale decrements both included in `realization.decrements`).
                if drain_lots {
                    portfolio_state.drain_lots(account_id, &realization.decrements);
                }
                if let Some(member) = owner
                    && portfolio_state.pooled_book().is_none()
                {
                    // Pooled transactions already recorded the loss atomically.
                    // Receipt gains precede this month's growth in the
                    // consumption fold. Re-express dollars, never quantities.
                    portfolio_state.record_sales(
                        *account_id,
                        member,
                        &realization.sells,
                        sale_date,
                        valuation,
                    );
                }
            }
            AccountType::Plan457b
            | AccountType::Ucrp
            | AccountType::Rrsp
            | AccountType::TraditionalIra
            | AccountType::Plan401k => {
                if let Some(facet) = deferred_distribution_facet(receipt.account_type) {
                    emit_full_distribution(ctx, owner, to_usd(amount), facet, valuation);
                }
            }
            // RothIra / Tfsa / Hsa / Cash / Plan529 / InsuranceCashValue:
            // no taxable event. A qualified HSA distribution (the only HSA
            // case modeled, 9zk.57) is tax-free like Roth/TFSA, so it emits
            // no income; the dollar debit still happens in fold_accounts.
            // The non-qualified HSA path (ordinary income + 20% pre-65
            // penalty) is deferred to merrillfront-j20 — it needs a
            // withdrawal-intent signal and the engine's first penalty
            // machinery. InsuranceCashValue draws are tax-free in the
            // merrillfront-7iky spike (no lot realization, no taxable
            // facet).
            AccountType::Cash
                if portfolio_state.usd_cash_book().is_some()
                    || portfolio_state.cad_cash_book().is_some() =>
            {
                for line in receipt.equity.income.iter().chain(&receipt.bond.income) {
                    let member = owner.expect("cash gain requires a resolved tax owner");
                    let custody_owner = match line.facet {
                        TaxFacet::CurrencyCapitalGainCA => {
                            portfolio_state
                                .usd_cash_book()
                                .expect("USD gain requires currency custody")
                                .custody(*account_id)
                                .expect("USD custody")
                                .owner
                        }
                        TaxFacet::CurrencyInvestmentGainUS => {
                            portfolio_state
                                .cad_cash_book()
                                .expect("CAD gain requires investment currency custody")
                                .book()
                                .custody(*account_id)
                                .expect("CAD custody")
                                .owner
                        }
                        _ => panic!("unsupported currency gain facet"),
                    };
                    assert_eq!(custody_owner, member);
                    let ev = income_observed(line.facet, member, to_usd(line.amount), sale_date);
                    ctx.append_valued_tax_observation(&ev, valuation);
                }
            }
            AccountType::RothIra
            | AccountType::Cash
            | AccountType::Tfsa
            | AccountType::Hsa
            | AccountType::InsuranceCashValue
            | AccountType::Plan529 { .. } => {}
        }
    }

    // Local helpers ---------------------------------------------------

    fn income_observed(
        facet: TaxFacet,
        member: MemberId,
        amount: Currency<USD>,
        at: domain::time::Date,
    ) -> cashflow::CashflowEvent {
        cashflow::CashflowEvent::IncomeObserved {
            id: "realized_gain".into(),
            category: "capital_gains".into(),
            member,
            amount,
            at,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: facet,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: crate::realization::gain_currency(facet),
            },
        }
    }

    /// The ordinary-income tax facet a full distribution from a
    /// tax-deferred account produces. `None` for account types handled
    /// elsewhere (taxable accounts realize per lot; Roth/TFSA/HSA/Cash/529
    /// distributions are tax-free).
    fn deferred_distribution_facet(account_type: AccountType) -> Option<TaxFacet> {
        Some(match account_type {
            AccountType::Plan457b => TaxFacet::Plan457bDistribution,
            AccountType::Ucrp => TaxFacet::UcrpPension,
            AccountType::Rrsp => TaxFacet::RrspDistribution,
            AccountType::TraditionalIra => TaxFacet::TraditionalIraDistribution,
            AccountType::Plan401k => TaxFacet::Plan401kDistribution,
            _ => return None,
        })
    }

    fn emit_full_distribution(
        ctx: &mut EmitCtx<'_>,
        owner: Option<MemberId>,
        amount: Currency<USD>,
        facet: TaxFacet,
        valuation: cashflow::accounting::AccountingValuation,
    ) {
        let Some(member) = owner else {
            return;
        };
        let ev = income_observed(facet, member, amount, ctx.t.date());
        ctx.append_valued_tax_observation(&ev, valuation);
    }
    // A sale can match a purchase already held from this month's fold.
    // Publish that loss reversal now, including sales that fund a tax bill
    // after the ordinary credit/rebalance emission phases have finished.
    emit_acquisition_reversals(portfolio_state, ctx);
}

/// Emit a [`crate::realization::Realization`] for ONE taxable account: one
/// `TradeEvent::Sell` per lot + the merged LTCG/STCG `IncomeObserved`
/// lines (attributed to `owner`), then drain the live lot quantities.
/// Shared by the rebalance-turnover path (ADR 0043 §4); the withdrawal path
/// inlines the equivalent code in `realize_attribution`.
pub(crate) fn emit_taxable_realization(
    sell_emission: SellEmission,
    account_id: &AccountId,
    owner: Option<MemberId>,
    realization: &crate::realization::Realization,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
) {
    emit_applied_taxable_realization(
        sell_emission,
        account_id,
        owner,
        realization,
        portfolio_state.accounting_valuation(),
        ctx,
    );
    portfolio_state.drain_lots(account_id, &realization.decrements);
}

/// Emit immutable source receipts; custody and journal are already committed.
fn emit_applied_taxable_realization(
    sell_emission: SellEmission,
    account_id: &AccountId,
    owner: Option<MemberId>,
    realization: &crate::realization::Realization,
    valuation: cashflow::accounting::AccountingValuation,
    ctx: &mut EmitCtx<'_>,
) {
    use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
    use domain::currency::{Currency, USD};

    let to_usd = Currency::<USD>::from_f64;
    let sale_date = ctx.t.date();

    ctx.emit_sales(sell_emission, *account_id, &realization.sells);
    if let Some(member) = owner {
        for line in &realization.income {
            let ev = cashflow::CashflowEvent::IncomeObserved {
                id: "realized_gain".into(),
                category: "capital_gains".into(),
                member,
                amount: to_usd(line.amount),
                at: sale_date,
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: line.facet,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: crate::realization::gain_currency(line.facet),
                },
            };
            ctx.append_valued_tax_observation(&ev, valuation);
        }
    }
}

/// Post each account's synthetic dividends, retaining pension reinvestments in
/// their wrapper. Current taxable dividends and personal foreign-tax credit
/// bases are attributed to the actual live owner of each distributing account.
/// These are tax-only records: net cash has already been posted to the portfolio.
/// Both executors drain the same growth-time receipts. Rebalancing, withdrawals
/// and tax payments must not change which account earned the month's coupon.
pub(crate) fn emit_investment_income(
    portfolio: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
) {
    use crate::foreign_dividend::AccountDividendTax;
    use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet};
    emit_acquisition_reversals(portfolio, ctx);
    for receipt in portfolio.take_investment_income() {
        if receipt.tax != AccountDividendTax::Current {
            continue;
        }
        let kind = receipt
            .kind
            .expect("current investment income lacks tax character");
        ctx.append_valued_tax_observation(
            &CashflowEvent::IncomeObserved {
                id: match kind {
                    crate::account_market::IncomeKind::Interest => "bond_interest",
                    crate::account_market::IncomeKind::OrdinaryDividendUs => "fund_dividend",
                    crate::account_market::IncomeKind::CapitalGainDistributionUs => {
                        "fund_capital_distribution"
                    }
                }
                .into(),
                category: match kind {
                    crate::account_market::IncomeKind::Interest => "interest",
                    crate::account_market::IncomeKind::OrdinaryDividendUs => "dividends",
                    crate::account_market::IncomeKind::CapitalGainDistributionUs => {
                        "capital_distributions"
                    }
                }
                .into(),
                member: *owners
                    .get(&receipt.account)
                    .expect("investment income account has no live owner"),
                amount: domain::currency::Currency::from_f64(receipt.gross_usd),
                at: ctx.t.date(),
                facets: FacetBag {
                    category: CategoryFacet::TaxObservation,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: kind.facet(),
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            },
            receipt.valuation,
        );
    }
}

fn emit_foreign_dividends(
    market_state: &MarketState,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    live_owners: &BTreeMap<AccountId, MemberId>,
) {
    use crate::foreign_dividend::{AccountDividendTax, DividendYields};
    use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
    use domain::currency::{Currency, USD};
    use domain::symbol::Symbol;
    use rust_decimal::prelude::ToPrimitive;

    let yield_of = |name: &str| -> f64 {
        market_state
            .projection
            .latest(&Symbol::new(name))
            .and_then(|r| r.value().to_f64())
            .unwrap_or(0.0)
    };
    let yields = DividendYields {
        us_qualified: yield_of("SYNTH_DIV_US_QUAL"),
        ca_eligible: yield_of("SYNTH_DIV_CA_ELIG"),
        foreign_qualified: yield_of("SYNTH_DIV_FGN_QUAL"),
        foreign_ordinary: yield_of("SYNTH_DIV_FGN_ORD"),
        withholding_qualified: yield_of("SYNTH_DIV_WHT_QUAL"),
        withholding_ordinary: yield_of("SYNTH_DIV_WHT_ORD"),
    };
    // Non-GlobalDeveloped deck / empty investable cross-section ⇒ no dividend.
    if yields.is_zero() {
        return;
    }
    for receipt in portfolio_state.emit_account_dividends(&yields, ctx.t.date()) {
        if receipt.tax != AccountDividendTax::Current || receipt.emission.is_zero() {
            continue;
        }
        let emission = receipt.emission;
        let member = *live_owners
            .get(&receipt.account)
            .expect("taxable dividend account has no live owner");
        let at = ctx.t.date();
        for leg in emission.legs() {
            if leg.gross <= 0.0 {
                continue;
            }
            let ev = cashflow::CashflowEvent::IncomeObserved {
                id: "foreign_dividend".into(),
                category: "dividends".into(),
                member,
                amount: Currency::<USD>::from_f64(leg.gross),
                at,
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: leg.facet,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            };
            ctx.append_valued_tax_observation(&ev, portfolio_state.accounting_valuation());
        }

        // ADR 0098 inc4: carry the source-country foreign tax withheld into the tax
        // projection as a single `ForeignWithholdingPaid` administrative leg
        // (NOT income — the projection intercepts this facet into
        // `AnnualReturn::foreign_withholding_paid`, never an income line). The tax
        // settlement reads it to claim the §901/§126 foreign tax credit, capped by
        // each return's tax on the foreign income. The withholding cash already left
        // the household at the dividend (inc3 net-vs-gross split); this leg moves no
        // money — it is the credit base, attributed to the same dividend owner.
        //
        // CAVEAT (over-count risk, ADR 0098 Limits): this leg rides on a
        // `CashflowEvent::IncomeObserved` tagged `CategoryFacet::Income` because that
        // is the only event/bucket that threads a `TaxFacet` — but it is NOT spendable
        // income, and the four gross dividend legs above already INCLUDE this
        // withholding (`gross = net + withholding`). The tax projection is safe (it
        // intercepts on the `ForeignWithholdingPaid` facet), but any NON-tax income
        // aggregator summing `CategoryFacet::Income` would over-count by this amount.
        // Such an aggregator (wired at inc5) must exclude this leg by its
        // `foreign_withholding` id / `foreign_tax_withheld` category / the
        // `ForeignWithholdingPaid` facet.
        let total_withholding = emission.total_withholding();
        if total_withholding > 0.0 {
            let ev = cashflow::CashflowEvent::IncomeObserved {
                id: "foreign_withholding".into(),
                category: "foreign_tax_withheld".into(),
                member,
                amount: Currency::<USD>::from_f64(total_withholding),
                at,
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: cashflow::TaxFacet::ForeignWithholdingPaid,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            };
            ctx.append_valued_tax_observation(&ev, portfolio_state.accounting_valuation());
        }
    }
    emit_acquisition_reversals(portfolio_state, ctx);
}

/// Initial tax observations must be visible before policy initialization and
/// the first forecast/settlement, not postponed until the month's end.
pub(crate) fn initialize_opening_acquisition_reversals(
    states: &mut SimStates,
    log: &mut EventLog,
    start: Option<Timestamp>,
    seed: u64,
    counter: &mut u64,
) {
    let Some(t) = start else {
        assert!(
            states.portfolio.take_acquisition_reversals().is_empty(),
            "opening acquisition reversals require a simulation epoch"
        );
        return;
    };
    let before = log.len();
    emit_acquisition_reversals(
        &mut states.portfolio,
        &mut EmitCtx {
            log,
            t,
            actor: &Actor::System(SystemActor::InitialPlanIngest),
            seed,
            event_id_counter: counter,
        },
    );
    if log.len() != before {
        states.cashflow = CashflowState::from_log(log);
    }
}

/// Purchases already updated their basis inside the accounting operation.
/// Emit each reversal once in the source sale's tax year. Its amount is in
/// match-time real units, so retain the match-time valuation even though the
/// tax-effective date is earlier. The annual assembler handles reassessment.
fn emit_acquisition_reversals(portfolio: &mut PortfolioState, ctx: &mut EmitCtx<'_>) {
    for receipt in portfolio.take_acquisition_reversals() {
        assert_eq!(
            receipt.at,
            ctx.t.date(),
            "unconsumed acquisition reversal crossed a turn"
        );
        ctx.append_valued_tax_observation(&receipt.income_event(), receipt.valuation);
    }
}

/// Freeze end-window custody before this turn can trade or change ownership.
/// Evidence has its own event family: it is not spendable income, an ACB
/// addition, or a tax assessment. Completed records leave the live journal.
pub(crate) fn close_canadian_windows_before_turn(
    portfolio: &mut PortfolioState,
    policy: Option<&dyn crate::portfolio_state::CanadianLossPolicy>,
    ctx: &mut EmitCtx<'_>,
) {
    for observation in portfolio
        .close_canadian_windows_before_turn(ctx.t.date())
        .expect("valid dated replacement evidence")
    {
        let env = observation.encode(ctx.next_event_id(), ctx.t, ctx.actor.clone());
        ctx.append(env);
    }
    let corrections = portfolio
        .finalize_closed_canadian_losses(ctx.t.date(), policy)
        .expect("supported, input-bound Canadian loss finalization");
    for correction in corrections {
        ctx.append_valued_tax_observation(&correction.event, correction.valuation);
    }
}

/// Compatibility adapter for undated account-local matching. Native household
/// receipts retain their source sale date and use `emit_acquisition_reversals`.
fn emit_wash_reversal(
    ctx: &mut EmitCtx<'_>,
    member: MemberId,
    facet: cashflow::TaxFacet,
    amount: f64,
    valuation: cashflow::accounting::AccountingValuation,
) {
    let receipt = crate::portfolio_state::wash_sale::AcquisitionReversal {
        member,
        facet,
        amount,
        at: ctx.t.date(),
        source_at: None,
        valuation,
    };
    ctx.append_valued_tax_observation(&receipt.income_event(), valuation);
}

/// Apply pre-fold portfolio conversions for one turn (ADR 0051 step 4a,
/// merrillfront-i4ug; n4fo / ADR 0062 §1). For each component-emitted
/// `Action::Trade { Sell }` (the annuity premium at `t*`), realize a taxable
/// capital gain — exactly as an in-fold rebalance/withdrawal sale does — and
/// reduce the investable balance, BEFORE `fold_portfolio` runs, so the
/// strategy's frictionless wealth math for this turn (and every later turn)
/// is computed on the post-conversion balance.
///
/// Two phases per Sell, mirroring the rebalance-turnover path:
/// 1. [`PortfolioState::pre_fold_sale_plan`] computes the proceeds + runs
///    `realize_taxable_withdrawal_at_fx` on the sold sleeve (pure).
/// 2. [`Self::emit_taxable_realization`] appends the `TradeEvent::Sell`s +
///    LTCG/STCG `IncomeObserved` (attributed to the account owner resolved
///    from `account_state`, exactly as `live_owners` is built) AND drains
///    the lots; then [`PortfolioState::apply_pre_fold_sale_debit`] reduces
///    the sleeve value by the proceeds (the balance-only effect this seam
///    has always had). The downstream tax projection then taxes the gain
///    like any rebalance sale (US Sched D; CA line 12700 @ 50%).
///
/// `lot_id` selection stays `None` ⇒ the engine's average-basis default
/// relief (ADR 0038 / 0041); the realization helper drains every lot
/// pro-rata at the synthetic per-sleeve price.
///
/// This is the NEW portfolio-mutation surface ADR 0051 commits us to: it is
/// the L2 pre-fold seam. Unlike `apply_exogenous_debits` (post-fold, L3) it
/// runs PRE-fold, because an annuity premium *changes what the strategy is
/// optimizing* (less investable wealth, more guaranteed floor) — it must be
/// inside the frictionless math, not bolted on after it.
///
/// **Byte-identity when absent.** With no `Action::Trade` emitted (every
/// frictionless TPAW/SPAW/DasDP golden), the loop body never executes and
/// neither `portfolio_state` nor `log` is touched — the goldens stay
/// byte-identical, exactly as the empty cases of `realize_net_flow` /
/// `apply_exogenous_debits` do. (When no account owner resolves — the
/// migration-shim constructors with an empty `account_state` — the Sells +
/// lot-drain + value debit still fire, but no `IncomeObserved` is emitted,
/// matching `emit_taxable_realization`'s owner guard.)
pub(crate) fn apply_pre_fold_trades(
    realize: bool,
    sell_emission: SellEmission,
    actions: &[crate::action::Action],
    states: &mut SimStates,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::Action;
    let sale_date = ctx.t.date();
    for action in actions {
        let Action::Trade(trade) = action else {
            continue;
        };
        // Phase 1 (pure): proceeds + LTCG/STCG realization on the sold
        // sleeve. `None` for a Buy / unknown account / degenerate sleeve.
        let Some(sale) = states.portfolio.pre_fold_sale_plan(trade, sale_date) else {
            continue;
        };
        // Phase 2: emit Sells + income + drain lots — UNLESS `realize` is
        // false (the last-death turn, zk8k): the deemed disposition at
        // step 1 already realized these lots at FMV and the terminal
        // settlement ran at 2b, so emitting here would re-count the gain
        // in the report only (debit < report). The path ends this turn,
        // so the undrained lots are never read again (the 9zk.70
        // rationale). The dollar debit below ALWAYS applies.
        if realize {
            // Owner for gain attribution — resolved from the CURRENT
            // account state, exactly as `live_owners` is built (so a
            // rolled-over account credits the survivor, not the decedent).
            let owner = states.accounts.get(&sale.account).and_then(resolve_owner);
            emit_taxable_realization(
                sell_emission,
                &sale.account,
                owner,
                &sale.realization,
                &mut states.portfolio,
                ctx,
            );
        }
        states
            .portfolio
            .apply_pre_fold_sale_debit(&sale.account, sale.asset_class, sale.proceeds);
    }
}

/// Apply component-emitted cashflow-stream registrations for one turn (ADR
/// 0057 + b4su amendment, the L1 mirror of [`Self::apply_pre_fold_trades`]).
/// For each `Action::RegisterCashflowStream`, synthesize the
/// `CashflowEvent::Recurring{Income,Expense}Started` segment(s) by direction
/// (nominal→real deflated by the registration's expected inflation, expanded
/// one constant-real segment per year — see [`synthesize_income_stream_events`]
/// for `In`, [`synthesize_cashflow_segments`] for the generalized core),
/// then for each synthesized envelope BOTH (a) fold it into the live
/// `cashflow_state` so `net_income_at_mfn` / `essential_per_month` reflects
/// the stream this turn onward, AND (b) append it to `log` so the scorer's
/// re-projection + the tax projection see it.
///
/// `In` registrations (the annuity payout, the DI benefit) synthesize income;
/// `Out` registrations (the DI premium) synthesize an essential expense that
/// raises the scorer's essential target. The annuity is unchanged (it always
/// emits `In`).
///
/// **Byte-identity when absent.** With no `Action::RegisterCashflowStream`
/// present (every frictionless TPAW/SPAW path; any `fraction == 0` annuity /
/// no-configured-owner DI composition) the loop body never runs and
/// neither `cashflow_state` nor `log` is touched — goldens stay
/// byte-identical, the same golden-safety bar `apply_pre_fold_trades` /
/// `apply_exogenous_debits` meet.
pub(crate) fn apply_cashflow_registrations(
    actions: &[crate::action::Action],
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::Action;
    for action in actions {
        let Action::RegisterCashflowStream(reg) = action else {
            continue;
        };
        // The path-realized annuity (ADR 0061 part 1) is NOT expanded eagerly
        // here — the runner records it as active and emits one
        // path-deflated year-segment per anniversary (see the loop's step-3c
        // annuity handling). Only the disability-insurance one-month segments
        // (and any future single-shot stream) take this eager expansion.
        if is_path_realized_annuity(reg) {
            continue;
        }
        for ev in synthesize_income_stream_events(reg, ctx.seed, ctx.event_id_counter) {
            let env = ctx.encode_cashflow(&ev);
            // Fold into the LIVE schedule first (so reads this turn onward
            // see it), then append to the log (so scoring re-projects it).
            cashflow_state.fold(&env);
            ctx.append(env);
        }
    }
}

/// Apply component-emitted `Action::StopCashflowStream`s — the on-schedule
/// stop verb (mlmh / ADR 0095), the sibling of [`apply_cashflow_registrations`]
/// (same loop shape: synthesize → fold into `cashflow_state` → append to `log`).
///
/// Scheduled in the same pre-fold band (3c) **after** the registrations for the
/// turn, so a degenerate same-turn start-then-stop (a benefit-end-age boundary)
/// is well-ordered: the start lays the stream down, the stop truncates it to a
/// net zero forward window — not rejected (ADR 0095 acceptance ruling). For each
/// stop it synthesizes one `CashflowEvent::RecurringIncomeStopped` (or
/// `RecurringExpenseStopped`, per `direction`) for `stream_id` at the turn's
/// date and folds it; the existing `schedule_from_log` stop-truncation
/// (`projection.rs`, "`Recurring*Stopped` → truncates the active stream at the
/// stop date") does the rest, so the live schedule + scorer/tax re-projection
/// both drop the stream from `t` onward.
///
/// **Byte-identity when absent.** With no `Action::StopCashflowStream` present
/// (every path today — only the DI benefit's recovery turn emits one) the loop
/// body never runs and neither `cashflow_state` nor `log` is touched — goldens
/// stay byte-identical, the same golden-safety bar `apply_cashflow_registrations`
/// / `apply_exogenous_debits` meet.
pub(crate) fn apply_cashflow_stops(
    actions: &[crate::action::Action],
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::{Action, CashflowDirection};
    for action in actions {
        let Action::StopCashflowStream(stop) = action else {
            continue;
        };
        let ev = match stop.direction {
            CashflowDirection::In => cashflow::CashflowEvent::RecurringIncomeStopped {
                id: stop.stream_id,
                at: ctx.t.date(),
                reason: stop.reason,
            },
            CashflowDirection::Out => cashflow::CashflowEvent::RecurringExpenseStopped {
                id: stop.stream_id,
                at: ctx.t.date(),
                reason: stop.reason,
            },
        };
        let env = ctx.encode_cashflow(&ev);
        // Fold into the LIVE schedule first (so reads this turn onward see the
        // truncation), then append to the log (so scoring re-projects it).
        cashflow_state.fold(&env);
        ctx.append(env);
    }
}

/// Apply component-emitted `Action::ModifyCashflowStream`s — the re-strike verb
/// (ADR 0074 inc6), the sibling of [`apply_cashflow_registrations`] /
/// [`apply_cashflow_stops`] (same loop shape: synthesize → fold into
/// `cashflow_state` → append to `log`). Scheduled in the same pre-fold band (3c)
/// after the registrations, so a same-turn register-then-modify is well-ordered.
/// For each modify it synthesizes one `CashflowEvent::RecurringIncomeModified`
/// (or `RecurringExpenseModified`, per `direction`) `AmountSet` for `stream_id` at
/// the turn's date and folds it; the existing `schedule_from_log` modify handling
/// re-strikes the active stream from `t` onward. Sole consumer: the housing
/// overlay's imputed-rent dividend mirroring the re-struck universal-rent debit.
///
/// **Byte-identity when absent.** With no `Action::ModifyCashflowStream` present
/// the loop body never runs and neither `cashflow_state` nor `log` is touched.
pub(crate) fn apply_cashflow_modifications(
    actions: &[crate::action::Action],
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::{Action, CashflowDirection};
    for action in actions {
        let Action::ModifyCashflowStream {
            stream_id,
            direction,
            amount,
        } = action
        else {
            continue;
        };
        let change = cashflow::RecurringChange::AmountSet(*amount);
        let ev = match direction {
            CashflowDirection::In => cashflow::CashflowEvent::RecurringIncomeModified {
                id: *stream_id,
                change,
                at: ctx.t.date(),
            },
            CashflowDirection::Out => cashflow::CashflowEvent::RecurringExpenseModified {
                id: *stream_id,
                change,
                at: ctx.t.date(),
            },
        };
        let env = ctx.encode_cashflow(&ev);
        cashflow_state.fold(&env);
        ctx.append(env);
    }
}

/// Annuity registration at purchase (ADR 0064, the loop's step 3d). Lays down
/// the FULL-LIFE NOMINAL stream ONCE, eagerly, so the planning consumer sees
/// the whole stream the turn it is bought — fixing the back-loaded-consumption
/// bug where the lazy per-anniversary emitter exposed only a rolling 12-month
/// window (`merrillfront-ia0j`). Two jobs:
///
/// 1. **Record the active annuity.** For each `Action::RegisterCashflowStream`
///    this turn that [`is_path_realized_annuity`], build + push an
///    [`ActiveAnnuity`]. The realization seam still needs it for the tax split
///    (Task 7) and the J&S survivor residual (Task 8).
/// 2. **Emit the full-life NOMINAL stream once.** Synthesize the ENTIRE
///    `payout_months`-long stream via [`synthesize_cashflow_segments`] on a
///    clone of the registration with `expected_inflation_annual = 0.0`. Zeroing
///    π̄ makes the synthesizer's `annual_real_factor = (1+esc)/(1+0) = (1+esc)`,
///    so the emitted per-segment amount is `nominal·(1+esc)^k` — i.e. the
///    NOMINAL contract (flat for Nominal SPIA, `1.03^k` for Graded). The event
///    `category` stays `reg.category` (the `annuity_payout_…` nominal marker),
///    which `synthesize_cashflow_segments` propagates verbatim. The REAL value
///    is restored read-time by the view's price_level deflation (Tasks 4-5) —
///    that deflation must be the ONLY one, so we MUST NOT bake π̄ into the
///    event here (else double-counting).
///
/// Each event is folded into the live `cashflow_state` (so `net_income_at_mfn`
/// / the `fold_portfolio` income credit see the full stream this turn onward)
/// and appended to `log` (so the scorer re-projects it) — the PLAIN mechanism
/// (mirror [`Self::apply_cashflow_registrations`]), NOT the per-segment tax
/// split (that relocates to the realization seam in Task 7). With no annuity on
/// the path `actions` carries no annuity registration, so this is a no-op and
/// goldens stay byte-identical.
pub(crate) fn register_and_emit_annuity_segments(
    actions: &[crate::action::Action],
    active_annuities: &mut Vec<ActiveAnnuity>,
    household: &HouseholdSnapshot,
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::Action;

    for action in actions {
        let Action::RegisterCashflowStream(reg) = action else {
            continue;
        };
        if !is_path_realized_annuity(reg) {
            continue;
        }
        let mut active = ActiveAnnuity {
            reg: reg.clone(),
            last_tag: None,
            basis_recovered: 0.0,
            per_year_exclusion_fractions: Vec::new(),
        };
        // Emit the full-life NOMINAL stream once, tagged the living annuitant
        // (normally the registration's tagged member, alive at purchase). The
        // π̄-zeroed clone makes `synthesize_cashflow_segments` lay down the
        // entire nominal contract (`nominal·(1+esc)^k`); the view deflates it
        // to real at read time (Tasks 4-5). Record the eager tag in `last_tag`
        // so the J&S survivor re-registration (Task 8) fires exactly when the
        // decedent is this stream's tagged annuitant.
        if let Some(tag) = active.living_tag(household) {
            active.last_tag = Some(tag);
            let mut nominal_reg = reg.clone();
            nominal_reg.expected_inflation_annual = 0.0;
            // Apply the n4fo exclusion-ratio tax split (ADR 0062) to EACH
            // yearly segment, threading `basis_recovered` cumulatively across
            // the full eager stream — the same deterministic basis-recovery
            // schedule the old per-anniversary path produced, just laid down at
            // once. The split clones the FacetBag changing only `TaxFacet`, so
            // each segment keeps `PathDependenceFacet::Nominal` (the view still
            // deflates it) and the GROSS nominal amount (taxes are nominal —
            // correct); both halves sum to the full payment, so the planner's
            // `net_income_at_mfn` (which ignores `TaxFacet`) is unchanged.
            // `&active.reg` and `&mut active.basis_recovered` are disjoint
            // fields, so the borrows are fine. `nominal_reg` was π̄-zeroed only
            // for the AMOUNT synthesis; the split reads the registration's real
            // `exclusion_fraction`/`investment_in_contract` via `active.reg`.
            for ev in synthesize_cashflow_segments(
                &nominal_reg,
                tag,
                None,
                ctx.seed,
                ctx.event_id_counter,
            ) {
                let eff = emit_split_annuity_segment(
                    ev,
                    &active.reg,
                    &mut active.basis_recovered,
                    cashflow_state,
                    ctx,
                );
                // Record this payout-year's effective exclusion fraction in
                // order; the J&S survivor re-registration replays it for the
                // survivor's matching absolute payout-year (Task 8).
                active.per_year_exclusion_fractions.push(eff);
            }
        }
        active_annuities.push(active);
    }
}

/// Split ONE synthesized annuity-year segment into its taxable + tax-free
/// components per the registration's `exclusion_fraction` (n4fo / ADR 0062 §2),
/// advancing `basis_recovered` (§72(b)(2)), then fold + log each resulting
/// event with its own deterministic `EventId`. Returns the EFFECTIVE per-
/// payment exclusion fraction the split used (the level fraction, reduced in
/// the basis-recovery crossover year), which the caller stores so the J&S
/// survivor residual continues the current year at the SAME fraction without
/// re-consuming basis.
///
/// With a non-annuity registration (`exclusion_fraction == 0` /
/// `investment_in_contract == 0`) the split is degenerate (one event), and the
/// emitted event's `amount_per_period` is byte-identical to the unsplit path —
/// only the tax facet differs (it becomes `NonQualifiedAnnuityPayout`). The
/// pre-tax score path ignores tax facets, and goldens carry no annuity, so the
/// only observable change is on annuity-bearing, tax-aware runs.
// Live again as of Task 7: called per yearly segment by
// `register_and_emit_annuity_segments` to apply the exclusion-ratio tax split
// on the eager nominal stream (the n4fo split reconnected at the registration
// seam). Threads `basis_recovered` cumulatively across the full stream.
pub(crate) fn emit_split_annuity_segment(
    ev: cashflow::CashflowEvent,
    reg: &crate::action::CashflowStreamRegistration,
    basis_recovered: &mut f64,
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) -> f64 {
    let investment = reg.investment_in_contract.to_f64_lossy();
    let (events, effective_fraction) = split_annuity_year_for_tax(
        ev,
        reg.exclusion_fraction,
        investment,
        basis_recovered,
        ctx.seed,
        ctx.event_id_counter,
    );
    for ev in events {
        let env = ctx.encode_cashflow(&ev);
        cashflow_state.fold(&env);
        ctx.append(env);
    }
    effective_fraction
}

/// J&S-100 survivor re-registration under the EAGER model (ADR 0057 + ADR
/// 0064). The annuity was registered at purchase as the full-life NOMINAL
/// stream tagged the annuitant; `schedule_from_log`'s `stop_stream` truncates
/// that decedent-tagged stream *exclusive* of the death month (last paid month
/// = `death − 1`). When `decedent` was that tagged annuitant and a J&S
/// co-annuitant `spouse` survives, this lays down the WHOLE remaining stream
/// `[death_year .. end]` tagged the survivor — continued geometric (no reset),
/// the death-year segment trimmed to START at `death_ym` so it is gapless with
/// the truncated decedent stream and there is no double-pay (the decedent's
/// post-death segments are in the log but truncated out by `stop_stream`).
///
/// The survivor segments inherit `PathDependenceFacet::Nominal`, so the view
/// deflates them at read time. Their realized tax split REPLAYS the contract's
/// exact per-payout-year exclusion fractions (`per_year_exclusion_fractions`,
/// indexed by absolute payout-year) — so the survivor's realized
/// taxable/tax-free split equals what the decedent's would have been, with no
/// basis double-count (the decedent's truncated post-death segments contribute
/// nothing).
///
/// Only annuities whose eager-tagged member is the decedent AND that are joint
/// with the survivor continue; single-life annuities lapse with their member,
/// and a death of any other member does not perturb the (still-tagged) stream.
pub(crate) fn reregister_active_annuities_to_survivor(
    decedent: MemberId,
    spouse: MemberId,
    active_annuities: &[ActiveAnnuity],
    cashflow_state: &mut CashflowState,
    ctx: &mut EmitCtx<'_>,
) {
    use cashflow::schedule::YearMonth;
    let death_ym = YearMonth::from_date(ctx.t.date());
    for active in active_annuities {
        // Continue only the annuities the decedent was actually PAYING: the
        // decedent must be the member the eager stream is tagged to (so this
        // death truncates it), and the J&S set must include the surviving
        // spouse (single-life streams lapse with their member; a death of any
        // other member doesn't perturb the still-tagged stream).
        if active.last_tag != Some(decedent) || !active.members().contains(&spouse) {
            continue;
        }
        // Re-register the FULL remaining stream tagged the survivor. The
        // π̄-zeroed clone makes `synthesize_cashflow_segments` lay down the
        // remaining nominal segments [death_year..end]; `emit_from =
        // Some(death_ym)` trims the death-year segment to START at the death
        // month (gapless with the decedent stream truncated at death − 1) and
        // drops earlier years, WITHOUT resetting the geometric (the real amount
        // stays indexed by the absolute payout-year). The view deflates these
        // `Nominal`-tagged flows at read time.
        let mut nominal_reg = active.reg.clone();
        nominal_reg.expected_inflation_annual = 0.0;
        let survivor_segments = synthesize_cashflow_segments(
            &nominal_reg,
            spouse,
            Some(death_ym),
            ctx.seed,
            ctx.event_id_counter,
        );
        // Absolute payout-year index containing the death: payout-years are
        // keyed off the FIRST payout month (`purchase_month + 1`), so year `k`
        // covers `[first_payout + 12k, first_payout + 12k + 11]`. The first
        // survivor segment is the death-year (k = death_year); subsequent
        // segments are death_year + 1, .... Clamp to ≥ 0 (a death at/before the
        // first payout starts at year 0).
        let first_payout_ym = YearMonth::from_date(active.reg.purchase_month).add_months(1);
        let months_since_first = (death_ym.year() as i64 * 12 + death_ym.month() as i64)
            - (first_payout_ym.year() as i64 * 12 + first_payout_ym.month() as i64);
        let death_year = (months_since_first.max(0) / 12) as usize;
        for (i, ev) in survivor_segments.into_iter().enumerate() {
            // Replay the contract's exact per-payout-year exclusion fraction
            // for this survivor segment's absolute payout-year. The decedent's
            // eager split already consumed basis for these years, but those
            // post-death segments are truncated out by `stop_stream`, so the
            // survivor's replay restores the correct realized tax WITHOUT
            // double-counting basis. Years past the recorded schedule (defensive
            // — shouldn't happen) fall back to fully taxable (frac 0.0).
            let frac = active
                .per_year_exclusion_fractions
                .get(death_year + i)
                .copied()
                .unwrap_or(0.0);
            let events = split_segment_at_fraction(ev, frac, ctx.seed, ctx.event_id_counter);
            for ev in events {
                let env = ctx.encode_cashflow(&ev);
                cashflow_state.fold(&env);
                ctx.append(env);
            }
        }
    }
}

/// Apply exogenous CREDITS for one turn (zrxu, ADR 0058) — the post-fold
/// inflow mirror of [`Self::apply_exogenous_debits`]. For each
/// `Action::ExogenousCredit` (today only a life-insurance death benefit) it
/// credits per-account balances via
/// [`PortfolioState::apply_exogenous_credit`] — a PURE dollar inflow, NO lot
/// realization (the benefit is tax-free cash with no embedded gain: the
/// credit mints a fresh basis==value lot at `t`'s date and preserves the
/// account's existing lots — c5dw2x / ADR 0075), so it is correct on the
/// last-death turn where the lot-sell re-realization is suppressed (9zk.70:
/// the credit realizes nothing). The proceeds land in `portfolio_state`,
/// which the scorer reads directly as the post-everything estate
/// (`score.rs::compute_lifespan_and_terminal_wealth`).
///
/// Ordinary credits emit no income event. Nominal tax refunds emit a priced
/// `TaxRefunded` receipt after crediting the balance; that receipt is a
/// cashflow projection no-op. For other credits this mirrors the annuity
/// premium's `apply_pre_fold_trade` discipline (ADR 0051 §3: "only moves the
/// dollars"): the CA death benefit is income-tax-free, so there is no
/// taxable line to record, and the scorer reads the balance, not a
/// re-projection of an income event. Emitting a (tax-free) `IncomeObserved`
/// would risk a downstream re-projection double-counting it into wealth, so
/// we keep the credit a pure scalar movement.
///
/// **Byte-identity when absent.** With no `Action::ExogenousCredit` present
/// (every frictionless path; any `coverage == 0` life composition) the loop
/// body never runs and `portfolio_state` is untouched — goldens stay
/// byte-identical, the same bar `apply_exogenous_debits` /
/// `apply_pre_fold_trades` meet.
pub(crate) fn apply_exogenous_credits(
    actions: &[crate::action::Action],
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
) {
    use crate::action::Action;
    let at = ctx.t.date();
    for action in actions {
        let Action::ExogenousCredit {
            per_account_attribution,
            kind,
        } = action
        else {
            continue;
        };
        if let crate::action::ExogenousCreditKind::NominalTaxRefund { year } = kind {
            let valuation = portfolio_state.accounting_valuation();
            let level = valuation.usd_price_level();
            let reduction: rust_decimal::Decimal =
                per_account_attribution.values().map(|v| v.amount()).sum();
            assert!(
                per_account_attribution
                    .values()
                    .all(|v| v.amount() >= rust_decimal::Decimal::ZERO)
            );
            // A reduced bill first cancels debt. Refunding unpaid taxes as cash
            // would create wealth while leaving the liability outstanding.
            let nominal = portfolio_state
                .reduce_unpaid_nominal_tax(*year, domain::currency::Currency::new(reduction))
                .amount();
            let mut refund_left = nominal;
            let credits = per_account_attribution
                .iter()
                .map(|(id, amount)| {
                    assert!(amount.amount() >= rust_decimal::Decimal::ZERO);
                    let refund = refund_left.min(amount.amount());
                    refund_left -= refund;
                    let account = portfolio_state
                        .account(id)
                        .expect("missing nominal-refund account");
                    let fx = if account.currency == domain::currency::CurrencyFacet::Cad {
                        portfolio_state
                            .cad_to_usd()
                            .map(|r| r.rate())
                            .unwrap_or(rust_decimal::Decimal::ONE)
                    } else {
                        rust_decimal::Decimal::ONE
                    };
                    assert!(fx > rust_decimal::Decimal::ZERO);
                    // The shared credit fold takes native account face amounts.
                    (
                        *id,
                        domain::currency::Currency::<domain::currency::USD>::new(
                            refund / level / fx,
                        ),
                    )
                })
                .collect();
            portfolio_state.apply_exogenous_credit(&credits, at);
            if nominal > rust_decimal::Decimal::ZERO {
                ctx.append_valued_tax_observation(
                    &cashflow::CashflowEvent::TaxRefunded {
                        year: *year,
                        amount: domain::currency::Currency::new(nominal / level),
                        refunded_at: at,
                    },
                    valuation,
                );
            }
        } else {
            portfolio_state.apply_exogenous_credit(per_account_attribution, at);
        }
    }
    emit_acquisition_reversals(portfolio_state, ctx);
}

/// Apply exogenous debits for one turn (merrillfront-0me). For each
/// `Action::ExogenousDebit`:
///   1. Realizes non-cash drains via `realize_attribution` (lot drains +
///      `TradeEvent::Sell` + per-account-type `IncomeObserved`) — UNLESS
///      `realize_drains` is false (9zk.70: the last-death turn, where the
///      deemed disposition already realized these lots and a re-realization
///      would be double-counted by the report).
///   2. Debits per-account balances via
///      `PortfolioState::apply_exogenous_debit`.
///   3. Emits one `CashflowEvent::TaxPaid` per `TaxObligation` in the kind.
///
/// Steps 2 and 3 always run; only the step-1 lot re-realization is gated by
/// `realize_drains`. The strategy never sees these actions; with no
/// settlement rewriter attached no `ExogenousDebit` is ever emitted, so
/// this stage is a no-op and goldens stay byte-identical.
pub(crate) fn apply_exogenous_debits(
    realize_drains: bool,
    sell_emission: SellEmission,
    actions: &[crate::action::Action],
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
) {
    use crate::action::{Action, ExogenousDebitKind};

    // Old arrears are paid first from this turn's actual balances. Their tax
    // years have already been assessed; never consume loss banks again.
    let arrears = portfolio_state.take_unpaid_tax_for_payment();
    tax_payments::pay(
        arrears,
        &BTreeMap::new(),
        realize_drains,
        sell_emission,
        portfolio_state,
        ctx,
        owners,
    );
    for action in actions {
        let Action::ExogenousDebit {
            per_account_attribution,
            kind,
        } = action
        else {
            continue;
        };
        let payments = match kind {
            ExogenousDebitKind::Tax { payments } if !payments.is_empty() => Some(payments.clone()),
            ExogenousDebitKind::NominalTax { payments } => {
                let valuation = portfolio_state.accounting_valuation();
                Some(
                    payments
                        .iter()
                        .map(|p| p.at_payment_valuation(valuation))
                        .collect(),
                )
            }
            _ => None,
        };
        if let Some(payments) = payments {
            tax_payments::pay(
                payments,
                per_account_attribution,
                realize_drains,
                sell_emission,
                portfolio_state,
                ctx,
                owners,
            );
            continue;
        }
        // Tax sales use one receipt for values, quantities and emitted gains.
        // On the terminal-death turn only the gain emission is suppressed.
        // Premiums and cash-value draws retain their non-realizing treatment.
        let realizes = matches!(kind, ExogenousDebitKind::Tax { .. });
        if realizes {
            withdraw_tax_attribution(
                realize_drains,
                sell_emission,
                per_account_attribution,
                portfolio_state,
                ctx,
                owners,
            );
        } else {
            portfolio_state.apply_exogenous_debit(per_account_attribution, false);
        }
        // 3. Emit one TaxPaid per TaxObligation (Tax only). An
        //    `InsurancePremium` is NOT a tax payment, so it emits no
        //    `TaxPaid` — only the balance debit above (zrxu, ADR 0058).
        match kind {
            ExogenousDebitKind::NominalTax { .. } => unreachable!("nominal obligations paid above"),
            ExogenousDebitKind::Tax { payments } => {
                for p in payments {
                    let ev = cashflow::CashflowEvent::TaxPaid {
                        jurisdiction: p.jurisdiction,
                        year: p.year,
                        amount: p.amount,
                        paid_at: ctx.t.date(),
                    };
                    ctx.append_valued_tax_observation(&ev, portfolio_state.accounting_valuation());
                }
            }
            ExogenousDebitKind::InsurancePremium { coverage: _ } => {
                // No TaxPaid: the premium is an external charge, not a tax.
            }
            ExogenousDebitKind::CashValueDraw => {
                // No TaxPaid: a whole-life cash-value drawdown / absorption
                // (7iky) is a pure dollar movement on the CV account, not a
                // tax payment. Like `InsurancePremium`, only the balance
                // debit above applies.
            }
        }
    }
}

/// Death handling for one turn. For each member who died this turn:
///
/// - NON-last death (a36 Task 2, ITA 70(6)): if a spouse is STILL ALIVE
///   (the death folded at step 1, so `surviving_spouse_of` reflects it),
///   emit `AccountEvent::Retitled` for every account whose
///   `tax_attribution` is `SoleOwner(decedent)`, transferring ownership to
///   the surviving spouse at ACB. Lots/balances are untouched (rollover at
///   ACB, no deemed disposition). Plus the ADR 0057 J&S-100 survivor
///   re-registration when the decedent was an active annuity's tagged
///   annuitant (a no-op while `active_annuities` is empty).
///
/// - LAST death (a36 Task 5, ITA 70(5)): if NO spouse survives, the
///   decedent's non-registered capital property is deemed disposed at FMV.
///   Emit one `CashflowEvent::IncomeObserved` LTCG line per taxable account
///   (FMV − ACB), attributed to the decedent. These carry NO balance/lot
///   change — the gain is informational; the tax debit is settled
///   downstream — so frictionless goldens stay byte-identical.
pub(crate) fn handle_deaths_at_turn(
    deceased_this_turn: &[MemberId],
    household_state: &HouseholdSnapshot,
    active_annuities: &[ActiveAnnuity],
    states: &mut SimStates,
    ctx: &mut EmitCtx<'_>,
) {
    for &decedent in deceased_this_turn {
        match household_state.surviving_spouse_of(decedent) {
            Some(spouse) => {
                let inherited: Vec<_> = states
                    .accounts
                    .iter()
                    .filter(|(_, a)| {
                        a.tax_attribution
                            == domain::tax_attribution::TaxAttribution::SoleOwner(decedent)
                    })
                    .map(|(id, _)| *id)
                    .collect();
                roll_over_to_spouse(
                    decedent,
                    spouse,
                    &mut states.accounts,
                    &mut states.portfolio,
                    ctx,
                );
                for id in inherited {
                    states
                        .portfolio
                        .retitle_funding(id, household_state.dob_of(spouse));
                }
                // ADR 0057 J&S-100 survivorship under the yearly model
                // (ADR 0061 part 1): if the decedent was the tagged member
                // of an active annuity payout and a spouse survives, the
                // payout continues (J&S-100 pays while EITHER alive).
                // `schedule_from_log` truncated the decedent's CURRENT-year
                // segment at this death (folded at step 1); re-register
                // ONLY the remainder of that current year tagged the
                // SURVIVOR (gapless, same real amount). FUTURE years are
                // laid down tagged the survivor by the per-turn anniversary
                // emitter (step 3d) — this is the simplification over the
                // prior "re-register all remaining years" residual. Folded
                // into `cashflow_state` + appended here.
                reregister_active_annuities_to_survivor(
                    decedent,
                    spouse,
                    active_annuities,
                    &mut states.cashflow,
                    ctx,
                );
            }
            None => {
                // A continuing estate/beneficiary needs its own taxpayer and
                // inherited currency cost. Only the household's terminal mark
                // is connected here; do not keep spending a dead owner's pool.
                assert!(
                    household_state.n_alive_members() == 0
                        || !(states.portfolio.usd_cash_book().is_some_and(|book| {
                            book.accounts().any(|(_, held)| held.owner == decedent)
                        }) || states.portfolio.cad_cash_book().is_some_and(|cash| {
                            cash.book()
                                .accounts()
                                .any(|(_, held)| held.owner == decedent)
                        })),
                    "non-spousal currency inheritance requires beneficiary accounting"
                );
                realize_deemed_disposition(decedent, &states.accounts, &states.portfolio, ctx);
            }
        }
    }
}

/// Spousal rollover at a non-last death (ITA 70(6) + IRC §1014, a36 Task 2 /
/// ADR 0096 iem9). Emit one `AccountEvent::Retitled` per account whose
/// `tax_attribution` is `SoleOwner(decedent)`, transferring `to_owners =
/// {spouse}` + `to_attribution = SoleOwner(spouse)`. Appends each event to
/// `log` and folds it into `account_state` so subsequent turns (and a later
/// decedent's death) see the new ownership.
///
/// **Per-jurisdiction basis at the rollover (ADR 0096 iem9):**
/// - **CA — ITA §70(6):** ownership rolls over at ACB, no deemed disposition.
///   `ca_per_unit` is UNCHANGED.
/// - **US — IRC §1014:** the inherited property's US basis steps UP to
///   date-of-death FMV, extinguishing the embedded US gain. We rewrite
///   `us_per_unit ← FMV-per-unit` on every lot of each rolled account
///   (`PortfolioState::step_up_us_basis_to_fmv`). This is the single write that
///   diverges the two jurisdictions' basis; survivor-phase US realized gains
///   then read the stepped-up basis (smaller US gain, smaller US tax pre-FTC).
///
/// Sleeve VALUES, balances, and quantities are untouched — only `us_per_unit`
/// changes. With NO death (every frictionless path) this is never called, so
/// goldens stay byte-identical; the first observable divergence is exactly this
/// step-up on a survivor-phase tax-aware run.
///
/// Only accounts present in `account_state` are emitted for, so the strict
/// `Retitled`-before-`Opened` fold can never fire `MissingPrerequisite`.
pub(crate) fn roll_over_to_spouse(
    decedent: MemberId,
    spouse: MemberId,
    account_state: &mut BTreeMap<AccountId, portfolio::Account>,
    portfolio_state: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
) {
    use domain::tax_attribution::TaxAttribution;
    use portfolio::AccountEvent;
    use std::collections::BTreeSet;

    // Snapshot the decedent's SoleOwner account ids first; emitting +
    // folding below mutates `account_state`, so we can't borrow it across
    // the loop.
    let pooled = portfolio_state.pooled_book().is_some();
    let unresolved_before = portfolio_state.unresolved_inherited_losses().len();
    let to_roll: Vec<AccountId> = if pooled {
        portfolio_state
            .roll_over_bound_accounts(decedent, spouse, ctx.t.date(), account_state)
            .expect("pooled spousal ownership transition")
    } else {
        account_state
            .iter()
            .filter(|(_, acct)| {
                matches!(&acct.tax_attribution, TaxAttribution::SoleOwner(m) if *m == decedent)
            })
            .map(|(id, _)| *id)
            .collect()
    };

    let unresolved = portfolio_state.unresolved_inherited_losses().len() - unresolved_before;
    if unresolved > 0 {
        eprintln!(
            "WARN: {unresolved} US replacement-loss windows crossed inheritance; tax treatment remains unresolved and blocks recommendation publication"
        );
    }

    for account in to_roll {
        let ev = AccountEvent::Retitled {
            account,
            to_owners: BTreeSet::from([spouse]),
            to_attribution: TaxAttribution::SoleOwner(spouse),
        };
        let id = ctx.next_event_id();
        let env = portfolio::codec::account::encode(&ev, id, ctx.t, ctx.t, ctx.actor.clone());
        // Fold into the live account state so a later decedent's rollover
        // reads the new ownership, then append the envelope to the log.
        if !pooled {
            events::Projection::apply(&portfolio::AccountProjection, account_state, &env)
                .expect("Retitled folds (account exists in projection)");
        }
        ctx.append(env);
        // IRC §1014 step-up (ADR 0096 iem9): the survivor inherits the
        // decedent's US basis at date-of-death FMV. Rewrites `us_per_unit`
        // plus its adjusted holding coordinate (IRC §1223(9)); actual purchase
        // dates remain unchanged. `ca_per_unit` carries over at ACB (ITA §70(6)).
        // This is a tax attribute, not a realization or balance movement.
        if !pooled {
            portfolio_state.step_up_us_basis_to_fmv(&account, ctx.t.date());
        }
    }
}

/// Deemed disposition at the LAST death (ITA 70(5), a36 Task 5). For each
/// of the decedent's `SoleOwner` non-registered (Taxable / CaNonRegistered)
/// accounts with a nonzero embedded gain, emit ONE
/// `CashflowEvent::IncomeObserved` LTCG line (FMV − ACB), attributed to the
/// decedent. We emit **one event per taxable account** (mirroring the
/// realized-gain emission in `emit_taxable_realization`, which emits one
/// `IncomeObserved` per income line; the per-account split keeps line items
/// traceable). Accounts with exactly-zero gain are skipped — matching the
/// `gain != 0.0` guard in `realize_taxable_withdrawal_at_fx`.
///
/// `account_state` carries the per-account `AccountType` + attribution;
/// `portfolio_state` carries the live FMV (sleeve value) + lot bases. We
/// compute the native CAD gain inline as `balance()/sale_fx − Σ(lot.basis.ca_per_unit ·
/// lot.quantity)` over the decedent's taxable accounts (the deemed-
/// disposition gain, ITA §70(5) — the CA ACB, ADR 0096). NO balance/lot mutation here: the gain
/// is informational; the terminal tax debit is settled downstream at the
/// death turn by `tax_optimize`'s `TaxSettlementRewriter` (a36 Task 6).
/// Explicit USD currency custody contributes nominal currency-gain observations
/// through its shared ACB ledger. Those join the individual's annual currency
/// net rather than being reclassified as security gains or spendable income.
/// Frictionless goldens stay byte-identical.
pub(crate) fn realize_deemed_disposition(
    decedent: MemberId,
    account_state: &BTreeMap<AccountId, portfolio::Account>,
    portfolio_state: &PortfolioState,
    ctx: &mut EmitCtx<'_>,
) {
    use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::account_type::AccountType;
    use domain::currency::{Currency, USD};
    use domain::tax_attribution::TaxAttribution;

    // Deemed currency gains use nominal source custody and the same ACB
    // disposal operation as an actual payment. Validate the entire set before
    // emitting anything. No cash is moved; terminal payment below already
    // suppresses re-realization of property valued in this final assessment.
    let currency_dispositions = portfolio_state
        .terminal_currency_dispositions(decedent, account_state)
        .expect("terminal currency requires current custody, ownership, cost and FX");
    let sale_date = ctx.t.date();
    for disposition in currency_dispositions {
        if !disposition.gain.amount().is_zero() {
            ctx.append_valued_tax_observation(
                &disposition.tax_observation(
                    format!("terminal-currency-{}", disposition.account).into(),
                    sale_date,
                ),
                portfolio_state.accounting_valuation(),
            );
        }
    }
    for (id, acct) in account_state {
        // SoleOwner(decedent) + non-registered (taxable) only — the
        // deemed-disposition ownership predicate (ITA §70(5)).
        if !matches!(&acct.tax_attribution, TaxAttribution::SoleOwner(m) if *m == decedent) {
            continue;
        }
        if !matches!(
            acct.account_type,
            AccountType::Taxable | AccountType::CaNonRegistered
        ) {
            continue;
        }
        let Some(runtime) = portfolio_state.account(id) else {
            continue;
        };
        let fmv = runtime.balance();
        // ITA §70(5) deemed disposition is a CA capital gain (the emission is
        // tagged `DeemedDispositionGain`; US §1014 makes it a non-event), so
        // the ACB sum reads `ca_per_unit` (ADR 0096). After a §1014 step-up at
        // an EARLIER first death, the US side correctly no longer sees this
        // gain because US settlement reads the stepped-up `us_per_unit`.
        let acb = portfolio_state
            .current_ca_cost(*id)
            .expect("deemed disposition requires current Canadian custody and cost");
        let gain = fmv / portfolio_state.tax_cad_to_usd() - acb;
        // Skip exactly-zero gains (mirrors the realized-gain bucket guard).
        if gain == 0.0 {
            continue;
        }
        let amount = Currency::<USD>::from_f64(gain);
        let ev = cashflow::CashflowEvent::IncomeObserved {
            id: "deemed_disposition".into(),
            category: "capital_gains".into(),
            member: decedent,
            amount,
            at: sale_date,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                // a36 Task 8: CA capital gain (ITA §70(5)), US non-event
                // (IRC §1014 basis step-up) — NOT a plain LTCG, which
                // would (wrongly) tax the gain on the US return too.
                tax: TaxFacet::DeemedDispositionGain,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Cad,
            },
        };
        ctx.append_valued_tax_observation(&ev, portfolio_state.accounting_valuation());
    }
}

/// Apply the housing overlay's per-turn [`Action::SetHousingPosition`] to the
/// net-worth ledger (ADR 0074 Decision 3, v4 inc3). The LAST such Action in the
/// turn wins (a household owns at most one home per phase; the overlay emits one
/// per owned phase, and phases do not overlap — the defensive last-wins keeps a
/// single net-worth position rather than summing). With no housing overlay
/// present no `SetHousingPosition` is emitted and this is a no-op, so every
/// pre-housing golden is byte-identical.
pub(crate) fn apply_housing_position(
    actions: &[crate::action::Action],
    portfolio_state: &mut PortfolioState,
) {
    use crate::action::Action;
    for action in actions {
        if let Action::SetHousingPosition {
            home_value,
            mortgage_balance,
        } = action
        {
            portfolio_state.set_housing_position(crate::portfolio_state::HousingPosition {
                home_value_cad: home_value.to_f64_lossy(),
                mortgage_balance_cad: mortgage_balance.to_f64_lossy(),
            });
        }
    }
}

/// Realize the US §121 sale gain on a lifetime principal-residence sale (ADR 0074
/// inc5). For each [`Action::RealizeHomeSaleGain`] this appends a
/// `CashflowEvent::IncomeObserved` tagged `TaxFacet::PrincipalResidenceGainUS` —
/// the exact mirror of [`realize_deemed_disposition`]'s emission: a US long-term
/// capital gain the CA/BC return ignores (the §40(2)(b) PRE), settled at the
/// year's tax boundary by the sequencer reading this log. The overlay has already
/// applied the §121 $500k MFJ exclusion, so only the taxable excess (`> 0`)
/// arrives; a zero gain emits nothing. Moves NO cash — the proceeds ride a
/// separate one-month tax-free credit stream. With no sale this is a no-op and
/// every golden stays byte-identical.
pub(crate) fn apply_home_sale_gain(actions: &[crate::action::Action], ctx: &mut EmitCtx<'_>) {
    for action in actions {
        if let crate::action::Action::RealizeHomeSaleGain {
            member,
            taxable_gain,
        } = action
        {
            append_home_sale_tax(
                *member,
                *taxable_gain,
                cashflow::TaxFacet::PrincipalResidenceGainUS,
                None,
                ctx,
            );
        }
    }
}

fn append_home_sale_tax(
    member: domain::id::MemberId,
    amount: domain::currency::Currency<domain::currency::USD>,
    tax: cashflow::TaxFacet,
    valuation: Option<cashflow::accounting::AccountingValuation>,
    ctx: &mut EmitCtx<'_>,
) {
    if amount.to_f64_lossy() <= 0. {
        return;
    }
    // Nominal gain comes from the source-date residence ledger. Real event
    // amount plus its source valuation round-trips through the shared tax engine.
    let amount = valuation.map_or(amount, |v| {
        domain::currency::Currency::new(amount.amount() / v.usd_price_level())
    });
    let ev = cashflow::CashflowEvent::IncomeObserved {
        id: "principal_residence_sale".into(),
        category: "capital_gains".into(),
        member,
        amount,
        at: ctx.t.date(),
        facets: cashflow::FacetBag {
            category: cashflow::CategoryFacet::TaxObservation,
            path_dependence: cashflow::PathDependenceFacet::Independent,
            tax,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    match valuation {
        Some(v) => ctx.append_valued_tax_observation(&ev, v),
        None => ctx.append_tax_observation(&ev),
    }
}

/// Net-worth snapshot for one turn (ADR 0061). If this turn's month index is
/// configured, emit a `PortfolioEvent::BalanceObserved` carrying the
/// POST-fold (post-debit) total balance. DEFAULT empty `snapshot_months` ⇒
/// this never fires ⇒ logs/goldens are byte-identical. Runs before the
/// last-death break so a snapshot at the terminal (last-death) turn is still
/// recorded; the terminal balance == `total_balance()` here (step-4 fold,
/// unaffected by the suppressed 4a/4b lot re-realization).
pub(crate) fn emit_net_worth_snapshot(
    snapshot_months: &std::collections::BTreeSet<u32>,
    portfolio_state: &PortfolioState,
    horizon_start: Timestamp,
    ctx: &mut EmitCtx<'_>,
) {
    if !snapshot_months.is_empty() {
        let m = ctx.t.months_since(horizon_start);
        if snapshot_months.contains(&m) {
            use rust_decimal::prelude::FromPrimitive;
            // NET WORTH, not investable balance (ADR 0074 Decision 3, inc3 Step
            // B): the net-worth snapshot (`nw_cvar_oct_2040`) counts owned-home
            // equity. `net_worth_f64 == total_balance` with no home ⇒ every
            // pre-housing golden snapshot is byte-identical.
            let total = portfolio_state.net_worth_f64();
            let dec = rust_decimal::Decimal::from_f64(total).unwrap_or(rust_decimal::Decimal::ZERO);
            let ev = portfolio::PortfolioEvent::BalanceObserved {
                total: domain::currency::Currency::<domain::currency::USD>::new(dec),
            };
            let env = portfolio::codec::portfolio::encode(
                &ev,
                ctx.next_event_id(),
                ctx.t,
                ctx.t,
                ctx.actor.clone(),
            );
            ctx.append(env);
        }
    }
}

/// Price-level series the strategy views receive this turn
/// (merrillfront-ia0j / ADR 0064): the realized closing P(m) map (months ≤ t)
/// is extended, then shifted to opening prices for pre-growth cashflows,
/// with an expected-ahead tail compounding at `pi_annual` over the
/// horizon — any active nominal annuity's registration
/// `expected_inflation_annual` captured at TURN START (an annuity purchased
/// THIS turn must not retroactively change the tail this turn's views
/// compound at — nwn7); `0.0` with no annuity active and on inflation-free
/// fixtures. `None` when no inflation is realized AND none expected (the
/// empty-map case), so the view stays price-level-free → byte-identical.
///
/// nwn7 gate: `Nominal` flows are the ONLY reader of P(m)
/// (`CashflowView::amount_in_usd_f64` deflation), and none exist in the
/// live schedule on annuity-less paths — so the O(horizon) tail
/// materialization (plus its per-turn deep clones into the act and fold
/// views) would compute values nothing can read. Supply an EMPTY series
/// instead: `Some` keeps `SimView::cashflow()` off its per-call log-fold
/// fallback, and the map is provably unread while `has_nominal_flows()` is
/// false (byte-identical by vacuity). The returned flag is the gate;
/// [`recheck_turn_price_level_series`] re-checks it mid-turn — an annuity
/// registering this turn flips it.
pub(crate) fn turn_price_level_series(
    realized_price_levels: &BTreeMap<YearMonth, rust_decimal::Decimal>,
    cashflow_state: &CashflowState,
    pi_annual: f64,
    horizon: &TimeRange,
    required_by_accounting: bool,
) -> (Option<PriceLevelSeries>, bool) {
    let build_series = || {
        Some(extend_price_level_with_expected_tail(
            realized_price_levels,
            pi_annual,
            YearMonth::from_date(horizon.start_at.date()),
            horizon.len_months,
        ))
    };
    let series_gated_empty = !required_by_accounting
        && !realized_price_levels.is_empty()
        && !cashflow_state.has_nominal_flows();
    let price_level_series = if realized_price_levels.is_empty() {
        None
    } else if series_gated_empty {
        Some((BTreeMap::new(), rust_decimal::Decimal::ONE))
    } else {
        build_series()
    };
    (price_level_series, series_gated_empty)
}

/// nwn7 gate re-check: an annuity that registered THIS turn (during step-3d
/// materialization) put its Nominal payout stream into the live schedule
/// AFTER the gated turn-start build — the fold view reads those payouts via
/// `net_income_at_mfn`, so it must carry the REAL series. Rebuilding with
/// the turn-start π̄ yields exactly the series the ungated pre-nwn7 code
/// handed this view. Flips at most once per path; every turn after, the
/// top-of-turn build is already real.
pub(crate) fn recheck_turn_price_level_series(
    price_level_series: Option<PriceLevelSeries>,
    series_gated_empty: bool,
    realized_price_levels: &BTreeMap<YearMonth, rust_decimal::Decimal>,
    cashflow_state: &CashflowState,
    pi_annual: f64,
    horizon: &TimeRange,
) -> Option<PriceLevelSeries> {
    if series_gated_empty && cashflow_state.has_nominal_flows() {
        Some(extend_price_level_with_expected_tail(
            realized_price_levels,
            pi_annual,
            YearMonth::from_date(horizon.start_at.date()),
            horizon.len_months,
        ))
    } else {
        price_level_series
    }
}

impl<C: SamplerChain, St: Strategy> MCRunner<C, St> {
    /// Consume the runner and return its strategy. Lets a caller run a
    /// preliminary pass (e.g. ADR 0080's expected-investment-tax estimation),
    /// then recover the (non-`Clone`) strategy to inject the result and build
    /// the scoring runner — without requiring `St: Clone`.
    pub fn into_strategy(self) -> St {
        self.strategy
    }

    /// Run horizon: half-open monthly range starting at `turns[0]` with
    /// length `turns.len()`. Empty turns yield a degenerate
    /// `TimeRange::new(Timestamp::now(), 0)` so the runner stays
    /// constructible with no turns (used by some unit tests).
    pub fn horizon(&self) -> TimeRange {
        match self.turns.first() {
            Some(&start) => TimeRange::new(start, self.turns.len() as u32),
            None => TimeRange::new(Timestamp::now(), 0),
        }
    }

    /// Build a `SimView` over a completed-path result. Plumbs the
    /// runner's per-path final portfolio state + reprojected household
    /// snapshot from the completed log. Used by Phase 3 scoring to
    /// read realized withdrawals / wealth at path end.
    ///
    /// Allocates `PreferenceSnapshot::default()` + empty
    /// `CashflowState` / `MarketState` lazily inside; callers that need
    /// non-empty versions can build a SimView by hand from
    /// `PathResult.log` + their own state borrows.
    pub fn view_for_completed_path<'a>(
        &'a self,
        result: &'a PathResult,
        scratch: &'a mut CompletedPathScratch,
    ) -> SimView<'a> {
        // ADR 0079: thread the withholding table so the SCORER reads income net
        // of earned-income tax — realized take-home pay, not gross, funds the
        // goal scorecard. `None` ⇒ byte-identical (frictionless scoring).
        completed_path_view(result, self.horizon(), scratch)
            .with_withholding_rates(self.withholding_rates.as_ref())
    }
}

/// Scratch buffer for `view_for_completed_path` — holds the
/// reprojected states the returned `SimView` borrows. Construct
/// empty with `CompletedPathScratch::new()`; the runner's
/// `view_for_completed_path` overwrites every field.
pub struct CompletedPathScratch {
    pub market: MarketState,
    pub cashflow: CashflowState,
    pub preference: PreferenceSnapshot,
    pub household: HouseholdSnapshot,
    pub tax: TaxState,
    pub horizon: TimeRange,
}

impl CompletedPathScratch {
    pub fn new() -> Self {
        Self {
            market: MarketState::empty(),
            cashflow: CashflowState::empty(),
            preference: PreferenceSnapshot::default(),
            household: HouseholdSnapshot::empty(),
            tax: TaxState::default(),
            horizon: TimeRange::new(Timestamp::now(), 0),
        }
    }
}

impl Default for CompletedPathScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// Resolve the `MemberId` that realized gains on this account attribute to.
///
/// **Joint-account simplification (TODO):** for `SplitByContribution` and
/// `JointAndSeveral`, this picks the first owner in `MemberId` order. A
/// faithful split would attribute realized gains per contribution share /
/// per joint-and-several rule; that lives downstream in the tax engine's
/// attribution layer (ADR 0035). Here we pick a deterministic single member
/// so the emitted `IncomeObserved` is well-formed.
///
/// Returns `None` only when a split/joint attribution carries no resolvable
/// member at all (empty shares AND empty `legal_owners`) — a malformed
/// account. We deliberately do NOT mint a fresh `MemberId` in that case: a
/// random member would break golden reproducibility (non-deterministic event
/// payload). Callers skip realized-gain emission for such an account; the
/// `debug_assert!` flags it in debug builds.
pub(crate) fn resolve_owner(account: &portfolio::Account) -> Option<MemberId> {
    use domain::tax_attribution::TaxAttribution;
    let resolved = match &account.tax_attribution {
        TaxAttribution::SoleOwner(m) => Some(*m),
        // First owner in deterministic order; see fn doc.
        TaxAttribution::SplitByContribution(shares) => shares
            .keys()
            .next()
            .copied()
            .or_else(|| account.legal_owners.iter().next().copied()),
        TaxAttribution::JointAndSeveral(members) => members
            .iter()
            .next()
            .copied()
            .or_else(|| account.legal_owners.iter().next().copied()),
    };
    debug_assert!(
        resolved.is_some(),
        "account {:?} has a split/joint tax attribution but no resolvable owner",
        account.id
    );
    resolved
}

/// Per-path tracking for an active annuity payout (ADR 0061 part 1). The runner
/// remembers the registration at purchase `t*` and emits ONE year-segment per
/// anniversary as the path reaches it, deflating each by the PATH-REALIZED
/// cumulative price level instead of the registration's mean π̄ (the bug the ADR
/// fixes). This is the only `RegisterCashflowStream` consumer routed lazily; the
/// disability-insurance overlay (one-month segments, `payout_months == 1`) stays
/// on the eager [`synthesize_income_stream_events`] path, byte-identical.
///
/// The synthesized segments carry `escalator = 0`, `expected_inflation = 0`
/// (a unit `annual_real_factor`) and a one-year `payout_months` so
/// [`synthesize_cashflow_segments`] lays down a single flat 12-month segment at
/// the pre-computed real amount — same facets / category / id-minting as the
/// eager path, only the deflation source differs.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct ActiveAnnuity {
    /// The original registration (carries nominal, escalator, category, the J&S
    /// `condition`, `purchase_month`, `payout_months`, direction/essential).
    /// `pub(crate)`: the kernel's v2d loop reads `expected_inflation_annual`
    /// for the π̄ tail, exactly as the oracle loop does.
    pub(crate) reg: crate::action::CashflowStreamRegistration,
    /// The member the eager full-life stream is tagged to (the annuitant alive at
    /// purchase — normally the registration's tagged member). `schedule_from_log`
    /// truncates this stream on that member's death; the J&S survivor
    /// re-registration (`reregister_active_annuities_to_survivor`) fires ONLY when
    /// the decedent is THIS member AND a J&S co-annuitant survives — a death of any
    /// other member does not truncate the live stream, so no survivor stream is
    /// needed (this restores the prior `reg.member != decedent` guard under the
    /// eager model). Set at registration; `None` only if no annuitant was alive.
    last_tag: Option<MemberId>,
    /// Cumulative return-of-basis (tax-free) dollars emitted so far across all
    /// years of this annuity (n4fo / ADR 0062 §2; IRC §72(b)(2) basis recovery).
    /// Each year's excluded amount is capped at the remaining basis
    /// (`investment_in_contract − basis_recovered`); once this reaches the
    /// investment, the tax-free segment is zero and every later payment is fully
    /// taxable.
    // Live as of Task 7: `register_and_emit_annuity_segments` threads it through
    // `emit_split_annuity_segment` to recover basis across the eager stream.
    basis_recovered: f64,
    /// The EFFECTIVE per-payout-year exclusion fraction the eager split used, one
    /// entry per payout-year in order (the registration's level fraction, except in
    /// the basis-recovery crossover year where it is reduced so that year's
    /// tax-free dollars exactly exhaust the remaining basis). The J&S survivor
    /// re-registration REPLAYS these fractions for the survivor's remaining years
    /// (indexed by absolute payout-year), so the survivor's realized tax split
    /// reproduces the contract's exact per-year split — gapless, no basis
    /// double-count. Empty until the eager stream is emitted.
    per_year_exclusion_fractions: Vec<f64>,
}

impl ActiveAnnuity {
    /// The J&S annuitant set (the members the payout may be tagged to over its
    /// life). Single-life streams (`MemberAlive` / `Always`) yield just the
    /// registration's tagged member.
    fn members(&self) -> Vec<MemberId> {
        match &self.reg.condition {
            cashflow::Condition::AnyMemberAlive(ids)
            | cashflow::Condition::AllMembersAlive(ids) => ids.clone(),
            cashflow::Condition::MemberAlive(id) => vec![*id],
            cashflow::Condition::Always => vec![self.reg.member],
        }
    }

    /// The member the payout should be tagged to right now: the original tagged
    /// member if still alive, else the first (deterministic) surviving J&S member,
    /// else `None` (no annuitant alive — the stream has lapsed).
    fn living_tag(&self, household: &HouseholdSnapshot) -> Option<MemberId> {
        let alive: std::collections::BTreeSet<MemberId> = household.alive_member_ids().collect();
        if alive.contains(&self.reg.member) {
            return Some(self.reg.member);
        }
        let mut members = self.members();
        members.sort();
        members.into_iter().find(|m| alive.contains(m))
    }
}

/// Whether a registration is the path-realized-deflation ANNUITY (ADR 0061 part
/// 1): an income (`In`) stream spanning more than one month. The
/// disability-insurance overlay registers one-month segments (`payout_months ==
/// 1`) for BOTH its benefit (`In`) and premium (`Out`); only the multi-year
/// annuity income is routed through the lazy yearly emitter. With no annuity
/// present the runner's lazy path is never entered, so goldens stay
/// byte-identical.
fn is_path_realized_annuity(reg: &crate::action::CashflowStreamRegistration) -> bool {
    use crate::action::CashflowDirection;
    // A path-realized annuity is a multi-month `In` stream with NO caller handle.
    // The DI benefit (mlmh / ADR 0095) is ALSO a multi-month `In` stream now (one
    // forward stream over the claim), so `payout_months > 1` alone no longer
    // discriminates; the annuity-specific machinery (nominal price-level
    // deflation, the §72 basis/exclusion tax split, J&S survivor re-registration)
    // must NOT run on the DI benefit. The annuity always registers
    // `stream_id: None` (the runner mints its per-year-segment ids); only the DI
    // benefit carries `Some(handle)` (so its on-schedule stop can name it). So a
    // present handle excludes the annuity path — the handled stream takes the
    // eager single-segment expansion in `apply_cashflow_registrations` instead.
    reg.direction == CashflowDirection::In && reg.payout_months > 1 && reg.stream_id.is_none()
}

/// Read the path's REALIZED monthly inflation from the live [`MarketState`] —
/// the `SYNTH_INFLATION` leg (a monthly rate, emitted by the block bootstrap
/// alongside the monthly stock/bond returns). Returns `0.0` when the leg is
/// absent (e.g. a fixture with no inflation series), so the price level simply
/// holds flat.
pub(crate) fn realized_monthly_inflation(market_state: &MarketState) -> f64 {
    crate::inflation::observed_monthly(&market_state.projection).unwrap_or(0.0)
}

/// This turn's realized return on the STOCK-like leg — the series Estrada's
/// trailing-year test is defined over (tk mj9r9k). Mirrors
/// [`realized_monthly_inflation`]: reads the path's latest `SYNTH_STOCKS`
/// observation, `0.0` when the leg is absent (a market-free fixture), which
/// makes the trailing year flat and therefore never a down year.
pub(crate) fn realized_monthly_equity_return(market_state: &MarketState) -> f64 {
    use rust_decimal::prelude::ToPrimitive;
    market_state
        .projection
        .latest(&domain::symbol::Symbol::new("SYNTH_STOCKS"))
        .map(|r| r.value().to_f64().unwrap_or(0.0))
        .unwrap_or(0.0)
}

/// The realized CAD→USD conversion rate for THIS turn, derived from the path's
/// latest `SYNTH_CADUSD` level (USD/CAD — the value of one USD in CAD, ≈1.37);
/// CAD→USD is its reciprocal. `None` when no FX leg is present (no `SYNTH_CADUSD`
/// observation) ⇒ the runner leaves the portfolio at parity (the pre-ADR-0068
/// behavior), so an all-`Usd` portfolio / every golden is byte-identical. This is
/// the held-instrument analogue of the `SimView::cashflow()` FX read (ADR
/// 0054/0068 §2): both invert the SAME `SYNTH_CADUSD` level into a CAD→USD
/// multiplier (`1 / level`), so the spending seam and the asset seam agree on
/// the path FX direction convention for every realized (non-zero) level (sa3m /
/// ADR 0068 §3). The inversion is `tax::fx::cad_to_usd_rate_from_level`. Only
/// the zero-level guard differs: this seam returns parity, leaving an
/// absent/degenerate level at the pre-ADR-0068 behavior, whereas `tax::fx`
/// falls back to its pinned constant.
pub(crate) fn realized_cad_to_usd_rate(
    market_state: &MarketState,
) -> Option<domain::currency::ExchangeRate<domain::currency::CAD, domain::currency::USD>> {
    market_state
        .projection
        .latest(&domain::symbol::Symbol::new("SYNTH_CADUSD"))
        .map(|level| {
            let cad_usd_level = level.value();
            if cad_usd_level.is_zero() {
                domain::currency::ExchangeRate::new(
                    rust_decimal::Decimal::ONE,
                    tax::fx::pinned_cad_usd().observed_at(),
                )
            } else {
                tax::fx::cad_to_usd_rate_from_level(cad_usd_level)
            }
        })
}

/// Split a `RecurringIncomeStarted` at an ALREADY-DECIDED effective exclusion
/// fraction into its tax-free (`TaxFree`) + taxable (`NonQualifiedAnnuityPayout`)
/// segments — the shared splitter (no basis-cap logic, no accumulator). The
/// taxable amount is the original `amount_per_period` MINUS the rounded tax-free
/// amount (one `Decimal` subtraction) so the two ALWAYS sum to the original to
/// the cent. Degenerate fractions (`≤ 0` or `≥ 1`) return ONE event with the
/// amount untouched, only the tax facet set — never a zero-amount segment. The
/// taxable segment (when present) mints a fresh `RecurringId`.
fn split_segment_at_fraction(
    ev: cashflow::CashflowEvent,
    effective_fraction: f64,
    seed: u64,
    event_id_counter: &mut u64,
) -> Vec<cashflow::CashflowEvent> {
    use cashflow::{CashflowEvent, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::RecurringId;
    use rust_decimal::prelude::ToPrimitive;

    let CashflowEvent::RecurringIncomeStarted {
        id,
        category,
        member,
        amount_per_period,
        period,
        start,
        end,
        mut facets,
    } = ev
    else {
        return vec![ev];
    };

    // Degenerate: fully taxable. Keep the SAME event (amount untouched), retag.
    if effective_fraction <= 0.0 {
        facets.tax = TaxFacet::NonQualifiedAnnuityPayout;
        return vec![CashflowEvent::RecurringIncomeStarted {
            id,
            category,
            member,
            amount_per_period,
            period,
            start,
            end,
            facets,
        }];
    }
    // Degenerate: fully tax-free (whole payment is basis).
    if effective_fraction >= 1.0 {
        facets.tax = TaxFacet::TaxFree;
        return vec![CashflowEvent::RecurringIncomeStarted {
            id,
            category,
            member,
            amount_per_period,
            period,
            start,
            end,
            facets,
        }];
    }

    let monthly = amount_per_period.amount();
    let monthly_f64 = monthly.to_f64().unwrap_or(0.0);
    let taxfree_amt = crate::sampler_util::decimal_from_f64(monthly_f64 * effective_fraction);
    let taxable_amt = monthly - taxfree_amt;
    let build = |rec_id: RecurringId, amt: rust_decimal::Decimal, tax: TaxFacet| {
        let mut f = facets.clone();
        f.tax = tax;
        CashflowEvent::RecurringIncomeStarted {
            id: rec_id,
            category: category.clone(),
            member,
            amount_per_period: Currency::<USD>::new(amt),
            period,
            start,
            end,
            facets: f,
        }
    };
    let taxfree_ev = build(id, taxfree_amt, TaxFacet::TaxFree);
    let taxable_id = RecurringId::from_path_local(seed, *event_id_counter);
    *event_id_counter += 1;
    let taxable_ev = build(taxable_id, taxable_amt, TaxFacet::NonQualifiedAnnuityPayout);
    vec![taxfree_ev, taxable_ev]
}

/// Split a single year's annuity income segment into its TAXABLE
/// (`NonQualifiedAnnuityPayout`) and tax-free return-of-basis (`TaxFree`)
/// components (n4fo / ADR 0062 §2/§3), advancing the per-path basis-recovery
/// accumulator (`basis_recovered`, IRC §72(b)(2)).
///
/// `level_fraction` is the registration's constant exclusion fraction (the
/// tax-free share of each payment). The year's tax-free dollars are
/// `monthly · level_fraction · n_months`, CAPPED at the remaining basis
/// (`investment_in_contract − basis_recovered`); the per-payment EFFECTIVE
/// fraction is derived from that capped total so the crossover year exhausts
/// basis exactly (a year-granularity approximation of the §72(b)(2) crossover —
/// the single-base / level simplification of ADR 0062 §3). Once basis is fully
/// recovered the effective fraction is 0 and the whole payment is taxable.
///
/// **Cash byte-identity:** the taxable amount is the original
/// `amount_per_period` MINUS the (rounded) tax-free amount — a single `Decimal`
/// subtraction — so the two segments' `amount_per_period` ALWAYS sum to the
/// original to the cent. When the split is degenerate (effective fraction 0 or
/// ≥ 1, or zero basis), ONE event is returned with its `amount_per_period`
/// untouched, only the tax facet set — never a zero-amount segment.
///
/// Returns `(events, effective_fraction)`. `events` is 1 or 2; the second
/// segment (when present) mints a fresh `RecurringId` from `event_id_counter`
/// (bumped once), so the no-split path keeps the prior counter cadence exactly.
// Live again as of Task 7: `emit_split_annuity_segment` calls it per yearly
// segment of the eager nominal stream (the n4fo split reconnected at the
// registration seam). Also exercised by the `#[cfg(test)]` tax-split unit tests.
fn split_annuity_year_for_tax(
    ev: cashflow::CashflowEvent,
    level_fraction: f64,
    investment_in_contract: f64,
    basis_recovered: &mut f64,
    seed: u64,
    event_id_counter: &mut u64,
) -> (Vec<cashflow::CashflowEvent>, f64) {
    use cashflow::CashflowEvent;

    // Only RecurringIncomeStarted carries a payment to split; pass anything else
    // through untouched (no basis consumed).
    let CashflowEvent::RecurringIncomeStarted {
        amount_per_period,
        start,
        end,
        ..
    } = &ev
    else {
        return (vec![ev], 0.0);
    };

    let monthly_f64 = amount_per_period.to_f64_lossy();
    // Reconstruct the year's month span from start/end (both first-of-month).
    let n_months = {
        let s = cashflow::schedule::YearMonth::from_date(*start);
        let e = end
            .map(cashflow::schedule::YearMonth::from_date)
            .unwrap_or(s);
        (month_diff(e, s) + 1).max(0) as u32
    };

    // Year's tax-free dollars at the level fraction, CAPPED at remaining basis;
    // derive the EFFECTIVE per-payment fraction from that capped total so the
    // crossover year exhausts basis exactly (§72(b)(2), year-granularity).
    let remaining_basis = (investment_in_contract - *basis_recovered).max(0.0);
    let year_payment = monthly_f64 * n_months as f64;
    let uncapped_excluded = (year_payment * level_fraction).max(0.0);
    let year_excluded = uncapped_excluded.min(remaining_basis);
    let effective_fraction = if year_payment > 0.0 {
        (year_excluded / year_payment).clamp(0.0, 1.0)
    } else {
        0.0
    };
    *basis_recovered += year_excluded;

    let events = split_segment_at_fraction(ev, effective_fraction, seed, event_id_counter);
    (events, effective_fraction)
}

/// Whole-month difference `a − b` (`a.year*12 + a.month − …`). Positive when
/// `a` is after `b`.
fn month_diff(a: cashflow::schedule::YearMonth, b: cashflow::schedule::YearMonth) -> i64 {
    (a.year() as i64 * 12 + a.month() as i64) - (b.year() as i64 * 12 + b.month() as i64)
}

/// Expand a [`crate::action::CashflowStreamRegistration`] into per-YEAR
/// constant-real `CashflowEvent::Recurring{Income,Expense}Started` events (ADR
/// 0057 + b4su amendment) — income for `direction: In` (the annuity payout, the
/// DI benefit), an essential/discretionary expense for `Out` (the DI premium).
/// Income behavior is byte-identical to the pre-b4su path.
///
/// The registration carries the SPIA's NOMINAL terms; this deflates to real by
/// the registration's expected annual inflation π̄ (the expected-inflation cut —
/// path-realized deflation is a deferred follow-up) and emits one segment per
/// year so the real amount tracks the nominal escalator net of π̄:
///
/// - real amount for year `k` (0-indexed from the first payout) =
///   `nominal · ((1 + escalator) / (1 + π̄))^k`,
/// - NominalSpia (`escalator = 0`): real declines at π̄/yr;
/// - GradedSpia (`escalator = 0.03`): real drifts at `(1.03 / (1+π̄)) − 1`.
///
/// The first payout lands the month AFTER the purchase month (the pricing sum
/// runs over `t > t*`), so segment `k` covers months
/// `[purchase + 1 + 12k, purchase + 12 + 12k]`, the last segment trimmed to
/// `payout_months` total months. Each segment is tagged `reg.member` (the
/// truncation key) and carries `Condition`-irrelevant Income facets (the live
/// schedule gates survivorship by member truncation, ADR 0057).
///
/// Tax: the payout is tagged `TaxFacet::TaxFree` for the naive-stacked pre-tax
/// cut (n7b is cash-mechanics-only; the pre-tax score path ignores tax facets).
/// Taxing annuity income as ordinary income is a tax-engine follow-up.
///
/// `RecurringId`s are minted deterministically from `(seed, counter)` so paths
/// stay byte-reproducible; `counter` is post-incremented per segment.
fn synthesize_income_stream_events(
    reg: &crate::action::CashflowStreamRegistration,
    seed: u64,
    event_id_counter: &mut u64,
) -> Vec<cashflow::CashflowEvent> {
    synthesize_cashflow_segments(reg, reg.member, None, seed, event_id_counter)
}

/// J&S-100 residual after a tagged member's death (ADR 0057): re-emit the
/// SAME stream tagged `survivor`, starting AT `death_ym` (inclusive).
///
/// **Gapless, no overlap.** `schedule_from_log`'s `stop_stream` truncates the
/// decedent-tagged original *exclusive* of the death month — its last paid
/// month is `death_ym − 1`. J&S-100 pays while EITHER member is alive, so the
/// survivor must be paid IN the death month: the residual covers
/// `[death_ym, end]`. Starting at `death_ym` (not `death_ym.next()`) closes the
/// one-month gap with no double-pay (the original already stopped at
/// `death_ym − 1`). The real amount continues the SAME geometric keyed to
/// `purchase_month`, so the survivor's stream is the uninterrupted continuation.
///
/// In production (ADR 0064) the runner re-registers the FULL remaining stream
/// tagged the survivor on the tagged annuitant's death, via
/// `reregister_active_annuities_to_survivor` calling `synthesize_cashflow_segments`
/// with `emit_from = Some(death_ym)` directly. Retained as a test-only validator
/// of `synthesize_cashflow_segments`' `emit_from` trimming + continued geometric.
#[cfg(test)]
fn synthesize_residual_income_stream_events(
    reg: &crate::action::CashflowStreamRegistration,
    survivor: MemberId,
    death_ym: cashflow::schedule::YearMonth,
    seed: u64,
    event_id_counter: &mut u64,
) -> Vec<cashflow::CashflowEvent> {
    synthesize_cashflow_segments(reg, survivor, Some(death_ym), seed, event_id_counter)
}

/// Core expansion shared by the initial registration and the J&S residual.
/// Emits one constant-real `RecurringIncomeStarted` per YEAR (real amount for
/// year `k` from the FIRST payout = `nominal · ((1+esc)/(1+π̄))^k`), tagging
/// each with `tag_member`. When `emit_from` is `Some(ym)`, segments ending
/// before `ym` are dropped and the segment containing `ym` is trimmed to start
/// at `ym` — the survivorship residual, which must not re-pay months the
/// original (now-truncated) stream already covered. Crucially the real amount
/// for each segment is still indexed by the segment's absolute year-from-
/// purchase `k`, so a trimmed/late start does NOT reset the geometric.
fn synthesize_cashflow_segments(
    reg: &crate::action::CashflowStreamRegistration,
    tag_member: MemberId,
    emit_from: Option<cashflow::schedule::YearMonth>,
    seed: u64,
    event_id_counter: &mut u64,
) -> Vec<cashflow::CashflowEvent> {
    use crate::action::CashflowDirection;
    use cashflow::schedule::YearMonth;
    use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, Period, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::RecurringId;
    use domain::time::Date;

    if reg.payout_months == 0 {
        return Vec::new();
    }
    let nominal = { reg.nominal_at_purchase.to_f64_lossy() };
    if nominal <= 0.0 {
        return Vec::new();
    }
    // Annual geometric factor on the REAL amount (constant within a year);
    // NominalSpia (esc=0) declines at π̄, GradedSpia (esc=0.03) drifts up. For
    // the DI one-month segments (esc=0, π̄=0) this is 1.0 — a flat real amount.
    let annual_real_factor = (1.0 + reg.escalator_annual) / (1.0 + reg.expected_inflation_annual);

    // First payout month = purchase month + 1 (pricing sum runs over t > t*).
    let purchase_ym = YearMonth::from_date(reg.purchase_month);
    let first_payout_ym = purchase_ym.add_months(1);

    // Facets by direction. `In` (annuity payout, DI benefit) is Income/TaxFree —
    // byte-identical to the pre-b4su income-only path. `Out` (DI premium) is an
    // Essential (or Discretionary) expense; TaxFree in this pre-tax cut.
    let category = match reg.direction {
        CashflowDirection::In => CategoryFacet::Income,
        CashflowDirection::Out if reg.essential => CategoryFacet::Essential,
        CashflowDirection::Out => CategoryFacet::Discretionary,
    };
    let facets = FacetBag {
        category,
        // The annuity payout is a NOMINAL contract (Task 3's eager full-life
        // registration lays down the nominal stream); tag it `Nominal` so the
        // view deflates it by the price-level series at read time (ADR 0064, the
        // FX-seam analogue). DI (category not `annuity_payout`, `payout_months==1`)
        // and every other income/expense stays `Independent` — real, unchanged.
        path_dependence: if reg.category.starts_with("annuity_payout") {
            PathDependenceFacet::Nominal
        } else {
            PathDependenceFacet::Independent
        },
        // Naive-stacked pre-tax cut: TaxFree (the pre-tax score path ignores tax
        // facets; taxing is a tax-engine follow-up). The DI benefit is genuinely
        // tax-free (self-paid premiums); the taxable employer-paid asymmetry is a
        // flag deferred to the tax engine (b4su).
        tax: TaxFacet::TaxFree,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        // 7l0y / ADR 0068 §5: carry the registration's settlement currency onto
        // the synthesized flow. A `Cad`-denominated annuity payout is converted
        // CAD→USD at the realized path FX rate (`SYNTH_CADUSD`) at the view read
        // boundary; `Usd` (every existing registration's default) is parity, so
        // this stays byte-identical. The survivor re-registration
        // (`reregister_active_annuities_to_survivor`) re-enters here with the
        // cloned `reg`, so the survivor's CAD payout stays CAD.
        currency: reg.currency,
    };

    // ADR 0095: a caller-supplied `stream_id` names the synthesized stream so a
    // later `Action::StopCashflowStream` can truncate it on schedule with a
    // SINGLE handle. Such a stream must therefore be ONE segment (not the
    // year-by-year expansion below, which mints a distinct id per year a single
    // stop could not reach). The DI benefit is flat-real (no escalator, no
    // deflation: `annual_real_factor == 1.0`), so a single constant-real segment
    // spanning the whole `payout_months` is exact — and the stop seam truncates
    // it wholly. `emit_from` is `None` for this path (the handle is the initial
    // registration, never the J&S survivor residual). Asserted, not silently
    // mis-modeled, if a future caller passes a handle on an escalating stream.
    if let Some(handle) = reg.stream_id {
        debug_assert!(
            (annual_real_factor - 1.0).abs() < 1e-12 && emit_from.is_none(),
            "ADR 0095 stream_id is single-segment-only: a handled stream must be \
             flat-real (escalator=0, π̄=0) and not a residual continuation"
        );
        let last_offset = reg.payout_months - 1;
        let start = Date::from_ymd(first_payout_ym.year(), first_payout_ym.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        let end_ym = first_payout_ym.add_months(last_offset as usize);
        let end = Date::from_ymd(end_ym.year(), end_ym.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        let amount = Currency::<USD>::new(crate::sampler_util::decimal_from_f64(nominal));
        let ev = match reg.direction {
            CashflowDirection::In => CashflowEvent::RecurringIncomeStarted {
                id: handle,
                category: reg.category.clone().into(),
                member: tag_member,
                amount_per_period: amount,
                period: Period::Monthly,
                start,
                end: Some(end),
                facets,
            },
            CashflowDirection::Out => CashflowEvent::RecurringExpenseStarted {
                id: handle,
                category: reg.category.clone().into(),
                payer: tag_member,
                amount_per_period: amount,
                period: Period::Monthly,
                start,
                end: Some(end),
                facets,
                condition: cashflow::Condition::MemberAlive(tag_member),
            },
        };
        return vec![ev];
    }

    let n_years = reg.payout_months.div_ceil(12);
    let mut out = Vec::with_capacity(n_years as usize);
    let mut real_amount = nominal;
    for k in 0..n_years {
        let seg_start_offset = 12 * k;
        // Inclusive last month of this segment, capped at payout_months - 1.
        let seg_end_offset = (seg_start_offset + 11).min(reg.payout_months - 1);
        let seg_start_ym = first_payout_ym.add_months(seg_start_offset as usize);
        let seg_end_ym = first_payout_ym.add_months(seg_end_offset as usize);

        // Residual trimming: drop segments wholly before `emit_from`; trim the
        // start of the straddling segment. The real `real_amount` is indexed by
        // `k` regardless, so the geometric is NOT reset by the late start.
        let effective_start_ym = match emit_from {
            Some(from) => {
                if seg_end_ym < from {
                    real_amount *= annual_real_factor;
                    continue;
                }
                if from > seg_start_ym {
                    from
                } else {
                    seg_start_ym
                }
            }
            None => seg_start_ym,
        };

        let start = Date::from_ymd(effective_start_ym.year(), effective_start_ym.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        let end = Date::from_ymd(seg_end_ym.year(), seg_end_ym.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        let amount = Currency::<USD>::new(crate::sampler_util::decimal_from_f64(real_amount));
        let id = RecurringId::from_path_local(seed, *event_id_counter);
        *event_id_counter += 1;
        let ev = match reg.direction {
            CashflowDirection::In => CashflowEvent::RecurringIncomeStarted {
                id,
                category: reg.category.clone().into(),
                member: tag_member,
                amount_per_period: amount,
                period: Period::Monthly,
                start,
                end: Some(end),
                facets: facets.clone(),
            },
            CashflowDirection::Out => CashflowEvent::RecurringExpenseStarted {
                id,
                category: reg.category.clone().into(),
                payer: tag_member,
                amount_per_period: amount,
                period: Period::Monthly,
                start,
                end: Some(end),
                facets: facets.clone(),
                // Registered streams keep PER-MEMBER death-gating: J&S
                // survivorship is enforced by survivor RE-registration
                // (ADR 0057), not by a shared condition — `reg.condition`
                // is the audit record, and passing it here would let the
                // stream survive the tag member's death AND double-pay
                // alongside the survivor re-registration.
                condition: cashflow::Condition::MemberAlive(tag_member),
            },
        };
        out.push(ev);
        real_amount *= annual_real_factor;
    }
    out
}

/// In-memory clone of `prior`. Disk-backed logs are duplicated as in-memory:
/// an MC path is conceptually a forked in-memory branch off the lived log;
/// paths are never written back to the canonical log.
/// Build the scoring view over a completed path — shared by the oracle
/// (`MCRunner::view_for_completed_path`) and the kernel scoring path
/// (`scoring::run_experiment_kernel`, ADR 0073).
pub fn completed_path_view<'a>(
    result: &'a PathResult,
    horizon: TimeRange,
    scratch: &'a mut CompletedPathScratch,
) -> SimView<'a> {
    scratch.market = MarketState::from_log(&result.log);
    scratch.cashflow = CashflowState::from_log(&result.log);
    scratch.preference = PreferenceSnapshot::default();
    scratch.household =
        HouseholdSnapshot::from_log(&result.log).expect("household projection on path log");
    scratch.tax = TaxState::default();
    scratch.horizon = horizon;
    SimView::new(
        &result.log,
        &result.portfolio_state,
        &scratch.market,
        &scratch.cashflow,
        &scratch.preference,
        &scratch.household,
        &scratch.tax,
        &scratch.horizon,
    )
    .with_occurrence_prices(result.currency.as_ref().map(|currency| &currency.observed))
}

fn clone_in_memory(prior: &EventLog) -> EventLog {
    let mut clone = EventLog::in_memory();
    for env in prior.iter() {
        clone
            .append(env.clone())
            .expect("in-memory append is infallible");
    }
    clone
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mock::MockSampler;
    use crate::sampler::Sampler;
    use crate::strategy_view::StrategyView;
    use domain::id::EventId;
    use domain::time::Date;
    use events::{Actor, EventEnvelope, SamplerId, SystemActor};

    fn ts(date: (i32, u32, u32)) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(date.0, date.1, date.2).unwrap())
    }

    #[test]
    fn both_trade_emitters_preserve_exact_accounted_share_debits() {
        use domain::currency::Currency;
        use domain::quantity::Quantity;
        use rust_decimal::Decimal;
        let account = AccountId::new();
        let source =
            crate::portfolio_state::test_helpers::single_account_state_with_id(account, 1000., 1.);
        let when = ts((2026, 1, 1));
        let valuation =
            cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap();
        let mut receipt = crate::realization::plan_account_withdrawal(
            source.account(&account).unwrap(),
            1000.,
            crate::withdrawal_sourcing::SleevePriority::ProRata,
            when.date(),
            valuation,
            0.,
        );
        let exact = Quantity::new(Decimal::from(1000) - Decimal::new(1, 15));
        assert_eq!(receipt.equity.sells[0].quantity, 1000.);
        receipt.equity.sells[0].exact_quantity = Some(exact);
        for use_account_receipt in [false, true] {
            let mut state = source.clone();
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            let mut ctx = EmitCtx {
                log: &mut log,
                t: when,
                actor: &actor,
                seed: 0,
                event_id_counter: &mut counter,
            };
            if use_account_receipt {
                emit_account_withdrawals(
                    SellEmission::Forensic,
                    vec![(account, receipt.clone())],
                    &mut state,
                    &mut ctx,
                    &BTreeMap::new(),
                    false,
                );
            } else {
                emit_taxable_realization(
                    SellEmission::Forensic,
                    &account,
                    None,
                    &receipt.equity,
                    &mut state,
                    &mut ctx,
                );
            }
            let sales: Vec<_> = log
                .iter()
                .filter_map(|env| portfolio::codec::trade::decode(env).ok())
                .collect();
            assert_eq!(sales.len(), 1);
            match &sales[0] {
                portfolio::TradeEvent::Sell {
                    quantity,
                    unit_proceeds,
                    ..
                } => {
                    assert_eq!(*quantity, exact);
                    assert_eq!(*unit_proceeds, Currency::from_f64(1.));
                }
                _ => panic!("expected disposal"),
            }
        }
    }

    #[test]
    fn tax_payment_posts_prior_purchase_loss_reversal_in_sale_month() {
        use domain::currency::Currency;
        for emission in [SellEmission::Forensic, SellEmission::Skip] {
            let id = AccountId::new();
            let owner = MemberId::new();
            let owners = BTreeMap::from([(id, owner)]);
            let mut state =
                crate::portfolio_state::test_helpers::single_account_state_with_id(id, 1000., 1.);
            let when = ts((2026, 12, 1));
            state.fold_accounts(crate::portfolio_state::AccountFold {
                at: when.date(),
                aggregate_ending_balance: 500.,
                stock_fraction: 1.,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: -0.5,
                returns_b: 0.,
                withdrawal_total: 0.,
                attribution: &BTreeMap::new(),
                income: 0.,
            });
            // Buy first, then sell at a loss to pay tax later in the same turn.
            state.apply_exogenous_credit(
                &BTreeMap::from([(id, Currency::from_f64(100.))]),
                when.date(),
            );
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            withdraw_tax_attribution(
                true,
                emission,
                &BTreeMap::from([(id, Currency::from_f64(100.))]),
                &mut state,
                &mut EmitCtx {
                    log: &mut log,
                    t: when,
                    actor: &actor,
                    seed: 17,
                    event_id_counter: &mut counter,
                },
                &owners,
            );
            assert!(state.take_acquisition_reversals().is_empty());
            let reversals: Vec<_> = log
                .iter()
                .filter_map(|env| match cashflow::codec::decode(env).ok()? {
                    cashflow::CashflowEvent::IncomeObserved {
                        id,
                        amount,
                        at,
                        member,
                        ..
                    } if id == "wash_sale_reversal" => {
                        assert_eq!(at, when.date());
                        assert_eq!(env.occurred_at, when);
                        assert_eq!(member, owner);
                        Some(amount.to_f64_lossy())
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(reversals.len(), 1);
            assert!(reversals[0] > 0.);
            // A later phase cannot emit the same adjustment twice.
            let count = log.len();
            emit_acquisition_reversals(
                &mut state,
                &mut EmitCtx {
                    log: &mut log,
                    t: ts((2027, 1, 1)),
                    actor: &actor,
                    seed: 17,
                    event_id_counter: &mut counter,
                },
            );
            assert_eq!(log.len(), count);
        }
    }

    #[test]
    fn tax_depletion_retains_a_ledger_for_every_positive_sleeve() {
        use crate::action::{Action, ExogenousDebitKind};
        use domain::currency::{Currency, USD};
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(991);
        for _ in 0..10_000 {
            let id = AccountId::new();
            let mut book =
                crate::portfolio_state::test_helpers::single_account_state_with_id(id, 2000.0, 0.5);
            let eq = rng.gen_range(1.0..1e6);
            let bd = rng.gen_range(1.0..1e6);
            book.fold_accounts(crate::portfolio_state::AccountFold {
                at: ts((2026, 1, 1)).date(),
                aggregate_ending_balance: eq + bd,
                stock_fraction: 0.5,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: eq / 1000.0 - 1.0,
                returns_b: bd / 1000.0 - 1.0,
                withdrawal_total: 0.0,
                attribution: &BTreeMap::new(),
                income: 0.0,
            });
            let before = book.account(&id).unwrap().clone();
            let amount = Currency::<USD>::from_f64(before.balance());
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            apply_exogenous_debits(
                true,
                SellEmission::Forensic,
                &[Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::from([(id, amount)]),
                    kind: ExogenousDebitKind::Tax { payments: vec![] },
                }],
                &mut book,
                &mut EmitCtx {
                    log: &mut log,
                    t: ts((2026, 1, 1)),
                    actor: &actor,
                    seed: 991,
                    event_id_counter: &mut counter,
                },
                &BTreeMap::new(),
            );
            let after = book.account(&id).unwrap();
            assert!(
                after.equity.value() <= 0.0 || after.equity.lots.iter().any(|l| l.quantity > 0.0),
                "before={before:?}, amount={amount:?}, after={after:?}"
            );
        }
    }

    #[test]
    fn native_tax_depletion_near_total() {
        use crate::action::{Action, ExogenousDebitKind};
        use domain::currency::{Currency, USD};
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(991);
        for _ in 0..10_000 {
            let id = AccountId::new();
            let mut book =
                crate::portfolio_state::test_helpers::single_account_state_with_id(id, 2000.0, 0.5);
            let eq = rng.gen_range(1.0..1e6);
            let bd = rng.gen_range(1.0..1e6);
            book.fold_accounts(crate::portfolio_state::AccountFold {
                at: ts((2026, 1, 1)).date(),
                aggregate_ending_balance: eq + bd,
                stock_fraction: 0.5,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: eq / 1000.0 - 1.0,
                returns_b: bd / 1000.0 - 1.0,
                withdrawal_total: 0.0,
                attribution: &BTreeMap::new(),
                income: 0.0,
            });
            let before = book.account(&id).unwrap().clone();
            let amount = Currency::<USD>::from_f64(before.balance());
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            apply_exogenous_debits(
                true,
                SellEmission::Forensic,
                &[Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::from([(id, amount)]),
                    kind: ExogenousDebitKind::Tax {
                        payments: vec![crate::action::TaxObligation {
                            jurisdiction: cashflow::TaxJurisdiction::Us,
                            year: cashflow::TaxYear(2026),
                            amount,
                        }],
                    },
                }],
                &mut book,
                &mut EmitCtx {
                    log: &mut log,
                    t: ts((2026, 1, 1)),
                    actor: &actor,
                    seed: 991,
                    event_id_counter: &mut counter,
                },
                &BTreeMap::new(),
            );
            let after = book.account(&id).unwrap();
            assert!(
                after.equity.value() <= 0.0 || after.equity.lots.iter().any(|l| l.quantity > 0.0),
                "before={before:?}, amount={amount:?}, after={after:?}"
            );
        }
    }

    #[test]
    fn native_tax_depletion_exhausted() {
        use crate::action::{Action, ExogenousDebitKind};
        use domain::currency::{Currency, USD};
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(991);
        for _ in 0..10_000 {
            let id = AccountId::new();
            let mut book =
                crate::portfolio_state::test_helpers::single_account_state_with_id(id, 2000.0, 0.5);
            let eq = rng.gen_range(1.0..1e6);
            let bd = rng.gen_range(1.0..1e6);
            book.fold_accounts(crate::portfolio_state::AccountFold {
                at: ts((2026, 1, 1)).date(),
                aggregate_ending_balance: eq + bd,
                stock_fraction: 0.5,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: eq / 1000.0 - 1.0,
                returns_b: bd / 1000.0 - 1.0,
                withdrawal_total: 0.0,
                attribution: &BTreeMap::new(),
                income: 0.0,
            });
            let before = book.account(&id).unwrap().clone();
            let amount = Currency::<USD>::from_f64(before.balance());
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            apply_exogenous_debits(
                true,
                SellEmission::Forensic,
                &[Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::from([(id, amount)]),
                    kind: ExogenousDebitKind::Tax {
                        payments: vec![crate::action::TaxObligation {
                            jurisdiction: cashflow::TaxJurisdiction::Us,
                            year: cashflow::TaxYear(2026),
                            amount: Currency::<USD>::from_f64(1e9),
                        }],
                    },
                }],
                &mut book,
                &mut EmitCtx {
                    log: &mut log,
                    t: ts((2026, 1, 1)),
                    actor: &actor,
                    seed: 991,
                    event_id_counter: &mut counter,
                },
                &BTreeMap::new(),
            );
            let after = book.account(&id).unwrap();
            assert!(
                after.equity.value() <= 0.0 || after.equity.lots.iter().any(|l| l.quantity > 0.0),
                "before={before:?}, amount={amount:?}, after={after:?}"
            );
        }
    }

    #[test]
    fn native_tax_depletion_boundary_sweep() {
        use crate::action::{Action, ExogenousDebitKind};
        use domain::currency::{Currency, USD};
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(991);
        for fraction in [0.25, 0.5, 0.75, 1.0, 2.0] {
            let mut broken_equity = 0;
            let mut broken_bond = 0;
            let mut roundtrip_down = 0;
            for _ in 0..10_000 {
                let id = AccountId::new();
                let mut book = crate::portfolio_state::test_helpers::single_account_state_with_id(
                    id, 2000.0, 0.5,
                );
                let eq = rng.gen_range(1.0..1e6);
                let bd = rng.gen_range(1.0..1e6);
                book.fold_accounts(crate::portfolio_state::AccountFold {
                    at: ts((2026, 1, 1)).date(),
                    aggregate_ending_balance: eq + bd,
                    stock_fraction: 0.5,
                    per_account_stock_fraction: &BTreeMap::new(),
                    returns_a: eq / 1000.0 - 1.0,
                    returns_b: bd / 1000.0 - 1.0,
                    withdrawal_total: 0.0,
                    attribution: &BTreeMap::new(),
                    income: 0.0,
                });
                let before = book.account(&id).unwrap().clone();
                let amount = Currency::<USD>::from_f64(before.balance());
                let mut log = EventLog::in_memory();
                let actor = Actor::System(SystemActor::InitialPlanIngest);
                let mut counter = 0;
                apply_exogenous_debits(
                    true,
                    SellEmission::Forensic,
                    &[Action::ExogenousDebit {
                        per_account_attribution: BTreeMap::from([(id, amount)]),
                        kind: ExogenousDebitKind::Tax {
                            payments: vec![crate::action::TaxObligation {
                                jurisdiction: cashflow::TaxJurisdiction::Us,
                                year: cashflow::TaxYear(2026),
                                amount: Currency::<USD>::from_f64_retain(
                                    before.balance() * fraction,
                                ),
                            }],
                        },
                    }],
                    &mut book,
                    &mut EmitCtx {
                        log: &mut log,
                        t: ts((2026, 1, 1)),
                        actor: &actor,
                        seed: 991,
                        event_id_counter: &mut counter,
                    },
                    &BTreeMap::new(),
                );
                let after = book.account(&id).unwrap();
                broken_equity += usize::from(
                    after.equity.value() > 0.0
                        && !after.equity.lots.iter().any(|l| l.quantity > 0.0),
                );
                broken_bond += usize::from(
                    after.bond.value() > 0.0 && !after.bond.lots.iter().any(|l| l.quantity > 0.0),
                );
                roundtrip_down += usize::from(
                    Currency::<USD>::from_f64_retain(before.balance()).to_f64_lossy()
                        < before.balance(),
                );
            }
            assert_eq!((broken_equity, broken_bond), (0, 0), "fraction={fraction}");
            println!(
                "BOUNDARY_SWEEP fraction={fraction} trials=10000 broken_equity={broken_equity} broken_bond={broken_bond} roundtrip_down={roundtrip_down}"
            );
        }
    }

    #[test]
    fn native_tax_depletion_reaches_security_assertion() {
        use crate::action::{Action, ExogenousDebitKind};
        use domain::currency::{Currency, USD};
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(991);
        for _ in 0..10_000 {
            let id = AccountId::new();
            let mut book =
                crate::portfolio_state::test_helpers::single_account_state_with_id(id, 2000.0, 0.5);
            let eq = rng.gen_range(1.0..1e6);
            let bd = rng.gen_range(1.0..1e6);
            book.fold_accounts(crate::portfolio_state::AccountFold {
                at: ts((2026, 1, 1)).date(),
                aggregate_ending_balance: eq + bd,
                stock_fraction: 0.5,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: eq / 1000.0 - 1.0,
                returns_b: bd / 1000.0 - 1.0,
                withdrawal_total: 0.0,
                attribution: &BTreeMap::new(),
                income: 0.0,
            });
            let before = book.account(&id).unwrap().clone();
            let amount = Currency::<USD>::from_f64(before.balance());
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let mut counter = 0;
            apply_exogenous_debits(
                true,
                SellEmission::Forensic,
                &[Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::from([(id, amount)]),
                    kind: ExogenousDebitKind::Tax {
                        payments: vec![crate::action::TaxObligation {
                            jurisdiction: cashflow::TaxJurisdiction::Us,
                            year: cashflow::TaxYear(2026),
                            amount: Currency::<USD>::from_f64(1e9),
                        }],
                    },
                }],
                &mut book,
                &mut EmitCtx {
                    log: &mut log,
                    t: ts((2026, 1, 1)),
                    actor: &actor,
                    seed: 991,
                    event_id_counter: &mut counter,
                },
                &BTreeMap::new(),
            );
            let after = book.account(&id).unwrap();
            if after.equity.value() > 0.0 && !after.equity.lots.iter().any(|l| l.quantity > 0.0) {
                eprintln!(
                    "NATIVE_DIAGNOSTIC before_equity={} before_bond={} before_balance={} retained_money={} roundtrip={} residual_equity={} equity_shares={}",
                    before.equity.value(),
                    before.bond.value(),
                    before.balance(),
                    Currency::<USD>::from_f64_retain(before.balance()).amount(),
                    Currency::<USD>::from_f64_retain(before.balance()).to_f64_lossy(),
                    after.equity.value(),
                    after.equity.lots.iter().map(|l| l.quantity).sum::<f64>()
                );
            }
            book.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
        }
    }

    #[test]
    fn cash_buffer_sale_drains_each_lot_once_and_preserves_remaining_basis() {
        use cashflow::TaxFacet;
        use domain::currency::CurrencyFacet;

        for stock_fraction in [0.0, 1.0] {
            for reserve in [1000.0, 3000.0] {
                let id = AccountId::new();
                let owner = MemberId::new();
                let mut book = crate::portfolio_state::test_helpers::single_account_state_with_id(
                    id,
                    2000.0,
                    stock_fraction,
                );
                // $2,000 basis grows to $4,000. A 25% or 75% sale must
                // remove exactly that fraction of both value and shares.
                book.grow_with_nominal_contracts(1.0, 1.0, 0.0, &BTreeMap::new());
                book.install_cash_buffer(reserve, CurrencyFacet::Usd);
                let mut log = EventLog::in_memory();
                let actor = Actor::System(SystemActor::InitialPlanIngest);
                let mut counter = 0;
                let t = ts((2026, 1, 1));
                top_up_cash_buffer(
                    SellEmission::Forensic,
                    &mut book,
                    &mut EmitCtx {
                        log: &mut log,
                        t,
                        actor: &actor,
                        seed: 991,
                        event_id_counter: &mut counter,
                    },
                    &BTreeMap::from([(id, owner)]),
                );
                let account = book.account(&id).unwrap();
                let sleeve = if stock_fraction == 1.0 {
                    &account.equity
                } else {
                    &account.bond
                };
                let remaining = 4000.0 - reserve;
                let shares: f64 = sleeve.lots.iter().map(|l| l.quantity).sum();
                let us_basis: f64 = sleeve
                    .lots
                    .iter()
                    .map(|l| l.quantity * l.basis.us_per_unit)
                    .sum();
                let ca_basis: f64 = sleeve
                    .lots
                    .iter()
                    .map(|l| l.quantity * l.basis.ca_per_unit)
                    .sum();
                assert_eq!(sleeve.value(), remaining);
                assert_eq!(shares, remaining / 2.0);
                assert_eq!(us_basis, remaining / 2.0);
                assert!((ca_basis - remaining / 2.0 / book.tax_cad_to_usd()).abs() < 1e-8);
                let cash = book.cash_buffer().unwrap().account_id;
                assert_eq!(book.account(&cash).unwrap().balance(), reserve);
                assert_eq!(book.total_balance(), 4000.0);
                let realized: f64 = log
                    .iter()
                    .filter_map(|e| cashflow::codec::decode(e).ok())
                    .filter_map(|e| match e {
                        cashflow::CashflowEvent::IncomeObserved { amount, facets, .. }
                            if facets.tax == TaxFacet::RealizedLTCGUS =>
                        {
                            Some(amount.to_f64_lossy())
                        }
                        _ => None,
                    })
                    .sum();
                let final_sale =
                    crate::realization::realize_taxable_withdrawal(sleeve, remaining, t.date());
                let remaining_gain: f64 = final_sale
                    .income
                    .iter()
                    .filter(|l| l.facet == TaxFacet::RealizedLTCGUS)
                    .map(|l| l.amount)
                    .sum();
                assert_eq!(realized, reserve / 2.0);
                assert_eq!(realized + remaining_gain, 2000.0);
                // The next security-risk turn must retain a live equity
                // ledger after a refill consuming more than half its shares.
                book.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
            }
        }
    }

    fn env(at: Timestamp, tag: &str) -> EventEnvelope {
        EventEnvelope {
            id: EventId::new(),
            occurred_at: at,
            recorded_at: at,
            actor: Actor::System(SystemActor::Sampler(SamplerId(tag.into()))),
            variant: format!("Test::{tag}"),
            schema_version: 1,
            payload: vec![],
        }
    }

    #[test]
    fn single_sampler_single_turn_emits_event() {
        let t = ts((2026, 1, 1));
        let sampler = MockSampler::new(vec![env(t, "a")]);
        let runner = MCRunner::new(sampler, vec![t]);
        let log = runner.run_path(&EventLog::in_memory(), 0).log;
        assert_eq!(log.len(), 1);
    }

    #[test]
    fn iterates_all_turns_in_order() {
        let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1)), ts((2026, 3, 1))];
        let events = turns.iter().map(|&t| env(t, "tick")).collect();
        let sampler = MockSampler::new(events);
        let runner = MCRunner::new(sampler, turns.clone());
        let log = runner.run_path(&EventLog::in_memory(), 0).log;

        let occurred: Vec<_> = log.iter().map(|e| e.occurred_at).collect();
        assert_eq!(occurred, turns);
    }

    #[test]
    fn deterministic_in_seed() {
        // Same prior + sampler + turns + seed → byte-identical log. Uses a
        // sampler that does react to seed (stamps it into the payload) so
        // determinism is a real property, not a vacuous one (MockSampler
        // ignores seed; this struct doesn't).
        struct SeedStampingSampler;
        impl Sampler for SeedStampingSampler {
            type PathState = ();
            fn init_path(&self, _view: &SimView, _seed: u64) -> Self::PathState {}
            fn sample(
                &self,
                _view: &SimView,
                _state: &mut Self::PathState,
                t: Timestamp,
                seed: u64,
                event_id_counter: &mut u64,
            ) -> Vec<EventEnvelope> {
                let id = EventId::from_path_local(seed, *event_id_counter);
                *event_id_counter += 1;
                vec![EventEnvelope {
                    id,
                    occurred_at: t,
                    recorded_at: t,
                    actor: Actor::System(SystemActor::Sampler(SamplerId("seed".into()))),
                    variant: "Test::Seeded".into(),
                    schema_version: 1,
                    payload: seed.to_le_bytes().to_vec(),
                }]
            }
        }

        let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1))];
        let runner = MCRunner::new(SeedStampingSampler, turns);
        let prior = EventLog::in_memory();

        let a = runner.run_path(&prior, 42).log;
        let b = runner.run_path(&prior, 42).log;

        let a_payloads: Vec<_> = a.iter().map(|e| e.payload.clone()).collect();
        let b_payloads: Vec<_> = b.iter().map(|e| e.payload.clone()).collect();
        assert_eq!(a_payloads, b_payloads);

        let c = runner.run_path(&prior, 43).log;
        let c_payloads: Vec<_> = c.iter().map(|e| e.payload.clone()).collect();
        assert_ne!(a_payloads, c_payloads);
    }

    #[test]
    fn empty_turn_list_returns_clone_of_prior() {
        let mut prior = EventLog::in_memory();
        let e = env(ts((2026, 1, 1)), "lived");
        let id = e.id;
        prior.append(e).unwrap();

        let runner = MCRunner::new(MockSampler::new(vec![]), vec![]);
        let path = runner.run_path(&prior, 0).log;
        assert_eq!(path.len(), 1);
        assert_eq!(path.iter().next().unwrap().id, id);
    }

    #[test]
    fn prior_log_is_preserved_in_path() {
        // Prior log events appear in the returned path, with sampler
        // emissions appended after.
        let mut prior = EventLog::in_memory();
        let lived = env(ts((2025, 12, 1)), "lived");
        let lived_id = lived.id;
        prior.append(lived).unwrap();

        let t = ts((2026, 1, 1));
        let sampled = env(t, "sampled");
        let sampled_id = sampled.id;
        let sampler = MockSampler::new(vec![sampled]);

        let runner = MCRunner::new(sampler, vec![t]);
        let path = runner.run_path(&prior, 0).log;

        let ids: Vec<_> = path.iter().map(|e| e.id).collect();
        assert_eq!(ids, vec![lived_id, sampled_id]);
    }

    /// Test-only named chain — composes two `Sampler` impls into one
    /// `SamplerChain`. Mirrors the named-struct pattern from ADR 0005;
    /// production chains in Phase 5+ follow the same shape.
    struct TwoSamplers<A: crate::sampler::Sampler, B: crate::sampler::Sampler> {
        a: A,
        b: B,
    }

    struct TwoSamplerState<A: crate::sampler::Sampler, B: crate::sampler::Sampler> {
        a: A::PathState,
        b: B::PathState,
    }

    impl<A, B> SamplerChain for TwoSamplers<A, B>
    where
        A: crate::sampler::Sampler,
        B: crate::sampler::Sampler,
        A::PathState: Send,
        B::PathState: Send,
    {
        type PathState = TwoSamplerState<A, B>;

        fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
            TwoSamplerState {
                a: self.a.init_path(view, seed),
                b: self.b.init_path(view, seed),
            }
        }

        fn fire(
            &self,
            view: &SimView,
            state: &mut Self::PathState,
            t: Timestamp,
            seed: u64,
            event_id_counter: &mut u64,
        ) -> Vec<events::EventEnvelope> {
            let mut out = self.a.sample(view, &mut state.a, t, seed, event_id_counter);
            out.extend(self.b.sample(view, &mut state.b, t, seed, event_id_counter));
            out
        }
    }

    #[test]
    fn two_samplers_chain_fires_in_declared_order_within_a_turn() {
        // a emits event tagged "a"; b emits event tagged "b". After fire
        // via MCRunner, log should have [a, b] in that order.
        let t = ts((2026, 1, 1));
        let a = MockSampler::new(vec![env(t, "a")]);
        let b = MockSampler::new(vec![env(t, "b")]);
        let chain = TwoSamplers { a, b };

        let runner = MCRunner::new(chain, vec![t]);
        let log = runner.run_path(&EventLog::in_memory(), 0).log;

        let variants: Vec<_> = log.iter().map(|e| e.variant.clone()).collect();
        assert_eq!(variants, vec!["Test::a".to_string(), "Test::b".to_string()]);
    }

    // Within-turn cascading (B reads A's emissions during the same
    // fire call) was a Phase 2a capability that depended on chains
    // appending to a mutable log. The Phase 3 task 11 trait refactor
    // (fire returns events; runner appends) drops within-turn
    // cascading by design — Phase 3's JointMCSamplerChain doesn't
    // need it (mortality reads `view.portfolio()`, not market
    // emissions). The previous `two_samplers_chain_later_sees_earlier_
    // emissions_in_same_turn` test is removed here. Cross-turn
    // cascading still works: turn N's strategy + sampler runs see
    // turn N-1's emissions through the runner-folded live state.

    #[test]
    fn two_samplers_chain_with_independent_states() {
        // Each sub-sampler has its own PathState (here, both `()`).
        // Verify the chain's PathState composes correctly — both
        // components run through init_path and fire without state
        // collision.
        let t = ts((2026, 1, 1));
        let a = MockSampler::new(vec![env(t, "a")]);
        let b = MockSampler::new(vec![env(t, "b")]);
        let chain = TwoSamplers { a, b };

        let runner = MCRunner::new(chain, vec![t, ts((2026, 2, 1))]);
        let log = runner.run_path(&EventLog::in_memory(), 0).log;

        // Two turns × two sub-samplers per turn × 1 event matching per
        // sub-sampler = 2 events at turn 1; turn 2 has no matching
        // events (MockSampler filters by occurred_at == t). Final log:
        // 2 events from turn 1.
        assert_eq!(log.len(), 2);
    }

    #[test]
    fn fold_portfolio_is_invoked_per_turn() {
        use crate::action::Action;
        use events::StrategyId;
        struct BumpStrategy {
            called: std::sync::Arc<std::sync::Mutex<u32>>,
        }
        impl Strategy for BumpStrategy {
            type PathState = ();
            fn id(&self) -> StrategyId {
                StrategyId("bump".into())
            }
            fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {}
            fn act<V: StrategyView>(
                &self,
                _view: &V,
                _state: &Self::PathState,
                _t: Timestamp,
                _seed: u64,
            ) -> Vec<Action> {
                Vec::new()
            }
            fn fold_portfolio<V: StrategyView>(
                &self,
                prior: PortfolioState,
                _state: &Self::PathState,
                _actions: &[Action],
                _view: &V,
                _t: Timestamp,
            ) -> PortfolioState {
                *self.called.lock().unwrap() += 1;
                // Migration-window pattern: strategies mutate the cached
                // `balance` field on the prior state. Per-account writes
                // arrive with v2.0.0 Tasks 15-17.
                let mut next = prior;
                next.balance += 1.0;
                next
            }
        }
        let called = std::sync::Arc::new(std::sync::Mutex::new(0u32));
        let strategy = BumpStrategy {
            called: called.clone(),
        };
        let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1)), ts((2026, 3, 1))];
        let runner = MCRunner::with_strategy_and_portfolio(
            MockSampler::new(vec![]),
            strategy,
            turns,
            PortfolioState::new(10.0, 0.0),
        );
        let result = runner.run_path(&EventLog::in_memory(), 0);
        assert_eq!(*called.lock().unwrap(), 3, "fold called once per turn");
        assert_eq!(result.portfolio_state.balance, 13.0);
    }

    #[test]
    fn no_strategy_fold_is_identity_on_runner() {
        let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1))];
        let runner = MCRunner::new(MockSampler::new(vec![]), turns);
        let result = runner.run_path(&EventLog::in_memory(), 0);
        assert_eq!(result.portfolio_state, PortfolioState::default());
    }

    // ---- ADR 0096 / iem9: IRC §1014 step-up at the first death --------------

    /// Acceptance (ADR 0096 iem9): driving `roll_over_to_spouse` directly on a
    /// seeded portfolio with one appreciated taxable account, the survivor's
    /// **US** realized gains drop to ~zero (the US basis steps up to
    /// date-of-death FMV under IRC §1014) while the **CA** ACB — and so any
    /// CA / deemed-disposition gain — is UNCHANGED (ITA §70(6) rolls at ACB).
    /// Plus: pre-death the two bases are equal-init (byte-identity holds until
    /// this single divergence).
    #[test]
    fn rollover_steps_up_us_basis_to_fmv_ca_acb_unchanged() {
        for pooled in [false, true] {
            rollover_basis_case(pooled);
        }
    }

    fn rollover_basis_case(pooled: bool) {
        use crate::realization::realize_taxable_withdrawal;
        use domain::account_type::AccountType;
        use domain::currency::{Currency, CurrencyFacet, USD};
        use domain::id::{AccountId, LotId, MemberId};
        use domain::quantity::Quantity;
        use domain::symbol::Symbol;
        use domain::tax_attribution::TaxAttribution;
        use portfolio::{Account, AccountHoldings, Holdings, Lot, LotBasis};
        use rust_decimal::Decimal;
        use std::collections::{BTreeMap, BTreeSet};

        let decedent = MemberId::new();
        let spouse = MemberId::new();
        let account = AccountId::new();
        let acquired = Date::from_ymd(2010, 1, 1).unwrap();
        let death = ts((2030, 6, 1));

        // One taxable account: 100 shares of SYNTH_STOCKS at ACB $100/unit
        // ($10,000 cost). FMV at death = $30,000 (price $300/share), so the
        // embedded gain is $20,000 in BOTH jurisdictions pre-step-up.
        let lot = Lot {
            id: LotId::new(),
            symbol: Symbol::new("SYNTH_STOCKS"),
            quantity: Quantity::new(Decimal::new(100, 0)),
            basis: LotBasis::from_usd_reference(Currency::<USD>::new(Decimal::new(100, 0))),
            market_unit_price: Currency::<USD>::new(Decimal::new(100, 0)),
            acquired_at: acquired,
            purchased_at: None,
        };
        let mut per_account = BTreeMap::new();
        per_account.insert(
            account,
            AccountHoldings {
                // Authoritative balance = FMV $30,000; `from_holdings` scales the
                // sleeve to this, giving the lot a synthetic price of $300/share
                // (embedded gain) while per-unit basis stays $100.
                balance: Currency::<USD>::new(Decimal::new(30_000, 0)),
                lots: vec![lot],
            },
        );
        let holdings = Holdings { per_account };

        // Structural account state: SoleOwner(decedent), Taxable.
        let acct = Account {
            id: account,
            legal_owners: BTreeSet::from([decedent]),
            tax_attribution: TaxAttribution::SoleOwner(decedent),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: acquired,
            closed_at: None,
            currency: CurrencyFacet::Usd,
        };
        let mut account_state = BTreeMap::new();
        account_state.insert(account, acct);

        let mut ps = PortfolioState::from_holdings_with_accounts(&holdings, &account_state);
        if pooled {
            let binding = tax::ca::acb_book::PropertyBinding {
                account,
                lot: holdings.per_account[&account].lots[0].id,
                property: "declared-fixture-property".into(),
                shares_per_native_unit: Decimal::ONE,
            };
            let book =
                tax::ca::acb_book::Book::from_holdings(&account_state, &holdings, &[binding])
                    .unwrap();
            ps.install_pooled_book(book).unwrap();
        }

        // --- Pre-death: equal-init byte-identity. ---
        {
            let runtime = ps.account(&account).expect("seeded account");
            for l in runtime.lots_iter() {
                assert_eq!(
                    l.basis.us_per_unit,
                    l.basis.ca_per_unit * 0.73,
                    "pre-death lot basis is equal-init"
                );
                assert!((l.basis.us_per_unit - 100.0).abs() < 1e-9);
            }
        }

        // Realized US gain on a full liquidation BEFORE the step-up: the whole
        // $20,000 embedded gain ($30,000 FMV − $10,000 ACB).
        let us_gain_before: f64 = {
            let runtime = ps.account(&account).expect("seeded account");
            let r = realize_taxable_withdrawal(&runtime.equity, 30_000.0, death.date());
            r.income
                .iter()
                .filter(|i| i.facet != cashflow::TaxFacet::RealizedGainCA)
                .map(|i| i.amount)
                .sum()
        };
        assert!(
            (us_gain_before - 20_000.0).abs() < 1e-6,
            "pre-step-up US gain is the full embedded gain: {us_gain_before}"
        );
        // CA ACB sum before (ITA §70(5) reads ca_per_unit).
        let ca_acb_before: f64 = ps
            .account(&account)
            .unwrap()
            .lots_iter()
            .map(|l| l.quantity * l.basis.ca_per_unit)
            .sum();

        // --- Drive the rollover directly. ---
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let mut counter = 0u64;
        let mut ctx = EmitCtx {
            log: &mut log,
            t: death,
            actor: &actor,
            seed: 0,
            event_id_counter: &mut counter,
        };
        roll_over_to_spouse(decedent, spouse, &mut account_state, &mut ps, &mut ctx);

        // --- Post-death: US basis stepped up to FMV, CA ACB unchanged. ---
        {
            let runtime = ps.account(&account).expect("account still present");
            for l in runtime.lots_iter() {
                // US basis stepped to the $300/share FMV-per-unit.
                assert!(
                    (l.basis.us_per_unit - 300.0).abs() < 1e-6,
                    "US basis steps up to FMV-per-unit: {}",
                    l.basis.us_per_unit
                );
                // CA basis untouched at the original $100/share ACB.
                assert!(
                    (l.basis.ca_per_unit - 100.0 / 0.73).abs() < 1e-9,
                    "CA ACB carries over unchanged: {}",
                    l.basis.ca_per_unit
                );
            }
        }

        // Survivor US realized gain DROPS to ~0 after the step-up (FMV == basis).
        let us_gain_after: f64 = {
            let runtime = ps.account(&account).expect("account present");
            let r = realize_taxable_withdrawal(&runtime.equity, 30_000.0, death.date());
            r.income
                .iter()
                .filter(|i| i.facet != cashflow::TaxFacet::RealizedGainCA)
                .map(|i| i.amount)
                .sum()
        };
        assert!(
            us_gain_after.abs() < 1e-6,
            "post-step-up US gain is ~0 (basis == FMV): {us_gain_after}"
        );
        assert!(
            us_gain_after < us_gain_before - 1.0,
            "step-up strictly reduces survivor US gain"
        );

        // CA ACB (and so any CA / deemed-disposition gain) is unchanged.
        let ca_acb_after: f64 = ps
            .account(&account)
            .unwrap()
            .lots_iter()
            .map(|l| l.quantity * l.basis.ca_per_unit)
            .sum();
        assert!(
            (ca_acb_after - ca_acb_before).abs() < 1e-9,
            "CA ACB unchanged by the §70(6) rollover: before={ca_acb_before} after={ca_acb_after}"
        );
        assert!(
            (ca_acb_after - 10_000.0 / 0.73).abs() < 1e-6,
            "CA ACB stays $10,000"
        );
        assert_eq!(ctx.log.len(), 1, "one already-applied ownership event");
        assert_eq!(
            account_state[&account].tax_attribution,
            TaxAttribution::SoleOwner(spouse)
        );
        if pooled {
            assert_eq!(
                ps.pooled_book().unwrap().tax_owner(account).unwrap(),
                spouse
            );
        }
        realize_deemed_disposition(spouse, &account_state, &ps, &mut ctx);
        let gains: Vec<_> = ctx
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode(e).ok())
            .filter_map(|event| match event {
                cashflow::CashflowEvent::IncomeObserved {
                    member,
                    amount,
                    facets,
                    ..
                } if facets.tax == cashflow::TaxFacet::DeemedDispositionGain => {
                    Some((member, amount.to_f64_lossy()))
                }
                _ => None,
            })
            .collect();
        assert_eq!(gains.len(), 1);
        assert_eq!(gains[0].0, spouse);
        assert!((gains[0].1 - 20_000. / 0.73).abs() < 1e-6);
    }

    // ---- ADR 0057 income-stream synthesis (nominal→real expansion) ----------

    mod income_stream_synthesis {
        use crate::action::{CashflowDirection, CashflowStreamRegistration};
        use cashflow::schedule::YearMonth;
        use cashflow::{CashflowEvent, Condition};
        use domain::currency::{Currency, USD};
        use domain::id::MemberId;
        use domain::time::Date;
        use rust_decimal::prelude::ToPrimitive;

        fn reg(escalator: f64, pi_bar: f64, payout_months: u32) -> CashflowStreamRegistration {
            CashflowStreamRegistration {
                direction: CashflowDirection::In,
                essential: false,
                member: MemberId::new(),
                condition: Condition::AnyMemberAlive(vec![MemberId::new(), MemberId::new()]),
                purchase_month: Date::from_ymd(2030, 1, 1).unwrap(),
                nominal_at_purchase: Currency::<USD>::new(rust_decimal::Decimal::new(1_000, 0)),
                escalator_annual: escalator,
                expected_inflation_annual: pi_bar,
                payout_months,
                category: "annuity_payout".to_string(),
                // These synthesis-shape tests pre-date the tax split; zero basis /
                // exclusion keeps the single-segment shape they assert on.
                investment_in_contract: Currency::<USD>::new(rust_decimal::Decimal::ZERO),
                exclusion_fraction: 0.0,
                currency: domain::currency::CurrencyFacet::Usd,
                stream_id: None,
            }
        }

        fn amount(ev: &CashflowEvent) -> f64 {
            match ev {
                CashflowEvent::RecurringIncomeStarted {
                    amount_per_period, ..
                } => amount_per_period.amount().to_f64().unwrap(),
                _ => panic!("expected RecurringIncomeStarted"),
            }
        }

        #[test]
        fn nominal_spia_real_amount_declines_at_expected_inflation() {
            // NominalSpia (esc=0): year-k real amount = nominal · (1/(1+π̄))^k →
            // strictly declining. 24 months → 2 yearly segments.
            let r = reg(0.0, 0.02, 24);
            let mut counter = 0u64;
            let evs = super::super::synthesize_income_stream_events(&r, 7, &mut counter);
            assert_eq!(evs.len(), 2, "24 payout months → 2 yearly segments");
            let y0 = amount(&evs[0]);
            let y1 = amount(&evs[1]);
            assert!((y0 - 1000.0).abs() < 1e-6, "year 0 real == nominal: {y0}");
            assert!(
                (y1 - 1000.0 / 1.02).abs() < 1e-6,
                "year 1 real = nominal/1.02: {y1}"
            );
            assert!(
                y1 < y0,
                "NominalSpia real amount must decline: y0={y0} y1={y1}"
            );
        }

        #[test]
        fn graded_spia_real_amount_drifts_by_escalator_net_of_inflation() {
            // GradedSpia (esc=0.03), π̄=0.02 → year-k real = nominal·(1.03/1.02)^k,
            // a slight real increase.
            let r = reg(0.03, 0.02, 24);
            let mut counter = 0u64;
            let evs = super::super::synthesize_income_stream_events(&r, 7, &mut counter);
            let y0 = amount(&evs[0]);
            let y1 = amount(&evs[1]);
            assert!((y1 - 1000.0 * (1.03 / 1.02)).abs() < 1e-6, "y1={y1}");
            assert!(
                y1 > y0,
                "GradedSpia real amount drifts up when esc>π̄: y0={y0} y1={y1}"
            );
        }

        #[test]
        fn first_payout_lands_month_after_purchase() {
            // t* = 2030-01; first payout 2030-02 (pricing sum runs over t > t*).
            let r = reg(0.0, 0.02, 12);
            let mut counter = 0u64;
            let evs = super::super::synthesize_income_stream_events(&r, 7, &mut counter);
            match &evs[0] {
                CashflowEvent::RecurringIncomeStarted { start, .. } => {
                    assert_eq!(*start, Date::from_ymd(2030, 2, 1).unwrap());
                }
                _ => panic!("expected RecurringIncomeStarted"),
            }
        }

        #[test]
        fn residual_starts_at_death_month_inclusive_and_keeps_the_geometric() {
            // Original: t*=2030-01, NominalSpia, π̄=0.02, 36 months. Member dies
            // 2031-06. J&S-100 pays the survivor IN the death month (the original
            // was truncated at death−1 by stop_stream, so death_ym is otherwise
            // unpaid → a gap). The residual must therefore start AT 2031-06
            // (inclusive, no gap, no overlap), and its real amount must CONTINUE
            // the geometric at that month's year index (NOT reset to nominal).
            let r = reg(0.0, 0.02, 36);
            let survivor = MemberId::new();
            let death_ym = YearMonth::new(2031, 6).unwrap();
            let mut counter = 0u64;
            let evs = super::super::synthesize_residual_income_stream_events(
                &r,
                survivor,
                death_ym,
                7,
                &mut counter,
            );
            assert!(
                !evs.is_empty(),
                "residual must have segments at/after the death"
            );
            match &evs[0] {
                CashflowEvent::RecurringIncomeStarted {
                    start,
                    member,
                    amount_per_period,
                    ..
                } => {
                    // Gapless: starts AT the death month, not the month after.
                    assert_eq!(*start, Date::from_ymd(2031, 6, 1).unwrap());
                    assert_eq!(*member, survivor, "residual is tagged the survivor");
                    // 2031-06 is in payout-year index 1 (year 0 = 2030-02..2031-01;
                    // year 1 = 2031-02..2032-01) → real = nominal/1.02, the
                    // continued geometric (NOT nominal — that would be a reset).
                    let a = amount_per_period.amount().to_f64().unwrap();
                    assert!((a - 1000.0 / 1.02).abs() < 1e-6, "continued geometric: {a}");
                }
                _ => panic!("expected RecurringIncomeStarted"),
            }
        }

        #[test]
        fn zero_payout_months_yields_no_events() {
            let r = reg(0.0, 0.02, 0);
            let mut counter = 0u64;
            assert!(super::super::synthesize_income_stream_events(&r, 7, &mut counter).is_empty());
        }

        /// Inclusive count of monthly periods a single segment pays over
        /// [`start`, `end`] (both first-of-month). A flat stream's total paid
        /// dollars = Σ amount · months over its segments.
        fn months_inclusive(start: &Date, end: &Date) -> i64 {
            (end.year() as i64 - start.year() as i64) * 12
                + (end.month() as i64 - start.month() as i64)
                + 1
        }

        fn paid_total(evs: &[CashflowEvent]) -> f64 {
            evs.iter()
                .map(|ev| match ev {
                    CashflowEvent::RecurringIncomeStarted {
                        amount_per_period,
                        start,
                        end,
                        ..
                    } => {
                        let end = end.expect("synthesized segments are bounded");
                        amount_per_period.amount().to_f64().unwrap()
                            * months_inclusive(start, &end) as f64
                    }
                    _ => panic!("expected RecurringIncomeStarted"),
                })
                .sum()
        }

        /// inc6 baseline resolution (ADR 0074 / ADR 0095): registering a FLAT
        /// stream (escalator=0, π̄=0) as a single handled segment
        /// (`stream_id: Some`) versus the year-by-year expansion (`None`) pays
        /// the IDENTICAL cashflow — same total dollars, same span, same flat
        /// per-month amount — but the two paths consume a DIFFERENT number of
        /// `event_id_counter` increments (one per year-segment vs zero). That
        /// counter delta is the ONLY machine-visible difference, so any sim-level
        /// outcome shift from flipping a flat stream between the two modes is an
        /// id-labeling artifact, NOT a change in the dollars the stream emits.
        #[test]
        fn flat_stream_single_segment_vs_year_by_year_pays_identical_cashflow() {
            // 60 flat monthly payouts of $1000 → 5 year-segments the lazy way,
            // 1 segment the handled way. Both pay 60 · $1000 over the same span.
            let mut r = reg(0.0, 0.0, 60);

            // Year-by-year (stream_id: None): 5 segments, counter advances by 5.
            let mut counter_lazy = 100u64;
            let lazy = super::super::synthesize_cashflow_segments(
                &r,
                r.member,
                None,
                7,
                &mut counter_lazy,
            );
            assert_eq!(lazy.len(), 5, "60 months → 5 year-segments");
            assert_eq!(counter_lazy, 105, "year-by-year minted 5 ids");

            // Single-segment (stream_id: Some): 1 segment, counter UNTOUCHED.
            r.stream_id = Some(domain::id::RecurringId::new());
            let mut counter_handled = 100u64;
            let handled = super::super::synthesize_cashflow_segments(
                &r,
                r.member,
                None,
                7,
                &mut counter_handled,
            );
            assert_eq!(handled.len(), 1, "handled flat stream → 1 segment");
            assert_eq!(
                counter_handled, 100,
                "single-segment minted 0 path-local ids"
            );

            // The DOLLARS are identical: same total, same flat per-month amount.
            let lazy_total = paid_total(&lazy);
            let handled_total = paid_total(&handled);
            assert!(
                (lazy_total - handled_total).abs() < 1e-6,
                "flat stream pays the same either way: lazy={lazy_total} handled={handled_total}"
            );
            assert!(
                (lazy_total - 60_000.0).abs() < 1e-6,
                "60 · $1000 = $60k: {lazy_total}"
            );
            // Same span: first payout month and last payout month coincide.
            let (l_start, l_end) = match (&lazy[0], lazy.last().unwrap()) {
                (
                    CashflowEvent::RecurringIncomeStarted { start, .. },
                    CashflowEvent::RecurringIncomeStarted { end, .. },
                ) => (*start, end.unwrap()),
                _ => panic!("expected RecurringIncomeStarted"),
            };
            let (h_start, h_end) = match &handled[0] {
                CashflowEvent::RecurringIncomeStarted { start, end, .. } => (*start, end.unwrap()),
                _ => panic!("expected RecurringIncomeStarted"),
            };
            assert_eq!(l_start, h_start, "same first payout month");
            assert_eq!(l_end, h_end, "same last payout month");
        }

        /// b4su: an `Out` direction with `essential: true` synthesizes a
        /// `RecurringExpenseStarted` carrying `CategoryFacet::Essential` — the
        /// DI-premium shape. A one-month segment (`payout_months == 1`, esc=0,
        /// π̄=0) is a single flat real expense at `purchase_month + 1`.
        #[test]
        fn out_direction_synthesizes_essential_expense() {
            use cashflow::CategoryFacet;
            let m = MemberId::new();
            let r = CashflowStreamRegistration {
                direction: CashflowDirection::Out,
                essential: true,
                member: m,
                condition: Condition::MemberAlive(m),
                purchase_month: Date::from_ymd(2030, 1, 1).unwrap(),
                nominal_at_purchase: Currency::<USD>::new(rust_decimal::Decimal::new(110, 0)),
                escalator_annual: 0.0,
                expected_inflation_annual: 0.0,
                payout_months: 1,
                category: "di_premium".to_string(),
                investment_in_contract: Currency::<USD>::new(rust_decimal::Decimal::ZERO),
                exclusion_fraction: 0.0,
                currency: domain::currency::CurrencyFacet::Usd,
                stream_id: None,
            };
            let mut counter = 0u64;
            let evs = super::super::synthesize_income_stream_events(&r, 7, &mut counter);
            assert_eq!(evs.len(), 1, "one-month segment → one event");
            match &evs[0] {
                CashflowEvent::RecurringExpenseStarted {
                    payer,
                    amount_per_period,
                    start,
                    facets,
                    ..
                } => {
                    assert_eq!(*payer, m);
                    assert_eq!(*start, Date::from_ymd(2030, 2, 1).unwrap());
                    let a = amount_per_period.amount().to_f64().unwrap();
                    assert!((a - 110.0).abs() < 1e-6, "flat real expense: {a}");
                    assert_eq!(
                        facets.category,
                        CategoryFacet::Essential,
                        "essential premium raises essential-CVaR"
                    );
                }
                _ => panic!("expected RecurringExpenseStarted for an Out registration"),
            }
        }
    }

    /// Unit tests for the non-qualified-annuity taxable/basis split (n4fo / ADR
    /// 0062 §2/§3): cash conservation, the two-facet split, and §72(b)(2) basis
    /// recovery — all against the free functions, no full sim.
    mod annuity_tax_split {
        use super::super::{split_annuity_year_for_tax, split_segment_at_fraction};
        use cashflow::{
            CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, Period, TaxFacet,
        };
        use domain::currency::{Currency, USD};
        use domain::id::{MemberId, RecurringId};
        use domain::time::Date;
        use rust_decimal::Decimal;

        /// A one-year `RecurringIncomeStarted` of `monthly` over `n_months`
        /// (Jan-anchored), tagged `TaxFree` like the synthesizer emits.
        fn year_income(monthly: Decimal, n_months: u32, counter: &mut u64) -> CashflowEvent {
            let id = RecurringId::from_path_local(99, *counter);
            *counter += 1;
            let start = Date::from_ymd(2030, 1, 1).unwrap();
            let end = cashflow::schedule::YearMonth::new(2030, 1)
                .unwrap()
                .add_months((n_months - 1) as usize);
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "annuity_payout_nominal".into(),
                member: MemberId::new(),
                amount_per_period: Currency::<USD>::new(monthly),
                period: Period::Monthly,
                start,
                end: Some(Date::from_ymd(end.year(), end.month(), 1).unwrap()),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::TaxFree,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            }
        }

        fn monthly_of(ev: &CashflowEvent) -> Decimal {
            match ev {
                CashflowEvent::RecurringIncomeStarted {
                    amount_per_period, ..
                } => amount_per_period.amount(),
                _ => panic!("expected RecurringIncomeStarted"),
            }
        }
        fn tax_of(ev: &CashflowEvent) -> TaxFacet {
            match ev {
                CashflowEvent::RecurringIncomeStarted { facets, .. } => facets.tax,
                _ => panic!("expected RecurringIncomeStarted"),
            }
        }

        #[test]
        fn two_segments_sum_to_full_payment_to_the_cent() {
            // Cash conservation: tax-free + taxable monthly == original monthly,
            // EXACTLY (Decimal), so net_income_at_mfn is unchanged vs one segment.
            let mut counter = 0u64;
            let monthly = Decimal::new(123_456, 2); // $1,234.56
            let ev = year_income(monthly, 12, &mut counter);
            let mut basis = 0.0;
            // Big basis ⇒ no cap binds this year; level fraction 0.4.
            let (events, eff) =
                split_annuity_year_for_tax(ev, 0.4, 10_000_000.0, &mut basis, 99, &mut counter);
            assert_eq!(events.len(), 2, "genuine split → two segments");
            assert!(
                (eff - 0.4).abs() < 1e-9,
                "uncapped ⇒ effective == level: {eff}"
            );
            let sum: Decimal = events.iter().map(monthly_of).sum();
            assert_eq!(sum, monthly, "two monthly amounts must sum to the original");
            // One TaxFree, one NonQualifiedAnnuityPayout; both same category.
            let mut taxes: Vec<TaxFacet> = events.iter().map(tax_of).collect();
            taxes.sort_by_key(|t| format!("{t:?}"));
            assert_eq!(
                taxes,
                vec![TaxFacet::NonQualifiedAnnuityPayout, TaxFacet::TaxFree]
            );
        }

        #[test]
        fn fixed_fraction_split_conserves_cash_and_tags_both_facets() {
            let mut counter = 0u64;
            let monthly = Decimal::new(99_999, 2);
            let ev = year_income(monthly, 12, &mut counter);
            let events = split_segment_at_fraction(ev, 0.55, 99, &mut counter);
            assert_eq!(events.len(), 2);
            let sum: Decimal = events.iter().map(monthly_of).sum();
            assert_eq!(sum, monthly);
        }

        #[test]
        fn zero_exclusion_keeps_single_segment_full_amount_taxable() {
            // Degenerate (fraction 0 / zero basis): ONE event, amount untouched,
            // retagged fully taxable — byte-identical cash to the unsplit path.
            let mut counter = 0u64;
            let monthly = Decimal::new(200_000, 2); // $2,000.00
            let ev = year_income(monthly, 12, &mut counter);
            let counter_before = counter;
            let mut basis = 0.0;
            let (events, eff) =
                split_annuity_year_for_tax(ev, 0.0, 0.0, &mut basis, 99, &mut counter);
            assert_eq!(events.len(), 1, "no exclusion → single segment");
            assert_eq!(eff, 0.0);
            assert_eq!(monthly_of(&events[0]), monthly, "amount untouched");
            assert_eq!(tax_of(&events[0]), TaxFacet::NonQualifiedAnnuityPayout);
            assert_eq!(basis, 0.0, "no basis consumed");
            assert_eq!(
                counter, counter_before,
                "single-segment path must not mint an extra RecurringId"
            );
        }

        #[test]
        fn basis_recovery_crosses_over_to_fully_taxable() {
            // §72(b)(2): with a SMALL investment, the early years carry a tax-free
            // return-of-basis segment; once cumulative excluded == investment, the
            // tax-free segment vanishes and every later payment is fully taxable.
            //
            // monthly $1,000 × 12 = $12,000/yr; level fraction 0.5 ⇒ $6,000
            // tax-free/yr uncapped. Investment $9,000 ⇒ basis exhausts partway
            // through year 1 ($6,000) into year 2 ($3,000 left, then 0).
            let monthly = Decimal::new(100_000, 2); // $1,000.00
            let investment = 9_000.0;
            let level = 0.5;
            let mut basis = 0.0;
            let mut counter = 0u64;

            // Year 0: full $6,000 excluded (basis 0 → 6,000); split, tax-free > 0.
            let ev0 = year_income(monthly, 12, &mut counter);
            let (y0, eff0) =
                split_annuity_year_for_tax(ev0, level, investment, &mut basis, 99, &mut counter);
            assert_eq!(y0.len(), 2, "year 0 has a tax-free + taxable segment");
            assert!((eff0 - 0.5).abs() < 1e-9, "year 0 uncapped ⇒ 0.5: {eff0}");
            assert!((basis - 6_000.0).abs() < 1e-6, "basis after y0: {basis}");
            // Year 0 tax-free monthly = 1000 × 0.5 = 500; taxable = 500.
            let y0_taxfree: Decimal = y0
                .iter()
                .filter(|e| tax_of(e) == TaxFacet::TaxFree)
                .map(monthly_of)
                .sum();
            assert_eq!(y0_taxfree, Decimal::new(50_000, 2));

            // Year 1: only $3,000 basis remains; uncapped wants $6,000 → capped to
            // $3,000 ⇒ effective fraction 0.25; still a tax-free segment.
            let ev1 = year_income(monthly, 12, &mut counter);
            let (y1, eff1) =
                split_annuity_year_for_tax(ev1, level, investment, &mut basis, 99, &mut counter);
            assert!((eff1 - 0.25).abs() < 1e-9, "year 1 capped ⇒ 0.25: {eff1}");
            assert!(
                (basis - 9_000.0).abs() < 1e-6,
                "basis fully recovered: {basis}"
            );
            assert_eq!(y1.len(), 2, "crossover year still splits");

            // Year 2: basis exhausted → effective fraction 0 → single fully-taxable
            // segment, amount untouched.
            let ev2 = year_income(monthly, 12, &mut counter);
            let full_monthly = monthly_of(&ev2);
            let (y2, eff2) =
                split_annuity_year_for_tax(ev2, level, investment, &mut basis, 99, &mut counter);
            assert_eq!(eff2, 0.0, "post-recovery effective fraction is 0");
            assert_eq!(y2.len(), 1, "fully taxable → single segment");
            assert_eq!(tax_of(&y2[0]), TaxFacet::NonQualifiedAnnuityPayout);
            assert_eq!(monthly_of(&y2[0]), full_monthly, "full payment taxable");
            assert!((basis - 9_000.0).abs() < 1e-6, "basis stays at the cap");
        }

        #[test]
        fn each_year_conserves_cash_even_across_the_crossover() {
            // The per-year two-segment sum equals the full payment in EVERY year,
            // including the partial-basis crossover year (cash path byte-identical).
            let monthly = Decimal::new(133_700, 2);
            let investment = 5_000.0;
            let mut basis = 0.0;
            let mut counter = 0u64;
            for _ in 0..4 {
                let ev = year_income(monthly, 12, &mut counter);
                let (events, _) =
                    split_annuity_year_for_tax(ev, 0.5, investment, &mut basis, 99, &mut counter);
                let sum: Decimal = events.iter().map(monthly_of).sum();
                assert_eq!(sum, monthly, "year sum must equal full payment");
            }
        }
    }
}

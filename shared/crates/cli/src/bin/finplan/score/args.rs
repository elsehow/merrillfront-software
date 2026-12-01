//! `finplan score` argument surface: the clap `ScoreArgs` struct, its
//! `ValueEnum`s (tax mode / sequencer / FX risk / market deck), and the trial
//! JSON shape. Pure declarations — resolution and scoring live in
//! [`super::run`].

use std::path::PathBuf;

use clap::{Args, ValueEnum};
use serde::Deserialize;

/// Which withdrawal-sequencing policy the tax-aware scoring path runs.
/// Selected via `finplan score --sequencer {proportional|tax-aware}`.
/// Absent → the pre-tax scoring path (byte-identical goldens).
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SequencerKind {
    /// No-op baseline: keep the strategy's proportional attribution, but
    /// still compute + pay tax via the settlement rewriter.
    Proportional,
    /// Treaty-aware drainage hierarchy (Cash → Taxable → TFSA → Deferred
    /// → Roth), plus tax settlement.
    #[value(name = "tax-aware")]
    TaxAware,
}

impl SequencerKind {
    pub(super) fn as_str(&self) -> &'static str {
        match self {
            SequencerKind::Proportional => "proportional",
            SequencerKind::TaxAware => "tax-aware",
        }
    }
}

/// Household tax-engine mode selected by `finplan score --sequencer
/// {off|proportional|tax-aware}`. The CLI mirror of
/// [`plan_loader::schema::TaxMode`] (the YAML `tax:` key); the duplicate exists
/// only because `plan-loader` can't depend on this binary crate where the flag
/// lives — exactly the `FxRisk`/`FxRiskMode` split. `off` runs the pre-tax
/// scoring path (byte-identical goldens); the other two run the
/// tax-settlement-enabled chain with the named [`SequencerKind`]. The flag
/// overrides the plan YAML's `tax:` default per-run (YAML-default-then-flag,
/// the same contract as the `hazards:` switches).
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum TaxMode {
    /// Pre-tax: no tax engine. Use `--sequencer off` to override a plan that
    /// sets `tax: proportional|tax-aware` back to the pre-tax path.
    Off,
    /// Tax-on, proportional (no-op) withdrawal sequencer + settlement.
    Proportional,
    /// Tax-on, treaty-aware drainage hierarchy + settlement.
    #[value(name = "tax-aware")]
    TaxAware,
}

impl TaxMode {
    /// The withdrawal sequencer this mode runs, or `None` for the pre-tax
    /// (`Off`) path. The tax-aware scoring path is entered iff this is `Some`,
    /// so `run_with_strategy_tax_aware` only ever receives a real sequencer
    /// (no `Off` variant to handle in the rewriter factory).
    pub(super) fn sequencer(self) -> Option<SequencerKind> {
        match self {
            TaxMode::Off => None,
            TaxMode::Proportional => Some(SequencerKind::Proportional),
            TaxMode::TaxAware => Some(SequencerKind::TaxAware),
        }
    }
}

impl From<plan_loader::schema::TaxMode> for TaxMode {
    /// Map the plan-loader YAML mirror (`tax:`) onto the CLI enum. Variants are
    /// 1:1; the duplicate enum exists only for the crate-dependency direction.
    fn from(mode: plan_loader::schema::TaxMode) -> Self {
        use plan_loader::schema::TaxMode as Yaml;
        match mode {
            Yaml::Off => TaxMode::Off,
            Yaml::Proportional => TaxMode::Proportional,
            Yaml::TaxAware => TaxMode::TaxAware,
        }
    }
}

/// Whether the CAD/USD FX hazard (the `SYNTH_CADUSD` bootstrap leg, ADR 0054)
/// is live or pinned. A diagnostic toggle: it isolates how much the FX risk
/// factor moves the scores, by comparing a realistic run against one where the
/// rate is held flat.
/// Which sleeve funds each turn's net withdrawal (tk mj9r9k). Mirrors
/// [`sim::withdrawal_sourcing::WithdrawalSourcing`]; the duplicate enum exists
/// only so `clap` owns the CLI spelling (same pattern as [`FxRisk`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Default)]
pub enum WithdrawalSourcingArg {
    /// PRODUCTION DEFAULT: both sleeves scale by the same factor, then the
    /// rebalancer returns the account to target. The pre-Estrada model — every
    /// golden and Layer-1 parity fixture runs this arm.
    #[default]
    #[value(name = "pro_rata")]
    ProRata,
    /// Estrada's T1 rule (JWM 2016), monthly-adapted per the bake-off spec
    /// (`docs/studies/2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md`): after a
    /// DOWN trailing-12-month equity year, fund the draw from the safe sleeve
    /// and skip the rebalance (let equities recover); otherwise fund from
    /// equity and rebalance to target.
    #[value(name = "estrada_t1")]
    EstradaT1,
}

impl From<WithdrawalSourcingArg> for sim::withdrawal_sourcing::WithdrawalSourcing {
    fn from(a: WithdrawalSourcingArg) -> Self {
        match a {
            WithdrawalSourcingArg::ProRata => Self::ProRata,
            WithdrawalSourcingArg::EstradaT1 => Self::EstradaT1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Default)]
pub enum FxRisk {
    /// PRODUCTION (default): the FX leg carries each bootstrapped month's
    /// realized CAD/USD real level, so FX variance and crash-time
    /// flight-to-USD co-movement flow into the spending numéraire and the tax
    /// seam.
    #[default]
    On,
    /// Pin CAD/USD to the single calibrated rate (`tax::fx::pinned_cad_usd()`,
    /// 1 CAD = 0.73 USD) every turn — no FX variance. The leg stays present so
    /// all other samplers' draws are byte-identical; only the FX level differs.
    Off,
    /// Diagnostic seam-split: FX risk LIVE in the spending numéraire but PINNED
    /// at the tax seam. The FX leg carries realized levels (so CAD-denominated
    /// essential/flex spending and income convert at the path rate), but the
    /// `TaxSettlementRewriter` settles at the constant rate. Lets the spending
    /// vs tax contributions be split additively: spending = (spending_only −
    /// off), tax = (on − spending_only).
    #[value(name = "spending_only")]
    SpendingOnly,
}

impl From<plan_loader::schema::FxRiskMode> for FxRisk {
    /// Map the plan-loader YAML mirror (`hazards.fx_risk`) onto the CLI enum.
    /// The variants are 1:1; the duplicate enum exists only because
    /// `plan-loader` can't depend on this binary crate where `FxRisk` lives.
    fn from(mode: plan_loader::schema::FxRiskMode) -> Self {
        use plan_loader::schema::FxRiskMode;
        match mode {
            FxRiskMode::On => FxRisk::On,
            FxRiskMode::Off => FxRisk::Off,
            FxRiskMode::SpendingOnly => FxRisk::SpendingOnly,
        }
    }
}

#[derive(Args, Clone)]
pub struct ScoreArgs {
    /// Path to plan-spec YAML.
    #[arg(long)]
    pub plan: PathBuf,
    /// Directory to resolve relative `lots_file:` / children `template:` refs
    /// against, instead of the plan file's own parent (ADR 0099: score an
    /// expanded instance from a scratch dir with `--base <source-plan-dir>`).
    #[arg(long)]
    pub base: Option<PathBuf>,
    /// Path to trial JSON.
    #[arg(
        long,
        required_unless_present_any = ["trial_batch", "trial_serve"],
        conflicts_with = "trial_batch"
    )]
    pub trial: Option<PathBuf>,
    /// Exact opening brokerage candidates; score hold plus every candidate
    /// using one household policy and one captured set of futures. Requires
    /// --emit_goal_scorecard and --goal_scores_per_path_csv PREFIX.csv;
    /// writes PREFIX.<candidate>.csv with the normal retained-score receipts.
    #[arg(long = "opening_trades", conflicts_with_all = ["trial_batch", "trial_serve", "manifest_out", "trace_csv", "goal_dollars_per_path_csv", "emit_goal_spending_null"])]
    pub opening_trades: Option<PathBuf>,
    /// Explicit source costs/property identities for the offline native book.
    #[arg(long = "opening_accounting", requires_all = ["opening_trades", "offline_conditional_comparison"])]
    pub opening_accounting: Option<PathBuf>,
    #[arg(skip)]
    pub opening_accounting_receipt: Option<serde_json::Value>,

    /// Evaluate one declared opening basket for Plan/Check. Retains the same
    /// pre-trade reference and native accounting as the paired comparison.
    /// Writes the supplied score CSV directly; grants no execution authority.
    #[arg(long = "opening_arm", requires_all = ["opening_trades", "offline_conditional_comparison", "emit_household_resources"])]
    pub opening_arm: Option<String>,
    /// Offline conditional-plan accounting comparison; grants no recommendation
    /// or execution authority. Requires validated, source-bound native inputs.
    #[arg(long = "offline_conditional_comparison", requires = "opening_trades")]
    pub offline_conditional_comparison: bool,
    /// Bind each opening basket to its own declared held-allocation chain.
    /// All other policy inputs must match the trial; hold retains its policy.
    /// Offline evidence only, with no recommendation or execution authority.
    #[arg(
        long = "conditional_policies",
        requires = "offline_conditional_comparison"
    )]
    pub conditional_policies: Option<PathBuf>,
    /// Validate a conditional policy or offline trade comparison and emit bound provenance
    /// without constructing or sampling any future worlds.
    #[arg(long = "validate_only")]
    pub validate_only: bool,

    /// Local one-decision housing stress comparison, using the native household
    /// runner. An authored finite scenario design, never an MC risk certificate.
    #[arg(long = "housing_policy_probe", requires = "emit_household_resources")]
    pub housing_policy_probe: Option<PathBuf>,
    #[arg(skip)]
    pub silent_validation: bool,
    /// Internal, invocation-local cache of reconciled native references.
    #[arg(skip)]
    pub reference_cache: super::conditional_reference::Cache,
    /// Continue a captured native reference during a same-date quote refresh.
    /// Requires unchanged plan, policy, holdings/basis and accounting contracts;
    /// only marked lot values may differ. Later-date continuation is not yet admitted.
    #[arg(long = "reference_refresh", requires_all = ["opening_trades", "offline_conditional_comparison", "reference_refresh_sha256"])]
    pub reference_refresh: Option<PathBuf>,
    /// Exact hash of the retained native reference artifact being continued.
    #[arg(long = "reference_refresh_sha256", requires = "reference_refresh")]
    pub reference_refresh_sha256: Option<String>,
    #[arg(skip)]
    pub reference_opening_facts: Option<serde_json::Value>,
    /// Explicit dated fund deck and account routes for offline native evaluation.
    /// Source/model inspection is not calibration or recommendation authority.
    #[arg(long = "market_inputs", conflicts_with_all = ["market_deck", "global_block_size", "global_equity", "global_safe_asset", "block_size", "equity_real_drift", "house_real_drift", "calibration_toml", "trial_batch", "trial_serve"])]
    pub market_inputs: Option<PathBuf>,
    #[arg(skip)]
    pub resolved_market_inputs: Option<std::sync::Arc<crate::market_inputs::Resolved>>,
    #[arg(skip)]
    pub purchase_policies: std::collections::BTreeMap<
        domain::id::AccountId,
        sim::portfolio_state::purchases::PurchasePolicy,
    >,
    /// Invocation-bound native custody. Reference and candidate are explicit;
    /// source admission owns construction, and no CLI flag invents tax costs.
    #[arg(skip)]
    pub pooled_openings: Option<sim::opening_sales::PairedOpening>,
    /// Invocation-bound authority, supplied by native evidence admission. The
    /// exact identity must match both opening arms; never inferred by a CLI flag.
    #[arg(skip)]
    pub canadian_loss_policy:
        Option<std::sync::Arc<dyn sim::portfolio_state::CanadianLossPolicy + Send + Sync>>,
    /// Diagnostic only: native opening ledger, monthly traces, goal dollars,
    /// and annual tax/carryforward reports for each exact opening candidate.
    #[arg(long = "opening_audit_dir", requires = "opening_trades")]
    pub opening_audit_dir: Option<PathBuf>,
    /// Paired empirical issuer residuals; requires exact opening trades.
    #[arg(long = "security_risk", requires = "opening_trades")]
    pub security_risk: Option<PathBuf>,
    #[arg(skip)]
    pub security_risk_model: Option<std::sync::Arc<sim::security_risk::SecurityRiskModel>>,
    #[arg(skip)]
    pub opening_trade_receipt: Option<serde_json::Value>,
    /// Path to a JSON ARRAY of trial objects (bead ve50): scores every
    /// trial in ONE process, compiling the plan once and capturing the
    /// exogenous world once (ADR 0073 frozen drivers) — sampling is reused
    /// across all trials, and eligible pre-tax base strategies run on the
    /// log-free kernel. All trials must share `seeds` and `tail_alpha`
    /// (the CRN contract). Output is NDJSON: one compact JSON object per
    /// trial, in input order, same per-trial shape as single-trial mode.
    #[arg(long = "trial_batch")]
    pub trial_batch: Option<PathBuf>,
    /// Serve mode (bead dicd): read trial JSON objects one per line from
    /// STDIN and emit one compact JSON result line per trial — a
    /// long-lived worker for the BO loop (q=1 iterations share ONE
    /// process, ONE plan compile, ONE exogenous-world capture). First
    /// trial's seeds anchor the capture; later trials must match
    /// (CRN contract). EOF ends the process.
    #[arg(
        long = "trial_serve",
        conflicts_with = "trial",
        conflicts_with = "trial_batch"
    )]
    pub trial_serve: bool,
    /// (internal) shared exogenous-world capture for batch mode.
    #[arg(skip)]
    pub batch_replay: Option<std::sync::Arc<sim::ReplayChain>>,
    /// Opening rate bound into the captured nominal currency path, if any.
    #[arg(skip)]
    pub batch_opening_cad_to_usd: Option<f64>,
    /// (internal) current trial may run on the log-free kernel.
    #[arg(skip)]
    pub kernel_eligible: bool,
    /// (internal) emit compact one-line JSON (batch/NDJSON mode).
    #[arg(skip)]
    pub compact_output: bool,
    /// Resolved manifest attached to retained CSVs after successful scoring.
    #[arg(skip)]
    pub score_provenance: Option<serde_json::Value>,
    /// Discretionary spending floor in real USD (preference; optional).
    /// When omitted, TPAW's wealth-aware flex scaling takes effect (per
    /// Phase 5.5 §4.5 decision 1: v1.0 default omits the floor).
    #[arg(long = "discretionary_spending_floor")]
    pub discretionary_spending_floor: Option<f64>,
    /// Discretionary spending ceiling in real USD (preference; optional override).
    /// Overrides the plan's `preferences.discretionary_spending_ceiling`, which
    /// defaults to 0 — disabling all extra-plan discretionary spending (the
    /// canonical no-off-scorecard-residual policy, ADR 0093) and making TPAW
    /// comparable to plan-schedule-only strategies (e.g. Das-DP). Omitting the
    /// flag uses the YAML value; there is no longer an "unlimited" config path.
    #[arg(long = "discretionary_spending_ceiling")]
    pub discretionary_spending_ceiling: Option<f64>,
    /// Initial portfolio wealth in real USD. Consumed ONLY on the pre-tax
    /// scoring path (`--sequencer off`, or a plan with no `tax:` key), where it
    /// is REQUIRED and seeds the monolithic single-account `PortfolioState`.
    /// REJECTED under `proportional`/`tax-aware` (including the plan's YAML
    /// `tax:` default): those paths project the REAL multi-account household
    /// from the plan log, so a scalar starting wealth is meaningless. To vary
    /// the funding ratio under tax, scale the household with
    /// `tools/bo/scale_household.py`, not this flag. (merrillfront-46x0: the
    /// silent no-op wasted a 3.4 hr box run on 79uu.)
    #[arg(long = "initial_wealth")]
    pub initial_wealth: Option<f64>,
    /// Optional override for the StatCan mortality table path. Defaults
    /// to the path inside `crates/sim/data/mortality/`.
    #[arg(long = "mortality_table")]
    pub mortality_table: Option<PathBuf>,
    /// If set, include a `per_path` array in the output JSON with each
    /// path's `(seed, lifespan_months, essential_shortfall, terminal_wealth)`.
    /// Diagnostic only — not emitted by default to keep the JSON parse cost low.
    #[arg(long = "emit_per_path")]
    pub emit_per_path: bool,
    /// Initial stock-allocation fraction of the portfolio at t=0. TPAW
    /// recomputes allocation every turn via Merton's α, so this only
    /// affects turn 0; the value washes out by turn 1. Default 0.6.
    #[arg(long = "initial_stock_allocation", default_value_t = 0.6)]
    pub initial_stock_allocation: f32,
    /// Optional override for the calibration TOML. Default = read
    /// `data/calibration/snapshot.toml` (live). Goldens pass a fixed
    /// V7-historical reference here so they stay calibration-independent.
    /// One-shot: must be set before any consumer reads `Calibration::active()`.
    #[arg(long = "calibration_toml")]
    pub calibration_toml: Option<PathBuf>,
    /// Recursion depth for hypothetical-descendant materialization.
    /// 0 = existing household kids get template-derived adult phase +
    ///     auto-generated annual-exclusion gifts. No grandkids.
    /// 1 = also expand each kid's `descendants:` block (grandkids).
    /// 2 = also expand grandkids' descendants (great-grandkids).
    #[arg(long = "descendant_depth", default_value_t = 0)]
    pub descendant_depth: u32,

    /// Path to lifecycle template YAML. Defaults to
    /// `config/descendant_default.yaml`.
    #[arg(long = "lifecycle_template")]
    pub lifecycle_template: Option<PathBuf>,

    /// What-if override for the household tax-engine mode
    /// (`off|proportional|tax-aware`). Absent, the per-run default is read from
    /// the plan YAML's top-level `tax:` key (`TaxMode::Off` when that is also
    /// absent → the pre-tax path, byte-identical goldens). This is the tax
    /// analogue of the `--unemployment`/`--disability`/`--fx_risk` hazard
    /// overrides: YAML sets the default, the flag overrides per-run.
    ///
    /// `off` runs the pre-tax scoring path. `proportional` / `tax-aware` run
    /// the MC experiment through a tax-settlement-enabled rewriter chain (the
    /// chosen withdrawal sequencer + `TaxSettlementRewriter`) built from the
    /// REAL multi-account household projected from the plan log —
    /// `--initial_wealth` is REJECTED on those paths (run() errors if it is
    /// passed; see the resolved-mode guard). The JSON summary then
    /// gains a `tax_summary` block: `tax_owed_us` / `tax_owed_ca` are the NET
    /// dollars paid to each government (CA net of the treaty FTC) and
    /// `ftc_claimed` is that credit, all averaged across paths.
    #[arg(long)]
    pub sequencer: Option<TaxMode>,

    /// ADR 0080: net the TPAW expected-wealth anchor by the expected
    /// investment-tax bill, so the flex-scale dial compares realized post-tax
    /// wealth against a *post-tax* expectation (removes the residual
    /// channel-B artifact left after withholding). Estimates E[investment tax
    /// per month] from a cheap preliminary MC over a seed subset, then injects
    /// it. Tax-aware path only; no-op for strategies without a tax-aware
    /// anchor. Off by default (opt-in until the grid is re-baselined).
    #[arg(long = "expected_tax_anchor", default_value_t = false)]
    pub expected_tax_anchor: bool,

    /// ADR 0081 D1: amortize TPAW's discretionary spend-down over the
    /// household's expected lifespan (decoupled from the sim's forced-death
    /// horizon) instead of to age 111, so a no-bequest household stops planning
    /// its surplus to spend down decades past expected death. No-op for
    /// strategies without a separate spending horizon. Off by default (opt-in
    /// until the grid is re-baselined).
    #[arg(long = "realistic_spending_horizon", default_value_t = false)]
    pub realistic_spending_horizon: bool,

    /// Rebalance tolerance band (ADR 0043 §6) — the fraction of post-flow
    /// account value below which sleeve drift is NOT realized. Default 0.0 =
    /// continuous-to-target (the golden/frictionless default: realize on any
    /// drift). ~0.05 is the realistic planning ("5/25"-style) calibration.
    #[arg(long = "rebalance_band", default_value_t = 0.0)]
    pub rebalance_band: f64,

    /// Rebalance cadence in months (ADR 0043 §6) — the net-flow rebalance
    /// realization fires at most once per this many months per account.
    /// Default 1 = monthly (every turn; preserves Phase-3 + byte-identical
    /// goldens). Set 12 for the realistic annual cadence. Gates ONLY the
    /// rebalance turnover, not the withdrawal realization or the dollar debit.
    #[arg(long = "rebalance_cadence_months", default_value_t = 1)]
    pub rebalance_cadence_months: u32,

    /// Which sleeve funds each turn's net withdrawal (tk mj9r9k). Default
    /// `pro_rata` reproduces the pre-Estrada model byte-for-byte;
    /// `estrada_t1` additionally SUPPRESSES the rebalance on down-equity-year
    /// turns, which is half the rule (see `sim::withdrawal_sourcing`).
    #[arg(long = "withdrawal_sourcing", value_enum, default_value_t = WithdrawalSourcingArg::ProRata)]
    pub withdrawal_sourcing: WithdrawalSourcingArg,

    /// Cash buffer sleeve target in USD numéraire (ADR 0087, tk 2hywhh / 4b6had).
    /// The runner holds this much cash: income credits it up to target before
    /// reconciling the remainder into equity/bond, and the annual tax settlement
    /// is paid from it instead of by selling appreciated lots (rtc6sq channel B).
    ///
    /// EXPLICIT-USD OVERRIDE. Absent ⇒ the per-run value is resolved from the plan
    /// YAML's `cash_buffer:` block (`months × monthly essential spend`, USD); pass
    /// `--cash_buffer_target <USD>` to override that magnitude for a what-if run
    /// (the same YAML-default-then-flag-override contract `hazards:` / `tax:` use).
    /// `0` ⇒ no buffer is installed: byte-identical to the no-buffer model
    /// (goldens + Layer-1 parity stay green). The buffer CURRENCY always comes
    /// from the YAML (`cash_buffer.currency`); this flag only sets the magnitude.
    #[arg(long = "cash_buffer_target")]
    pub cash_buffer_target: Option<f64>,

    /// Resolved cash-buffer currency (NOT a CLI flag — set in `run()` from the
    /// plan YAML's `cash_buffer.currency`). USD numéraire by default.
    #[arg(skip)]
    pub cash_buffer_currency: domain::currency::CurrencyFacet,

    /// What-if override for the v3.0.0 unemployment hazard (ADR 0060). Absent,
    /// the per-run default is read from the plan YAML's `hazards.unemployment`
    /// when present. Pass `--unemployment false`
    /// to override and pin the per-turn separation probability to `0.0` so no
    /// separation is ever drawn — the rest of the joint MC (market / disability
    /// / mortality) stays bit-for-bit identical per seed (domain-separated
    /// seeds), a clean paired comparison.
    #[arg(long = "unemployment", action = clap::ArgAction::Set)]
    pub unemployment: Option<bool>,

    /// What-if override for the v3.0.0 disability hazard (ADR 0059). Absent,
    /// the per-run default is read from the plan YAML's `hazards.disability`
    /// when present. Pass `--disability false`
    /// to override and force the disability sampler's default occupation to a
    /// zero `incidence_multiplier` so no episode is ever drawn — the rest of
    /// the joint MC (market / unemployment / mortality) stays bit-for-bit
    /// identical per seed, a clean paired comparison.
    #[arg(long = "disability", action = clap::ArgAction::Set)]
    pub disability: Option<bool>,

    /// CAD/USD FX hazard mode (diagnostic). Absent, the per-run default is read
    /// from the plan YAML's `hazards.fx_risk` (production `on` for the canonical
    /// household). `on` = realistic stochastic FX leg; `off` = pin CAD/USD to
    /// the calibrated constant rate every turn (no FX variance); `spending_only`
    /// = FX live in the spending numéraire but pinned at the tax seam. Pass
    /// `--fx_risk <mode>` to override the YAML default and measure how much the
    /// FX risk factor moves the policy scores / tax.
    #[arg(long = "fx_risk", value_enum)]
    pub fx_risk: Option<FxRisk>,

    /// STRESS TEST (tk 6w81nr): pin the equity leg's REAL geometric drift to
    /// this annual rate, e.g. `--equity_real_drift 0.0` for a permanent
    /// flat-real "Japanification" market (US-style monthly volatility / crashes
    /// preserved, zero real trend). Also supported on global-developed decks:
    /// shift the selected equity basket and country gross returns together,
    /// preserving dividends, FX, bonds and housing. Block-bootstrapping the unmodified US deck
    /// CANNOT draw a multi-decade real drawdown; this seam makes every path
    /// inhabit one. Bonds, rates, and FX stay at their V7 historical values
    /// (equity-only stress). Absent (default) = untouched production deck.
    #[arg(long = "equity_real_drift")]
    pub equity_real_drift: Option<f64>,

    /// STUDY (ADR 0074 v4 inc4 Step F): pin the housing leg's REAL geometric
    /// drift to this annual rate, e.g. `--house_real_drift 0.0` for flat-real
    /// house prices (the headline rent-vs-buy arm — a buy wins on the
    /// rent-dividend / tax / leverage mechanics, not on an extrapolated JST
    /// appreciation premium). Only bites the `global-developed-with-housing` deck
    /// (the only one carrying `SYNTH_HOUSE_CAPGAIN`); a no-op elsewhere. The
    /// rent-yield leg + the deck's monthly volatility are preserved. Absent
    /// (default) = the raw JST appreciation premium is left in.
    #[arg(long = "house_real_drift")]
    pub house_real_drift: Option<f64>,

    /// STUDY (ADR 0074 inc6): the annual forced-move (rent-risk) hazard
    /// probability. A sitting lease is CPI-flat; a forced move (renoviction /
    /// own-use eviction / non-renewal) re-strikes the renter's `housing_<phase>`
    /// rent to the current market level (anchor × cumulative `SYNTH_HOUSE_CAPGAIN`).
    /// The owner's imputed dividend mirrors the re-struck debit, so owning hedges
    /// the rent risk (Sinai-Souleles). Bracketed in studies, NOT tuned (Dec 7);
    /// only bites the `global-developed-with-housing` deck. Absent / `0.0` ⇒ no
    /// moves ⇒ byte-identical to inc1.
    #[arg(long = "forced_move_annual_prob")]
    pub forced_move_annual_prob: Option<f64>,

    /// ADR 0117: the buy SCENARIO selector. RENT IS THE BASE CASE — with no
    /// flag no buy rung engages and the household rents (rent rungs still
    /// compete for flex funding). `--housing_buy_rung <n>` engages ladder rung
    /// `n` (1-based, YAML order) as a flexible-start purchase on every trial.
    /// Which rung is AFFORDABLE is read off per-rung scenario results by
    /// dominance, never simulated as an in-sim choice policy. (Replaces the
    /// retired `--housing_no_buy`: the rent counterfactual is now the default.)
    #[arg(long = "housing_buy_rung")]
    pub housing_buy_rung: Option<u8>,

    /// ADR 0117 § 4: which edge of the committed whole-house listings band the
    /// whole-house rent rung AND the owned detached home's imputed-rent
    /// dividend read (low|mid|high; the two slide together — the band is one
    /// object). Overrides the plan's `housing_whole_house_rent_edge` (default
    /// mid). The band is thin: a verdict counts only if invariant low..high.
    #[arg(long = "housing_whole_house_rent")]
    pub housing_whole_house_rent: Option<String>,

    /// Market deck (ADR 0090). `v7-historical` (default, production US deck) or
    /// `global-developed` (the GFD global developed-market panel as a whole-panel
    /// time-block bootstrap). The global deck emits the same `SYNTH_STOCKS` /
    /// `SYNTH_BONDS` symbols every strategy reads, so any strategy runs on it
    /// unchanged.
    #[arg(long = "market_deck", value_enum, default_value_t = MarketDeck::V7Historical)]
    pub market_deck: MarketDeck,

    /// `--market_deck global-developed` block length in months (ADR 0090 §2;
    /// 120 ≈ multi-decade regimes, sensitivity at 60/240). Ignored for v7.
    #[arg(long = "global_block_size", default_value_t = 120)]
    pub global_block_size: u32,

    /// STRESS TEST (tk gh566z): override the production V7 deck's block-bootstrap
    /// block length in months (default 60 ≈ a business cycle). ACO (JFE 2022) use
    /// ~120 to keep multi-decade malaise/recovery runs intact. No effect with
    /// `--market_deck global-developed` (use `--global_block_size` there).
    #[arg(long = "block_size")]
    pub block_size: Option<u32>,

    /// `--market_deck global-developed` equity composition (ADR 0090 §5):
    /// `cap-weight` (global cap-weight basket) or `us-tilt` (USA-only, the
    /// status-quo control arm). Both arms share the panel + bootstrap index
    /// stream, so at a fixed seed they are CRN-paired. Ignored for v7.
    #[arg(long = "global_equity", value_enum, default_value_t = GlobalEquityArg::CapWeight)]
    pub global_equity: GlobalEquityArg,

    /// `--market_deck global-developed` safe asset for `SYNTH_BONDS` (ADR 0090
    /// inc5/inc6): `nominal-bill` (US real 3-mo bill — carries inflation risk) or
    /// `real-tips` (inflation-protected, constant real). Ignored for v7.
    #[arg(long = "global_safe_asset", value_enum, default_value_t = GlobalSafeAssetArg::NominalBill)]
    pub global_safe_asset: GlobalSafeAssetArg,

    /// Diagnostic (merrillfront-zyvj): emit a per-month cohort profile of the
    /// lifestyle-surplus / flex-shortfall axes over the FULL lived horizon, so
    /// an intervention's effect can be located in time — in particular, whether
    /// it lands inside or outside the fixed 2036–2046 `lifestyle_surplus` window
    /// (ADR 0066). Requires a tax mode (the profile is wired on the tax-aware
    /// scoring path). The output JSON gains a `monthly_profile` array; pass
    /// `--monthly_profile_csv` to also write a CSV for plotting.
    #[arg(long = "emit_monthly_profile")]
    pub emit_monthly_profile: bool,

    /// Optional path to write the `--emit_monthly_profile` cohort profile as CSV
    /// (one row per month). No effect unless `--emit_monthly_profile` is set.
    #[arg(long = "monthly_profile_csv")]
    pub monthly_profile_csv: Option<PathBuf>,

    /// Optional path to write the PER-PATH monthly surplus/shortfall as CSV (one
    /// row per path × lived month) — the raw the upside-metric bake-off consumes
    /// offline (merrillfront-c5e4). No effect unless `--emit_monthly_profile` is
    /// set. Larger than the cohort CSV (~n_paths × months rows).
    #[arg(long = "monthly_profile_per_path_csv")]
    pub monthly_profile_per_path_csv: Option<PathBuf>,

    /// Optional path to write the spending-adherence null as JSON (ADR 0104):
    /// per calendar year, the across-path 101-point quantiles of annualized
    /// realized flex+disc spend (the `cxygzk` "%ile world" null) + the median
    /// plan flex target. Tax-aware only (same per-path `SimView` seam as
    /// `--emit_monthly_profile`); reuses that arm's profiles, so it composes
    /// with or without `--emit_monthly_profile`.
    #[arg(long = "emit_spending_null")]
    pub emit_spending_null: Option<PathBuf>,

    /// Optional path to write the PER-GOAL spending-adherence null as JSON
    /// (ADR 0105): for each goal in the plan's `goals:` stack, its derived
    /// lifecycle (`recurring` / `lump` / `state`) and, per calendar year, the
    /// across-path 101-point quantiles of annualized realized goal funding (real
    /// USD; ownership-fraction for `state` housing goals) + the median plan demand.
    /// The goal-itemized parallel of `--emit_spending_null`, reducing the same
    /// per-path `goal_funding` waterfall the scorecard arm runs. Tax-aware only
    /// (per-path `SimView` seam); errors if the plan declares no `goals:` stack.
    #[arg(long = "emit_goal_spending_null")]
    pub emit_goal_spending_null: Option<PathBuf>,

    /// Emit the ADR 0076 goal scorecard: for each goal in the plan's `goals:`
    /// stack, the full-distribution native score (mean ± SE over ALL paths) in
    /// priority order. Tax-aware only (it reads tax-correct realized flexible
    /// spending via the per-path waterfall). The output JSON gains a
    /// `goal_scorecard` array; pass `--goal_scores_per_path_csv` to also write
    /// the retained per-path native scores (the full distribution, for offline
    /// tail reslicing).
    #[arg(long = "emit_goal_scorecard")]
    pub emit_goal_scorecard: bool,

    /// Export native household consumption/services, post-tax estate, shortfalls
    /// and per-goal outcomes without requiring a proposed opening trade.
    /// Uses the same resource observer as trade comparisons; requires retained
    /// scores and a source-bound nominal conditional policy. No publication or
    /// execution authority is granted.
    #[arg(long = "emit_household_resources", requires_all = ["emit_goal_scorecard", "goal_scores_per_path_csv"])]
    pub emit_household_resources: bool,

    /// Optional path to write the COMPLETE per-path record as CSV: one row per
    /// path = `seed`, every goal's native score, and every scalar `PathScore`
    /// field (flex/essential shortfalls incl. the L2 downside selectors, terminal
    /// wealth, lifespan, …). No effect unless `--emit_goal_scorecard` is set. This
    /// is the "retain everything per path" artifact (br5enh): once written, ANY
    /// offline reslice — any worst-tail definition, the essentials gate, a
    /// different downside metric — is a zero-re-sim read of this file.
    /// Automatically writes `<csv>.provenance.json`, binding the run manifest
    /// and essentials gate score to the CSV's content hash. Single-trial only.
    #[arg(long = "goal_scores_per_path_csv")]
    pub goal_scores_per_path_csv: Option<PathBuf>,

    /// Optional path to write per-path goal DOLLARS as CSV: one row per path =
    /// `seed`, then `<goal>_funded` and `<goal>_planned` (real-USD totals from
    /// the strict-priority waterfall, summed over the path's life), then
    /// `terminal_wealth` and `lifespan_months`. Same real-USD frame as
    /// `terminal_wealth`, so funded-goal dollars and bequest are summable
    /// (e.g. total lifetime+estate charitable giving). No effect unless
    /// `--emit_goal_scorecard` is set.
    #[arg(long = "goal_dollars_per_path_csv")]
    pub goal_dollars_per_path_csv: Option<PathBuf>,

    /// THROWAWAY DIAGNOSTIC (mf-retire2030 income-channel trace): write a
    /// per-lived-month CSV of the cashflow mechanics for EVERY path the trial
    /// scores (run a single-seed trial to get exactly one path). Tax-aware
    /// only — it reuses the `view_for_completed_path` seam + the tax-aware
    /// rewriter so realized flexible spend and exogenous tax debits are
    /// tax-correct. Forces all-month BalanceObserved snapshots so per-month
    /// portfolio balance is readable. Columns: month_index, year, month,
    /// portfolio_balance, income_credited, essential_withdrawn, flex_target,
    /// flex_withdrawn, flex_capped, tax_debit, equity_fraction. No behavior
    /// change when absent (no extra snapshots, normal scoring path).
    #[arg(long = "trace_csv")]
    pub trace_csv: Option<PathBuf>,

    /// Write a resolved RUN-MANIFEST JSON sidecar to this path (tk cx0geb):
    /// the receipt recording the fully-resolved `(household, decision, futures,
    /// scoring)` four-tuple that produced this score — AFTER the
    /// YAML-default → CLI-override resolution of the `hazards:` / `tax:` keys.
    /// It is an OUTPUT artifact, never re-read as input, and lives in a separate
    /// file from the scored stdout JSON, so absent it the goldens stay
    /// byte-identical (it does not touch the `score_envelope` shape). The four
    /// top-level keys mirror the architecture: there is no simulator, a run is
    /// `score(household, decision, futures)`; the manifest names those inputs.
    /// Phase 1 supports single-trial `--trial` mode only; `--trial_batch` /
    /// `--trial_serve` are rejected (per-trial manifests are future work).
    #[arg(long = "manifest_out")]
    pub manifest_out: Option<PathBuf>,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct TrialJson {
    pub(crate) strategy: String,
    pub(crate) params: serde_json::Value,
    pub(crate) seeds: Vec<u64>,
    pub(crate) tail_alpha: f64,
}

/// Which market deck a scoring run draws from (`--market_deck`). The `clap`
/// surface; mapped to [`sim::MarketSpec`] by [`resolve_market_spec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum MarketDeck {
    /// Production: the vendored TPAW V7 US historical deck.
    #[value(name = "v7-historical")]
    V7Historical,
    /// ADR 0090: the GFD global developed-market panel (whole-panel time-block).
    #[value(name = "global-developed")]
    GlobalDeveloped,
    /// ADR 0074 inc2a: `global-developed` PLUS the two housing legs
    /// (`SYNTH_HOUSE_CAPGAIN` + `SYNTH_HOUSE_YIELD`, JST Macrohistory), drawn in
    /// the same shared block so housing↔portfolio correlation is historical. The
    /// deck a `housing_needs` buy arm must draw from to make the owned home
    /// appreciate (it samples only the 1956–2020 housing-overlap calendar).
    #[value(name = "global-developed-with-housing")]
    GlobalDevelopedWithHousing,
}

/// Equity composition for the `global-developed` deck (`--global_equity`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum GlobalEquityArg {
    /// Global cap-weight basket (the policy under test).
    #[value(name = "cap-weight")]
    CapWeight,
    /// USA-only — the status-quo home-tilt control arm.
    #[value(name = "us-tilt")]
    UsTilt,
}

/// Safe asset for the `global-developed` deck's `SYNTH_BONDS` (`--global_safe_asset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum GlobalSafeAssetArg {
    /// US real 3-month T-bill (inc5) — carries inflation risk.
    #[value(name = "nominal-bill")]
    NominalBill,
    /// Inflation-protected constant-real safe asset (inc6).
    #[value(name = "real-tips")]
    RealTips,
}

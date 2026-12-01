//! Strategy registry — single source of truth for all known strategies.
//!
//! Adding a new strategy: add one `StrategyEntry` to `STRATEGIES` (declaring
//! its kernel eligibility) and one `run_*` function. Neither `score.rs` nor
//! `param_space.rs` need editing.

use anyhow::Context;
use domain::id::MemberId;
use events::EventLog;
use plan_loader::schema::Plan;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace};

use super::score::{ScoreArgs, TrialJson, run_with_strategy};

/// The runner's `snapshot_months` for the net-worth checkpoint objective
/// (ADR 0061): a single `BalanceObserved` snapshot at the Oct-2040 month
/// derived from the plan's evaluation date. Errors if the plan omits it.
fn nw_snapshot_months(plan_schema: &Plan) -> anyhow::Result<Vec<u32>> {
    let eval_date = plan_schema
        .evaluation_date
        .ok_or_else(|| anyhow::anyhow!("plan must declare evaluation_date"))?;
    Ok(vec![scoring::nw_snapshot_month(eval_date)])
}

// ---- Context ----------------------------------------------------------------

/// All data a `run_*` function needs; constructed once in `score::run()`.
#[derive(Clone, Copy)]
pub struct RunContext<'a> {
    pub adopted_plan_log: &'a EventLog,
    pub members: &'a std::collections::HashMap<String, MemberId>,
    pub trial: &'a TrialJson,
    pub plan_log: &'a EventLog,
    pub prefs: &'a PreferenceSnapshot,
    pub plan_schema: &'a Plan,
    pub args: &'a ScoreArgs,
    /// Per-member CA loss banks, keyed by `MemberId` (name-resolved from
    /// `household.yaml`'s `ca_net_capital_loss_carryforward`). Threaded to BOTH
    /// the in-sim `TaxSettlementRewriter` debit path (which settles per-member
    /// since the 9zk.71 unification) and the `path_tax_totals` reporting path
    /// (ADR 0045 §3 Task 4).
    pub initial_ca_loss_banks:
        &'a std::collections::BTreeMap<MemberId, tax::ca::CaLossCarryforward>,
    /// Household-level US §1212 capital-loss carryover (single, MFJ-joint;
    /// seeded from `household.yaml`'s `us_capital_loss_carryover`). Threaded to
    /// both the in-sim `TaxSettlementRewriter` and the `path_tax_totals`
    /// reporting path, where it is carried chronologically (nqt Task 5).
    pub initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
}

// ---- Entry type -------------------------------------------------------------

pub type RunFn = for<'a> fn(&RunContext<'a>) -> anyhow::Result<()>;

/// Which kernel fast path (ADR 0073) a strategy's batch/serve trials take.
/// `score.rs`'s `kernel_ok` reads this off the registry entry; an ineligible
/// trial stays on the slow oracle + replay path with no error or parity
/// signal, so eligibility is declared here — in the same table a new
/// strategy is added to — rather than implicitly elsewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelEligibility {
    /// Never runs the kernel; all trials stay on the oracle + replay.
    /// For strategies the kernel cannot run faithfully (or that lack a
    /// parity arm). Currently unpopulated: every registered strategy is
    /// kernel-validated.
    #[allow(dead_code)]
    No,
    /// Base strategy (Withdrawal/Allocation emitter; ADR 0073): pre-tax
    /// trials run the v1 `run_path`, tax-aware trials the full-fidelity v2
    /// `run_path_with_rewriter` (kernel v2c).
    Base,
    /// Overlay composition (annuity / life / DI / FX-hedge on an eligible
    /// base): kernel-run TAX-AWARE only, via the v2d overlay seams
    /// (`KernelRunner::with_overlay_seams`): Trade / ExogenousCredit /
    /// RegisterCashflowStream route through the shared oracle helpers, views
    /// carry lots + the salary-feature reads. Pre-tax overlay trials stay on
    /// the oracle + replay (the v1 loop is base-only). Parity arms per
    /// family: `tax-optimize/tests/kernel_tax_parity.rs`.
    Overlay,
}

impl KernelEligibility {
    /// Whether a batch/serve trial runs the kernel fast path under the
    /// RESOLVED tax mode (overlays need the v2 full-fidelity loop, which
    /// only the tax-aware arm runs).
    pub fn runs_kernel(self, tax_aware: bool) -> bool {
        match self {
            KernelEligibility::No => false,
            KernelEligibility::Base => true,
            KernelEligibility::Overlay => tax_aware,
        }
    }
}

pub struct StrategyEntry {
    pub name: &'static str,
    pub parameter_space: fn() -> ParameterSpace,
    pub run: RunFn,
    /// Kernel fast-path eligibility — see `KernelEligibility`. Orthogonal to
    /// `deprecated`: deprecated entries stay eligible so deliberate
    /// `FINPLAN_ALLOW_DEPRECATED=1` control runs get the kernel too.
    pub kernel: KernelEligibility,
    /// `Some(reason)` if the strategy is deprecated. `score` and
    /// `param-space` refuse to invoke a deprecated strategy unless
    /// `FINPLAN_ALLOW_DEPRECATED=1` is set; this forces opt-in rather
    /// than silent inclusion in future studies. Strategy code stays
    /// available (Rust API + unit tests unaffected) so prior study
    /// outputs remain reproducible by anyone who sets the env var.
    pub deprecated: Option<&'static str>,
}

/// Returns `Ok(())` if the strategy is active or if the user has set
/// `FINPLAN_ALLOW_DEPRECATED=1`; otherwise an `Err` with the deprecation
/// reason. Call after the `find()` registry lookup in `score` / `param-space`.
pub fn ensure_not_deprecated(entry: &StrategyEntry) -> anyhow::Result<()> {
    if let Some(reason) = entry.deprecated {
        if std::env::var("FINPLAN_ALLOW_DEPRECATED").ok().as_deref() != Some("1") {
            return Err(anyhow::anyhow!(
                "strategy {:?} is deprecated: {}\n\
                 Set FINPLAN_ALLOW_DEPRECATED=1 to override (e.g. to reproduce historical study outputs).",
                entry.name,
                reason
            ));
        }
    }
    Ok(())
}

// ---- Registry ---------------------------------------------------------------

use strategy::TpawAllocationWithPlanSchedule;
// ADR 0085 risk-wealth dial (sibling of bare TPAW; same TpawParams space).
use strategy::TpawgStrategy;
use strategy::das_dp::DasDpParams;
use strategy::das_dp_with_plan_schedule::DasDpWithPlanSchedule;
use strategy::spaw::{SpawParams, SpawStrategy};
use strategy::tpaw::{TpawParams, TpawStrategy};
// v3.0.0 disability-insurance compositions (ADR 0070): the household's CONFIGURED
// per-owner IDI products on {TPAW, SPAW}. One config-driven variant per base
// (the configured owner set determines how many policies are worn — the former
// single/both split collapses). No `di.*` BO dims — DI is an on/off intervention.
// DasDp+DI is DEFERRED (the DI benefit is an income stream → desyncs the Das DP
// lattice, like the annuity; follow-up ties it to annuity-awareness, tuem).
// ADR 0122 Kaplan net-worth-amortization family (tk 7q3vr8): θ enumerated as
// fixed arm variants (the dial is unidentified — the scorecard, not the dial,
// decides). No BO dims; ρ/η/β dials ride KaplanParams serde defaults.
use strategy::kaplan::{
    KaplanBudgetT55, KaplanBudgetT75, KaplanBudgetT100, KaplanHousingT55, KaplanHousingT75,
    KaplanHousingT100, KaplanParams, KaplanWithHousingParams,
};
// Flat-optimum bake-off fixed-weight arms (docs/studies/
// 2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md): TPAW spending + constant
// allocation W, W enumerated as variants (never searched). Base emitters →
// kernel-eligible like `tpaw`.
use strategy::spaw_with_di::SpawWithDisabilityInsurance;
use strategy::tpaw_spend_fixed_alloc::{
    FixedAllocE75, FixedAllocE75H, FixedAllocE87, FixedAllocE87H, FixedAllocE90,
    FixedAllocE90GoalsH, FixedAllocE90H, FixedAllocE100, FixedAllocE100H,
    FixedAllocWithHousingParams,
};
use strategy::tpaw_with_di::TpawWithDisabilityInsurance;
// vgthrv DI-anomaly decomposition variants (diagnostic only, never in a study).
use strategy::tpaw_with_di_diag::{
    TpawWithDiDiagEps, TpawWithDiDiagNull, TpawWithDiDiagPremium, TpawWithDiDiagPremium10x,
};
// kptq3a split-dial arm + its unconditional placebo control (one shared
// 4-dim space: γ/tilt/ρ + sleeve.flex_years).
use strategy::tpaw_with_flex_sleeve::{
    TpawFlexSleeveParams, TpawWithFlexDefenseSleeve, TpawWithUnconditionalFlexSleeve,
};
// v4.0.0 housing composition (ADR 0074): bare TPAW + the household's SELECTED
// owned homes (tenure×tier enumeration). Same params as bare TPAW — the homes
// are a configured product (no housing BO dims).
use strategy::tpaw_with_housing::{TpawWithHousing, TpawWithHousingParams};
use strategy::tpawg_housing_estar_hold::{TpawgHousingEstarHold, TpawgHousingEstarHoldParams};
use strategy::tpawg_with_housing::{TpawgWithHousing, TpawgWithHousingParams};
pub static STRATEGIES: &[StrategyEntry] = &[
    StrategyEntry {
        name: "conditional-plan",
        parameter_space: || ParameterSpace::new(vec![]),
        run: run_conditional_plan,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-plan-h",
        parameter_space: strategy::fixed_plan::FixedPlanH::parameter_space,
        run: run_fixed_plan_h,
        // Eligibility is enabled only after oracle/kernel parity is verified.
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "tpaw",
        parameter_space: TpawStrategy::parameter_space,
        run: run_tpaw,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "spawglide",
        parameter_space: SpawStrategy::parameter_space,
        run: run_spawglide,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    // ADR 0085: TPAW with the risk-wealth dial — drives flexible scaling from
    // risky financial surplus only (income NPV out of the surprise ratio; flex
    // amortized from the surplus above immunized essentials). Byte-identical to
    // `tpaw` when the goal is affordable; same parameter space. Base emitter, so
    // kernel-eligible like `tpaw`.
    StrategyEntry {
        name: "tpawg",
        parameter_space: TpawgStrategy::parameter_space,
        run: run_tpawg,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "das_dp_with_plan_schedule",
        parameter_space: DasDpWithPlanSchedule::parameter_space,
        run: run_das_dp,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "tpaw_allocation_with_plan_schedule",
        parameter_space: TpawAllocationWithPlanSchedule::parameter_space,
        run: run_tpaw_alloc,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    // ADR 0122: the Kaplan budget arm — CD(t) = (F+H−L_ess)/Δ(t) as the flex
    // budget (min(asks, CD); excess stays invested, ADR 0093 honored by
    // construction) + balance-sheet allocation θ·W − β_HC·H + β_L·L. Base
    // Withdrawal/Allocation emitter → kernel-eligible like the plan-schedule
    // arms. Three θ variants, ranked as separate arms on shared CRN seeds.
    StrategyEntry {
        name: "kaplan-b-t55",
        parameter_space: KaplanBudgetT55::parameter_space,
        run: run_kaplan_t55,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "kaplan-b-t75",
        parameter_space: KaplanBudgetT75::parameter_space,
        run: run_kaplan_t75,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "kaplan-b-t100",
        parameter_space: KaplanBudgetT100::parameter_space,
        run: run_kaplan_t100,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    // Flat-optimum bake-off arms: TPAW spending rule + constant allocation W
    // (docs/studies/2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md). The
    // precompute is pinned to W (spec D1) and the emitted allocation is W
    // every turn. Params are TPAW's 3 dims (the sweep-fit spending prefs ride
    // the trial JSON); W is the variant, ranked as separate arms on shared
    // CRN seeds like the Kaplan θ family.
    StrategyEntry {
        name: "fixed-e75",
        parameter_space: FixedAllocE75::parameter_space,
        run: run_fixed_e75,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e87",
        parameter_space: FixedAllocE87::parameter_space,
        run: run_fixed_e87,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e90",
        parameter_space: FixedAllocE90::parameter_space,
        run: run_fixed_e90,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e100",
        parameter_space: FixedAllocE100::parameter_space,
        run: run_fixed_e100,
        kernel: KernelEligibility::Base,
        deprecated: None,
    },
    // Housing-aware siblings of the fixed-W arms — required on plans that
    // declare a home-purchase goal (the plan-of-record does). Same
    // KernelEligibility::No fallback as tpaw-with-housing (SetHousingPosition
    // isn't a kernel seam yet).
    StrategyEntry {
        name: "fixed-e75-h",
        parameter_space: FixedAllocE75H::parameter_space,
        run: run_fixed_e75_h,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e87-h",
        parameter_space: FixedAllocE87H::parameter_space,
        run: run_fixed_e87_h,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e90-h",
        parameter_space: FixedAllocE90H::parameter_space,
        run: run_fixed_e90_h,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "fixed-e100-h",
        parameter_space: FixedAllocE100H::parameter_space,
        run: run_fixed_e100_h,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // The bake-off's missing 2×2 cell: tpawg's Goals funding rule + fixed
    // 90/10 (see tpaw_spend_fixed_alloc.rs doc).
    StrategyEntry {
        name: "fixed-e90-goals-h",
        parameter_space: FixedAllocE90GoalsH::parameter_space,
        run: run_fixed_e90_goals_h,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // NO registered annuity strategy — deliberate. Both annuity arms were
    // retired: the v3.0.0 fraction-dial family (n7b, ADR 0051/0057: TPAW/SPAW ×
    // {Nominal,Graded} SPIA at a wealth-fraction dial) in c3z8, and annuitize-the-
    // floor (ADR 0083, tk m4zvnz) in tzfe3v as an INFORMATIVE NULL — it funds the
    // goal stack WORSE than bare TPAW+D1 (ruin tail already reserved by D1 + SPIA
    // load + flat c* vs the lumpy flex stream). Box verdict + theory in study
    // tools/bo/studies/2026-06-17-annuitize-floor-vs-d1/FINDING.md. The annuity
    // machinery (`WithAnnuity`, pricing, SPIA product, the ADR 0062 tax leg) is
    // RETAINED as a library combinator (exercised by the kernel-parity tests); a
    // strategy is reconstructible from it if an underfunded household ever makes
    // the longevity case live. Do not re-register one without that case.
    // Personally-owned life-insurance arms removed: 7iky found a robust no-flip
    // (permanent dominated by bare+term even tax-free-CV) and the DI study showed
    // the essential floor holds on early-death paths. WithLifeInsurance combinator
    // + InsuranceCashValue machinery KEPT for the live corp-owned + CDA question
    // (tk merrillfront-9wi8).
    // v3.0.0 disability-insurance compositions (ADR 0070). The household's
    // CONFIGURED per-owner IDI products on {TPAW, SPAW}; one config-driven variant
    // per base (wears whatever owners are configured in `household.yaml`). DI is an
    // on/off intervention — no `di.*` BO dims. DasDp+DI deferred (income-stream →
    // lattice desync).
    StrategyEntry {
        name: "tpaw-with-di",
        parameter_space: TpawWithDisabilityInsurance::parameter_space,
        run: run_tpaw_disability_insurance,
        kernel: KernelEligibility::Overlay,
        deprecated: None,
    },
    StrategyEntry {
        name: "spaw-with-di",
        parameter_space: SpawWithDisabilityInsurance::parameter_space,
        run: run_spaw_disability_insurance,
        kernel: KernelEligibility::Overlay,
        deprecated: None,
    },
    // vgthrv DIAGNOSTIC variants — the configured DI products with the cash
    // amounts transformed (premium ×{0, 1e-4, 1, 10}, benefit zeroed) for the
    // no-claim-anomaly dose-response decomposition. Single-trial diagnostic
    // runs only: kernel-ineligible, never part of a study's strategy list.
    StrategyEntry {
        name: "tpaw-with-di-diag-null",
        parameter_space: TpawWithDiDiagNull::parameter_space,
        run: run_tpaw_di_diag_null,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "tpaw-with-di-diag-eps",
        parameter_space: TpawWithDiDiagEps::parameter_space,
        run: run_tpaw_di_diag_eps,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "tpaw-with-di-diag-premium",
        parameter_space: TpawWithDiDiagPremium::parameter_space,
        run: run_tpaw_di_diag_premium,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "tpaw-with-di-diag-premium-10x",
        parameter_space: TpawWithDiDiagPremium10x::parameter_space,
        run: run_tpaw_di_diag_premium_10x,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // (FX-hedge strategy family removed — ADR 0087 phase 2 / tk fy0eem: its only
    // real freedom, hold a safe bucket in USD or CAD, is the cash buffer's
    // (months, currency) config. The fx-hedge-confound research found the value
    // was the safe buffer, not currency hedging — USD dominated CAD 8/0.)
    // kptq3a split-dial probe: drawdown-contingent flex-defense sleeve over
    // TPAW (γ/tilt/ρ + sleeve.flex_years, 4 dims). Pays the flex plan from a
    // USD-cash sleeve ONLY while the risk sleeve's return index is below its
    // high-water mark; refills to target only at/above it (both triggers
    // parameter-free). N=0 ⇒ byte-identical to bare tpaw (the
    // machinery-matched control, vgthrv rule).
    StrategyEntry {
        name: "tpaw-flex-sleeve",
        parameter_space: TpawWithFlexDefenseSleeve::parameter_space,
        run: run_tpaw_flex_sleeve,
        kernel: KernelEligibility::Overlay,
        deprecated: None,
    },
    // kptq3a placebo control: the SAME sleeve with the contingent rule
    // removed (draw + refill every turn) — the path-independent twin per the
    // Sharpe/Dybvig cost-efficiency prior. `split-dial − uncond` isolates the
    // HWM rule's marginal value from the generic safe-sleeve effect.
    StrategyEntry {
        name: "tpaw-flex-sleeve-uncond",
        parameter_space: TpawWithUnconditionalFlexSleeve::parameter_space,
        run: run_tpaw_flex_sleeve_uncond,
        kernel: KernelEligibility::Overlay,
        deprecated: None,
    },
    // v4.0.0 housing composition (ADR 0074 Dec 4): bare TPAW + the household's
    // SELECTED owned homes. The homes are a configured product compiled from
    // `housing_needs`; an arm engages them by naming (phase, tier) pairs — no
    // housing BO dims. An EMPTY selection ⇒ byte-identical to bare `tpaw` (the
    // all-rent identity arm). Kernel = No: the housing overlay's
    // `SetHousingPosition` net-worth-ledger action (runner step 4b.5) is not yet
    // a kernel seam, so it falls back to the full-fidelity oracle + replay path
    // (ADR 0074 Dec 7: new event families lag the kernel; a parity arm extends it
    // later). Correctness over speed for the first housing probe.
    StrategyEntry {
        name: "tpaw-with-housing",
        parameter_space: TpawWithHousing::parameter_space,
        run: run_tpaw_with_housing,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // The production-dial (tpawg, ADR 0085) buy arm — the inc4 Step-G dominance
    // base, so rent-vs-buy is measured against the same dial as the all-rent
    // baseline (not confounded with dial-vs-no-dial). Same KernelEligibility::No
    // fallback as tpaw-with-housing (the SetHousingPosition action isn't a kernel
    // seam yet).
    StrategyEntry {
        name: "tpawg-with-housing",
        parameter_space: TpawgWithHousing::parameter_space,
        run: run_tpawg_with_housing,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // ADR 0103: the buy-by-default household holding the robust E* equity until
    // the open decisions resolve (~2030), then deferring to `tpawg-with-housing`.
    // Same parameter space; `e_star`/`resume_year` are fixed inputs. Same No
    // kernel fallback as the strategy it wraps.
    StrategyEntry {
        name: "tpawg-housing-estar-hold",
        parameter_space: TpawgHousingEstarHold::parameter_space,
        run: run_tpawg_housing_estar_hold,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    // The Kaplan θ arms wearing the housing overlay (tk 7q3vr8 dominance
    // report: the canonical plan carries the buy catalogue, so the bare
    // `kaplan-b-t*` arms are guardrail-refused on it). Same No kernel fallback
    // as every housing arm (SetHousingPosition isn't a kernel seam yet).
    // Funding is live (the registered housing streams are funded); the
    // BALANCE SHEET stays plan-schedule (rent) based even on a buy leg —
    // tenure-aware H/L is kaplan-ldi (tk 6hya54).
    StrategyEntry {
        name: "kaplan-h-t55",
        parameter_space: KaplanHousingT55::parameter_space,
        run: run_kaplan_h_t55,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "kaplan-h-t75",
        parameter_space: KaplanHousingT75::parameter_space,
        run: run_kaplan_h_t75,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
    StrategyEntry {
        name: "kaplan-h-t100",
        parameter_space: KaplanHousingT100::parameter_space,
        run: run_kaplan_h_t100,
        kernel: KernelEligibility::No,
        deprecated: None,
    },
];

// ---- Per-strategy runners ---------------------------------------------------
// Each function is a direct extraction of the corresponding match arm in score.rs.

/// Per-strategy runner generator: parse `$params` from the trial, construct
/// `$strat`, derive the horizon, and hand off to `run_with_strategy`. The
/// optional `|strategy, ctx| expr` arm supplies the horizon for BASE
/// strategies (each base carries its own horizon field); without it the
/// horizon comes from `horizon_from_log(plan)` — the composition case, where
/// the wrapper hides the base's field but the log carries the same value the
/// base computed from in its own `from_params`.
macro_rules! run_composition {
    ($fn_name:ident, $strat:ty, $params:ty, $ctx_label:literal) => {
        run_composition!($fn_name, $strat, $params, $ctx_label, |strategy, ctx| {
            let _ = &strategy;
            sim::horizon::horizon_from_log(ctx.plan_log).len_months
        });
    };
    ($fn_name:ident, $strat:ty, $params:ty, $ctx_label:literal,
     |$strategy:ident, $ctx:ident| $horizon:expr) => {
        fn $fn_name($ctx: &RunContext<'_>) -> anyhow::Result<()> {
            let params: $params = serde_json::from_value($ctx.trial.params.clone())
                .context(concat!("parsing ", $ctx_label, " params"))?;
            let $strategy = <$strat>::from_params(params, $ctx.plan_log, $ctx.prefs)
                .map_err(|e| anyhow::anyhow!("strategy construction: {e}"))?;
            let horizon_months = $horizon;
            run_with_strategy(
                $strategy,
                horizon_months,
                $ctx.plan_log,
                $ctx.trial,
                $ctx.args,
                $ctx.initial_ca_loss_banks,
                $ctx.initial_us_carryover,
                &nw_snapshot_months($ctx.plan_schema)?,
                &$ctx.plan_schema.goals,
            )
        }
    };
}

fn conditional_sources(
    ctx: &RunContext<'_>,
    spec: &strategy::conditional_plan::native::NativeSpec,
    start: domain::time::Timestamp,
    months: usize,
) -> anyhow::Result<Option<std::sync::Arc<sim::forecast_source::ForecastSources>>> {
    use sim::forecast_source::{ForecastSources, SourceTemplate};
    if spec.shared.iter().all(|s| s.source.is_none()) {
        return Ok(None);
    }
    anyhow::ensure!(
        spec.shared.iter().all(|s| s.source.is_some()),
        "every conditional stretch needs a source receipt"
    );
    anyhow::ensure!(
        !matches!(ctx.args.sequencer, None | Some(super::score::TaxMode::Off)),
        "conditional source forecasts currently require native tax accounting"
    );
    let date_at = |m: usize| {
        let offset = start.month() as usize - 1 + m;
        domain::time::Date::from_ymd(
            start.year() + (offset / 12) as i32,
            (offset % 12 + 1) as u32,
            1,
        )
        .unwrap()
    };
    let mut sources = Vec::new();
    for stretch in &spec.shared {
        let input = stretch.source.as_ref().unwrap();
        anyhow::ensure!(
            plan_loader::fingerprint::plan_fingerprint(&input.path)? == input.fingerprint,
            "conditional source input fingerprint changed"
        );
        let source = super::score::load_conditional_source(&input.path, ctx.args)?;
        anyhow::ensure!(
            source.expanded.evaluation_date == ctx.plan_schema.evaluation_date,
            "conditional sources must use the same opening date"
        );
        anyhow::ensure!(
            plan_loader::retirement::continuation_accounts(&source.expanded)?
                == plan_loader::retirement::continuation_accounts(ctx.plan_schema)?,
            "conditional sources must share account continuation rules"
        );
        let members = source
            .compiled
            .members
            .iter()
            .map(|(name, id)| (*id, ctx.members.get(name).copied().unwrap_or(*id)))
            .collect();
        let template = SourceTemplate::new(
            ctx.plan_log,
            &source.compiled.log,
            &members,
            date_at(stretch.until_month),
        )
        .map_err(anyhow::Error::msg)?;
        sources.push((stretch.until_month, template));
    }
    sources.push((
        months,
        SourceTemplate::new(
            ctx.plan_log,
            ctx.plan_log,
            &Default::default(),
            date_at(months),
        )
        .map_err(anyhow::Error::msg)?,
    ));
    Ok(Some(std::sync::Arc::new(ForecastSources {
        start,
        sources,
    })))
}

/// Validated native accounting slice. Offline comparisons are distinct from
/// joint Plan/Check/Optimize recommendation publication (still gated).
fn run_conditional_plan(ctx: &RunContext<'_>) -> anyhow::Result<()> {
    use strategy::conditional_plan::native::{NativePolicy, NativeSpec, PreparedNative};
    anyhow::ensure!(
        ctx.args.opening_trades.is_none() || ctx.args.offline_conditional_comparison,
        "conditional opening trades require explicit --offline_conditional_comparison; joint recommendation publication remains unavailable"
    );
    anyhow::ensure!(
        !ctx.args.expected_tax_anchor && !ctx.args.realistic_spending_horizon,
        "conditional Plan owns its forecast anchor and horizon; runner overrides are incompatible"
    );
    let accounts = events::project(ctx.plan_log, &portfolio::AccountProjection, None)?;
    if super::score::deck_emits_foreign_dividends(ctx.args) {
        anyhow::ensure!(
            accounts
                .values()
                .all(|a| sim::foreign_dividend::account_tax(a.account_type).is_some()),
            "conditional account dividend tax treatment is not supported"
        );
        for account in ctx.plan_schema.accounts.iter().flatten() {
            if account.account_type == plan_loader::schema::AccountTypeYaml::RothIra {
                anyhow::ensure!(
                    account
                        .retirement_facts
                        .as_ref()
                        .and_then(|facts| facts.canadian_roth_election_filed)
                        == Some(true),
                    "conditional Roth dividend deferral requires a confirmed Canadian election"
                );
            }
        }
    }
    let horizon = sim::horizon::horizon_from_log(ctx.plan_log);
    let accounting =
        super::score::conditional_accounting::policy(ctx.trial, ctx.args, horizon.start_at)?;
    let mut opening_book = super::score::household_runner::opening_state(
        ctx.plan_log,
        ctx.args,
        accounting,
        Some(horizon.start_at.date()),
    )?;
    if ctx.args.pooled_openings.is_none()
        && let Some(target) = ctx.args.cash_buffer_target.filter(|target| *target > 0.)
    {
        opening_book.install_cash_buffer(target, ctx.args.cash_buffer_currency);
    }
    NativePolicy::validate_book(&opening_book)?;
    let spec: NativeSpec = serde_json::from_value(ctx.trial.params.clone())
        .context("parsing conditional Plan policy")?;
    anyhow::ensure!(
        !strategy::plan_has_housing_buy(ctx.plan_log) || spec.housing.is_some(),
        "conditional home-purchase goals require a prepared native housing policy"
    );
    // A prepared rent life deliberately has no purchase contracts, even when
    // its source plan contains optional ownership goals. PreparedNative checks
    // every selected purchase against its contract below; requiring a nonempty
    // contract map here incorrectly excludes the explicit rental alternative.
    if let Some(source) = &spec.own_source {
        anyhow::ensure!(
            plan_loader::plan_fingerprint(&source.path)? == source.fingerprint
                && plan_loader::plan_fingerprint(&ctx.args.plan)? == source.fingerprint,
            "conditional own-source input fingerprint changed or differs from the scored plan"
        );
    } else {
        anyhow::ensure!(
            ctx.args.opening_trades.is_none(),
            "offline comparison requires an own-source receipt"
        );
    }
    if let Some(accounting) = accounting {
        // Reject an unsupported liquidation book during zero-world admission,
        // before constructing the deterministic reference or scoring futures.
        opening_book
            .install_lot_selection(accounting.lot_selection)
            .map_err(anyhow::Error::msg)?;
    }
    let sources = conditional_sources(ctx, &spec, horizon.start_at, horizon.len_months as usize)?;
    let reference = super::score::conditional_reference::Bound::new(ctx, &spec)?;
    let reference_sources = if reference.is_some() {
        conditional_sources(
            &RunContext {
                plan_log: ctx.adopted_plan_log,
                ..*ctx
            },
            &spec,
            horizon.start_at,
            horizon.len_months as usize,
        )?
    } else {
        None
    };
    let probe_spec = spec.clone();
    let prepared = PreparedNative::for_market(spec, &super::score::resolve_market_spec(ctx.args))?;
    let schedule = prepared.schedule()?;
    anyhow::ensure!(
        schedule.horizon_months() == horizon.len_months as usize,
        "conditional forecast horizon differs from the staged plan"
    );
    let accounts =
        plan_loader::retirement::bind_continuation(ctx.plan_schema, ctx.plan_log, ctx.members)?;
    let access = plan_loader::retirement::access_dates(&accounts);
    let credits = plan_loader::retirement::nominal_credits(&accounts);
    let account_markets = ctx
        .args
        .resolved_market_inputs
        .as_ref()
        .map(|input| {
            input
                .bind(&accounts, &opening_book)
                .map(std::sync::Arc::new)
        })
        .transpose()?;
    anyhow::ensure!(
        credits.is_empty() || super::score::deck_emits_contract_inflation(ctx.args),
        "nominal credited accounts require complete observed inflation; use the supported global-developed-with-housing overlap or V7 deck"
    );
    let make_policy = |sources| -> anyhow::Result<NativePolicy<'_>> {
        let policy = prepared
            .policy(horizon.start_at)?
            .with_retirement_access(access.clone())
            .with_nominal_credits(credits.clone())
            .with_sources(sources)
            .with_observed_forecast(!matches!(
                ctx.args.sequencer,
                None | Some(super::score::TaxMode::Off)
            ))?;
        Ok(match &account_markets {
            Some(markets) => policy.with_account_markets(markets.clone()),
            None => policy,
        })
    };
    let strategy = make_policy(sources.clone())?;
    let mut args = ctx.args.clone();
    args.purchase_policies = ctx
        .args
        .resolved_market_inputs
        .as_ref()
        .map(|input| input.bind_purchases(&accounts, &opening_book))
        .transpose()?
        .unwrap_or_default();
    if let Some(model) = &args.security_risk_model {
        for policy in args.purchase_policies.values() {
            anyhow::ensure!(
                policy
                    .equity
                    .keys()
                    .all(|symbol| model.securities.contains_key(symbol.as_str())),
                "security risk lacks a declared future purchase instrument"
            );
        }
    }
    if let Some(reference) = &reference {
        args.score_provenance
            .as_mut()
            .expect("bound reference provenance")["decision"]["accounted_reference"] =
            reference.declaration();
        if let Some(refresh) = reference.refresh_declaration() {
            args.score_provenance.as_mut().unwrap()["decision"]["reference_refresh"] =
                refresh.clone();
        }
    }
    let probe_admission = args
        .housing_policy_probe
        .as_ref()
        .map(|_| {
            super::score::housing_policy_probe::admit(
                &RunContext {
                    args: &args,
                    ..*ctx
                },
                &probe_spec,
            )
        })
        .transpose()?;
    if ctx.args.validate_only {
        let resource =
            crate::score::resource_policy::settings(&ctx.trial.strategy, &ctx.trial.params)?;
        // The initial manifest precedes native policy/reference admission.
        // Retain the admitted declaration too, without claiming observations
        // or simulated worlds that validation has not constructed.
        if let Some(path) = &args.manifest_out {
            let mut bytes = serde_json::to_vec_pretty(
                args.score_provenance
                    .as_ref()
                    .expect("validation provenance"),
            )?;
            bytes.push(b'\n');
            std::fs::write(path, bytes)?;
        }
        if !ctx.args.silent_validation {
            let mut receipt = serde_json::json!({"kind":if ctx.args.opening_trades.is_some() { "conditional_comparison_validation" } else { "conditional_policy_validation" },
                "opening_trade":ctx.args.opening_trade_receipt, "provenance":args.score_provenance,
                "accounting_scope":resource.scope,"discount_rate":resource.rho,"relative_risk_aversion":resource.gamma,
                "worlds_generated":0,"execution_authority":false});
            if let Some(reference) = &reference {
                receipt["accounted_reference"] = reference.declaration();
            }
            if let Some(probe) = &probe_admission {
                receipt["housing_policy_probe"] = probe.clone();
            }
            if let Some(directory) = &args.opening_audit_dir {
                let id = ctx
                    .args
                    .opening_trade_receipt
                    .as_ref()
                    .and_then(|trade| trade["id"].as_str())
                    .context("opening admission audit requires an arm identity")?;
                std::fs::write(
                    directory.join(format!("validation.{id}.json")),
                    serde_json::to_vec_pretty(&receipt)?,
                )?;
            }
            println!("{receipt}");
        }
        return Ok(());
    }
    if probe_admission.is_some() {
        let probe_ctx = RunContext {
            args: &args,
            ..*ctx
        };
        return super::score::housing_policy_probe::run(&probe_ctx, &probe_spec, || {
            let policy = make_policy(sources.clone())?;
            let reference = reference
                .as_ref()
                .context("probe requires the original reference")?;
            Ok(reference
                .attach(&probe_ctx, make_policy(reference_sources.clone())?, policy)?
                .0)
        });
    }
    let strategy = if let Some(reference) = reference {
        let (policy, receipt) = reference.attach(
            &RunContext {
                args: &args,
                ..*ctx
            },
            make_policy(reference_sources)?,
            strategy,
        )?;
        args.score_provenance
            .as_mut()
            .expect("bound reference provenance")["accounted_reference"] = receipt;
        policy
    } else {
        strategy
    };
    run_with_strategy(
        strategy,
        horizon.len_months,
        ctx.plan_log,
        ctx.trial,
        &args,
        ctx.initial_ca_loss_banks,
        ctx.initial_us_carryover,
        &nw_snapshot_months(ctx.plan_schema)?,
        &ctx.plan_schema.goals,
    )
}

run_composition!(
    run_tpaw,
    TpawStrategy,
    TpawParams,
    "tpaw",
    |strategy, ctx| { strategy.horizon_months as u32 }
);
run_composition!(
    run_fixed_plan_h,
    strategy::fixed_plan::FixedPlanH,
    strategy::fixed_plan::FixedPlanParams,
    "fixed-plan-h"
);
run_composition!(
    run_spawglide,
    SpawStrategy,
    SpawParams,
    "spawglide",
    |strategy, ctx| strategy.horizon_months as u32
);
// ADR 0085: risk-wealth dial. Newtype over TpawStrategy (hides the base's
// horizon field), so the horizon comes from the plan log — the same value the
// base computes in its own `from_params`, like the other newtype compositions.
run_composition!(run_tpawg, TpawgStrategy, TpawParams, "tpawg");
run_composition!(
    run_das_dp,
    DasDpWithPlanSchedule,
    DasDpParams,
    "das-dp",
    |strategy, ctx| strategy.dp.horizon_months() as u32
);
run_composition!(
    run_tpaw_alloc,
    TpawAllocationWithPlanSchedule,
    TpawParams,
    "tpaw-allocation-with-plan-schedule",
    |strategy, ctx| strategy.allocation.horizon_months() as u32
);

// ADR 0122 Kaplan θ variants — each a base strategy carrying its own horizon.
run_composition!(
    run_kaplan_t55,
    KaplanBudgetT55,
    KaplanParams,
    "kaplan-b-t55",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_kaplan_t75,
    KaplanBudgetT75,
    KaplanParams,
    "kaplan-b-t75",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_kaplan_t100,
    KaplanBudgetT100,
    KaplanParams,
    "kaplan-b-t100",
    |strategy, ctx| strategy.horizon_months() as u32
);
// Flat-optimum bake-off fixed-W arms — TpawStrategy newtype stack, horizon
// carried by the wrapped base.
run_composition!(
    run_fixed_e75,
    FixedAllocE75,
    TpawParams,
    "fixed-e75",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e87,
    FixedAllocE87,
    TpawParams,
    "fixed-e87",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e90,
    FixedAllocE90,
    TpawParams,
    "fixed-e90",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e100,
    FixedAllocE100,
    TpawParams,
    "fixed-e100",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e75_h,
    FixedAllocE75H,
    FixedAllocWithHousingParams,
    "fixed-e75-h",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e87_h,
    FixedAllocE87H,
    FixedAllocWithHousingParams,
    "fixed-e87-h",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e90_h,
    FixedAllocE90H,
    FixedAllocWithHousingParams,
    "fixed-e90-h",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e100_h,
    FixedAllocE100H,
    FixedAllocWithHousingParams,
    "fixed-e100-h",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_fixed_e90_goals_h,
    FixedAllocE90GoalsH,
    FixedAllocWithHousingParams,
    "fixed-e90-goals-h",
    |strategy, ctx| strategy.horizon_months() as u32
);

run_composition!(
    run_kaplan_h_t55,
    KaplanHousingT55,
    KaplanWithHousingParams,
    "kaplan-h-t55",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_kaplan_h_t75,
    KaplanHousingT75,
    KaplanWithHousingParams,
    "kaplan-h-t75",
    |strategy, ctx| strategy.horizon_months() as u32
);
run_composition!(
    run_kaplan_h_t100,
    KaplanHousingT100,
    KaplanWithHousingParams,
    "kaplan-h-t100",
    |strategy, ctx| strategy.horizon_months() as u32
);

// (Personally-owned life-insurance composition runners removed alongside their
// registry arms — see the breadcrumb in STRATEGIES. WithLifeInsurance combinator
// + InsuranceCashValue machinery KEPT for tk merrillfront-9wi8.)

// v3.0.0 disability-insurance composition runners (ADR 0070). Same plumbing as the
// annuity/life runners (the composition wraps the base; horizon from the plan
// log); `run_composition!` is generic over the strategy + params type. The
// Params type is the BASE's (DI carries no search dims — the product is config).
run_composition!(
    run_tpaw_disability_insurance,
    TpawWithDisabilityInsurance,
    TpawParams,
    "tpaw-with-di"
);
run_composition!(
    run_spaw_disability_insurance,
    SpawWithDisabilityInsurance,
    SpawParams,
    "spaw-with-di"
);

// vgthrv diagnostic DI variants (premium dose-response, benefit zeroed).
run_composition!(
    run_tpaw_di_diag_null,
    TpawWithDiDiagNull,
    TpawParams,
    "tpaw-with-di-diag-null"
);
run_composition!(
    run_tpaw_di_diag_eps,
    TpawWithDiDiagEps,
    TpawParams,
    "tpaw-with-di-diag-eps"
);
run_composition!(
    run_tpaw_di_diag_premium,
    TpawWithDiDiagPremium,
    TpawParams,
    "tpaw-with-di-diag-premium"
);
run_composition!(
    run_tpaw_di_diag_premium_10x,
    TpawWithDiDiagPremium10x,
    TpawParams,
    "tpaw-with-di-diag-premium-10x"
);
// kptq3a split-dial composition runners: γ/tilt/ρ + sleeve.flex_years (4 dims),
// shared by the HWM-gated arm and its unconditional placebo control.
run_composition!(
    run_tpaw_flex_sleeve,
    TpawWithFlexDefenseSleeve,
    TpawFlexSleeveParams,
    "tpaw-flex-sleeve"
);
run_composition!(
    run_tpaw_flex_sleeve_uncond,
    TpawWithUnconditionalFlexSleeve,
    TpawFlexSleeveParams,
    "tpaw-flex-sleeve-uncond"
);

// v4.0.0 housing composition runner (ADR 0074). The selection rides in
// `trial.params.housing`; the BASE's dims are searched, the homes are configured.
run_composition!(
    run_tpaw_with_housing,
    TpawWithHousing,
    TpawWithHousingParams,
    "tpaw-with-housing"
);

// The risk-wealth-dial (tpawg) housing composition — the Step-G dominance base
// (same selection mechanism; the base flips to FundingRule::Goals).
run_composition!(
    run_tpawg_with_housing,
    TpawgWithHousing,
    TpawgWithHousingParams,
    "tpawg-with-housing"
);

// ADR 0103: tpawg-with-housing held to robust E* until the decisions resolve.
run_composition!(
    run_tpawg_housing_estar_hold,
    TpawgHousingEstarHold,
    TpawgHousingEstarHoldParams,
    "tpawg-housing-estar-hold"
);

#[cfg(test)]
mod tests {
    use super::*;

    /// The vgthrv diag arms are registered (selectable for diagnostic runs),
    /// kernel-INELIGIBLE (single-trial oracle only), and expose exactly
    /// TPAW's parameter space (the cash transforms are fixed per entry, not
    /// search dims).
    #[test]
    fn di_diag_entries_are_kernel_ineligible_with_tpaw_space() {
        let tpaw_space = (STRATEGIES
            .iter()
            .find(|e| e.name == "tpaw")
            .unwrap()
            .parameter_space)();
        for name in [
            "tpaw-with-di-diag-null",
            "tpaw-with-di-diag-eps",
            "tpaw-with-di-diag-premium",
            "tpaw-with-di-diag-premium-10x",
        ] {
            let entry = STRATEGIES.iter().find(|e| e.name == name).unwrap();
            assert_eq!(entry.kernel, KernelEligibility::No, "{name}");
            assert!(entry.deprecated.is_none(), "{name}");
            let space = (entry.parameter_space)();
            assert_eq!(space.dims.len(), tpaw_space.dims.len(), "{name}");
        }
    }
}

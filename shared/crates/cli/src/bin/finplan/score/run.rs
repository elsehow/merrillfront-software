//! `finplan score` orchestration: plan ingestion + YAML-default/CLI-override
//! resolution, the trial loop, and the pre-tax / tax-aware scoring paths.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::Context;
use domain::AccountType;
use domain::currency::{Currency, USD};
use domain::id::{AccountId, MemberId};
use domain::time::{Date, Timestamp};
use events::EventLog;
use events::SamplerId;
use plan_loader::load_plan_schema_from;
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use scoring::{run_experiment, run_experiment_with_paths, run_experiment_with_rewriter};
use sim::PortfolioState;
use sim::joint_mc::JointMCSamplerChain;
use sim::mortality::MortalitySampler;
use sim::runner::MCRunner;
use sim::strategy::{Strategy, StrategySeams};
use tax::ca::CaLossCarryforward;
use tax_optimize::path_tax_totals;

use super::args::{
    FxRisk, GlobalEquityArg, GlobalSafeAssetArg, MarketDeck, ScoreArgs, SequencerKind, TaxMode,
    TrialJson,
};
use super::household_runner::{
    Setup as HouseholdRunnerSetup, TaxRewriterPolicy, tax_rewriter_factory,
};
use super::output::{
    TraceRow, emit_tax_output, score_envelope, seed_digest, sha256_hex, trace_rows_from_view,
    write_goal_dollars_csv, write_goal_scores_csv, write_json, write_trace_csv,
};
use crate::registry;
use crate::tax_inputs::seed_loss_carryovers;

/// All per-run scoring inputs [`score_one`] needs beyond the `(trial, args)`
/// pair — the plan artifacts loaded once in [`run`] and shared across every
/// trial (single-, batch-, and serve-mode alike).
struct ScoreSession<'a> {
    adopted_log: Option<&'a EventLog>,
    members: std::collections::HashMap<String, MemberId>,
    plan_log: &'a EventLog,
    prefs: PreferenceSnapshot,
    /// The descendant-expanded, housing-desugared plan schema (gift extraction,
    /// preferences, goal specs) — `plan_loader::LoadedPlan::expanded`.
    plan_schema: plan_loader::schema::Plan,
    initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
}

pub(crate) fn load_conditional_source(
    path: &Path,
    args: &ScoreArgs,
) -> anyhow::Result<plan_loader::LoadedPlan> {
    load_conditional_source_with_options(
        path,
        args.lifecycle_template.as_deref(),
        args.descendant_depth,
        args.housing_whole_house_rent.as_deref(),
    )
}

pub(crate) fn load_conditional_source_with_options(
    path: &Path,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
    housing_whole_house_rent: Option<&str>,
) -> anyhow::Result<plan_loader::LoadedPlan> {
    load_conditional_source_with_base(
        path,
        path.parent(),
        lifecycle_template,
        descendant_depth,
        housing_whole_house_rent,
    )
}

pub(crate) fn load_conditional_source_with_base(
    path: &Path,
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
    housing_whole_house_rent: Option<&str>,
) -> anyhow::Result<plan_loader::LoadedPlan> {
    let template = resolve_source_template(path, base, lifecycle_template, descendant_depth)?;
    let edge = housing_whole_house_rent
        .map(str::parse::<home_cost::BandEdge>)
        .transpose()
        .map_err(|e| anyhow::anyhow!("invalid housing band: {e}"))?;
    Ok(plan_loader::load_for_scoring(
        path,
        base,
        Some(&template),
        descendant_depth,
        edge,
    )?)
}

fn custody_manifest(
    openings: &sim::opening_sales::PairedOpening,
) -> anyhow::Result<serde_json::Value> {
    Ok(serde_json::to_value(openings.comparison_identity()?)?)
}

/// Resolve an explicit lifecycle template, or the plan's own sibling template.
/// A template-free plan at depth zero uses the inert default. Never search an
/// unrelated working directory for a household lifecycle.
fn resolve_lifecycle_template(
    args: &ScoreArgs,
    base: Option<&Path>,
) -> anyhow::Result<plan_loader::DescendantTemplate> {
    resolve_source_template(
        &args.plan,
        base,
        args.lifecycle_template.as_deref(),
        args.descendant_depth,
    )
}

pub(crate) fn source_template_path(
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
) -> PathBuf {
    lifecycle_template
        .map(Path::to_path_buf)
        .unwrap_or_else(|| {
            base.unwrap_or_else(|| Path::new("."))
                .join("descendant_default.yaml")
        })
}

fn resolve_source_template(
    path: &Path,
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
) -> anyhow::Result<plan_loader::DescendantTemplate> {
    let template_path = source_template_path(base, lifecycle_template);
    if template_path.exists() {
        let text = std::fs::read_to_string(&template_path)
            .with_context(|| format!("reading template {}", template_path.display()))?;
        return serde_yaml::from_str(&text)
            .with_context(|| format!("parsing template {}", template_path.display()));
    }
    anyhow::ensure!(
        lifecycle_template.is_none(),
        "explicit lifecycle template is missing: {}",
        template_path.display()
    );
    // Peek at the plan to decide whether the template is load-bearing.
    let peek = load_plan_schema_from(path, base).with_context(|| {
        format!(
            "reading plan schema {} (for template-need check)",
            path.display()
        )
    })?;
    let plan_has_descendants =
        !peek.descendants.is_empty() || peek.members.iter().any(|m| !m.descendants.is_empty());
    if descendant_depth > 0 || plan_has_descendants {
        anyhow::bail!(
            "lifecycle template not found at {} (provide --lifecycle_template or a sibling-of-plan template); \
             plan declares descendants or --descendant_depth={} > 0, so a template is required",
            template_path.display(),
            descendant_depth
        );
    }
    Ok(inert_template())
}

/// Resolve the per-run defaults that follow the YAML-default-then-CLI-override
/// contract, writing the concrete values back into `args` so every downstream
/// site reads a resolved value:
///
/// - Hazard switches: the plan YAML's `hazards:` block sets the per-run default
///   when present; an explicit
///   `--unemployment`/`--disability`/`--fx_risk` flag overrides it for a
///   what-if run. Absent block AND absent flag → production-on
///   (`get_or_insert*` only fills the `None`, flag-absent, case).
/// - Tax mode: the plan YAML's top-level `tax:` key sets the per-run default
///   (`TaxMode::Off` → pre-tax when absent); `--sequencer` overrides. Tax is a
///   layer, not a hazard, so its key is a sibling of `hazards:` — but the
///   resolution contract is the same.
/// - Cash buffer (ADR 0087 amendment): the `cash_buffer:` block sizes it in
///   MONTHS of LIFESTYLE + the forward-year tax accrual, resolved HERE to a
///   USD-numéraire target. The monthly burn is
///   [`read_model::cash_runway::monthly_burn_usd`] — lifestyle
///   (essential + flexible + housing floor) PLUS `annual_tax / 12` — the
///   self-employed tax reserve, computed ground-up on the planned income — so
///   the tax scales with `months`. `--cash_buffer_target <USD>` overrides the
///   magnitude; currency always from the YAML. Absent block / 0 months /
///   absent flag ⇒ target 0 ⇒ no buffer ⇒ byte-identical goldens.
///
/// Then guards `--initial_wealth` against the RESOLVED tax mode: it is honored
/// ONLY on the pre-tax path (where it seeds the monolithic single-account
/// `PortfolioState`). The tax-on paths project the REAL multi-account household
/// from the plan log, so a scalar starting wealth is meaningless there — and
/// SILENTLY ignoring it has burned funding-ratio sweeps that varied the flag
/// and got byte-identical arms (merrillfront-46x0 / 79uu, a 3.4 hr box run).
/// Reject the mismatch loudly, keyed on the resolved mode so the plan's YAML
/// `tax:` default is covered, not only an explicit `--sequencer`. To vary
/// tax-path funding, scale the household with tools/bo/scale_household.py.
fn resolve_run_defaults(
    args: &mut ScoreArgs,
    authored: &plan_loader::schema::Plan,
    plan_log: &EventLog,
) -> anyhow::Result<()> {
    args.unemployment
        .get_or_insert(authored.hazards.unemployment);
    args.disability.get_or_insert(authored.hazards.disability);
    args.fx_risk
        .get_or_insert_with(|| authored.hazards.fx_risk.into());
    args.sequencer.get_or_insert_with(|| authored.tax.into());
    // The months→USD resolution is the shared read-model formula (ADR 0115) so
    // the OPTIMIZE cash lane reconciles against exactly the target the sim gets.
    let monthly_burn_usd = read_model::cash_runway::monthly_burn_usd(authored, plan_log);
    let (cash_buffer_target, cash_buffer_currency) = read_model::cash_runway::resolve_cash_buffer(
        &authored.cash_buffer,
        args.cash_buffer_target,
        monthly_burn_usd,
    )?;
    args.cash_buffer_target = Some(cash_buffer_target);
    args.cash_buffer_currency = cash_buffer_currency;

    let tax_on = args
        .sequencer
        .expect("tax mode resolved above")
        .sequencer()
        .is_some();
    match (tax_on, args.initial_wealth.is_some()) {
        (true, true) => anyhow::bail!(
            "--initial_wealth is ignored under tax-on scoring (resolved tax \
             mode is proportional|tax-aware, from --sequencer or the plan's \
             `tax:` key): those paths project the real multi-account household \
             from the plan log. Drop the flag; to vary the funding ratio scale \
             the household with tools/bo/scale_household.py. If you intended a \
             pre-tax run against a `tax:`-keyed plan, pass --sequencer off."
        ),
        (false, false) => anyhow::bail!(
            "--initial_wealth is required for the pre-tax scoring path \
             (--sequencer off, or a plan with no `tax:` key)."
        ),
        _ => {}
    }
    Ok(())
}

/// Parse the run's trials: an empty vec in serve mode (trials stream from
/// stdin in [`run`]'s tail), the validated array in `--trial_batch` mode
/// (all trials must share seeds + tail_alpha — the CRN contract; driver
/// capture is keyed to one seed set), or the single `--trial` file.
fn parse_trials(args: &ScoreArgs) -> anyhow::Result<Vec<TrialJson>> {
    if args.trial_serve {
        Ok(Vec::new())
    } else if let Some(batch_path) = &args.trial_batch {
        let text = std::fs::read_to_string(batch_path)
            .with_context(|| format!("reading trial batch JSON {}", batch_path.display()))?;
        let trials: Vec<TrialJson> =
            serde_json::from_str(&text).context("parsing trial batch JSON (array of trials)")?;
        anyhow::ensure!(!trials.is_empty(), "--trial_batch: empty trial array");
        for t in &trials[1..] {
            anyhow::ensure!(
                t.seeds == trials[0].seeds && t.tail_alpha == trials[0].tail_alpha,
                "--trial_batch: all trials must share seeds + tail_alpha (CRN contract; \
                 driver capture is keyed to one seed set)"
            );
        }
        Ok(trials)
    } else {
        let trial_path = args.trial.as_ref().expect("clap: --trial required");
        let trial_text = std::fs::read_to_string(trial_path)
            .with_context(|| format!("reading trial JSON {}", trial_path.display()))?;
        Ok(vec![
            serde_json::from_str(&trial_text).context("parsing trial JSON")?,
        ])
    }
}

/// Resolve the run manifest for explicit receipts and retained score CSVs:
/// the resolved receipt for this run. Called after the `hazards:`/`tax:`
/// YAML-default→CLI-override resolution and the trial parse, before any
/// scoring. An explicitly requested manifest exists even if scoring aborts;
/// the automatic CSV receipt is written only after scores finish. Separate
/// from the scored stdout JSON, so the
/// byte-identical goldens are untouched when the flag is absent. The four
/// nested keys (household / decision / futures / scoring) are the run's
/// four-tuple: there is no simulator, a run is
/// `score(household, decision, futures)` and this names those inputs resolved.
pub(super) fn resolved_run_manifest(
    args: &ScoreArgs,
    trials: &[TrialJson],
    plan_log: &EventLog,
    plan_schema: &plan_loader::schema::Plan,
    goals: &[plan_loader::schema::GoalSpec],
) -> anyhow::Result<Option<serde_json::Value>> {
    if args.manifest_out.is_none() && args.goal_scores_per_path_csv.is_none() {
        return Ok(None);
    }
    anyhow::ensure!(
        !args.trial_serve && args.trial_batch.is_none(),
        "--manifest_out and --goal_scores_per_path_csv require single-trial --trial mode; \
         a shared output path cannot retain distinct batch/serve trial receipts"
    );
    let trial = trials
        .first()
        .expect("single-trial mode parses exactly one trial");
    let plan_bytes = std::fs::read(&args.plan)
        .with_context(|| format!("reading plan {} for manifest hash", args.plan.display()))?;
    let horizon_start = plan_log.iter().next().map(|env| env.occurred_at);
    let horizon_months = sim::horizon::horizon_from_log(plan_log).len_months;
    let fx_risk = match args.fx_risk.expect("fx_risk resolved above") {
        FxRisk::On => "on",
        FxRisk::Off => "off",
        FxRisk::SpendingOnly => "spending_only",
    };
    let tax_mode = match args.sequencer.expect("tax mode resolved above") {
        TaxMode::Off => "off",
        TaxMode::Proportional => "proportional",
        TaxMode::TaxAware => "tax-aware",
    };
    use crate::score_provenance::{goal_contracts, hash_file};
    // Expanded inputs include template-derived cashflows and CLI housing edges.
    // Lot CSV contents are external to the expanded schema: hash them too,
    // resolving --base exactly as the loader does.
    let base = args
        .base
        .as_deref()
        .or_else(|| args.plan.parent())
        .unwrap_or(Path::new("."));
    let inputs = crate::score_provenance::inputs_sha256(plan_schema, base)?;
    let calibration = args
        .calibration_toml
        .as_deref()
        .map(hash_file)
        .transpose()?;
    let mortality = args.mortality_table.as_deref().map(hash_file).transpose()?;
    let account_continuation = if trial.strategy == "conditional-plan" {
        Some(plan_loader::retirement::continuation_accounts(plan_schema)?)
    } else {
        None
    };
    let mut manifest = serde_json::json!({
        "schema_version": 1,
        "engine": {
            "finplan_version": env!("CARGO_PKG_VERSION"),
            "executable_sha256": hash_file(&std::env::current_exe()?)?,
        },
        "household": {
            "plan_path": args.plan.display().to_string(),
            "plan_sha256": sha256_hex(&plan_bytes),
            "inputs_sha256": inputs,
            "declared_inputs_sha256": inputs,
            "evaluation_date": plan_schema.evaluation_date,
            "horizon_start": horizon_start,
            "horizon_months": horizon_months,
            "descendant_depth": args.descendant_depth,
        },
        "decision": {
            "retirement_continuation": account_continuation.as_deref().map(plan_loader::retirement::named_access),
            "strategy": &trial.strategy,
            "params": &trial.params,
        },
        "futures": {
            "seed_count": trial.seeds.len(),
            "seed_digest": seed_digest(&trial.seeds),
            "hazards": {
                "unemployment": args.unemployment.expect("hazard toggle resolved above"),
                "disability": args.disability.expect("hazard toggle resolved above"),
                "fx_risk": fx_risk,
            },
            "mortality_table": args
                .mortality_table
                .as_ref()
                .map(|p| p.display().to_string())
                .unwrap_or_else(|| "default".to_string()),
        },
        "binding": {
            "initial_stock_allocation": args.initial_stock_allocation,
            "rebalance_band": args.rebalance_band,
            "rebalance_cadence_months": args.rebalance_cadence_months,
            "withdrawal_sourcing": format!("{:?}", args.withdrawal_sourcing),
            "initial_wealth": args.initial_wealth,
            "cash_buffer_target": args.cash_buffer_target,
            "cash_buffer_currency": format!("{:?}", args.cash_buffer_currency),
            "discretionary_spending_floor": args.discretionary_spending_floor,
            "discretionary_spending_ceiling": args.discretionary_spending_ceiling,
            "reserve_pre_fold_trades": trial.strategy == "fixed-plan-h",
        },
        "scoring": {
            "tax_mode": tax_mode,
            "tail_alpha": trial.tail_alpha,
            "expected_tax_anchor": args.expected_tax_anchor,
            "realistic_spending_horizon": args.realistic_spending_horizon,
        },
        "compatibility": {
            "worlds": {
                "evaluation_date": plan_schema.evaluation_date,
                "horizon_start": horizon_start,
                "horizon_months": horizon_months,
                "members": format!("{:?}", plan_schema.members),
                "descendant_depth": args.descendant_depth,
                "market": match args.market_deck {
                    MarketDeck::V7Historical => "v7-historical".to_owned(),
                    _ => format!("{:?}|{}|{:?}|{:?}", args.market_deck, args.global_block_size, args.global_equity, args.global_safe_asset),
                },
                "block_size": args.block_size,
                "calibration_override_sha256": calibration,
                "mortality_override_sha256": mortality,
                "unemployment": args.unemployment,
                "disability": args.disability,
                "fx_risk": fx_risk,
                "equity_real_drift": args.equity_real_drift,
                "house_real_drift": args.house_real_drift,
                "forced_move_annual_prob": args.forced_move_annual_prob,
            },
            "scoring": {"tax_mode": tax_mode, "tail_alpha": trial.tail_alpha},
            "goals": goal_contracts(goals),
        },
    });
    if let Some(initial) = opening_currency(trial)? {
        let currency = serde_json::json!({
            "method":"observed-opening-shared-monthly-fx-changes-v1",
            "initial_cad_to_usd":initial,
            "historical_first_row":"omitted_from_all_sampled_legs_without_predecessor",
            "timing":"sampled_month_change_applies_to_next_opening",
        });
        manifest["futures"]["currency_path"] = currency.clone();
        manifest["compatibility"]["worlds"]["currency_path"] = currency;
    }
    if let Some(receipt) = &args.opening_accounting_receipt {
        manifest["household"]["opening_accounting"] = receipt.clone();
        manifest["household"]["inputs_sha256"] = serde_json::json!(sha256_hex(
            format!(
                "{}|{}",
                manifest["household"]["inputs_sha256"], receipt["sha256"]
            )
            .as_bytes()
        ));
    }
    if let Some(openings) = &args.pooled_openings {
        manifest["decision"]["opening_custody"] = custody_manifest(openings)?;
    }
    if super::household_runner::uses_compact_trade_log(&trial.strategy) {
        manifest["binding"]["path_log"] = serde_json::json!({
            "simulated_per_lot_sales": "omitted",
            "sale_event_ids": "reserved",
            "live_custody_and_tax_journals": "retained",
        });
    }
    if let Some(accounts) = account_continuation {
        manifest["binding"]["account_continuation"] = serde_json::to_value(accounts)?;
        manifest["binding"]["investment_accounting"] = investment_accounting(args);
        if let Some(policy) = super::conditional_accounting::policy(
            trial,
            args,
            horizon_start.context("native accounting requires a bound household opening date")?,
        )? {
            let value = serde_json::to_value(policy)?;
            manifest["binding"]["household_accounting"] = value.clone();
            manifest["compatibility"]["scoring"]["household_accounting"] = value;
            let investment = &mut manifest["binding"]["investment_accounting"];
            investment["schema_version"] = serde_json::json!(2);
            investment["basis_units"] =
                serde_json::json!("nominal_cost_reexpressed_in_real_units_each_growth_step");
            investment["annual_tax_aggregation"] = serde_json::json!("source_date_nominal");
            investment["loss_carryforward_units"] = serde_json::json!("nominal_native_currency");
            investment["us_replacement_matching"] =
                serde_json::json!(sim::portfolio_state::US_REPLACEMENT_MATCHING_CONTRACT);
            investment["us_inheritance_loss_windows"] =
                serde_json::json!(sim::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION);
            investment["us_reversal_tax_date"] =
                serde_json::json!("source_sale_date_with_match_valuation");
            investment["limitations"] = serde_json::json!([
                "not_actual_bond_fund_holdings",
                "no_premium_amortization_election",
                "oid_not_modeled",
                "loss_deferral_identity_quantity_and_history_unverified",
                "tax_reference_validation_pending"
            ]);
        }
    }
    if let Some(inputs) = &args.resolved_market_inputs {
        let receipt = inputs.receipt();
        manifest["binding"]["market_inputs"] = receipt.clone();
        manifest["compatibility"]["worlds"]["market"] = serde_json::json!({
            "deck": receipt["deck"], "block_size": receipt["block_size"],
        });
        let investment = &mut manifest["binding"]["investment_accounting"];
        let strict = !inputs.bond_coverage.allows_fallback();
        investment["bond_model"] = if strict {
            "dated_account_funds_require_named_bonds"
        } else {
            "dated_account_funds_with_base_fallback"
        }
        .into();
        investment["account_fund_routes"] = receipt["accounts"].clone();
        investment["direct_bond_tax_scope"] = receipt["direct_bond_tax_scope"].clone();
        investment["limitations"] = serde_json::json!([
            "fund_calibration_pending",
            "fund_routes_do_not_certify_complete_coverage",
            "no_premium_amortization_election",
            "oid_not_modeled",
            "loss_deferral_identity_quantity_and_history_unverified",
            "tax_reference_validation_pending",
        ]);
        if strict {
            investment["limitations"]
                .as_array_mut()
                .unwrap()
                .retain(|v| v != "fund_routes_do_not_certify_complete_coverage");
            investment["bond_coverage"] = receipt["bond_coverage"].clone();
        }
        if inputs.fund_shareholder_bond_scope() {
            investment["limitations"]
                .as_array_mut()
                .unwrap()
                .retain(|v| v != "no_premium_amortization_election" && v != "oid_not_modeled");
            investment["oid"] = "not_applicable_to_fund_shareholder".into();
        }
        if let Some(limitations) = receipt["fund_model_limitations"].as_array() {
            investment["limitations"]
                .as_array_mut()
                .unwrap()
                .extend(limitations.iter().cloned());
        }
    }
    manifest["binding"]["model_scope"] = super::model_scope::receipt(&manifest);
    if let Some(manifest_path) = &args.manifest_out {
        let mut bytes = serde_json::to_vec_pretty(&manifest).expect("manifest serializes");
        bytes.push(b'\n');
        std::fs::write(manifest_path, bytes)
            .with_context(|| format!("writing run-manifest {}", manifest_path.display()))?;
    }
    Ok(Some(manifest))
}

/// Resolve the run's `PreferenceSnapshot` from the flags + plan schema.
///
/// Discretionary spending ceiling (ADR 0093): YAML default-then-flag override,
/// the same contract as `cash_buffer` / `hazards` / `tax`. The plan's
/// `preferences.discretionary_spending_ceiling` sets the per-run default
/// (canonical 0 = no off-scorecard residual); an explicit
/// `--discretionary_spending_ceiling` flag overrides it. Unlike the library
/// `PreferenceSnapshot` (whose `None` means unlimited), the config path always
/// resolves to a concrete ceiling.
fn build_preferences(
    args: &ScoreArgs,
    plan_schema: &plan_loader::schema::Plan,
) -> anyhow::Result<PreferenceSnapshot> {
    let discretionary_spending_floor = args
        .discretionary_spending_floor
        .map(|f| {
            Decimal::try_from(f)
                .context("discretionary_spending_floor → Decimal")
                .map(Currency::<USD>::new)
        })
        .transpose()?;
    let discretionary_spending_ceiling = {
        let ceiling_usd = args
            .discretionary_spending_ceiling
            .unwrap_or(plan_schema.preferences.discretionary_spending_ceiling);
        Some(
            Decimal::try_from(ceiling_usd)
                .context("discretionary_spending_ceiling → Decimal")
                .map(Currency::<USD>::new)?,
        )
    };
    Ok(PreferenceSnapshot {
        discretionary_spending_floor,
        discretionary_spending_ceiling,
        ..PreferenceSnapshot::default()
    })
}

/// Shared-capture setup (beads ve50/dicd): batch and serve modes capture
/// the exogenous world ONCE for the shared seed set — every trial
/// replays it (ADR 0073 frozen drivers), and eligible trials run on the
/// log-free kernel. The capture's turn grid is the plan horizon; a
/// strategy whose own horizon disagrees trips ReplayChain's turn assert
/// loudly rather than diverging.
fn make_capture(
    plan_log: &EventLog,
    args: &ScoreArgs,
    seeds: &[u64],
    opening_cad_to_usd: Option<f64>,
) -> anyhow::Result<std::sync::Arc<sim::ReplayChain>> {
    let horizon_start = plan_log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .ok_or_else(|| anyhow::anyhow!("plan log is empty"))?;
    let horizon_months = sim::horizon::horizon_from_log(plan_log).len_months;
    let turns = monthly_turns(horizon_start, horizon_months);
    let capture_chain = build_joint_mc_chain(
        horizon_start,
        args.mortality_table.as_deref(),
        args.unemployment.expect("hazard toggle resolved above"),
        args.disability.expect("hazard toggle resolved above"),
        args.fx_risk.expect("hazard toggle resolved above"),
        args.equity_real_drift,
        args.house_real_drift,
        args.forced_move_annual_prob,
        args.block_size,
        resolve_market_spec(args),
        opening_cad_to_usd,
    )?;
    Ok(std::sync::Arc::new(sim::ReplayChain::capture(
        capture_chain,
        plan_log,
        &turns,
        seeds,
    )))
}

fn opening_currency(trial: &TrialJson) -> anyhow::Result<Option<f64>> {
    if trial.strategy != "conditional-plan" {
        return Ok(None);
    }
    let spec: strategy::conditional_plan::native::NativeSpec =
        serde_json::from_value(trial.params.clone())?;
    Ok(spec.accounting.map(|a| a.currency.initial_cad_to_usd))
}

fn capture_trials(
    plan_log: &EventLog,
    args: &mut ScoreArgs,
    trials: &[TrialJson],
) -> anyhow::Result<()> {
    let first = trials
        .first()
        .context("capture requires a declared trial")?;
    let opening = opening_currency(first)?;
    for trial in trials {
        anyhow::ensure!(
            opening_currency(trial)? == opening,
            "shared capture requires the same opening currency contract for every trial"
        );
    }
    let replay = make_capture(plan_log, args, &first.seeds, opening)?;
    args.batch_replay = Some(replay);
    args.batch_opening_cad_to_usd = opening;
    Ok(())
}

/// Score one trial: registry dispatch on `trial.strategy`, the housing-aware
/// guardrail, then the strategy's `run_*` entry with the session's shared
/// plan artifacts.
fn score_one(session: &ScoreSession, trial: &TrialJson, args: &ScoreArgs) -> anyhow::Result<()> {
    let entry = registry::STRATEGIES
        .iter()
        .find(|e| e.name == trial.strategy.as_str())
        .ok_or_else(|| {
            let known: Vec<&str> = registry::STRATEGIES.iter().map(|e| e.name).collect();
            anyhow::anyhow!(
                "unsupported strategy {:?}; known: {}",
                trial.strategy,
                known.join(", ")
            )
        })?;
    registry::ensure_not_deprecated(entry)?;
    // Guardrail (inc5b lesson): a plan that declares a home-PURCHASE goal is
    // only modeled correctly by a HOUSING-aware strategy. A bare strategy
    // wears no `HousingPolicy` overlay, so it silently IGNORES the buy — the
    // home is never bought, `own_and_hold` scores 0, and an all-rent result is
    // mislabeled as a failed purchase (a whole inc5b sweep ran on bare `tpawg`
    // this way). Refuse it loudly. The rent counterfactual is a housing
    // strategy (unflagged = the rent base case, ADR 0117), not a bare strategy.
    const HOUSING_AWARE_STRATEGIES: &[&str] = &[
        "fixed-plan-h",
        "tpaw-with-housing",
        "tpawg-with-housing",
        "tpawg-housing-estar-hold",
        "kaplan-h-t55",
        "kaplan-h-t75",
        "kaplan-h-t100",
        "fixed-e75-h",
        "fixed-e87-h",
        "fixed-e90-h",
        "fixed-e100-h",
        "fixed-e90-goals-h",
    ];
    if strategy::plan_has_housing_buy(session.plan_log)
        && !HOUSING_AWARE_STRATEGIES.contains(&entry.name)
        // Native conditional policies carry their own funded housing book.
        // Their runner validates the prepared contracts before any worlds run.
        && entry.name != "conditional-plan"
    {
        anyhow::bail!(
            "strategy {:?} cannot model this plan's home-purchase goal: it wears \
             no housing overlay, so the buy is silently ignored (own_and_hold = 0, \
             a misleading all-rent result). Use a housing-aware strategy ({}); for \
             the buy scenario add --housing_buy_rung <n>; unflagged is the rent base case.",
            entry.name,
            HOUSING_AWARE_STRATEGIES.join(" / "),
        );
    }
    (entry.run)(&registry::RunContext {
        trial,
        plan_log: session.plan_log,
        adopted_plan_log: session.adopted_log.unwrap_or(session.plan_log),
        members: &session.members,
        prefs: &session.prefs,
        plan_schema: &session.plan_schema,
        args,
        initial_ca_loss_banks: &session.initial_ca_loss_banks,
        initial_us_carryover: session.initial_us_carryover,
    })
}

/// Whether this trial may run on the log-free kernel. Eligibility lives on
/// the registry entry (`KernelEligibility`): base strategies always, overlays
/// only TAX-AWARE (the v2 full-fidelity loop is the only one with the v2d
/// overlay seams). An unknown strategy name is [`score_one`]'s error to report.
fn kernel_ok(trial: &TrialJson, args: &ScoreArgs) -> bool {
    let tax_aware = args
        .sequencer
        .expect("tax mode resolved above")
        .sequencer()
        .is_some();
    let strategy_ok = registry::STRATEGIES
        .iter()
        .find(|e| e.name == trial.strategy.as_str())
        .is_some_and(|e| e.kernel.runs_kernel(tax_aware));
    args.batch_replay.is_some()
        && strategy_ok
        // tk mj9r9k: the log-free kernel carries no withdrawal-sourcing
        // policy — it always folds pro-rata and never suppresses the
        // rebalance. Running `estrada_t1` through it would SILENTLY produce
        // pro-rata numbers under an Estrada label, so the kernel simply
        // declines the work and the oracle path runs instead.
        && matches!(args.withdrawal_sourcing, super::args::WithdrawalSourcingArg::ProRata)
        // The monthly-profile + spending-null + goal-scorecard extractors
        // are wired oracle-side only (they need the per-path
        // `view_for_completed_path` seam `run_experiment_with_rewriter`
        // exposes).
        && !args.emit_monthly_profile
        && args.emit_spending_null.is_none()
        && args.emit_goal_spending_null.is_none()
        && !args.emit_goal_scorecard
        && args.trace_csv.is_none()
        // ADR 0098 inc5a: the tax-aware foreign-dividend emission lives in the
        // oracle `MCRunner` (the per-turn `emit_foreign_dividends` seam), NOT
        // the log-free `KernelRunner`. Route a tax-aware `GlobalDeveloped`
        // (or `WithHousing`) run through the oracle so its SYNTH_DIV_* legs
        // are actually emitted + taxed. Pre-tax global runs stay kernel-
        // eligible (they emit nothing); V7 is unaffected either way.
        && !(tax_aware && deck_emits_foreign_dividends(args))
}

pub fn run(mut args: ScoreArgs) -> anyhow::Result<()> {
    if let Some(cal_path) = &args.calibration_toml {
        let text = std::fs::read_to_string(cal_path)
            .with_context(|| format!("reading calibration TOML {}", cal_path.display()))?;
        market::calibration::Calibration::set_override_from_toml(&text)
            .context("installing calibration override")?;
    }

    // Base directory for resolving the plan's relative `lots_file:` / children
    // `template:` / sibling `descendant_default.yaml` refs. Defaults to the plan
    // file's own parent; `--base` overrides it so an ADR 0099 expanded instance
    // living in a scratch dir resolves the SOURCE plan's files (ADR 0099).
    let base = args
        .base
        .clone()
        .or_else(|| args.plan.parent().map(Path::to_path_buf));
    let base = base.as_deref();

    let template = resolve_lifecycle_template(&args, base)?;

    // One shared plan-ingestion pass (`plan_loader::load_for_scoring`): the
    // compiled log (descendants expanded), the AUTHORED schema (housing
    // flex-tiers desugared — hazard/tax/cash-buffer defaults + loss seeds read
    // this), and the EXPANDED schema (gift extraction, preferences, goal specs).
    let whole_house_edge = args
        .housing_whole_house_rent
        .as_deref()
        .map(|s| {
            s.parse::<home_cost::BandEdge>()
                .map_err(|e| anyhow::anyhow!("--housing_whole_house_rent: {e}"))
        })
        .transpose()?;
    let loaded = plan_loader::load_for_scoring(
        &args.plan,
        base,
        Some(&template),
        args.descendant_depth,
        whole_house_edge,
    )
    .with_context(|| format!("loading plan {}", args.plan.display()))?;

    let (loaded, source) = if let Some(path) = &args.opening_accounting {
        let request: super::opening_trades::Request = serde_json::from_slice(&std::fs::read(
            args.opening_trades
                .as_ref()
                .context("accounting evidence requires opening trades")?,
        )?)?;
        let (loaded, source, receipt) =
            super::custody_source::load(path, base.unwrap_or(Path::new(".")), loaded, &request)?;
        args.opening_accounting_receipt = Some(receipt);
        (loaded, Some(source))
    } else {
        (loaded, None)
    };
    run_loaded(args, loaded, source)
}

/// Source admission can supply books bound to this exact compilation. Re-loading
/// the plan would generate different account/lot identities. The ordinary CLI
/// retains its existing source path until explicit cost/property admission is wired.
pub(crate) fn run_loaded(
    mut args: ScoreArgs,
    loaded: plan_loader::LoadedPlan,
    native_source: Option<super::opening_trades::batch::CustodySource>,
) -> anyhow::Result<()> {
    anyhow::ensure!(
        args.pooled_openings.is_none() && args.canadian_loss_policy.is_none(),
        "opening arms and Canadian policy must be prepared from original source custody"
    );
    anyhow::ensure!(
        native_source.is_none()
            || (args.opening_trades.is_some() && args.offline_conditional_comparison),
        "native opening source requires an offline opening comparison"
    );
    if let Some(source) = &native_source {
        source.validate_policy()?;
        args.canadian_loss_policy = source.canadian_loss_policy.clone();
    }
    resolve_run_defaults(&mut args, &loaded.authored, &loaded.compiled.log)?;
    let (initial_ca_loss_banks, initial_us_carryover) =
        seed_loss_carryovers(&loaded.authored, &loaded.compiled.members)?;

    let mut trials = parse_trials(&args)?;
    if args.opening_trades.is_some()
        && trials
            .iter()
            .any(|trial| trial.strategy == "conditional-plan")
    {
        anyhow::ensure!(
            trials.len() == 1,
            "conditional opening comparisons require one source-bound nominal policy"
        );
        let spec: strategy::conditional_plan::native::NativeSpec =
            serde_json::from_value(trials[0].params.clone())?;
        anyhow::ensure!(
            spec.schema_version == 2 && spec.accounting.is_some() && spec.own_source.is_some(),
            "conditional opening comparisons require schema_version 2 source-bound nominal accounting"
        );
    }
    if let Some(path) = &args.market_inputs {
        anyhow::ensure!(
            trials.len() == 1
                && trials[0].strategy == "conditional-plan"
                && (args.emit_household_resources || args.offline_conditional_comparison),
            "dated market inputs require a retained offline conditional household evaluation"
        );
        let policy: strategy::conditional_plan::native::NativeSpec =
            serde_json::from_value(trials[0].params.clone())?;
        anyhow::ensure!(
            policy.accounting.is_some() && policy.dated_market_forecast.is_some(),
            "dated fund evaluation requires nominal accounting and an exact dated policy declaration"
        );
        args.resolved_market_inputs = Some(std::sync::Arc::new(crate::market_inputs::load(path)?));
    }
    anyhow::ensure!(
        !args.validate_only || args.offline_conditional_comparison || args.emit_household_resources,
        "--validate_only requires a native household resource export or offline conditional comparison"
    );

    if args.emit_household_resources {
        anyhow::ensure!(
            trials.len() == 1 && trials[0].strategy == "conditional-plan",
            "household resource export requires one conditional-plan trial"
        );
        let spec: strategy::conditional_plan::native::NativeSpec =
            serde_json::from_value(trials[0].params.clone())?;
        anyhow::ensure!(
            spec.accounting.is_some() && spec.own_source.is_some(),
            "household resource export requires a source-bound nominal policy"
        );
    }

    // ADR 0117: `--housing_buy_rung <n>` selects the buy scenario by setting
    // `housing.buy_rung` on every trial's params (rent is the base case — no
    // flag, no purchase). Injected into the raw params Value so it deserializes
    // into `HousingSelection.buy_rung` when the strategy is built.
    if let Some(rung) = args.housing_buy_rung {
        for t in &mut trials {
            if let Some(obj) = t.params.as_object_mut() {
                let housing = obj
                    .entry("housing")
                    .or_insert_with(|| serde_json::json!({}));
                if let Some(h) = housing.as_object_mut() {
                    h.insert("buy_rung".to_string(), serde_json::json!(rung));
                }
            }
        }
    }

    args.score_provenance = resolved_run_manifest(
        &args,
        &trials,
        &loaded.compiled.log,
        &loaded.expanded,
        &loaded.compiled.goals,
    )?;

    if let Some(path) = &args.opening_trades {
        use super::opening_trades::{Candidate, Request};
        anyhow::ensure!(
            args.opening_arm.is_some()
                || (!args.emit_monthly_profile
                    && args.monthly_profile_csv.is_none()
                    && args.monthly_profile_per_path_csv.is_none()),
            "opening monthly profiles require --opening_arm to identify one basket"
        );
        anyhow::ensure!(
            !args.offline_conditional_comparison || trials[0].strategy == "conditional-plan",
            "offline conditional comparison requires conditional-plan"
        );
        anyhow::ensure!(
            args.emit_goal_scorecard && args.goal_scores_per_path_csv.is_some(),
            "--opening_trades requires --emit_goal_scorecard and --goal_scores_per_path_csv"
        );
        anyhow::ensure!(
            args.sequencer.and_then(|t| t.sequencer()).is_some(),
            "opening trade comparisons require household tax settlement"
        );
        let bytes = std::fs::read(path).context("reading opening trades")?;
        let request: Request = serde_json::from_slice(&bytes).context("parsing opening trades")?;
        let risk_receipt = if let Some(path) = &args.security_risk {
            anyhow::ensure!(
                loaded
                    .authored
                    .accounts
                    .iter()
                    .flatten()
                    .all(|a| a.lots_file.is_none() || a.name == request.account),
                "security risk requires normalization of every lot-backed account; only the opening-trade account is supported"
            );
            let raw = std::fs::read(path).context("reading security risk model")?;
            let model: sim::security_risk::SecurityRiskModel = serde_json::from_slice(&raw)?;
            model.validate().map_err(anyhow::Error::msg)?;
            // Source checks travel with the retained calibration. Surface them
            // when the model is admitted, rather than burying stale constituent
            // warnings in JSON or logging once per simulated path.
            if let Some(warnings) = model.provenance.get("warnings").and_then(|v| v.as_array()) {
                for warning in warnings.iter().filter_map(|v| v.as_str()) {
                    eprintln!("WARN security_risk_source: {warning}");
                }
            }
            eprintln!(
                "WARN security_risk_market_proxy: VT follows the declared base equity return; residual blocks use an independent sampling stream, with no sector/country beta model"
            );
            for symbol in request.lots.iter().map(|l| &l.symbol).chain(
                request
                    .candidates
                    .iter()
                    .flat_map(|c| c.buys.iter().map(|b| &b.symbol)),
            ) {
                if domain::asset_class::AssetClass::classify_symbol(&domain::symbol::Symbol::new(
                    symbol,
                )) != domain::asset_class::AssetClass::Bond
                {
                    anyhow::ensure!(
                        model.securities.contains_key(symbol),
                        "security risk lacks opening symbol {symbol}"
                    );
                }
            }
            let receipt = serde_json::json!({"sha256":sha256_hex(&raw), "method":model.method,
                "calibrated_on":model.calibrated_on,"provenance":model.provenance});
            args.security_risk_model = Some(std::sync::Arc::new(model));
            Some(receipt)
        } else {
            None
        };
        let account = request.validate(&loaded)?;
        if let Some(arm) = &args.opening_arm {
            anyhow::ensure!(
                arm == "hold" || request.candidates.iter().any(|c| &c.id == arm),
                "unknown --opening_arm {arm}"
            );
        }
        let conditional_policies = args
            .conditional_policies
            .as_ref()
            .map(|path| {
                super::conditional_policies::BoundPolicies::load(
                    path,
                    &trials[0].params,
                    request.candidates.iter().map(|c| c.id.as_str()),
                    &resolve_market_spec(&args),
                )
            })
            .transpose()?;
        let hold = Candidate {
            id: "hold".into(),
            sales: vec![],
            buys: vec![],
            fees_usd: 0.0,
            cash_topup_usd: 0.0,
        };
        // Revalue the baseline from the same quote snapshot as every candidate.
        let prepared = super::opening_trades::batch::PreparedBatch::new_with_adopted_check(
            &request,
            &loaded.compiled.log,
            account,
            native_source.as_ref(),
            |log, opening| {
                // Check the marked adopted inventory before a candidate can
                // remove a lot requiring historical fund distributions.
                if let (Some(opening), Some(markets)) = (opening, &args.resolved_market_inputs) {
                    let at = super::opening_trades::date(request.as_of);
                    let book =
                        sim::opening_sales::initial_state(log, Some(at), Some(opening.clone()))?;
                    let accounts = plan_loader::retirement::bind_continuation(
                        &loaded.expanded,
                        log,
                        &loaded.compiled.members,
                    )?;
                    markets
                        .bind(&accounts, &book)?
                        .validate_opening_fund_history(&book, at)
                        .map_err(anyhow::Error::msg)?;
                }
                Ok(())
            },
        )?;
        let baseline = &prepared.arm("hold")?.log;
        args.kernel_eligible = false; // exact lots + normal native tax path
        args.compact_output = true;
        let prefix = args.goal_scores_per_path_csv.clone().unwrap();
        if let Some(dir) = &args.opening_audit_dir {
            std::fs::create_dir_all(dir)?;
        }
        let manifest = args
            .score_provenance
            .clone()
            .context("opening score manifest missing")?;
        let request_hash = sha256_hex(&bytes);
        let mut starting_facts = serde_json::to_value(&request)?;
        starting_facts.as_object_mut().unwrap().remove("candidates");
        let starting_facts_hash = sha256_hex(&serde_json::to_vec(&starting_facts)?);
        let household_inputs_hash = {
            let base = format!(
                "{}|{}",
                manifest["household"]["inputs_sha256"], starting_facts_hash
            );
            if let Some(custody) = &prepared.arm("hold")?.custody {
                // Historical currency costs are not present in the broker
                // dollar snapshot. A changed adopted tax book is a changed
                // household input, not merely a different proposed decision.
                sha256_hex(
                    format!("{base}|{}", custody.comparison_identity()?.adopted_sha256).as_bytes(),
                )
            } else {
                sha256_hex(base.as_bytes())
            }
        };
        args.reference_opening_facts = Some(starting_facts);
        let requested_validation = args.validate_only;
        let accounted_reference = trials[0]
            .params
            .get("accounted_reference")
            .map(|v| v.as_bool().context("accounted_reference must be boolean"))
            .transpose()?
            .unwrap_or(false);
        let phases = if (accounted_reference || native_source.is_some()) && !requested_validation {
            vec![true, false]
        } else {
            vec![requested_validation]
        };
        // Bind and validate every native reference before generating any of
        // the scored futures. This silent admission pass generates no worlds.
        for validate in phases {
            args.validate_only = validate;
            args.silent_validation = validate && !requested_validation;
            if !validate {
                args.pooled_openings = prepared.arm("hold")?.custody.clone();
                capture_trials(baseline, &mut args, &trials)?;
            }
            for candidate in std::iter::once(&hold).chain(request.candidates.iter()) {
                if args
                    .opening_arm
                    .as_ref()
                    .is_some_and(|id| id != &candidate.id)
                {
                    continue;
                }
                let arm = prepared.arm(&candidate.id)?;
                args.pooled_openings = arm.custody.clone();
                let mut trial = trials[0].clone();
                if let Some(policies) = &conditional_policies {
                    trial.params = policies.params(&candidate.id);
                }
                if let Some(dir) = &args.opening_audit_dir {
                    args.trace_csv = Some(dir.join(format!("trace.{}.csv", candidate.id)));
                    args.goal_dollars_per_path_csv =
                        Some(dir.join(format!("dollars.{}.csv", candidate.id)));
                }
                let output = if args.opening_arm.is_some() {
                    prefix.clone()
                } else {
                    prefix.with_file_name(format!(
                        "{}.{}.csv",
                        prefix
                            .file_stem()
                            .context("invalid score CSV prefix")?
                            .to_string_lossy(),
                        candidate.id
                    ))
                };
                args.goal_scores_per_path_csv = Some(output.clone());
                // A single-trajectory cache is admitted in a fresh temporary
                // directory on every read. Name its CSV relative to the output
                // artifact directory: scratch placement is not a new decision.
                // The actual writer still uses the caller's complete path.
                let receipt_csv = if args.opening_arm.is_some() {
                    Path::new(output.file_name().context("invalid opening score CSV")?)
                        .to_path_buf()
                } else {
                    output.clone()
                };
                let receipt = serde_json::json!({"id": candidate.id,
                "schema_version": 1, "request_sha256": request_hash,
                "source_revision": request.source_revision, "as_of": request.as_of,
                "intervention_sha256": sha256_hex(&serde_json::to_vec(&serde_json::json!({
                    "sales":candidate.sales,"buys":candidate.buys,"fees_usd":candidate.fees_usd,
                    "cash_topup_usd":candidate.cash_topup_usd}))?),
                "score_csv": receipt_csv, "candidate": candidate, "security_risk": risk_receipt,
                "original_acquisition_review":prepared.arm(&candidate.id)?.original_acquisition_review});
                args.opening_trade_receipt = Some(receipt.clone());
                let mut provenance = manifest.clone();
                if let Some(openings) = &args.pooled_openings {
                    provenance["decision"]["opening_custody"] = custody_manifest(openings)?;
                }
                if let Some(source) = &native_source {
                    provenance["decision"]["opening_cash_minimum_usd"] =
                        serde_json::json!(source.minimum_cash_usd.amount().to_string());
                }
                if let Some(policies) = &conditional_policies {
                    provenance["decision"]["params"] = trial.params.clone();
                    provenance["decision"]["joint_intervention"] =
                        policies.receipt(&candidate.id, &receipt)?;
                }
                provenance["decision"]["opening_trade"] = receipt;
                if let Some(risk) = &risk_receipt {
                    provenance["futures"]["security_risk"] = risk.clone();
                    provenance["compatibility"]["worlds"]["security_risk_sha256"] =
                        risk["sha256"].clone();
                }
                // A different marked opening snapshot is a different household input,
                // even when the source plan and the seed roster happen to match.
                provenance["household"]["inputs_sha256"] = serde_json::json!(household_inputs_hash);
                args.score_provenance = Some(provenance);
                let session = ScoreSession {
                    adopted_log: Some(baseline),
                    members: loaded.compiled.members.clone(),
                    prefs: build_preferences(&args, &loaded.expanded)?,
                    plan_log: &arm.log,
                    plan_schema: loaded.expanded.clone(),
                    initial_ca_loss_banks: initial_ca_loss_banks.clone(),
                    initial_us_carryover,
                };
                if let Some(dir) = &args.opening_audit_dir
                    && !args.silent_validation
                {
                    std::fs::write(
                        dir.join(format!("opening.{}.json", candidate.id)),
                        serde_json::to_vec_pretty(&request.audit(session.plan_log, account)?)?,
                    )?;
                }
                score_one(&session, &trial, &args)?;
            }
        }
        return Ok(());
    }

    let session = ScoreSession {
        adopted_log: None,
        members: loaded.compiled.members,
        prefs: build_preferences(&args, &loaded.expanded)?,
        plan_log: &loaded.compiled.log,
        plan_schema: loaded.expanded,
        initial_ca_loss_banks,
        initial_us_carryover,
    };

    // Serve mode: one trial JSON per stdin line; one result line out.
    if args.trial_serve {
        args.compact_output = true;
        let mut anchor: Option<(Vec<u64>, f64)> = None;
        let stdin = std::io::stdin();
        for line in std::io::BufRead::lines(stdin.lock()) {
            let line = line.context("reading trial line from stdin")?;
            if line.trim().is_empty() {
                continue;
            }
            let trial: TrialJson =
                serde_json::from_str(&line).context("parsing trial JSON line (serve mode)")?;
            match &anchor {
                None => {
                    capture_trials(session.plan_log, &mut args, std::slice::from_ref(&trial))?;
                    anchor = Some((trial.seeds.clone(), trial.tail_alpha));
                }
                Some((seeds, tail_alpha)) => {
                    anyhow::ensure!(
                        trial.seeds == *seeds && trial.tail_alpha == *tail_alpha,
                        "serve mode: every trial must share the first trial's seeds + \
                         tail_alpha (CRN contract; the capture is keyed to one seed set)"
                    );
                }
            }
            args.kernel_eligible = kernel_ok(&trial, &args);
            score_one(&session, &trial, &args)?;
        }
        return Ok(());
    }

    if args.trial_batch.is_some() {
        args.compact_output = true;
        capture_trials(session.plan_log, &mut args, &trials)?;
    }
    for trial in &trials {
        args.kernel_eligible = kernel_ok(trial, &args);
        score_one(&session, trial, &args)?;
    }
    Ok(())
}

/// Wire the constructed strategy into an `MCRunner`, run the
/// experiment, emit `PolicyScore` JSON to stdout. Generic over
/// `Strategy` so the dispatch above is the only branch.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_with_strategy<St: Strategy + StrategySeams + Sync>(
    strategy: St,
    horizon_months: u32,
    plan_log: &EventLog,
    trial: &TrialJson,
    args: &ScoreArgs,
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    // ADR 0061: months at which the runner emits a `BalanceObserved` snapshot
    // so scoring can read net worth at the Oct-2040 checkpoint. Empty = no
    // snapshot (pre-tax goldens stay byte-identical).
    snapshot_months: &[u32],
    // ADR 0076 goal stack (priority order). Empty unless the plan declares
    // `goals:` and `--emit_goal_scorecard` is set.
    goal_specs: &[plan_loader::schema::GoalSpec],
) -> anyhow::Result<()> {
    let horizon_start = plan_log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .ok_or_else(|| anyhow::anyhow!("plan log is empty"))?;
    let turns = monthly_turns(horizon_start, horizon_months);

    // Tax-aware path (v2.x, merrillfront-9zk.56): when the resolved tax mode is
    // tax-on (`proportional`/`tax-aware`, from the plan `tax:` key or a
    // `--sequencer` override), run the experiment through a
    // tax-settlement-enabled rewriter chain built from the REAL multi-account
    // household (projected from the plan log). `TaxMode::Off` falls through to
    // the pre-tax path below, which is left completely unchanged so its goldens
    // stay byte-identical. `.sequencer()` is `None` exactly for `Off`, so the
    // tax path only ever receives a real `SequencerKind`.
    if let Some(kind) = args
        .sequencer
        .expect("tax mode resolved in run()")
        .sequencer()
    {
        return run_with_strategy_tax_aware(
            strategy,
            kind,
            &turns,
            horizon_start,
            plan_log,
            trial,
            args,
            initial_ca_loss_banks,
            initial_us_carryover,
            snapshot_months,
            goal_specs,
        );
    }

    // The monthly profile (merrillfront-zyvj) is wired on the tax-aware path
    // only — it needs the per-path `PathResult`/`SimView` seam that
    // `run_experiment_with_rewriter` exposes; the pre-tax `run_experiment_with_paths`
    // has no such hook. Fail loudly rather than silently emit nothing.
    if args.emit_monthly_profile || args.emit_spending_null.is_some() {
        anyhow::bail!(
            "--emit_monthly_profile / --emit_spending_null require a tax mode (set \
             `tax: tax-aware` in the plan or pass `--sequencer tax-aware`); the per-path \
             profile is only wired on the tax-aware scoring path"
        );
    }
    if args.emit_goal_scorecard || args.emit_goal_spending_null.is_some() {
        anyhow::bail!(
            "--emit_goal_scorecard / --emit_goal_spending_null require a tax mode (set \
             `tax: tax-aware` in the plan or pass `--sequencer tax-aware`); the goal \
             waterfall reads tax-correct realized flexible spending, only wired on the \
             tax-aware scoring path"
        );
    }

    let initial_portfolio = PortfolioState::new(
        args.initial_wealth
            .expect("pre-tax path: --initial_wealth presence validated in run()"),
        args.initial_stock_allocation,
    );

    // Kernel fast path (ADR 0073, bead ve50): batch mode + an eligible base
    // strategy runs log-free against the shared capture. Same PolicyScore
    // by the kernel parity gate; the batch equivalence test in
    // cli/tests/score_batch.rs holds this end-to-end.
    if args.kernel_eligible {
        let replay = args
            .batch_replay
            .as_ref()
            .expect("kernel_eligible implies batch_replay");
        let drivers: Vec<&sim::FrozenDriver> = trial
            .seeds
            .iter()
            .map(|s| {
                replay
                    .driver(*s)
                    .expect("batch capture covers every trial seed")
            })
            .collect();
        let kernel = sim::KernelRunner::new(strategy, turns, initial_portfolio)
            .with_rebalance_policy(args.rebalance_band, args.rebalance_cadence_months)
            .with_snapshot_months(snapshot_months.iter().copied())
            .with_tax_fx_pinned(matches!(args.fx_risk, Some(FxRisk::SpendingOnly)))
            .with_cash_buffer(
                args.cash_buffer_target.unwrap_or(0.0),
                args.cash_buffer_currency,
            );
        let (policy_score, per_path) =
            scoring::run_experiment_kernel(&kernel, plan_log, &drivers, trial.tail_alpha);
        use std::io::Write;
        let stdout = std::io::stdout();
        let mut handle = stdout.lock();
        if args.emit_per_path {
            let combined = score_envelope(&policy_score, &per_path, None, args);
            write_json(&mut handle, &combined, args.compact_output)?;
        } else {
            write_json(&mut handle, &policy_score, args.compact_output)?;
        }
        writeln!(handle)?;
        return Ok(());
    }

    let chain = chain_for(args, horizon_start, trial)?;
    let runner = MCRunner::with_strategy_and_portfolio(chain, strategy, turns, initial_portfolio)
        .with_rebalance_policy(args.rebalance_band, args.rebalance_cadence_months)
        .with_withdrawal_sourcing(args.withdrawal_sourcing.into())
        .with_snapshot_months(snapshot_months.iter().copied())
        .with_tax_fx_pinned(matches!(args.fx_risk, Some(FxRisk::SpendingOnly)))
        .with_cash_buffer(
            args.cash_buffer_target.unwrap_or(0.0),
            args.cash_buffer_currency,
        );

    use std::io::Write;
    let stdout = std::io::stdout();
    let mut handle = stdout.lock();

    if args.emit_per_path {
        let (policy_score, per_path) =
            run_experiment_with_paths(&runner, plan_log, &trial.seeds, trial.tail_alpha);
        let combined = score_envelope(&policy_score, &per_path, None, args);
        write_json(&mut handle, &combined, args.compact_output)?;
    } else {
        let policy_score = run_experiment(&runner, plan_log, &trial.seeds, trial.tail_alpha);
        write_json(&mut handle, &policy_score, args.compact_output)?;
    }
    writeln!(handle)?;
    Ok(())
}

/// Number of trial seeds used for the ADR 0080 expected-investment-tax
/// estimation pass. E[tax/month] is a smooth quantity, so a subset suffices;
/// the full trial seed set is used for the scored run.
const EXPECTED_TAX_EST_SEEDS: usize = 256;

/// ADR 0080: estimate the per-month expected investment tax and inject it into
/// the strategy's expected-wealth anchor.
///
/// Runs a cheap preliminary MC (the SAME tax-aware rewriter chain, CRN seeds, a
/// seed subset) on the tax-free-anchor strategy, then sums each path's
/// settlement `TaxPaid` events per month-from-now. Post-0079 those events ARE
/// the investment-tax remainder (earned-income tax is withheld at source and
/// never debits the portfolio), so their per-month mean is exactly the bill the
/// anchor must expect. The strategy is recovered from the estimation runner
/// (`into_strategy`, so no `St: Clone`) and the series injected.
///
/// This is a one-iteration fixed point: the estimate is taken under the
/// tax-free-anchor spending policy, while the scored run uses the netted anchor
/// (whose slightly different spending shifts realized tax). The gap is the same
/// single-trajectory approximation TPAW already makes for its anchor (ADR 0080).
#[allow(clippy::too_many_arguments)]
fn estimate_and_inject_expected_tax<St: Strategy + StrategySeams + Sync>(
    strategy: St,
    plan_log: &EventLog,
    turns: &[Timestamp],
    horizon_start: Timestamp,
    trial: &TrialJson,
    args: &ScoreArgs,
    account_types: &BTreeMap<AccountId, AccountType>,
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    withholding: &BTreeMap<i32, f64>,
    kind: SequencerKind,
    tax_fx_pinned: bool,
) -> anyhow::Result<St> {
    use rust_decimal::prelude::ToPrimitive;
    let horizon_n = turns.len();
    let hs_year = horizon_start.year();
    let hs_month = horizon_start.month() as i32;

    // Preliminary runner: a fresh chain (the scored path builds its own), the
    // tax-free-anchor strategy, withholding wired so the captured tax is the
    // post-0079 investment remainder.
    let est_chain = chain_for(args, horizon_start, trial)?;
    let mut est_runner =
        MCRunner::with_strategy_from_log(est_chain, strategy, turns.to_vec(), plan_log)
            .context("building expected-tax estimation runner")?
            .with_rebalance_policy(args.rebalance_band, args.rebalance_cadence_months)
            .with_withdrawal_sourcing(args.withdrawal_sourcing.into())
            .with_withholding_rates(withholding.clone())
            // ADR 0087: estimate the expected tax against the same buffered
            // routing the scored run uses. Default 0.0 ⇒ byte-identical.
            .with_tax_fx_pinned(matches!(args.fx_risk, Some(FxRisk::SpendingOnly)))
            .with_cash_buffer(
                args.cash_buffer_target.unwrap_or(0.0),
                args.cash_buffer_currency,
            );
    // ADR 0098 inc5a: the expected-tax anchor must see the same foreign-dividend
    // tax drag the scored run does, so the GlobalDeveloped deck family enables
    // emission here too (no-op / byte-identical on V7).
    if deck_emits_foreign_dividends(args) {
        est_runner = est_runner.with_foreign_dividend_emission();
    }

    // Fresh rewriter factory (its own clones; the scored path has another).
    let est_make_rewriter = tax_rewriter_factory(
        kind,
        account_types.clone(),
        initial_ca_loss_banks.clone(),
        initial_us_carryover,
        tax_fx_pinned,
        withholding.clone(),
        TaxRewriterPolicy::default(),
    );

    // Per-path extractor: sum settlement `TaxPaid` (USD) into per-MFN buckets.
    let extract_tax_by_mfn = move |result: &sim::runner::PathResult| -> Vec<f64> {
        let mut tax = vec![0.0_f64; horizon_n];
        for env in result.log.iter() {
            if !env.variant.starts_with("CashflowEvent::TaxPaid") {
                continue;
            }
            if let Ok(cashflow::CashflowEvent::TaxPaid {
                amount, paid_at, ..
            }) = cashflow::codec::decode(env)
            {
                let m = (paid_at.year() - hs_year) * 12 + (paid_at.month() as i32 - hs_month);
                if m >= 0 && (m as usize) < horizon_n {
                    tax[m as usize] += amount.amount().to_f64().unwrap_or(0.0);
                }
            }
        }
        tax
    };

    let est_seeds = &trial.seeds[..trial.seeds.len().min(EXPECTED_TAX_EST_SEEDS)];
    let (_ps, _per_path, per_path_tax): (_, _, Vec<Vec<f64>>) = run_experiment_with_rewriter(
        &est_runner,
        plan_log,
        est_seeds,
        trial.tail_alpha,
        est_make_rewriter,
        extract_tax_by_mfn,
    );

    // Mean across paths → E[investment tax per month].
    let n = per_path_tax.len().max(1) as f64;
    let mut series = vec![0.0_f64; horizon_n];
    for pt in &per_path_tax {
        for (m, v) in pt.iter().enumerate() {
            series[m] += *v;
        }
    }
    for v in series.iter_mut() {
        *v /= n;
    }
    eprintln!(
        "expected_tax_anchor: estimated E[investment tax] over {} paths, \
         lifetime mean ${:.0}",
        per_path_tax.len(),
        series.iter().sum::<f64>()
    );

    Ok(est_runner
        .into_strategy()
        .with_expected_investment_tax(series))
}

/// Settled-years set = the years a JANUARY turn in the horizon settles
/// (the previous year — 72xo). This mirrors `TaxSettlementRewriter`'s
/// boundary semantic (`settled_year`) exactly: the rewriter only debits
/// year Y on the following January turn, so the report must only settle
/// those same years. A horizon's final partial year (no following
/// January) is settled by neither side unless the path ends in a last
/// death (the terminal settlement, which `path_tax_totals` mirrors) —
/// reported tax == paid tax.
fn settled_years(turns: &[Timestamp]) -> Vec<i32> {
    let mut ys: Vec<i32> = turns
        .iter()
        .filter_map(|t| tax_optimize::settled_year(*t))
        .collect();
    ys.sort_unstable();
    ys.dedup();
    ys
}

/// The sampler chain a scoring run draws from: batch mode replays the shared
/// capture (no re-sampling — sampling reused across trials); single-trial mode
/// builds the live chain — pure delegation, byte-identical (bead ve50).
fn chain_for(
    args: &ScoreArgs,
    horizon_start: Timestamp,
    trial: &TrialJson,
) -> anyhow::Result<sim::DriverOrLive<JointMCSamplerChain>> {
    let opening = opening_currency(trial)?;
    if args.batch_replay.is_some() {
        anyhow::ensure!(
            args.batch_opening_cad_to_usd == opening,
            "captured worlds use a different opening currency contract"
        );
    }
    Ok(match &args.batch_replay {
        Some(replay) => sim::DriverOrLive::Replay(replay.clone()),
        None => sim::DriverOrLive::Live(build_joint_mc_chain(
            horizon_start,
            args.mortality_table.as_deref(),
            args.unemployment.expect("hazard toggle resolved in run()"),
            args.disability.expect("hazard toggle resolved in run()"),
            args.fx_risk.expect("hazard toggle resolved in run()"),
            args.equity_real_drift,
            args.house_real_drift,
            args.forced_move_annual_prob,
            args.block_size,
            resolve_market_spec(args),
            opening,
        )?),
    })
}

/// Apply the tax-aware path's construction-time strategy adjustments, in the
/// order the scored run depends on:
///
/// 1. ADR 0091 (goal-set monotonicity): split the flexible schedule into
///    priority tranches (senior-first + a catch-all for goal-unbound flex) and
///    hand them to the strategy. The `Goals` flexible withdrawal then fills
///    the affordable budget in strict priority order, so deleting a junior goal
///    cannot starve a senior one. Path-independent; built once from the
///    construction-time cashflow over the SAME window the strategy's aggregate
///    flexible schedule used (so the tranches sum to it). Injected BEFORE the
///    expected-tax-anchor estimation so that preliminary MC sees the same
///    (goal-aware) withdrawals the scored run will. No goals (frictionless / no
///    `goals:` stack) ⇒ empty ⇒ the dial stays goal-blind, byte-identical.
/// 2. ADR 0080: net the TPAW expected-wealth anchor by the expected
///    investment-tax bill (opt-in `--expected_tax_anchor`). A no-op for
///    strategies without a tax-aware anchor. NOTE: the kernel-eligible branch
///    returns before this point, so the kernel path does not yet net its anchor
///    (follow-up — same status as the kernel withholding gap).
/// 3. ADR 0081 D1: decouple TPAW's discretionary spend-down horizon from the
///    sim horizon by amortizing it over the household's expected lifespan. The
///    horizon is path-independent (mortality table + member dob/sex), computed
///    once and injected like the withholding table. No-op for strategies
///    without a separate spending horizon. `None` (no members / no mortality)
///    ⇒ unchanged.
#[allow(clippy::too_many_arguments)]
fn prepare_tax_aware_strategy<St: Strategy + StrategySeams + Sync>(
    strategy: St,
    kind: SequencerKind,
    turns: &[Timestamp],
    horizon_start: Timestamp,
    plan_log: &EventLog,
    trial: &TrialJson,
    args: &ScoreArgs,
    account_types: &BTreeMap<AccountId, AccountType>,
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    withholding: &BTreeMap<i32, f64>,
    tax_fx_pinned: bool,
    goal_specs: &[plan_loader::schema::GoalSpec],
) -> anyhow::Result<St> {
    let strategy = if goal_specs.is_empty() {
        strategy
    } else {
        use cashflow::schedule::YearMonth;
        use cashflow::view::MfnWindow;
        use cashflow::{CashflowState, CashflowView};
        let cf_state = CashflowState::from_log(plan_log);
        let cf_view = CashflowView::new(&cf_state);
        let start_date = horizon_start.date();
        let window_origin = YearMonth::new(start_date.year(), start_date.month())
            .expect("horizon start year/month form a valid YearMonth");
        let window = MfnWindow::from_origin(window_origin, turns.len());
        let goal_plans = scoring::goal_plans_from_specs(goal_specs);
        let demand =
            scoring::planned_flex_demand_by_priority(&cf_view, plan_log, window, &goal_plans);
        strategy.with_flex_priority(demand)
    };
    let strategy = if args.expected_tax_anchor && strategy.uses_tax_aware_anchor() {
        estimate_and_inject_expected_tax(
            strategy,
            plan_log,
            turns,
            horizon_start,
            trial,
            args,
            account_types,
            initial_ca_loss_banks,
            initial_us_carryover,
            withholding,
            kind,
            tax_fx_pinned,
        )?
    } else {
        strategy
    };
    Ok(if args.realistic_spending_horizon {
        match MortalitySampler::load_default(SamplerId("planning-horizon".into()))
            .ok()
            .and_then(|s| sim::horizon::expected_lifespan_months(plan_log, &s, turns.len() as u32))
        {
            Some(h) => strategy.with_spending_planning_horizon(h as usize),
            None => strategy,
        }
    } else {
        strategy
    })
}

/// Tax-aware scoring path (v2.x, merrillfront-9zk.56).
///
/// Builds the runner from the REAL multi-account household projected from
/// `plan_log` (`with_strategy_from_log` — required so tax-aware sequencing
/// can reason across account types; `--initial_wealth` is rejected by run()
/// before this path is reached). Runs the MC experiment through a fresh-per-path
/// `ChainedRewriter(SequencerRewriter, TaxSettlementRewriter)` and a tax
/// extractor that re-folds each path's `CashflowEvent`s into a per-year
/// US/CA settlement, then emits the combined JSON.
#[allow(clippy::too_many_arguments)]
fn run_with_strategy_tax_aware<St: Strategy + StrategySeams + Sync>(
    strategy: St,
    kind: SequencerKind,
    turns: &[Timestamp],
    horizon_start: Timestamp,
    plan_log: &EventLog,
    trial: &TrialJson,
    args: &ScoreArgs,
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    snapshot_months: &[u32],
    // ADR 0076 goal stack (priority order); only read when
    // `--emit_goal_scorecard` is set.
    goal_specs: &[plan_loader::schema::GoalSpec],
) -> anyhow::Result<()> {
    let setup = HouseholdRunnerSetup::new(
        &strategy,
        kind,
        horizon_start,
        plan_log,
        trial,
        args,
        initial_ca_loss_banks,
        initial_us_carryover,
    )?;
    let years = settled_years(turns);
    let make_rewriter = setup.rewriter_factory();
    let report_policy = setup.report_policy();
    let report_policy = report_policy.as_ref();

    // Kernel fast path (ADR 0073, kernel v2c): a batch/serve trial on an
    // eligible base strategy runs the full-fidelity kernel loop
    // (`KernelRunner::run_path_with_rewriter`) against the shared capture —
    // same rewriter chain, same per-path `path_tax_totals` extraction; the
    // kernel's synthesized log is tax-complete by the v2 contract. Parity:
    // tax-optimize/tests/kernel_tax_parity.rs; end-to-end equivalence:
    // cli/tests/score_batch.rs (batch/serve == single live-oracle JSON).
    // `--emit_monthly_profile` trials are excluded by `kernel_ok` (the
    // profile extractor is wired oracle-side).
    if args.kernel_eligible {
        let replay = args
            .batch_replay
            .as_ref()
            .expect("kernel_eligible implies batch_replay");
        let drivers: Vec<&sim::FrozenDriver> = trial
            .seeds
            .iter()
            .map(|s| {
                replay
                    .driver(*s)
                    .expect("batch capture covers every trial seed")
            })
            .collect();
        // The SAME projections `with_strategy_from_log` performs below.
        let holdings = events::project(plan_log, &portfolio::HoldingsProjection, None)
            .context("projecting holdings for kernel tax path")?;
        let initial_portfolio =
            sim::PortfolioState::from_holdings_with_accounts(&holdings, &setup.accounts);
        let mut kernel = sim::KernelRunner::new(strategy, turns.to_vec(), initial_portfolio)
            .with_rebalance_policy(args.rebalance_band, args.rebalance_cadence_months)
            .with_snapshot_months(snapshot_months.iter().copied())
            // ADR 0079: net income in the kernel's per-turn views too, so the
            // kernel↔oracle score-parity gate holds (same withholding both sides).
            .with_withholding_rates(setup.withholding.clone())
            // ADR 0087: cash buffer (kernel side; shares fold/realize/settlement
            // with the oracle). Default 0.0 ⇒ no buffer ⇒ byte-identical.
            .with_tax_fx_pinned(matches!(args.fx_risk, Some(FxRisk::SpendingOnly)))
            .with_cash_buffer(
                args.cash_buffer_target.unwrap_or(0.0),
                args.cash_buffer_currency,
            );
        // Overlay compositions (kernel v2d): open the Trade / ExogenousCredit /
        // RegisterCashflowStream seams + lots-bearing views. Base strategies
        // keep the cheap lots-stripped views.
        if registry::STRATEGIES.iter().any(|e| {
            e.name == trial.strategy.as_str() && e.kernel == registry::KernelEligibility::Overlay
        }) {
            kernel = kernel.with_overlay_seams();
        }
        let extract_banks = initial_ca_loss_banks.clone();
        let extract = move |result: &sim::runner::PathResult| -> (f64, f64, f64) {
            path_tax_totals(&result.log, &years, &extract_banks, initial_us_carryover)
        };
        let (policy_score, per_path, extras) = scoring::run_experiment_kernel_with_rewriter(
            &kernel,
            plan_log,
            &drivers,
            trial.tail_alpha,
            make_rewriter,
            extract,
        );
        return emit_tax_output(policy_score, &per_path, &extras, kind, args);
    }

    let chain = chain_for(args, horizon_start, trial)?;
    // THROWAWAY trace diagnostic: when --trace_csv is set, observe the
    // portfolio balance at EVERY month (not just the Oct-2040 checkpoint) so
    // the per-month CSV can read `net_worth_at_snapshot(m)` for all m. Behind
    // the flag; the normal scoring path keeps the single-snapshot list.
    let trace_snapshot_months: Vec<u32> = if args.trace_csv.is_some() {
        (0..turns.len() as u32).collect()
    } else {
        snapshot_months.to_vec()
    };
    let strategy = prepare_tax_aware_strategy(
        strategy,
        kind,
        turns,
        horizon_start,
        plan_log,
        trial,
        args,
        &setup.account_types,
        initial_ca_loss_banks,
        initial_us_carryover,
        &setup.withholding,
        setup.tax_fx_pinned,
        goal_specs,
    )?;
    let runner = setup.runner(chain, strategy, turns, &trace_snapshot_months)?;

    // ---- COMBINED ARM: one experiment, several artifacts --------------------
    //
    // The single-artifact arms below each run the FULL experiment and each
    // rebuild every completed path's `SimView`, differing only in how they fold
    // it. They early-return because `make_rewriter` is moved into
    // `run_experiment_with_rewriter`, so historically asking for two artifacts
    // meant running the simulation twice — which is exactly what
    // `tools/plan-viewer/rebuild_pinned.sh` does for every world (a goal-
    // scorecard pass, then a trace pass over the identical chain/seeds/
    // strategy). Measured on the real plan at 128 paths: 4.22s + 9.37s = 13.60s
    // split, versus ~9.37s merged — the second simulation was pure waste.
    //
    // This arm fires ONLY when a goal scorecard is requested alongside a
    // trace/profile artifact. With one artifact requested the arms below are
    // reached unchanged, so every existing invocation stays byte-identical
    // (the score-golden suite is the lock).
    //
    // Note it also fixes a silent-drop bug: passing `--emit_goal_scorecard`
    // together with `--trace_csv` used to take the trace arm and discard the
    // scorecard without a word.
    let resource_settings = (args.opening_trades.is_some() || args.emit_household_resources)
        .then(|| super::resource_policy::settings(&trial.strategy, &trial.params))
        .transpose()?;
    let housing_catalogue = if resource_settings.is_some() {
        super::resource_policy::housing_catalogue(&trial.strategy, &trial.params)?
    } else {
        None
    };
    let housing_catalogue_ref = housing_catalogue.as_deref();
    let wants_trace = args.trace_csv.is_some();
    let wants_profile = args.emit_monthly_profile || args.emit_spending_null.is_some();
    let wants_goal_null = args.emit_goal_spending_null.is_some();
    // Nominal Plan/Check must retain execution-tax evidence even without a
    // monthly profile. Use this same extraction/export path for both shapes.
    if args.emit_goal_scorecard && (wants_trace || wants_profile || setup.accounting.is_some()) {
        let goal_plans = scoring::goal_plans_from_specs(goal_specs);
        if goal_plans.is_empty() {
            anyhow::bail!("--emit_goal_scorecard set but the plan declares no `goals:` stack");
        }
        let runner_ref = &runner;
        let goal_plans_ref = &goal_plans;
        let export_tax_status = setup.accounting.is_some();

        /// One path's contribution to every requested artifact, folded from a
        /// SINGLE `SimView` rebuild. Unrequested parts stay empty/`None` so the
        /// per-path payload never carries artifacts nobody asked for.
        struct CombinedRow {
            annual_tax: Vec<serde_json::Value>,
            canadian_finalization: sim::portfolio_state::CanadianFinalizationStatus,
            canadian_finalization_blocker:
                Result<Option<sim::portfolio_state::CanadianFinalizationBlocker>, &'static str>,
            // Serialize immutable records once. A Value tree for a lifetime's
            // dispositions, followed by cloning it into the report, costs far
            // more memory than the actual JSON. RawValue retains every record.
            canadian_finalization_records: Option<Box<serde_json::value::RawValue>>,
            canadian_property_blockers:
                Result<Vec<sim::portfolio_state::CanadianPropertyBlocker>, &'static str>,
            canadian_tax_assumptions: Vec<sim::portfolio_state::CanadianTaxAssumption>,
            unresolved_inherited_losses: Vec<sim::portfolio_state::InheritedLossWindow>,
            closed_inherited_losses: Vec<sim::portfolio_state::InheritedLossWindow>,
            us_replacement: sim::portfolio_state::UsReplacementStatus,
            resources: Option<anyhow::Result<scoring::trade_value::Observation>>,
            trace: Vec<TraceRow>,
            profile: Option<scoring::MonthlyProfile>,
            scores: Vec<f64>,
            dollars: Vec<(f64, f64)>,
            /// Year-preserving funding for `--emit_goal_spending_null`, with the
            /// path's lived-month cap (the survivor-coverage gate the aggregator
            /// applies). `None` unless the null was asked for.
            funding_by_year: Option<(u32, Vec<Vec<scoring::GoalYearFunding>>)>,
        }

        let extract_combined = move |result: &sim::runner::PathResult,
                                     report: Option<
            &tax_optimize::nominal_report::NominalPathReport,
        >|
              -> CombinedRow {
            let mut annual_tax = Vec::new();
            if args.opening_audit_dir.is_some() {
                if let Some(report) = report {
                    annual_tax = super::conditional_accounting::annual_rows(report);
                } else {
                    tax_optimize::path_tax_totals_observed(
                        &result.log,
                        &years,
                        initial_ca_loss_banks,
                        initial_us_carryover,
                        |year, us, ca, ftc, threader| {
                            let (banks, carry) = threader.loss_state();
                            annual_tax.push(serde_json::json!({"year":year,
                            "us_remaining_usd":us.amount().to_string(), "ca_remaining_usd":ca.amount().to_string(),
                            "ftc_usd":ftc.amount().to_string(),
                            "us_short_term_carry_usd":carry.short_term().amount().to_string(),
                            "us_long_term_carry_usd":carry.long_term().amount().to_string(),
                            "ca_allowable_loss_banks_cad":banks.iter().map(|(member,bank)|
                                (member.to_string(),bank.balance().amount().to_string())).collect::<BTreeMap<_,_>>()
                        }));
                        },
                    );
                }
            }
            let mut scratch = sim::runner::CompletedPathScratch::new();
            // The rebuild the separate passes each paid for; now paid once.
            let view = runner_ref.view_for_completed_path(result, &mut scratch);
            let trace = if wants_trace {
                trace_rows_from_view(&view)
            } else {
                Vec::new()
            };
            let profile = wants_profile.then(|| scoring::monthly_profile_from_view(&view));
            // Identical to the scorecard arm's extractor: one waterfall pass
            // yields both the native scores and the (funded, planned) dollars.
            let cap = scoring::lived_months(&view);
            let evidence = scoring::goal_evidence_for_path(&view, goal_plans_ref, cap);
            let scores = evidence.scores;
            let dollars = evidence.funded_planned;
            // The spending null needs the SAME waterfall kept per calendar year
            // rather than summed. Folded here so it rides the one `SimView`
            // rebuild: emitting it used to require its own full re-simulation.
            let funding_by_year = wants_goal_null.then(|| (cap, evidence.years.clone()));
            let resources = resource_settings.map(|settings| {
                scoring::trade_value::observe(&view, settings.rho, &dollars, &scores).map(|o| {
                    o.with_goal_years(goal_plans_ref, evidence.years)
                        .with_housing_quality(&view, housing_catalogue_ref)
                })
            });
            CombinedRow {
                resources,
                annual_tax,
                canadian_finalization: result.portfolio_state.canadian_finalization_status(),
                us_replacement: result.portfolio_state.us_replacement_status(),
                closed_inherited_losses: result.portfolio_state.closed_inherited_losses().to_vec(),
                unresolved_inherited_losses: result
                    .portfolio_state
                    .unresolved_inherited_losses()
                    .to_vec(),
                canadian_tax_assumptions: result
                    .portfolio_state
                    .canadian_tax_assumptions()
                    .cloned()
                    .collect(),
                canadian_finalization_blocker: if export_tax_status
                    || args.opening_audit_dir.is_some()
                {
                    result.portfolio_state.canadian_finalization_blocker(
                        args.canadian_loss_policy
                            .as_deref()
                            .map(|p| p as &dyn sim::portfolio_state::CanadianLossPolicy),
                    )
                } else {
                    Ok(None)
                },
                canadian_finalization_records: if args.opening_audit_dir.is_some() {
                    struct Records<'a>(&'a sim::portfolio_state::PortfolioState);
                    impl serde::Serialize for Records<'_> {
                        fn serialize<S: serde::Serializer>(
                            &self,
                            serializer: S,
                        ) -> Result<S::Ok, S::Error> {
                            serializer.collect_seq(self.0.canadian_finalization_records())
                        }
                    }
                    Some(
                        serde_json::value::to_raw_value(&Records(&result.portfolio_state))
                            .expect("native finalization records serialize"),
                    )
                } else {
                    None
                },
                canadian_property_blockers: if args.opening_audit_dir.is_some() {
                    result.portfolio_state.canadian_property_blockers(
                        args.canadian_loss_policy
                            .as_deref()
                            .map(|p| p as &dyn sim::portfolio_state::CanadianLossPolicy),
                    )
                } else {
                    Ok(Vec::new())
                },
                trace,
                profile,
                scores,
                dollars,
                funding_by_year,
            }
        };

        let (policy_score, per_path, rows) = super::conditional_accounting::run(
            &runner,
            plan_log,
            &trial.seeds,
            trial.tail_alpha,
            make_rewriter,
            extract_combined,
            report_policy,
        );

        // Split the per-path payload into the shapes each writer wants. Moves
        // rather than clones — `TraceRow` is deliberately not `Clone`, and a
        // full-horizon trace over 512 paths is the largest thing here.
        let mut all_rows: Vec<Vec<TraceRow>> = Vec::with_capacity(rows.len());
        // Policy-only Plan/Check runs need the same uncertainty evidence as
        // trade comparisons. Keep it in their sealed score output even when a
        // full event/annual-tax audit was not requested.
        let execution_tax_status = trial
            .seeds
            .iter()
            .zip(&rows)
            .map(|(seed, row)| -> anyhow::Result<_> {
                let blocker = row
                    .canadian_finalization_blocker
                    .as_ref()
                    .map_err(|e| anyhow::anyhow!(*e))?;
                Ok(serde_json::json!({"seed":seed,
                "canadian_finalization":row.canadian_finalization,
                "canadian_finalization_blocker":blocker,
                "canadian_tax_assumptions":row.canadian_tax_assumptions,
                "unresolved_inherited_losses":row.unresolved_inherited_losses,
                "closed_inherited_losses":row.closed_inherited_losses,
                "us_replacement":row.us_replacement}))
            })
            .collect::<anyhow::Result<Vec<_>>>()?;
        if let Some(dir) = &args.opening_audit_dir {
            #[derive(serde::Serialize)]
            struct TaxAuditRow<'a> {
                #[serde(flatten)]
                status: &'a serde_json::Value,
                years: &'a [serde_json::Value],
                canadian_finalization_records: &'a serde_json::value::RawValue,
                canadian_property_blockers: &'a [sim::portfolio_state::CanadianPropertyBlocker],
            }
            let candidate = args.opening_trade_receipt.as_ref().unwrap()["id"]
                .as_str()
                .unwrap();
            let report: Vec<_> = execution_tax_status
                .iter()
                .zip(&rows)
                .map(|(status, row)| -> anyhow::Result<_> {
                    Ok(TaxAuditRow {
                        status,
                        years: &row.annual_tax,
                        canadian_finalization_records: row
                            .canadian_finalization_records
                            .as_deref()
                            .expect("audit records were requested"),
                        canadian_property_blockers: row
                            .canadian_property_blockers
                            .as_ref()
                            .map_err(|e| anyhow::anyhow!(*e))?,
                    })
                })
                .collect::<anyhow::Result<_>>()?;
            let mut writer = std::io::BufWriter::new(std::fs::File::create(
                dir.join(format!("tax.{candidate}.json")),
            )?);
            serde_json::to_writer(&mut writer, &report)?;
            std::io::Write::flush(&mut writer)?;
        }
        let mut profiles: Vec<scoring::MonthlyProfile> = Vec::with_capacity(rows.len());
        let mut score_rows: Vec<Vec<f64>> = Vec::with_capacity(rows.len());
        let mut dollar_rows: Vec<Vec<(f64, f64)>> = Vec::with_capacity(rows.len());
        let mut goal_funding: Vec<scoring::PathGoalFunding> = Vec::with_capacity(rows.len());
        let mut resource_rows = Vec::new();
        for r in rows {
            if let Some(o) = r.resources {
                resource_rows.push(o?);
            }
            all_rows.push(r.trace);
            if let Some(p) = r.profile {
                profiles.push(p);
            }
            score_rows.push(r.scores);
            dollar_rows.push(r.dollars);
            if let Some((cap, goals)) = r.funding_by_year {
                goal_funding.push(scoring::PathGoalFunding { cap, goals });
            }
        }

        // The goal spending null, from the SAME simulation. Before this, the
        // standalone arm below owned the only emission path and this arm returned
        // without reaching it — so `--emit_goal_spending_null` combined with
        // `--emit_goal_scorecard` + `--trace_csv` (exactly what the afford sweep
        // passes) was accepted, ran, and silently wrote nothing. Same class of
        // bug this arm's header claims to have fixed for the scorecard.
        if let Some(null_path) = &args.emit_goal_spending_null {
            let goals =
                scoring::aggregate_goal_spending_null(goal_plans_ref, &goal_funding, horizon_start);
            let n_goals = goals.len();
            let json = serde_json::json!({
                "meta": { "n_paths": trial.seeds.len() },
                "goals": goals,
            });
            let f = std::fs::File::create(null_path)
                .with_context(|| format!("creating {}", null_path.display()))?;
            serde_json::to_writer(std::io::BufWriter::new(f), &json)
                .with_context(|| format!("writing {}", null_path.display()))?;
            eprintln!(
                "emit_goal_spending_null: wrote {n_goals} goal(s) to {}",
                null_path.display()
            );
        }

        if let Some(trace_path) = args.trace_csv.clone() {
            write_trace_csv(&trace_path, &per_path, &all_rows)?;
            eprintln!(
                "trace_csv: wrote {} path(s) to {}",
                all_rows.len(),
                trace_path.display()
            );
        }

        // Profile aggregation, verbatim from the `emit_monthly_profile` arm.
        let profile_rows = if wants_profile {
            if let Some(null_path) = &args.emit_spending_null {
                let years = scoring::aggregate_spending_null(&profiles, horizon_start);
                let n_years = years.len();
                let json = serde_json::json!({
                    "meta": { "bucket": "flex", "n_paths": trial.seeds.len() },
                    "years": years,
                });
                let f = std::fs::File::create(null_path).with_context(|| {
                    format!("creating spending-null JSON {}", null_path.display())
                })?;
                serde_json::to_writer(std::io::BufWriter::new(f), &json)?;
                eprintln!(
                    "emit_spending_null: wrote {n_years} year(s) to {}",
                    null_path.display()
                );
            }
            let rows = scoring::aggregate_monthly_profiles(&profiles, horizon_start);
            if let Some(csv_path) = &args.monthly_profile_csv {
                scoring::write_monthly_profile_csv(csv_path, &rows)?;
            }
            if let Some(csv_path) = &args.monthly_profile_per_path_csv {
                scoring::write_per_path_monthly_csv(csv_path, &trial.seeds, &profiles)?;
            }
            Some(rows)
        } else {
            None
        };

        // Scorecard aggregation, verbatim from the `emit_goal_scorecard` arm.
        let all = scoring::all_paths(score_rows.len());
        let card = scoring::goal_scorecard(goal_plans_ref, &score_rows, &all);
        let card_json: Vec<serde_json::Value> = goal_plans_ref
            .iter()
            .zip(card.iter())
            .map(|(g, st)| {
                serde_json::json!({
                    "id": g.goal.id.as_str(),
                    "priority": g.goal.priority,
                    "mean": st.score.value(),
                    "se": st.se,
                })
            })
            .collect();
        if let Some(csv_path) = &args.goal_scores_per_path_csv {
            write_goal_scores_csv(csv_path, goal_plans_ref, &per_path, &score_rows)?;
            crate::score_provenance::write_with_trace(
                csv_path,
                args.score_provenance
                    .as_ref()
                    .expect("retained score manifest resolved"),
                policy_score.ess_es,
                args.trace_csv.as_deref(),
            )?;
        }
        if let Some(csv_path) = &args.goal_dollars_per_path_csv {
            write_goal_dollars_csv(csv_path, goal_plans_ref, &per_path, &dollar_rows)?;
        }

        // Stdout carries the scorecard envelope (what the pipeline's goal pass
        // captures), with `monthly_profile` folded in when it was asked for —
        // the same key the profile arm emits, so downstream readers of either
        // single-artifact envelope find what they expect.
        use std::io::Write;
        let stdout = std::io::stdout();
        let mut handle = stdout.lock();
        let mut combined = score_envelope(&policy_score, &per_path, None, args);
        let obj = combined.as_object_mut().expect("envelope is an object");
        obj.insert("goal_scorecard".into(), serde_json::Value::Array(card_json));
        if export_tax_status {
            obj.insert(
                "execution_tax_status".into(),
                serde_json::Value::Array(execution_tax_status),
            );
        }
        if let Some(settings) = resource_settings {
            obj.insert(
                "household_resources".into(),
                resource_envelope(settings, &trial.seeds, &resource_rows, args),
            );
        }
        if let Some(profile_rows) = &profile_rows {
            obj.insert(
                "monthly_profile".into(),
                serde_json::to_value(profile_rows).expect("profile rows serialize"),
            );
        }
        if let Some(policy) = setup.accounting {
            combined["household_accounting"] = serde_json::to_value(policy)?;
        }
        write_json(&mut handle, &combined, args.compact_output)?;
        writeln!(handle)?;
        return Ok(());
    }

    // THROWAWAY trace diagnostic (mf-retire2030 income-channel): for EVERY
    // path the trial scores, rebuild the completed path's `SimView` and dump a
    // per-lived-month CSV of the cashflow mechanics. Run a single-seed trial to
    // get exactly one path. Reuses the tax-aware `make_rewriter` (so realized
    // flex spend + exogenous tax debits are tax-correct) and the
    // `view_for_completed_path` seam (parallel-safe per-call scratch). Mirrors
    // the `emit_monthly_profile` arm; early-returns before the normal tax path
    // (which moves `make_rewriter` on its own arm — mutually exclusive).
    if let Some(trace_path) = args.trace_csv.clone() {
        let runner_ref = &runner;
        let extract_rows =
            move |result: &sim::runner::PathResult,
                  _report: Option<&tax_optimize::nominal_report::NominalPathReport>|
                  -> Vec<TraceRow> {
                let mut scratch = sim::runner::CompletedPathScratch::new();
                let view = runner_ref.view_for_completed_path(result, &mut scratch);
                trace_rows_from_view(&view)
            };
        let (_policy_score, per_path, all_rows) = super::conditional_accounting::run(
            &runner,
            plan_log,
            &trial.seeds,
            trial.tail_alpha,
            make_rewriter,
            extract_rows,
            report_policy,
        );
        write_trace_csv(&trace_path, &per_path, &all_rows)?;
        eprintln!(
            "trace_csv: wrote {} path(s) to {}",
            all_rows.len(),
            trace_path.display()
        );
        return Ok(());
    }

    // Monthly-profile diagnostic (merrillfront-zyvj): run the SAME tax-aware
    // experiment, but the per-path extractor rebuilds the completed path's
    // `SimView` (via `view_for_completed_path`, which takes `&self` so it is
    // parallel-safe with a per-call scratch) and folds it into a
    // `MonthlyProfile`. Reuses the tax-aware `make_rewriter` so realized
    // spending is tax-correct; emits a cohort-aggregated `monthly_profile`
    // instead of `tax_summary`. Early-returns before the normal tax path below
    // (which moves `make_rewriter` on its own arm — the early return makes the
    // two moves mutually exclusive).
    if args.emit_monthly_profile || args.emit_spending_null.is_some() {
        let runner_ref = &runner;
        let extract_profile =
            move |result: &sim::runner::PathResult,
                  _report: Option<&tax_optimize::nominal_report::NominalPathReport>|
                  -> scoring::MonthlyProfile {
                let mut scratch = sim::runner::CompletedPathScratch::new();
                let view = runner_ref.view_for_completed_path(result, &mut scratch);
                scoring::monthly_profile_from_view(&view)
            };
        let (policy_score, per_path, profiles) = super::conditional_accounting::run(
            &runner,
            plan_log,
            &trial.seeds,
            trial.tail_alpha,
            make_rewriter,
            extract_profile,
            report_policy,
        );
        // Spending-adherence null (ADR 0104): per-year across-path quantiles of
        // annualized realized flex spend, written to a FILE (never stdout — the
        // trace/profile arms hijack stdout for their JSON envelope).
        if let Some(null_path) = &args.emit_spending_null {
            let years = scoring::aggregate_spending_null(&profiles, horizon_start);
            let n_years = years.len();
            let json = serde_json::json!({
                "meta": { "bucket": "flex", "n_paths": trial.seeds.len() },
                "years": years,
            });
            let f = std::fs::File::create(null_path)
                .with_context(|| format!("creating spending-null JSON {}", null_path.display()))?;
            serde_json::to_writer(std::io::BufWriter::new(f), &json)?;
            eprintln!(
                "emit_spending_null: wrote {n_years} year(s) to {}",
                null_path.display()
            );
        }
        let rows = scoring::aggregate_monthly_profiles(&profiles, horizon_start);
        if let Some(csv_path) = &args.monthly_profile_csv {
            scoring::write_monthly_profile_csv(csv_path, &rows)?;
        }
        if let Some(csv_path) = &args.monthly_profile_per_path_csv {
            scoring::write_per_path_monthly_csv(csv_path, &trial.seeds, &profiles)?;
        }
        use std::io::Write;
        let stdout = std::io::stdout();
        let mut handle = stdout.lock();
        // `score_envelope` carries the optional `per_path` block so it composes
        // with the profile rather than silently dropping.
        let mut combined = score_envelope(&policy_score, &per_path, None, args);
        combined
            .as_object_mut()
            .expect("envelope is an object")
            .insert(
                "monthly_profile".into(),
                serde_json::to_value(&rows).expect("profile rows serialize"),
            );
        if let Some(policy) = setup.accounting {
            combined["household_accounting"] = serde_json::to_value(policy)?;
        }
        write_json(&mut handle, &combined, args.compact_output)?;
        writeln!(handle)?;
        return Ok(());
    }

    // ADR 0076 goal scorecard: same tax-aware experiment, but the per-path
    // extractor runs the strict-priority waterfall over this path's realized
    // flexible spending and scores each goal in its native unit. Reuses the
    // `view_for_completed_path` seam (parallel-safe per-call scratch) and the
    // tax-aware `make_rewriter` so realized spending is tax-correct. Emits the
    // full-distribution scorecard (mean ± SE over ALL paths, priority order).
    if let Some(null_path) = &args.emit_goal_spending_null {
        let goal_plans = scoring::goal_plans_from_specs(goal_specs);
        if goal_plans.is_empty() {
            anyhow::bail!("--emit_goal_spending_null set but the plan declares no `goals:` stack");
        }
        let runner_ref = &runner;
        let goal_plans_ref = &goal_plans;
        // Extractor returns this path's per-goal, per-calendar-year funding paired
        // with its lived-month count (the survivor-coverage gate), from ONE
        // waterfall pass — the year-preserving twin of the scorecard extractor.
        let extract_funding =
            move |result: &sim::runner::PathResult,
                  _report: Option<&tax_optimize::nominal_report::NominalPathReport>|
                  -> scoring::PathGoalFunding {
                let mut scratch = sim::runner::CompletedPathScratch::new();
                let view = runner_ref.view_for_completed_path(result, &mut scratch);
                let cap = scoring::lived_months(&view);
                scoring::PathGoalFunding {
                    cap,
                    goals: scoring::goal_funding_by_year_for_path(&view, goal_plans_ref, cap),
                }
            };
        let (_policy_score, _per_path, per_path_funding) = super::conditional_accounting::run(
            &runner,
            plan_log,
            &trial.seeds,
            trial.tail_alpha,
            make_rewriter,
            extract_funding,
            report_policy,
        );
        let goals =
            scoring::aggregate_goal_spending_null(goal_plans_ref, &per_path_funding, horizon_start);
        let n_goals = goals.len();
        let json = serde_json::json!({
            "meta": { "n_paths": trial.seeds.len() },
            "goals": goals,
        });
        let f = std::fs::File::create(null_path)
            .with_context(|| format!("creating {}", null_path.display()))?;
        serde_json::to_writer(std::io::BufWriter::new(f), &json)
            .with_context(|| format!("writing {}", null_path.display()))?;
        eprintln!(
            "emit_goal_spending_null: wrote {n_goals} goal(s) to {}",
            null_path.display()
        );
        return Ok(());
    }

    if args.emit_goal_scorecard {
        let goal_plans = scoring::goal_plans_from_specs(goal_specs);
        if goal_plans.is_empty() {
            anyhow::bail!("--emit_goal_scorecard set but the plan declares no `goals:` stack");
        }
        let runner_ref = &runner;
        let goal_plans_ref = &goal_plans;
        // Extractor returns (native scores, per-goal (funded, planned) USD totals).
        // Both derive from ONE waterfall pass over this path's realized flexible
        // spending; the dollars feed the optional `--goal_dollars_per_path_csv`.
        type GoalRow = (
            Vec<f64>,
            Vec<(f64, f64)>,
            Option<anyhow::Result<scoring::trade_value::Observation>>,
        );
        let extract_scores =
            move |result: &sim::runner::PathResult,
                  _report: Option<&tax_optimize::nominal_report::NominalPathReport>|
                  -> GoalRow {
                let mut scratch = sim::runner::CompletedPathScratch::new();
                let view = runner_ref.view_for_completed_path(result, &mut scratch);
                let cap = scoring::lived_months(&view);
                let evidence = scoring::goal_evidence_for_path(&view, goal_plans_ref, cap);
                let scores = evidence.scores;
                let dollars = evidence.funded_planned;
                let resources = resource_settings.map(|settings| {
                    scoring::trade_value::observe(&view, settings.rho, &dollars, &scores).map(|o| {
                        o.with_goal_years(goal_plans_ref, evidence.years)
                            .with_housing_quality(&view, housing_catalogue_ref)
                    })
                });
                (scores, dollars, resources)
            };
        let (policy_score, per_path, goal_rows) = super::conditional_accounting::run(
            &runner,
            plan_log,
            &trial.seeds,
            trial.tail_alpha,
            make_rewriter,
            extract_scores,
            report_policy,
        );
        let score_rows: Vec<Vec<f64>> = goal_rows.iter().map(|(s, _, _)| s.clone()).collect();
        // Full-distribution scorecard — the canonical report basis (all worlds;
        // ADR 0076, br5enh). Scoring is all-worlds by construction (ADR 0082).
        let all = scoring::all_paths(score_rows.len());
        let card = scoring::goal_scorecard(goal_plans_ref, &score_rows, &all);
        let card_json: Vec<serde_json::Value> = goal_plans_ref
            .iter()
            .zip(card.iter())
            .map(|(g, st)| {
                serde_json::json!({
                    "id": g.goal.id.as_str(),
                    "priority": g.goal.priority,
                    "mean": st.score.value(),
                    "se": st.se,
                })
            })
            .collect();
        if let Some(csv_path) = &args.goal_scores_per_path_csv {
            // `per_path` (seed, PathScore) and `score_rows` (goal scores) are
            // produced in the same per-path order by run_experiment_with_rewriter.
            write_goal_scores_csv(csv_path, goal_plans_ref, &per_path, &score_rows)?;
            crate::score_provenance::write_with_trace(
                csv_path,
                args.score_provenance
                    .as_ref()
                    .expect("retained score manifest resolved"),
                policy_score.ess_es,
                args.trace_csv.as_deref(),
            )?;
        }
        if let Some(csv_path) = &args.goal_dollars_per_path_csv {
            let dollar_rows: Vec<Vec<(f64, f64)>> =
                goal_rows.iter().map(|(_, d, _)| d.clone()).collect();
            write_goal_dollars_csv(csv_path, goal_plans_ref, &per_path, &dollar_rows)?;
        }
        use std::io::Write;
        let stdout = std::io::stdout();
        let mut handle = stdout.lock();
        let mut combined = score_envelope(&policy_score, &per_path, None, args);
        combined
            .as_object_mut()
            .expect("envelope is an object")
            .insert("goal_scorecard".into(), serde_json::Value::Array(card_json));
        if let Some(settings) = resource_settings {
            let observations = goal_rows
                .into_iter()
                .map(|(_, _, o)| o.context("missing resource observation")?)
                .collect::<anyhow::Result<Vec<_>>>()?;
            combined["household_resources"] =
                resource_envelope(settings, &trial.seeds, &observations, args);
        }
        if let Some(policy) = setup.accounting {
            combined["household_accounting"] = serde_json::to_value(policy)?;
        }
        write_json(&mut handle, &combined, args.compact_output)?;
        writeln!(handle)?;
        return Ok(());
    }

    // Per-path extractor: re-fold the completed path's CashflowEvents into
    // a single US (MFJ-joint) return + one CA return per member, settle each
    // horizon year threading the per-member loss banks, sum the dollars.
    let extract_banks = initial_ca_loss_banks.clone();
    let extract = move |result: &sim::runner::PathResult,
                        report: Option<&tax_optimize::nominal_report::NominalPathReport>|
          -> (f64, f64, f64) {
        report.map_or_else(
            || path_tax_totals(&result.log, &years, &extract_banks, initial_us_carryover),
            super::conditional_accounting::assessed_totals,
        )
    };

    let (policy_score, per_path, extras) = super::conditional_accounting::run(
        &runner,
        plan_log,
        &trial.seeds,
        trial.tail_alpha,
        make_rewriter,
        extract,
        report_policy,
    );

    if let Some(policy) = setup.accounting {
        use std::io::Write;
        let n = extras.len().max(1) as f64;
        let summary = serde_json::json!({
            "sequencer":kind.as_str(), "valuation":"assessment_date_today_usd",
            "tax_owed_us":extras.iter().map(|v| v.0).sum::<f64>()/n,
            "tax_owed_ca":extras.iter().map(|v| v.1).sum::<f64>()/n,
            "ftc_claimed":extras.iter().map(|v| v.2).sum::<f64>()/n,
        });
        let mut output = score_envelope(&policy_score, &per_path, Some(summary), args);
        output["household_accounting"] = serde_json::to_value(policy)?;
        let stdout = std::io::stdout();
        let mut handle = stdout.lock();
        write_json(&mut handle, &output, args.compact_output)?;
        writeln!(handle)?;
        Ok(())
    } else {
        emit_tax_output(policy_score, &per_path, &extras, kind, args)
    }
}

pub(super) fn monthly_turns(start: Timestamp, n: u32) -> Vec<Timestamp> {
    let d0 = start.date();
    (0..n)
        .map(|i| {
            // The opening state is observed at `start`, not retroactively on
            // the first of its month. Keep later monthly boundaries unchanged.
            if i == 0 {
                return start;
            }
            let total = d0.month() as i32 + i as i32 - 1;
            let dy = total / 12;
            let m = (total % 12) + 1;
            let y = d0.year() + dy;
            Timestamp::from_date(Date::from_ymd(y, m as u32, 1).unwrap())
        })
        .collect()
}

/// Resolve the CLI deck flags into the `sim::MarketSpec` the chain is built from.
/// The `global-developed` arms differ ONLY in the deck's `equity` / `safe_asset`
/// params (same panel, same bootstrap index stream), so at a fixed seed they are
/// CRN-paired — the inc4 dominance substrate (ADR 0090 §5).
pub(crate) fn resolve_market_spec(args: &ScoreArgs) -> sim::MarketSpec {
    if let Some(inputs) = &args.resolved_market_inputs {
        return inputs.market_spec();
    }
    market_spec_from(
        args.market_deck,
        args.global_block_size,
        args.global_equity,
        args.global_safe_asset,
    )
}

/// Whether the resolved market deck carries the ADR 0098 `SYNTH_DIV_*`
/// foreign-dividend legs — the `GlobalDeveloped` family (both the plain and the
/// `WithHousing` deck build the same dividend columns). The tax-aware
/// foreign-dividend emission (ADR 0098 inc5a) is enabled ONLY for these decks;
/// `V7Historical` carries no such legs, so the runner's per-turn emission seam is
/// a no-op there regardless of the flag (the byte-identity guarantee). When this
/// is true on a tax-aware run, the score is routed through `MCRunner` (the
/// log-free kernel does not carry the emission seam — see `kernel_ok`).
pub(crate) fn deck_emits_foreign_dividends(args: &ScoreArgs) -> bool {
    matches!(
        resolve_market_spec(args),
        sim::MarketSpec::GlobalDeveloped { .. }
            | sim::MarketSpec::GlobalDevelopedWithHousing { .. }
            | sim::MarketSpec::Dated { .. }
    )
}

pub(crate) fn deck_emits_contract_inflation(args: &ScoreArgs) -> bool {
    use sim::global_developed::{global_developed_columns, global_developed_columns_with_housing};
    let columns = match resolve_market_spec(args) {
        sim::MarketSpec::V7Historical => return true,
        sim::MarketSpec::Synthetic { .. } => return false,
        sim::MarketSpec::Dated { deck, .. } => deck.columns().to_vec(),
        sim::MarketSpec::GlobalDeveloped {
            equity, safe_asset, ..
        } => global_developed_columns(equity, safe_asset),
        sim::MarketSpec::GlobalDevelopedWithHousing {
            equity, safe_asset, ..
        } => global_developed_columns_with_housing(equity, safe_asset),
    };
    columns.iter().any(|c| matches!(c, sim::Column::Sampled { symbol, .. } if symbol.as_str() == "SYNTH_US_CONTRACT_INFLATION"))
}

/// Honest model capability, bound before worlds are evaluated. An idealized
/// real-safe return is not evidence of coupon/OID accounting or tax calibration.
fn investment_accounting(args: &ScoreArgs) -> serde_json::Value {
    use sim::global_developed::{global_developed_columns, global_developed_columns_with_housing};
    let (model, columns) = match resolve_market_spec(args) {
        sim::MarketSpec::Dated { deck, .. } => (
            deck.receipt()
                .base
                .expect("resolved native base")
                .safe_asset,
            deck.columns().to_vec(),
        ),
        sim::MarketSpec::GlobalDeveloped {
            equity, safe_asset, ..
        } => (safe_asset, global_developed_columns(equity, safe_asset)),
        sim::MarketSpec::GlobalDevelopedWithHousing {
            equity, safe_asset, ..
        } => (
            safe_asset,
            global_developed_columns_with_housing(equity, safe_asset),
        ),
        _ => {
            return serde_json::json!({"schema_version":1,
            "bond_model":"total_return_only", "cash_interest":"not_emitted",
            "basis_units":"legacy_fixed_real", "oid":"not_modeled",
            "tax_reference_validated":false});
        }
    };
    let income = columns.iter().any(|c| {
        matches!(c, sim::Column::Sampled { symbol, .. }
        if symbol.as_str() == "SYNTH_BOND_INTEREST")
    });
    serde_json::json!({"schema_version":1,
        "bond_model": match model {
            sim::global_developed::GlobalSafeAsset::NominalBill => "distributing_nominal_bill_proxy",
            sim::global_developed::GlobalSafeAsset::RealTips => "idealized_constant_real_return",
        },
        "cash_interest": if income { "monthly_ordinary_income_reinvested_same_account" } else { "not_emitted" },
        "basis_units": if income { "nominal_cost_reexpressed_in_real_units_each_growth_step" } else { "legacy_fixed_real" },
        "oid":"not_modeled", "tax_reference_validated":false,
        "limitations":["not_actual_bond_fund_holdings", "no_premium_amortization_election",
            "annual_tax_aggregation_uses_real_amounts", "loss_carryforward_numeraire_not_validated"]})
}

/// Value-based core of [`resolve_market_spec`]. Takes the (Copy) deck fields by
/// value so a caller inside a closure can pass pre-captured locals instead of
/// borrowing all of `args` (which would defeat disjoint closure capture).
fn market_spec_from(
    deck: MarketDeck,
    block_size: u32,
    equity: GlobalEquityArg,
    safe_asset: GlobalSafeAssetArg,
) -> sim::MarketSpec {
    match deck {
        MarketDeck::V7Historical => sim::MarketSpec::V7Historical,
        MarketDeck::GlobalDeveloped => sim::MarketSpec::GlobalDeveloped {
            block_size,
            equity: global_equity(equity),
            safe_asset: global_safe_asset(safe_asset),
        },
        MarketDeck::GlobalDevelopedWithHousing => sim::MarketSpec::GlobalDevelopedWithHousing {
            block_size,
            equity: global_equity(equity),
            safe_asset: global_safe_asset(safe_asset),
        },
    }
}

fn global_equity(equity: GlobalEquityArg) -> sim::global_developed::GlobalEquity {
    match equity {
        GlobalEquityArg::CapWeight => sim::global_developed::GlobalEquity::CapWeight,
        GlobalEquityArg::UsTilt => sim::global_developed::GlobalEquity::UsTilt,
    }
}

fn global_safe_asset(safe_asset: GlobalSafeAssetArg) -> sim::global_developed::GlobalSafeAsset {
    match safe_asset {
        GlobalSafeAssetArg::NominalBill => sim::global_developed::GlobalSafeAsset::NominalBill,
        GlobalSafeAssetArg::RealTips => sim::global_developed::GlobalSafeAsset::RealTips,
    }
}

/// Build the production v3.0.0 joint MC chain.
///
/// Thin wrapper over [`sim::canonical_v3_chain`] (bead rygi extracted the
/// construction so the binary, the scoring integration tests, the `joint_mc`
/// test module, and the hazard-pipeline regression test all share ONE source of
/// truth). [`CanonicalChainConfig::production`] pins exactly the production
/// configuration this function used before the extraction:
///
/// - Market: vendored TPAW V7 historical observations (1871-01 → 2025-09;
///   decomposed per-asset returns per ADR 0040, see
///   `crates/market/src/historical/`), stationary block of 60 months ≈ a
///   business cycle, incl. the `SYNTH_CADUSD` FX leg from the vendored CAD/USD
///   series.
/// - Mortality: loaded WITH the default overlays (cohort improvement + household
///   select grading; bead f62s) at `mortality_table_path` (or the default
///   vendored table). The bare period table understated longevity; the overlays
///   project q_x to a cohort basis and apply the CIA CPM-CAN3 top-earner
///   discount, so simulated death-months reflect realistic lifespans.
/// - Disability (bead 34ie): vendored tables, both adults at the resilient
///   cognitive white-collar default. Fires before mortality; its death-coupling
///   can seal an earlier death (mortality stays the sole `MemberDeceased`
///   emitter).
/// - Unemployment (bead nvf, ADR 0060): market-conditioned per-turn separation,
///   no pin. Fires after market (reads the realized drawdown), before mortality.
///   Members use the research/tech default class.
///
/// `SamplerId`s remain `"finplan-score-{market,mortality,disability,unemployment}"`,
/// so the chain is structurally identical to the pre-extraction one and the
/// `score_golden` suite stays byte-identical.
// The production chain has many independent knobs (mortality path, two hazard
// toggles, FX risk, the equity + housing real-drift study pins, the V7 block-size
// override, the deck) that are all genuinely distinct inputs; bundling them into a
// struct would not aid clarity at the four call sites.
#[allow(clippy::too_many_arguments)]
fn build_joint_mc_chain(
    anchor: Timestamp,
    mortality_table_path: Option<&std::path::Path>,
    unemployment_enabled: bool,
    disability_enabled: bool,
    fx_risk: FxRisk,
    equity_real_drift: Option<f64>,
    house_real_drift: Option<f64>,
    forced_move_annual_prob: Option<f64>,
    block_size_override: Option<u32>,
    market_spec: sim::MarketSpec,
    opening_cad_to_usd: Option<f64>,
) -> anyhow::Result<JointMCSamplerChain> {
    let mut cfg = sim::CanonicalChainConfig::production(anchor, mortality_table_path);
    if equity_real_drift.is_some_and(|r| !r.is_finite() || r <= -1.0) {
        anyhow::bail!("--equity_real_drift must be finite and exceed -1.0");
    }
    // `--market_deck` (ADR 0090): swap the production V7 deck for the GFD global
    // panel. Equity drift is applied to the global return columns as well.
    // The FX-level pin still acts only on V7/Synthetic observations: reject
    // that unsupported combination rather than silently ignoring it.
    if matches!(
        market_spec,
        sim::MarketSpec::GlobalDeveloped { .. }
            | sim::MarketSpec::GlobalDevelopedWithHousing { .. }
    ) {
        if matches!(fx_risk, FxRisk::Off) {
            anyhow::bail!(
                "--fx_risk off is not supported with a global-developed deck \
                 (the FX-level pin acts on the V7/Synthetic series the global deck does not build)"
            );
        }
        if block_size_override.is_some() {
            anyhow::bail!(
                "--block_size is not supported with --market_deck global-developed \
                 (use --global_block_size, which the global deck reads directly)"
            );
        }
    }
    // `--house_real_drift` is the inverse: it acts ONLY on the housing leg the
    // `global-developed-with-housing` deck builds, so reject it on any deck that
    // carries no `SYNTH_HOUSE_CAPGAIN` (where it would silently no-op).
    if house_real_drift.is_some()
        && !matches!(
            market_spec,
            sim::MarketSpec::GlobalDevelopedWithHousing { .. }
        )
    {
        anyhow::bail!(
            "--house_real_drift requires --market_deck global-developed-with-housing \
             (no other deck carries the SYNTH_HOUSE_CAPGAIN leg the pin acts on)"
        );
    }
    // `--forced_move_annual_prob` re-strikes `housing_*` rents off cumulative
    // `SYNTH_HOUSE_CAPGAIN`, so it likewise requires the housing deck (otherwise
    // there is no capgain leg and a move would re-strike to the flat anchor — a
    // silent no-op). Reject the combination loudly.
    let has_housing = match &market_spec {
        sim::MarketSpec::GlobalDevelopedWithHousing { .. } => true,
        sim::MarketSpec::Dated { deck, .. } => {
            deck.receipt().base.is_some_and(|b| b.housing_calendar)
        }
        _ => false,
    };
    if forced_move_annual_prob.is_some_and(|p| p > 0.0) && !has_housing {
        anyhow::bail!(
            "--forced_move_annual_prob requires --market_deck global-developed-with-housing \
             (no other deck carries the SYNTH_HOUSE_CAPGAIN leg the rent re-strike rides)"
        );
    }
    cfg.market = market_spec;
    // `--forced_move_annual_prob <p>` (ADR 0074 inc6): turn on the rent-risk
    // hazard. None / 0.0 leaves the renter's rent flat (byte-identical to inc1).
    if let Some(p) = forced_move_annual_prob {
        cfg.forced_move_annual_prob = p;
    }
    // `--house_real_drift <g>` (ADR 0074 inc4 Step F): pin the housing leg's real
    // geometric drift to `g` annually (flat-real house prices at g=0.0 — the
    // headline rent-vs-buy arm), preserving the rent-yield leg + volatility.
    if let Some(g) = house_real_drift {
        cfg.house_real_drift_pin = rust_decimal::Decimal::from_f64_retain(g);
    }
    // `--block_size <n>` (tk gh566z): override the V7 deck's 60-month block to
    // exercise ACO-style longer-run persistence. None leaves the deck
    // byte-identical (60). No effect on the GlobalDeveloped arm (rejected above).
    cfg.block_size_override = block_size_override;
    // `--equity_real_drift <g>` (tk 6w81nr): pin the equity leg's real geometric
    // drift to `g` annually (flat-real Japanification stress at g=0.0),
    // preserving the selected deck's monthly log-return volatility. None is a no-op.
    if let Some(g) = equity_real_drift {
        cfg.equity_real_drift_pin = Some(
            rust_decimal::Decimal::from_f64_retain(g)
                .context("--equity_real_drift is outside the supported decimal range")?,
        );
    }
    // `--fx_risk off`: pin CAD/USD to the calibrated constant level. The level
    // is USD/CAD (the reciprocal of the CAD→USD `pinned_cad_usd()` = 0.73, ≈1.37),
    // matching the units the FX leg carries (`MarketObservation::cad_usd`). This
    // flattens the leg so both the spending numéraire and the tax seam read one
    // fixed rate every turn — the FX hazard is disabled while all other sampler
    // draws stay byte-identical (the leg is still emitted, just constant).
    if matches!(fx_risk, FxRisk::Off) {
        cfg.fx_level_pin = Some(rust_decimal::Decimal::ONE / tax::fx::pinned_cad_usd().rate());
    }
    let mut chain = sim::canonical_v3_chain(cfg)
        .with_context(|| "building the production v3.0.0 joint MC sampler chain")?;
    if let Some(rate) = opening_cad_to_usd {
        let rate = Decimal::from_f64_retain(rate)
            .filter(|r| *r > Decimal::ZERO)
            .context("invalid observed opening exchange rate")?;
        let level = Decimal::ONE
            .checked_div(rate)
            .filter(|r| *r > Decimal::ZERO)
            .context("unrepresentable observed opening exchange rate")?;
        chain.market = chain
            .market
            .with_anchored_level(&domain::symbol::Symbol::new("SYNTH_CADUSD"), level)
            .map_err(anyhow::Error::msg)?;
    }
    if !unemployment_enabled {
        // Experimental what-if (ADR 0060): pin the per-turn separation
        // probability to 0.0 so no unemployment episode is ever drawn. The
        // other three samplers are untouched (domain-separated seeds), so
        // ON vs OFF stays paired per seed. Mirrors the `--disability` toggle.
        chain.unemployment.set_separation_probability_pin(0.0);
    }
    if !disability_enabled {
        // Experimental what-if: force every member's default occupation to a
        // zero incidence multiplier so no disability episode is ever drawn.
        // The other three samplers are untouched (domain-separated seeds), so
        // ON vs OFF stays paired per seed.
        chain
            .disability
            .set_default_occupation(sim::MemberOccupation::resilient_white_collar(0.0));
    }
    Ok(chain)
}

/// Inert lifecycle template: zero materializations, default scalars.
/// Returned by `score`'s template lookup when the plan declares no
/// descendants and `--descendant_depth=0` — `expand_descendants` walks
/// the empty `descendants:` vecs and does nothing, so this template's
/// contents are never read. Avoids requiring a YAML file callers
/// don't actually use.
fn inert_template() -> plan_loader::DescendantTemplate {
    plan_loader::DescendantTemplate {
        career_start_age: 23,
        income_streams: vec![],
        essential_streams: vec![],
        flexible_streams: vec![],
        num_kids: 0,
        kids_birth_age_first: 30,
        kids_birth_gap_years: 3,
        gift_per_donor_per_recipient_real: 19000.0,
        has_partner: false,
    }
}

fn resource_envelope(
    settings: super::resource_policy::Settings,
    seeds: &[u64],
    observations: &[scoring::trade_value::Observation],
    args: &ScoreArgs,
) -> serde_json::Value {
    assert_eq!(seeds.len(), observations.len());
    serde_json::json!({"framework":scoring::trade_value::FRAMEWORK,
        "gamma":settings.gamma,"time_preference":settings.rho,
        "scope":settings.scope,"numeraire":"real_usd",
        "execution_authority":false,
        "path_log":args.score_provenance.as_ref().map(|p| &p["binding"]["path_log"]),
        "investment_accounting":args.score_provenance.as_ref().map(|p| &p["binding"]["investment_accounting"]),
        "worlds":args.score_provenance.as_ref().map(|p| &p["compatibility"]["worlds"]),
        "paths":seeds.iter().zip(observations).map(|(seed,o)|serde_json::json!({"seed":seed,"world_id":seed,"observation":o})).collect::<Vec<_>>()})
}

#[cfg(test)]
mod tests {
    #[test]
    fn explicit_missing_lifecycle_fails_even_for_a_template_free_plan() {
        let temp = tempfile::tempdir().unwrap();
        let plan = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../plan-loader/tests/fixtures/minimal_household.yaml");
        let missing = temp.path().join("missing.yaml");
        let error =
            super::resolve_source_template(&plan, plan.parent(), Some(&missing), 0).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("explicit lifecycle template is missing")
        );
    }

    #[test]
    fn lifecycle_default_stays_with_selected_plan() {
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().join("selected inputs");
        assert_eq!(
            super::source_template_path(Some(&base), None),
            base.join("descendant_default.yaml")
        );
        let explicit = temp.path().join("chosen lifecycle.yaml");
        assert_eq!(
            super::source_template_path(Some(&base), Some(&explicit)),
            explicit
        );
    }

    #[test]
    fn monthly_turns_never_retrodate_the_observed_opening() {
        use domain::time::{Date, Timestamp};
        let at = |year, month, day| Timestamp::from_date(Date::from_ymd(year, month, day).unwrap());
        assert_eq!(
            super::monthly_turns(at(2026, 10, 5), 3),
            vec![at(2026, 10, 5), at(2026, 11, 1), at(2026, 12, 1)]
        );
        assert_eq!(
            super::monthly_turns(at(2026, 12, 31), 2),
            vec![at(2026, 12, 31), at(2027, 1, 1)]
        );
        assert!(super::monthly_turns(at(2026, 10, 5), 0).is_empty());
    }

    #[test]
    fn conditional_capture_binds_observed_opening_fx_and_rejects_changed_trial_currency() {
        #[derive(clap::Parser)]
        struct Cli {
            #[command(flatten)]
            score: ScoreArgs,
        }
        crate::score::opening_trades::tests::with_native_source_fixture(|loaded, _, _, path| {
            let mut args = Cli::try_parse_from([
                "test",
                "--plan",
                path.to_str().unwrap(),
                "--trial",
                "unused.json",
                "--market_deck",
                "global-developed-with-housing",
            ])
            .unwrap()
            .score;
            args.unemployment = Some(false);
            args.disability = Some(false);
            args.fx_risk = Some(FxRisk::On);
            let params = serde_json::json!({
                "schema_version":2, "spending":"planned_spending", "expected_wealth_usd":100000.,
                "assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},
                "own":{"income":[0.,0.],"essential":[0.,0.],"flexible":[0.,0.]}, "shared":[],
                "accounting":{"schema_version":1,
                    "currency":{"initial_cad_to_usd":0.8,"expected_us_inflation_annual":0.,"expected_ca_inflation_annual":0.},
                    "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}
            });
            let trial = TrialJson {
                strategy: "conditional-plan".into(),
                params: params.clone(),
                seeds: vec![991, 992],
                tail_alpha: 0.1,
            };
            let mut changed = TrialJson {
                strategy: "conditional-plan".into(),
                params,
                seeds: vec![991, 992],
                tail_alpha: 0.1,
            };
            changed.params["accounting"]["currency"]["initial_cad_to_usd"] = serde_json::json!(0.9);
            // The entire batch is checked before generating any worlds.
            let trials = [trial, changed];
            assert!(
                capture_trials(&loaded.compiled.log, &mut args, &trials)
                    .unwrap_err()
                    .to_string()
                    .contains("same opening currency")
            );
            assert!(args.batch_replay.is_none());
            capture_trials(&loaded.compiled.log, &mut args, &trials[..1]).unwrap();
            let expected = Decimal::ONE / Decimal::from_f64_retain(0.8).unwrap();
            for driver in args.batch_replay.as_ref().unwrap().drivers() {
                let opening = driver.emissions[0].iter().find_map(|env| {
                    let market::MarketEvent::ReturnsObserved { symbol, return_ } =
                        market::codec::decode(env).ok()?;
                    (symbol.as_str() == "SYNTH_CADUSD").then_some(return_.value())
                });
                assert_eq!(opening, Some(expected));
            }
            let start = loaded.compiled.log.iter().next().unwrap().occurred_at;
            assert!(chain_for(&args, start, &trials[0]).is_ok());
            assert!(
                chain_for(&args, start, &trials[1])
                    .err()
                    .unwrap()
                    .to_string()
                    .contains("different opening currency")
            );
        });
    }

    use super::*;
    use clap::Parser;
    use domain::currency::CAD;
    use tax::annual::Jurisdiction;
    use tax::projection::TaxReturnProjection;
    use tax_optimize::settle_path_years;

    #[test]
    fn market_spec_from_maps_each_deck_arm() {
        use sim::global_developed::{GlobalEquity, GlobalSafeAsset};
        // V7 default ignores the global-only knobs.
        assert!(matches!(
            market_spec_from(
                MarketDeck::V7Historical,
                120,
                GlobalEquityArg::CapWeight,
                GlobalSafeAssetArg::NominalBill
            ),
            sim::MarketSpec::V7Historical
        ));
        // GlobalDeveloped threads block_size + equity + safe_asset through.
        match market_spec_from(
            MarketDeck::GlobalDeveloped,
            60,
            GlobalEquityArg::CapWeight,
            GlobalSafeAssetArg::NominalBill,
        ) {
            sim::MarketSpec::GlobalDeveloped {
                block_size,
                equity,
                safe_asset,
            } => {
                assert_eq!(block_size, 60);
                assert_eq!(equity, GlobalEquity::CapWeight);
                assert_eq!(safe_asset, GlobalSafeAsset::NominalBill);
            }
            _ => panic!("expected GlobalDeveloped"),
        }
        match market_spec_from(
            MarketDeck::GlobalDeveloped,
            240,
            GlobalEquityArg::UsTilt,
            GlobalSafeAssetArg::RealTips,
        ) {
            sim::MarketSpec::GlobalDeveloped {
                block_size,
                equity,
                safe_asset,
            } => {
                assert_eq!(block_size, 240);
                assert_eq!(equity, GlobalEquity::UsTilt);
                assert_eq!(safe_asset, GlobalSafeAsset::RealTips);
            }
            _ => panic!("expected GlobalDeveloped"),
        }
    }

    #[test]
    fn deck_flags_parse_and_default_to_v7() {
        // ScoreArgs derives `Args` (a subcommand), so wrap it to parse standalone.
        #[derive(clap::Parser)]
        struct DeckCli {
            #[command(flatten)]
            score: ScoreArgs,
        }
        // Default: no deck flag ⇒ V7Historical (production unchanged).
        let a = DeckCli::try_parse_from(["finplan", "--plan", "p.yaml", "--trial", "t.json"])
            .unwrap()
            .score;
        assert!(matches!(
            resolve_market_spec(&a),
            sim::MarketSpec::V7Historical
        ));
        // Explicit global-developed + us-tilt arm (also checks the value-enum
        // names "global-developed" / "us-tilt" parse).
        let b = DeckCli::try_parse_from([
            "finplan",
            "--plan",
            "p.yaml",
            "--trial",
            "t.json",
            "--market_deck",
            "global-developed",
            "--global_equity",
            "us-tilt",
            "--global_safe_asset",
            "real-tips",
            "--global_block_size",
            "60",
        ])
        .unwrap()
        .score;
        match resolve_market_spec(&b) {
            sim::MarketSpec::GlobalDeveloped {
                block_size,
                equity,
                safe_asset,
            } => {
                assert_eq!(block_size, 60);
                assert_eq!(equity, sim::global_developed::GlobalEquity::UsTilt);
                assert_eq!(safe_asset, sim::global_developed::GlobalSafeAsset::RealTips);
            }
            _ => panic!("expected GlobalDeveloped"),
        }
    }

    #[test]
    fn trial_json_rejects_unknown_fields() {
        // A renamed/extra key in the trial JSON must fail loudly at parse
        // time, not be silently dropped (merrillfront-t9h).
        let json = r#"{"strategy":"tpaw","params":{},"seeds":[1],"tail_alpha":0.1,"bogus":true}"#;
        let msg = match serde_json::from_str::<TrialJson>(json) {
            Ok(_) => panic!("expected unknown-field error, but trial parsed successfully"),
            Err(e) => e.to_string(),
        };
        assert!(
            msg.contains("bogus") || msg.contains("unknown field"),
            "expected unknown-field error, got: {msg}"
        );
    }

    #[test]
    fn seed_digest_is_deterministic_and_order_sensitive() {
        // Same seed vector → same digest (the manifest's futures fingerprint
        // must be reproducible). Reordering changes it (order is part of the
        // CRN contract). Different seeds → different digest.
        let a = seed_digest(&[1, 2, 3, 4, 5]);
        assert_eq!(a, seed_digest(&[1, 2, 3, 4, 5]), "must be deterministic");
        assert!(a.starts_with("sha256:"), "carries the algo tag: {a}");
        assert_ne!(a, seed_digest(&[5, 4, 3, 2, 1]), "order-sensitive");
        assert_ne!(a, seed_digest(&[1, 2, 3, 4, 6]), "value-sensitive");
        assert_ne!(a, seed_digest(&[]), "empty differs from non-empty");
    }

    #[test]
    fn sha256_hex_is_known_answer() {
        // Known-answer test: SHA-256 of the empty input. Guards the hex
        // formatting (lowercase, zero-padded) the manifest's plan fingerprint
        // relies on.
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn trial_json_accepts_known_fields() {
        let json = r#"{"strategy":"tpaw","params":{"gamma":4.0},"seeds":[1,2],"tail_alpha":0.1}"#;
        let t = serde_json::from_str::<TrialJson>(json).expect("valid trial parses");
        assert_eq!(t.strategy, "tpaw");
        assert_eq!(t.seeds, vec![1, 2]);
    }

    #[derive(Parser)]
    struct TestCli {
        #[command(flatten)]
        args: ScoreArgs,
    }

    #[test]
    fn dated_inputs_drive_native_scoring_reference_and_retained_identity() {
        dated_inputs_case(true, false, 1940);
    }

    #[test]
    fn dated_highest_basis_policy_completes_full_scoring_and_resource_export() {
        // Exercise the policy emitted by fresh native household plans across
        // the original full horizon. Keep the proportional case independently.
        dated_inputs_case_with_selection(
            true,
            false,
            1940,
            Some(sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity),
        );
    }

    #[test]
    fn dated_inputs_complete_bounded_native_scoring_and_resource_export() {
        // The 15-month member-derived horizon crosses a tax-year boundary.
        // Keep the longer fixture above: this verifies source/export wiring,
        // not the unresolved long-horizon lot-fragmentation behavior.
        dated_inputs_case(true, false, 1917);
    }

    #[test]
    fn dated_reference_admission_preserves_semantic_identity_across_plan_recompiles() {
        dated_inputs_case(false, false, 1940);
    }

    #[test]
    fn income_fund_admission_preserves_uncertified_accounting_limitations() {
        dated_inputs_case(false, true, 1940);
    }

    fn dated_inputs_case(run_paths: bool, income_fund: bool, birth_year: i32) {
        dated_inputs_case_with_selection(run_paths, income_fund, birth_year, None);
    }

    fn dated_inputs_case_with_selection(
        run_paths: bool,
        income_fund: bool,
        birth_year: i32,
        selection: Option<sim::lot_selection::LotSelection>,
    ) {
        use serde_json::json;
        let (dir, manifest) = if income_fund {
            crate::market_inputs::tests::income_fixture()
        } else {
            crate::market_inputs::tests::fixture()
        };
        let path = crate::market_inputs::tests::write(dir.path(), &manifest);
        let inputs = crate::market_inputs::load(&path).unwrap();
        let p = dir.path();
        let plan = p.join("plan.yaml");
        std::fs::write(
            &plan,
            r#"
evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: FIXTURE_BIRTH_YEAR, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, balance: 1000000}
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2050}]
  flexible: [{name: travel, amount_per_yr: 1000, end_year: 2050}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#
            .replace("FIXTURE_BIRTH_YEAR", &birth_year.to_string()),
        )
        .unwrap();
        let compiled = plan_loader::load_plan(&plan).unwrap();
        let n = sim::horizon::horizon_from_log(&compiled.log).len_months as usize;
        if birth_year == 1917 {
            assert_eq!(n, 15);
        }
        let forecast = sim::market_forecast::DatedForecast::bind(&inputs.deck).unwrap();
        let moments = forecast.opening_moments(&inputs.deck).unwrap();
        let currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
            0.73,
            inputs.deck.columns(),
        )
        .unwrap();
        let mut params = json!({"schema_version": 2, "accounted_reference": true,
            "dated_market_forecast": forecast,
            "accounting": {"schema_version":1, "currency":currency,
                "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}},
            "expected_wealth_usd":1000000., "spending":"planned_spending",
            "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,
                "bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
            "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
            "own":{"income":vec![0.;n],"essential":vec![1000.;n],"flexible":vec![1000./12.;n]},
            "shared":[]});
        if let Some(selection) = selection {
            params["accounting"]["lot_selection"] = serde_json::to_value(selection).unwrap();
        }
        let trial = p.join("trial.json");
        std::fs::write(
            &trial,
            serde_json::to_vec(&json!({"strategy":"conditional-plan",
            "params":params,"seeds":[33217,33218],"tail_alpha":0.1}))
            .unwrap(),
        )
        .unwrap();
        let score = p.join("scores.csv");
        let provenance = p.join("run.json");
        let cli = [
            "test",
            "--plan",
            plan.to_str().unwrap(),
            "--trial",
            trial.to_str().unwrap(),
            "--market_inputs",
            path.to_str().unwrap(),
            "--emit_household_resources",
            "--emit_goal_scorecard",
            "--emit_per_path",
            "--goal_scores_per_path_csv",
            score.to_str().unwrap(),
            "--manifest_out",
            provenance.to_str().unwrap(),
        ];
        // Explicit overrides must not silently replace a manifest field.
        for extra in [
            ["--global_block_size", "120"],
            ["--market_deck", "v7-historical"],
            ["--equity_real_drift", "0.04"],
        ] {
            assert!(TestCli::try_parse_from(cli.iter().copied().chain(extra)).is_err());
        }
        let mut args = TestCli::try_parse_from(cli).unwrap().args;
        args.validate_only = true;
        run(args.clone()).unwrap();
        assert!(!score.exists());
        let receipt: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&provenance).unwrap()).unwrap();
        if let Some(selection) = selection {
            assert_eq!(
                receipt["binding"]["household_accounting"]["lot_selection"],
                serde_json::to_value(selection).unwrap()
            );
        }
        // Loading the same plan creates fresh compiled event/account UUIDs.
        // Archiving those UUIDs must not change the semantic reference binding.
        run(args.clone()).unwrap();
        let repeated: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&provenance).unwrap()).unwrap();
        let reference = &receipt["decision"]["accounted_reference"];
        assert_eq!(reference["input_sha256"].as_str().unwrap().len(), 64);
        assert_eq!(repeated["decision"]["accounted_reference"], *reference);
        assert!(reference["inputs"].get("opening_snapshot").is_none());
        assert_eq!(receipt["binding"]["market_inputs"], inputs.receipt());
        assert_eq!(
            receipt["compatibility"]["worlds"]["market"]["deck"],
            inputs.receipt()["deck"]
        );
        assert_eq!(
            receipt["binding"]["investment_accounting"]["tax_reference_validated"],
            false
        );
        assert_eq!(
            receipt["binding"]["investment_accounting"]["bond_model"],
            "dated_account_funds_with_base_fallback"
        );
        let mut strict_manifest = manifest;
        strict_manifest["bond_coverage"] = "require_named".into();
        crate::market_inputs::tests::write(dir.path(), &strict_manifest);
        run(args.clone()).unwrap();
        let strict: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&provenance).unwrap()).unwrap();
        let investment = &strict["binding"]["investment_accounting"];
        assert_eq!(
            investment["bond_model"],
            "dated_account_funds_require_named_bonds"
        );
        assert_eq!(investment["bond_coverage"], "require_named");
        assert_eq!(investment["tax_reference_validated"], false);
        assert_eq!(strict["binding"]["model_scope"]["supported"], true);
        assert_eq!(strict["binding"]["model_scope"]["blockers"], json!([]));
        assert_eq!(strict["binding"]["model_scope"]["certifies_tax_law"], false);
        assert_eq!(receipt["binding"]["model_scope"]["supported"], false);
        let limits = investment["limitations"].as_array().unwrap();
        assert!(!limits.contains(&json!("fund_routes_do_not_certify_complete_coverage")));
        assert_eq!(
            investment["direct_bond_tax_scope"],
            "not_applicable_fund_shares_or_deferred_funds"
        );
        assert_eq!(investment["oid"], "not_applicable_to_fund_shareholder");
        assert!(!limits.contains(&json!("no_premium_amortization_election")));
        assert!(!limits.contains(&json!("oid_not_modeled")));
        let fallback = &receipt["binding"]["investment_accounting"];
        assert_eq!(fallback["direct_bond_tax_scope"], "direct_or_unresolved");
        assert!(
            fallback["limitations"]
                .as_array()
                .unwrap()
                .contains(&json!("oid_not_modeled"))
        );
        assert!(limits.contains(&json!("fund_calibration_pending")));
        if income_fund {
            for limitation in inputs.receipt()["fund_model_limitations"]
                .as_array()
                .unwrap()
            {
                assert!(limits.contains(limitation));
            }
        }
        assert!(limits.contains(&json!(
            "loss_deferral_identity_quantity_and_history_unverified"
        )));
        if run_paths {
            args.validate_only = false;
            run(args).unwrap();
            assert!(score.exists()); // Full native replay reconciles taxes before producing this output.
            let scores = std::fs::read_to_string(&score).unwrap();
            let worlds: Vec<_> = scores
                .lines()
                .skip(1)
                .map(|line| line.split(',').next().unwrap().parse::<u64>().unwrap())
                .collect();
            assert_eq!(worlds, vec![33217, 33218]);
        }
    }

    #[test]
    fn investment_receipt_distinguishes_cash_income_from_unsupported_real_safe_asset() {
        let args = |safe| {
            TestCli::try_parse_from([
                "test",
                "--plan",
                "x.yaml",
                "--trial",
                "x.json",
                "--market_deck",
                "global-developed-with-housing",
                "--global_safe_asset",
                safe,
            ])
            .unwrap()
            .args
        };
        let bill = investment_accounting(&args("nominal-bill"));
        assert_eq!(
            bill["cash_interest"],
            "monthly_ordinary_income_reinvested_same_account"
        );
        assert_eq!(
            bill["basis_units"],
            "nominal_cost_reexpressed_in_real_units_each_growth_step"
        );
        assert_eq!(bill["tax_reference_validated"], false);
        let tips = investment_accounting(&args("real-tips"));
        assert_eq!(tips["bond_model"], "idealized_constant_real_return");
        assert_eq!(tips["cash_interest"], "not_emitted");
        assert_eq!(tips["oid"], "not_modeled");
        assert_eq!(tips["tax_reference_validated"], false);
    }

    #[test]
    fn hazard_flags_default_to_none_so_yaml_supplies_the_default() {
        // No `--unemployment/--disability/--fx_risk` → all `None`. `run()`
        // then fills each from the plan YAML's `hazards:` block via
        // `get_or_insert`, so the household.yaml value is the live default.
        let cli = TestCli::try_parse_from([
            "test",
            "--plan",
            "x.yaml",
            "--trial",
            "x.json",
            "--initial_wealth",
            "1.0",
        ])
        .expect("default parse");
        assert_eq!(cli.args.unemployment, None);
        assert_eq!(cli.args.disability, None);
        assert_eq!(cli.args.fx_risk, None);
    }

    #[test]
    fn hazard_flags_override_to_some_when_passed() {
        // An explicit flag parses to `Some(..)`, which `get_or_insert` leaves
        // untouched — the CLI wins over the YAML default.
        let cli = TestCli::try_parse_from([
            "test",
            "--plan",
            "x.yaml",
            "--trial",
            "x.json",
            "--initial_wealth",
            "1.0",
            "--unemployment=false",
            "--disability",
            "false",
            "--fx_risk",
            "off",
        ])
        .expect("override parse");
        assert_eq!(cli.args.unemployment, Some(false));
        assert_eq!(cli.args.disability, Some(false));
        assert_eq!(cli.args.fx_risk, Some(FxRisk::Off));
    }

    /// Direct test of the CA-loss-bank chronological threading in
    /// `settle_path_years` (per-member, ADR 0045 §3). Two tax years each
    /// receive a $200k LTCG to a single member; with the 50% inclusion rule
    /// that is $100k of CA-taxable gain per year.
    ///
    /// A $100k bank covers exactly one year of included gain. The test
    /// verifies:
    ///   (1) A seeded bank reduces CA tax relative to zero-bank (sheltering
    ///       works).
    ///   (2) The bank is carried chronologically: it is exhausted in year 1
    ///       and NOT re-applied fresh to year 2, so the banked-total is still
    ///       POSITIVE (year 2 is taxed). This rules out a per-year reset bug.
    #[test]
    fn settle_path_years_threads_ca_loss_bank_chronologically() {
        use cashflow::event::CashflowEvent;
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::MemberId;
        use domain::time::Date;
        use tax::ca::CaLossCarryforward;

        let member = MemberId::from_path_local(0, 0);
        let ltcg_facets = FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::LTCG,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };

        // Two $200k LTCG income events — one in each of 2030 and 2031.
        // The date must fall in that year so `TaxReturnProjection::observe`
        // buckets the event into the correct `TaxYear`.
        let ev_2030 = CashflowEvent::IncomeObserved {
            id: "cg_2030".into(),
            category: "capital_gain".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(200_000, 0)),
            at: Date::from_ymd(2030, 12, 1).unwrap(),
            facets: ltcg_facets.clone(),
        };
        let ev_2031 = CashflowEvent::IncomeObserved {
            id: "cg_2031".into(),
            category: "capital_gain".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(200_000, 0)),
            at: Date::from_ymd(2031, 12, 1).unwrap(),
            facets: ltcg_facets,
        };

        let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        let mut ca_proj = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
        for ev in [&ev_2030, &ev_2031] {
            us_proj.observe(ev);
            ca_proj.observe(ev);
        }
        let mut ca_per_member = BTreeMap::new();
        ca_per_member.insert(member, ca_proj);

        let years = [2030, 2031];

        // Baseline: zero bank → both years are fully taxed.
        let (_, ca_zero, _) = settle_path_years(
            &us_proj,
            &ca_per_member,
            &years,
            BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            &[],
            tax::fx::pinned_cad_usd(),
        );

        // A $100k bank for this member shelters exactly one year's included
        // gain ($100k at 50% inclusion of $200k).
        let mut banks = BTreeMap::new();
        banks.insert(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(100_000, 0))),
        );
        let (_, ca_banked, _) = settle_path_years(
            &us_proj,
            &ca_per_member,
            &years,
            banks,
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            &[],
            tax::fx::pinned_cad_usd(),
        );

        assert!(
            ca_banked < ca_zero,
            "seeded bank must reduce reported CA tax (zero={ca_zero}, banked={ca_banked})"
        );
        // Threading guard: if the bank were re-applied fresh per year it would
        // shelter both years, driving ca_banked to zero (or near zero for a
        // well-funded household). But it should be exhausted after year 2030,
        // leaving year 2031 fully taxed — so the banked total must remain
        // strictly positive.
        assert!(
            ca_banked > Decimal::ZERO,
            "bank must thread/exhaust, not re-apply per year (banked={ca_banked})"
        );
    }

    /// Direct test of the US §1212 capital-loss carryover chronological
    /// threading in `settle_path_years` (nqt Task 5). Year 1 realizes a net
    /// LONG-term capital loss; year 2 realizes a LONG-term capital gain.
    ///
    /// With the carryover threaded year-over-year, year 1's banked LT loss
    /// shelters year 2's LT gain, so the path's total US tax is STRICTLY LESS
    /// than the same path with the year-1 loss removed (the LT loss would
    /// otherwise evaporate against a clamped-to-zero year-1 LTCG, leaving
    /// year 2 fully taxed). This proves cross-year US sheltering in the
    /// authoritative totals.
    #[test]
    fn settle_path_years_threads_us_loss_carryover_chronologically() {
        use cashflow::event::CashflowEvent;
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::MemberId;
        use domain::time::Date;
        use tax::us::loss_carryover::UsCapitalLossCarryover;

        let member = MemberId::from_path_local(0, 0);
        let ltcg_facets = FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::LTCG,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };

        // Year-1 net LONG-term capital LOSS (negative amount → negative
        // us_1040_sch_d_long_term). Year-2 LONG-term capital GAIN of the same
        // magnitude. Both go to the (MFJ-joint) US return.
        let loss_2030 = CashflowEvent::IncomeObserved {
            id: "lt_loss_2030".into(),
            category: "capital_loss".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(-300_000, 0)),
            at: Date::from_ymd(2030, 12, 1).unwrap(),
            facets: ltcg_facets.clone(),
        };
        let gain_2031 = CashflowEvent::IncomeObserved {
            id: "lt_gain_2031".into(),
            category: "capital_gain".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(300_000, 0)),
            at: Date::from_ymd(2031, 12, 1).unwrap(),
            facets: ltcg_facets,
        };

        let years = [2030, 2031];

        // Build per-jurisdiction projections for the loss-then-gain path.
        let project = |events: &[&CashflowEvent]| {
            let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
            let mut ca_proj = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
            for ev in events {
                us_proj.observe(ev);
                ca_proj.observe(ev);
            }
            let mut ca_per_member = BTreeMap::new();
            ca_per_member.insert(member, ca_proj);
            (us_proj, ca_per_member)
        };

        // Path A: year-1 loss banks, then shelters year-2 gain.
        let (us_with_loss, ca_with_loss) = project(&[&loss_2030, &gain_2031]);
        let (us_paid_with_loss, _, _) = settle_path_years(
            &us_with_loss,
            &ca_with_loss,
            &years,
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
            &[],
            tax::fx::pinned_cad_usd(),
        );

        // Path B: same year-2 gain, NO year-1 loss to bank.
        let (us_no_loss, ca_no_loss) = project(&[&gain_2031]);
        let (us_paid_no_loss, _, _) = settle_path_years(
            &us_no_loss,
            &ca_no_loss,
            &years,
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
            &[],
            tax::fx::pinned_cad_usd(),
        );

        assert!(
            us_paid_with_loss < us_paid_no_loss,
            "year-1 LT loss must thread forward and shelter year-2 LT gain, \
             lowering total US tax (with_loss={us_paid_with_loss}, \
             no_loss={us_paid_no_loss})"
        );
    }

    /// Per-member CA total = Σ member CA settlements (ADR 0045 §3). Two
    /// members each earn $120k of employment salary; `path_tax_totals` must
    /// build one CA projection per distinct member, settle each on its own
    /// brackets/BPA, and sum — NOT fold both into one aggregate return.
    ///
    /// Employment income (CA's progressive fed+BC rates exceed the US MFJ
    /// rate at this level, so the treaty FTC leaves a positive CA residual)
    /// makes the per-member-vs-aggregate split observable: splitting $240k
    /// across two members (two BPAs + two separate bracket climbs) yields a
    /// strictly LOWER household CA tax than the same $240k on one return.
    #[test]
    fn path_tax_totals_sums_per_member_ca() {
        use cashflow::codec;
        use cashflow::event::CashflowEvent;
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, MemberId};
        use domain::time::{Date, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};

        let member_a = MemberId::from_path_local(0, 0);
        let member_b = MemberId::from_path_local(0, 1);
        let salary_facets = FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };
        let income = |id: &str, m: MemberId| CashflowEvent::IncomeObserved {
            id: id.into(),
            category: "salary".into(),
            member: m,
            amount: Currency::<USD>::new(Decimal::new(120_000, 0)),
            at: Date::from_ymd(2030, 12, 1).unwrap(),
            facets: salary_facets.clone(),
        };

        // Build a real EventLog with one income event per member (encoded
        // via the cashflow codec, exactly as the MC path materializes them).
        let mut log = EventLog::in_memory();
        let at = Timestamp::from_date(Date::from_ymd(2030, 12, 1).unwrap());
        let actor = Actor::System(SystemActor::Sampler(SamplerId("test".into())));
        for (id, m) in [("member_a_salary", member_a), ("member_b_salary", member_b)] {
            log.append(codec::encode(
                &income(id, m),
                EventId::new(),
                at,
                at,
                actor.clone(),
            ))
            .unwrap();
        }

        let years = [2030];

        // Per-member path: two distinct members ⇒ two CA returns, each $120k
        // salary on its own brackets/BPA.
        let (_, ca_per_member, _) = path_tax_totals(
            &log,
            &years,
            &BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
        );
        let mut observed_ca = 0.0;
        let observed = tax_optimize::path_tax_totals_observed(
            &log,
            &years,
            &BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            |year, _, ca, _, state| {
                assert_eq!(year, 2030);
                observed_ca += ca.amount().to_string().parse::<f64>().unwrap();
                assert_eq!(
                    state.loss_state().1,
                    tax::us::loss_carryover::UsCapitalLossCarryover::zero()
                );
            },
        );
        assert_eq!(observed.1, ca_per_member);
        assert_eq!(observed_ca, ca_per_member);

        // Reference: the same total ($240k) on a SINGLE aggregate CA return
        // (one BPA, one bracket climb).
        let agg_member = MemberId::from_path_local(0, 99);
        let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        let mut agg_ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, agg_member);
        for id in ["member_a_salary", "member_b_salary"] {
            let ev = income(id, agg_member);
            us_proj.observe(&ev);
            agg_ca.observe(&ev);
        }
        let mut agg_map = BTreeMap::new();
        agg_map.insert(agg_member, agg_ca);
        let (_, ca_aggregate, _) = settle_path_years(
            &us_proj,
            &agg_map,
            &years,
            BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            &[],
            tax::fx::pinned_cad_usd(),
        );

        // Two BPAs + two separate bracket progressions ⇒ the per-member
        // household CA tax is strictly less than the single-aggregate tax.
        assert!(
            ca_per_member > 0.0,
            "per-member CA tax should be positive (per_member={ca_per_member})"
        );
        assert!(
            Decimal::try_from(ca_per_member).unwrap() < ca_aggregate,
            "per-member CA (two returns) must be < single aggregate \
             (per_member={ca_per_member}, aggregate={ca_aggregate})"
        );
    }

    /// Ordinary income arrives in the log as `RecurringIncomeStarted`
    /// streams (salary/SE), NOT pre-materialized `IncomeObserved`. Before
    /// merrillfront-9zk.60, `path_tax_totals` only observed the log's
    /// existing `IncomeObserved`, so a salary-only path produced ZERO
    /// income tax (the bug). After the fix, `path_tax_totals` materializes
    /// the recurring stream into `IncomeObserved` for the tax layer, so US
    /// `us_1040_line_1a` + per-member CA `ca_t1_line_10100` populate and the
    /// household owes positive income tax.
    #[test]
    fn path_tax_totals_taxes_recurring_salary_income() {
        use cashflow::codec;
        use cashflow::event::{CashflowEvent, Period};
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, MemberId, RecurringId};
        use domain::time::{Date, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};

        let member_a = MemberId::from_path_local(0, 0);
        let salary_facets = FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };

        // A $10k/month salary stream active across 2030 — arrives as a
        // RecurringIncomeStarted, exactly as the plan-loader emits it. No
        // pre-materialized IncomeObserved in the log.
        let salary = CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "salary".into(),
            member: member_a,
            amount_per_period: Currency::<USD>::new(Decimal::new(10_000, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2030, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2030, 12, 31).unwrap()),
            facets: salary_facets,
        };

        let mut log = EventLog::in_memory();
        let at = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let actor = Actor::System(SystemActor::Sampler(SamplerId("test".into())));
        log.append(codec::encode(&salary, EventId::new(), at, at, actor))
            .unwrap();

        let years = [2030];

        let (us_paid, ca_paid, _ftc) = path_tax_totals(
            &log,
            &years,
            &BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
        );

        // Salary is ordinary income → US + CA income tax. Before the fix
        // both are zero (salary never materialized into the tax layer).
        assert!(
            us_paid > 0.0,
            "US income tax on $120k salary must be positive (us_paid={us_paid})"
        );
        assert!(
            ca_paid > 0.0,
            "CA income tax on $120k salary must be positive after FTC \
             (ca_paid={ca_paid})"
        );
    }

    /// merrillfront-9zk.66 (regression): a mid-year LAST death has no December
    /// turn, so its year is absent from the December-only `years` set. Before
    /// the fix `path_tax_totals` never settled it — the terminal
    /// deemed-disposition gain (ITA §70(5)) was dropped from the reported
    /// lifetime tax (reported < paid; the in-path rewriter debits it at the
    /// death turn). The fix detects the last `MemberDeceased` in the log,
    /// settles its year under the terminal rule (rule B), and reports it.
    #[test]
    fn path_tax_totals_settles_mid_year_terminal_deemed_disposition() {
        use cashflow::codec;
        use cashflow::event::CashflowEvent;
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId};
        use domain::time::{Date, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};

        let member_a = MemberId::from_path_local(0, 0);
        let actor = Actor::System(SystemActor::Sampler(SamplerId("test".into())));
        let at = Timestamp::from_date(Date::from_ymd(2050, 6, 1).unwrap());

        // Deemed-disposition LTCG realized at the LAST death (mid-year, June
        // 2050). CA-taxed (50% inclusion); US excludes it (IRC §1014 step-up).
        let deemed = CashflowEvent::IncomeObserved {
            id: "deemed".into(),
            category: "deemed_disposition".into(),
            member: member_a,
            amount: Currency::<USD>::new(Decimal::new(1_000_000, 0)),
            at: Date::from_ymd(2050, 6, 1).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::DeemedDispositionGain,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        let mut log = EventLog::in_memory();
        log.append(codec::encode(
            &deemed,
            EventId::new(),
            at,
            at,
            actor.clone(),
        ))
        .unwrap();
        // The last death lands mid-year (so there is no December 2050 turn).
        log.append(plan::codec::household::encode(
            &plan::HouseholdEvent::MemberDeceased {
                household: HouseholdId::new(),
                member: member_a,
                wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
            },
            EventId::new(),
            at,
            at,
            actor,
        ))
        .unwrap();

        // December-settled-years set excludes 2050 (the mid-year death year).
        let years = [2049];

        let (_us_paid, ca_paid, _ftc) = path_tax_totals(
            &log,
            &years,
            &BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
        );

        // The terminal deemed-disposition gain must be settled + reported even
        // though 2050 has no December turn. Before the fix: ca_paid == 0.
        assert!(
            ca_paid > 0.0,
            "mid-year terminal deemed-disposition CA tax must be reported (ca_paid={ca_paid})"
        );
    }
}

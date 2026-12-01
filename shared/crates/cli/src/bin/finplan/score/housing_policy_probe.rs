//! Household-backed, one-decision development probe. The authored stress tree
//! tests composition and accounting, not a stochastic conditional forecast.
mod design;
use super::{household_runner::Setup, output::sha256_hex};
use crate::registry::RunContext;
use anyhow::{Context, Result, ensure};
use design::Design;
use scoring::goal_utility::{PathUtility, Profile, funding, housing};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Mutex,
};
use strategy::conditional_plan::{
    PolicyError,
    native::{NativePolicy, NativeSpec},
};

#[derive(Serialize)]
struct Life {
    score: PathUtility,
    essential_failure: bool,
    funding: BTreeMap<String, funding::Attainment>,
    evidence: scoring::trade_value::Observation,
    observed_prefix_sha256: String,
    nominal_tax_report_sha256: String,
    #[serde(skip)]
    decision_book: sim::PortfolioState,
}

fn profile(ctx: &RunContext<'_>, design: &Design, spec: &NativeSpec) -> Result<Profile> {
    design.profile(spec, &scoring::goal_plans_from_specs(&ctx.plan_schema.goals), BTreeMap::from([
        ("household".into(), plan_loader::plan_fingerprint(&ctx.args.plan)?.strip_prefix("sha256:").context("unsupported household fingerprint")?.into()),
        ("scoring".into(),sha256_hex(&serde_json::to_vec(&json!({"mapping":"goal-utility-v3","goals":scoring::goal_plans_from_specs(&ctx.plan_schema.goals).iter().map(|g|&g.goal).collect::<Vec<_>>(),"engine":ctx.args.score_provenance.as_ref().map(|p|&p["engine"])}))?)),
        ("accounting".into(),sha256_hex(&serde_json::to_vec(&json!({"policy":spec,"execution":ctx.args.score_provenance.as_ref().map(|p|&p["binding"])}))?)),
    ]))
}

/// Admission is usable under --validate_only and generates no future.
pub(crate) fn admit(ctx: &RunContext<'_>, spec: &NativeSpec) -> Result<Value> {
    let path = ctx
        .args
        .housing_policy_probe
        .as_ref()
        .context("probe path required")?;
    let design: Design = serde_json::from_slice(&std::fs::read(path)?)?;
    ensure!(
        ctx.trial.strategy == "conditional-plan"
            && spec.accounted_reference
            && spec.shared.is_empty(),
        "probe needs one life and its original accounted reference; shared-life branches are not yet admitted"
    );
    ensure!(
        spec.dated_market_forecast.is_none(),
        "aggregate equity stress is not a declared per-fund dated-market shock"
    );
    ensure!(
        ctx.args.opening_trades.is_none() && ctx.args.reference_refresh.is_none(),
        "probe does not authorize trades or restart an observed household"
    );
    let p = profile(ctx, &design, spec)?;
    let phase = spec
        .housing
        .as_ref()
        .unwrap()
        .phases
        .iter()
        .find(|p| p.id == design.phase)
        .context("unknown decision phase")?;
    ensure!(
        phase.start > 0 && phase.start + 1 < phase.end,
        "decision requires a prior month and a future month"
    );
    let replays = design.prefix_equity_shocks.len()
        * design.suffix_equity_shocks.len()
        * (phase.choices.len() + 2);
    ensure!(
        replays <= design.max_replays,
        "declared replay budget exceeded: needs {replays}"
    );
    Ok(
        json!({"design":design,"profile":p,"decision_month":phase.start,"catalogue":phase.choices,
        "native_goal_order":scoring::goal_plans_from_specs(&ctx.plan_schema.goals).iter().map(|g|g.goal.id.as_str().to_owned()).collect::<Vec<_>>(),
        "incumbent_candidate_index":phase.choices.len(),
        "max_full_life_replays":replays,"worlds_generated":0,"kind":"household_housing_probe_admission",
        "recommendation_eligible":false,"execution_authority":false}),
    )
}

fn measure(
    observation: &scoring::trade_value::Observation,
    p: &Profile,
    goals: &[scoring::GoalPlan],
) -> Result<(PathUtility, BTreeMap<String, funding::Attainment>, bool)> {
    let source_ids: BTreeSet<_> = goals
        .iter()
        .map(|g| g.goal.id.as_str().to_owned())
        .collect();
    let native_outcomes: BTreeSet<_> = source_ids
        .difference(&p.spending.iter().cloned().collect())
        .cloned()
        .collect();
    let series: Vec<funding::Series> = serde_json::from_value(serde_json::to_value(
        observation
            .goal_funding_by_year
            .as_ref()
            .context("missing funding")?,
    )?)?;
    // Legacy rental grades have overlapping dollar attribution. They are
    // replaced in full by occupancy quality, not treated as separate dollars.
    let replaced: BTreeSet<_> = p
        .housing
        .iter()
        .flat_map(|h| h.replaces.iter().cloned())
        .collect();
    let native_outcomes: BTreeSet<_> = native_outcomes.difference(&replaced).cloned().collect();
    let funded = funding::measure(Some(&series), &p.spending, &native_outcomes, &source_ids)?
        .context("missing funding measure")?;
    let homes = housing::measure(
        &p.housing,
        observation.housing_periods.as_deref(),
        observation.lifespan_months,
    )?
    .context("housing trace unavailable")?;
    let mut values: BTreeMap<_, _> = funded
        .iter()
        .map(|(id, x)| (id.clone(), x.attainment))
        .collect();
    values.extend(homes.into_iter().map(|(id, x)| (id, x.attainment)));
    for (g, &value) in goals.iter().zip(&observation.goal_scores) {
        let id = g.goal.id.as_str();
        if !replaced.contains(id) && !values.contains_key(id) {
            values.insert(id.into(), value);
        }
    }
    let essential = observation
        .details
        .essential_periods
        .as_ref()
        .context("essential timeline unavailable")?;
    ensure!(
        essential.len() == observation.lifespan_months as usize
            && essential.iter().enumerate().all(|(m, p)| m == p.month),
        "incomplete essentials"
    );
    let failed = essential.iter().any(|p| p.shortfall_usd > 0.);
    // v3 scorer excludes essentials. Eligibility remains a separate output.
    Ok((p.compile()?.score(&values, 1.)?, funded, failed))
}

#[allow(clippy::too_many_arguments)]
fn life<'a>(
    ctx: &RunContext<'_>,
    setup: &Setup<'_>,
    make: &impl Fn() -> Result<NativePolicy<'a>>,
    driver: &sim::FrozenDriver,
    p: &Profile,
    phase: &strategy::conditional_plan::housing::Phase,
    choice: Option<usize>,
    expected_book: Option<&sim::PortfolioState>,
) -> Result<Life> {
    let spec: NativeSpec = serde_json::from_value(ctx.trial.params.clone())?;
    let phases = &spec.housing.as_ref().context("missing housing")?.phases;
    let position = phases
        .iter()
        .position(|p| p.id == phase.id)
        .context("missing phase")?;
    let width = phases[1].choices.len();
    let book = Mutex::new(None);
    let selector = |d: strategy::conditional_plan::native::HousingDecision<'_>| {
        if d.month == phase.start {
            if expected_book.is_some_and(|b| b != d.portfolio) {
                return Err(PolicyError(
                    "observed household state differs from selection history",
                ));
            }
            *book.lock().unwrap() = Some(d.portfolio.clone());
        }
        Ok(if d.month == phase.start {
            choice.map(|rung| choice_coordinate(d.current_index, position, width, rung))
        } else {
            None
        })
    };
    let horizon = sim::horizon::horizon_from_log(ctx.plan_log);
    let turns = super::run::monthly_turns(horizon.start_at, horizon.len_months);
    let runner = setup.runner(
        sim::ReplayChain::new([driver.clone()]),
        make()?.with_housing_selector(&selector)?,
        &turns,
        &[],
    )?;
    let result =
        runner.run_path_with_rewriter(ctx.plan_log, driver.seed, &mut setup.rewriter_factory()());
    let report = tax_optimize::nominal_report::replay(
        &result,
        &setup
            .report_policy()
            .context("nominal accounting required")?,
    )
    .map_err(anyhow::Error::msg)?;
    let prefix: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.occurred_at < turns[phase.start])
        .collect();
    let prefix_hash = sha256_hex(&serde_json::to_vec(&prefix)?);
    let mut scratch = sim::runner::CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let goals = scoring::goal_plans_from_specs(&ctx.plan_schema.goals);
    let evidence = scoring::goal_evidence_for_path(&view, &goals, scoring::lived_months(&view));
    let catalogue =
        super::resource_policy::housing_catalogue(&ctx.trial.strategy, &ctx.trial.params)?
            .context("ambiguous housing catalogue")?;
    let observation =
        scoring::trade_value::observe(&view, 0., &evidence.funded_planned, &evidence.scores)?
            .with_goal_years(&goals, evidence.years)
            .with_housing_quality(&view, Some(&catalogue));
    let (score, funding, essential_failure) = measure(&observation, p, &goals)?;
    Ok(Life {
        score,
        funding,
        essential_failure,
        evidence: observation,
        observed_prefix_sha256: prefix_hash,
        nominal_tax_report_sha256: sha256_hex(&serde_json::to_vec(
            &super::conditional_accounting::annual_rows(&report),
        )?),
        decision_book: book
            .into_inner()
            .unwrap()
            .context("household did not reach housing decision")?,
    })
}

// Native indices enumerate the product of both phase catalogues. A local
// family rung must not accidentally change the empty-nest coordinate.
fn choice_coordinate(current: usize, phase: usize, width: usize, rung: usize) -> usize {
    if phase == 0 {
        rung * width + current % width
    } else {
        current / width * width + rung
    }
}

pub(crate) fn run<'a>(
    ctx: &RunContext<'_>,
    spec: &NativeSpec,
    make: impl Fn() -> Result<NativePolicy<'a>>,
) -> Result<()> {
    let admission = admit(ctx, spec)?;
    let design: Design = serde_json::from_value(admission["design"].clone())?;
    let p: Profile = serde_json::from_value(admission["profile"].clone())?;
    let phase = spec
        .housing
        .as_ref()
        .unwrap()
        .phases
        .iter()
        .find(|p| p.id == design.phase)
        .unwrap();
    let horizon = sim::horizon::horizon_from_log(ctx.plan_log);
    let turns = super::run::monthly_turns(horizon.start_at, horizon.len_months);
    let control = sim::reference_world::Control::new(
        spec.market_forecast.context("control market required")?,
        spec.accounting
            .context("nominal accounting required")?
            .currency,
    )
    .map_err(anyhow::Error::msg)?;
    let captured = sim::ReplayChain::capture(
        control.sampler(horizon.start_at),
        ctx.plan_log,
        &turns,
        &[0],
    );
    let base = captured.driver(0).context("missing deterministic driver")?;
    // Residual security shocks are neutral in this authored control. This is
    // stated in the report, never presented as the full household risk model.
    let mut args = ctx.args.clone();
    args.security_risk_model = args
        .security_risk_model
        .as_ref()
        .map(|m| m.neutral_reference().map(std::sync::Arc::new))
        .transpose()
        .map_err(anyhow::Error::msg)?;
    eprintln!("housing probe: constructing original accounted reference");
    let setup = Setup::new(
        &make()?,
        args.sequencer
            .and_then(|m| m.sequencer())
            .context("tax mode required")?,
        horizon.start_at,
        ctx.plan_log,
        ctx.trial,
        &args,
        ctx.initial_ca_loss_banks,
        ctx.initial_us_carryover,
    )?;
    eprintln!("housing probe: original reference ready");
    let mut nodes = vec![];
    let mut current_lives = vec![];
    let mut adaptive_lives = vec![];
    let mut unresolved = 0;
    let mut runs = 0;
    for &prior in &design.prefix_equity_shocks {
        let mut prefix = base.clone();
        design::shock(&mut prefix, phase.start - 1, prior)?;
        let mut drivers = vec![];
        for &future in &design.suffix_equity_shocks {
            let mut driver = prefix.clone();
            design::shock(&mut driver, phase.start + 1, future)?;
            design::shared_prefix(&prefix, &driver, phase.start)?;
            drivers.push(driver);
        }
        let mut baseline = vec![];
        for (index, driver) in drivers.iter().enumerate() {
            eprintln!("housing probe: observed shock {prior:+.2}, incumbent continuation {index}");
            baseline.push(life(ctx, &setup, &make, driver, &p, phase, None, None)?);
            runs += 1;
        }
        let mut candidates: Vec<Vec<Life>> = vec![];
        for index in 0..phase.choices.len() {
            eprintln!(
                "housing probe: observed shock {prior:+.2}, candidate {index}/{}",
                phase.choices.len()
            );
            let mut lives = vec![];
            for (driver, baseline) in drivers.iter().zip(&baseline) {
                let outcome = life(
                    ctx,
                    &setup,
                    &make,
                    driver,
                    &p,
                    phase,
                    Some(index),
                    Some(&baseline.decision_book),
                )?;
                runs += 1;
                ensure!(
                    outcome.observed_prefix_sha256 == baseline.observed_prefix_sha256,
                    "candidate revised lived history"
                );
                funding::validate_paired(&baseline.funding, &outcome.funding)?;
                lives.push(outcome);
            }
            candidates.push(lives);
        }
        // Retaining the incumbent is itself an available policy action. Its
        // later fallback/other-phase decisions need not equal any forced entry.
        let alternatives: Vec<&[Life]> = candidates
            .iter()
            .map(Vec::as_slice)
            .chain(std::iter::once(baseline.as_slice()))
            .collect();
        let means: Vec<f64> = alternatives
            .iter()
            .map(|ls| ls.iter().map(|l| l.score.utility).sum::<f64>() / ls.len() as f64)
            .collect();
        let chosen = (0..alternatives.len())
            .filter(|&i| !alternatives[i].iter().any(|l| l.essential_failure))
            .max_by(|&a, &b| means[a].total_cmp(&means[b]).then_with(|| b.cmp(&a)));
        if let Some(index) = chosen {
            for (j, driver) in drivers.iter().enumerate() {
                let outer = life(
                    ctx,
                    &setup,
                    &make,
                    driver,
                    &p,
                    phase,
                    (index < phase.choices.len()).then_some(index),
                    Some(&baseline[j].decision_book),
                )?;
                runs += 1;
                ensure!(
                    serde_json::to_value(&outer)? == serde_json::to_value(&alternatives[index][j])?,
                    "outer replay differs from conditional arm"
                );
                adaptive_lives.push(json!({"observed_shock":prior,"future_shock":design.suffix_equity_shocks[j],"choice":index,"outcome":outer}));
            }
        } else {
            unresolved += drivers.len();
        }
        for (j, l) in baseline.iter().enumerate() {
            current_lives.push(json!({"observed_shock":prior,"future_shock":design.suffix_equity_shocks[j],"outcome":l}));
        }
        nodes.push(json!({"observed_shock":prior,"chosen":chosen,"candidate_expected_utilities":means,"candidates":alternatives}));
    }
    let total = design.prefix_equity_shocks.len() * design.suffix_equity_shocks.len();
    let summarize = |lives: &[Value]| {
        json!({"expected_utility":if lives.len()==total {Some(lives.iter().map(|v|v["outcome"]["score"]["utility"].as_f64().unwrap()).sum::<f64>()/total as f64)} else {None},
        "essential_failure_scenario_fraction":if lives.len()==total {Some(lives.iter().filter(|v|v["outcome"]["essential_failure"]==true).count() as f64/total as f64)} else {None}})
    };
    let result = json!({"schema_version":1,"kind":"household_housing_policy_probe","admission":admission,"provenance":ctx.args.score_provenance,
        "control":control,"scenario_weight":1./total as f64,"current":summarize(&current_lives),"adaptive":summarize(&adaptive_lives),
        "current_lives":current_lives,"adaptive_lives":adaptive_lives,"decision_nodes":nodes,"unresolved_scenario_mass":unresolved as f64/total as f64,
        "full_life_replays":runs,"additional_native_reference_runs":1,"additional_exogenous_control_captures":1,"scoring_futures_generated":0,"essential_risk_evidence":{"status":"insufficient_evidence","reason":"authored stress scenarios are not iid household futures","probability_interval":null},
        "estate_utility_weight":0,"preferences_approved":false,"recommendation_eligible":false,"execution_authority":false,
        "limitations":["source-loaded legacy runtime lots with native nominal tax replay; exact pooled CAD custody has not been independently source-admitted","finite authored equity shocks around the deterministic native control; not the household MC distribution","no future mortality, disability, unemployment, forced moves or security residual shocks","one utility-selected housing entry; later affordability fallback and other phase choices use the incumbent native policy","available catalogue is explicit and retained; missing alternatives are not homelessness","no additional moving-disruption utility penalty"]});
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn one_phase_choice_preserves_the_other_phase_commitment() {
        assert_eq!(choice_coordinate(11, 0, 3, 1), 5);
        assert_eq!(choice_coordinate(11, 1, 3, 0), 9);
    }
}

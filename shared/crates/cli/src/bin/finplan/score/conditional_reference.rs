//! Bound native reference construction, using the same runner/rewriter as scoring.
//! Binding excludes scoring seeds and proposed trades. The adopted marked book
//! remains upstream of the intervention; changing the continuation changes its
//! reference identity. This is a deterministic control, not mean MC wealth.
use super::{
    args::{ScoreArgs, TrialJson},
    household_runner::Setup,
    output::sha256_hex,
};
use crate::registry::RunContext;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use strategy::conditional_plan::{
    native::{NativePolicy, NativeSpec},
    reference::AccountedReference,
};

type Completed = (AccountedReference, Value);
mod snapshot;

pub(crate) struct Bound {
    world: sim::reference_world::Control,
    inputs: Value,
    sha256: String,
    opening_snapshot: snapshot::Snapshot,
}
impl Bound {
    pub(crate) fn new(ctx: &RunContext<'_>, spec: &NativeSpec) -> Result<Option<Self>> {
        if !spec.accounted_reference {
            return Ok(None);
        }
        ensure!(
            ctx.args.equity_real_drift.is_none() && ctx.args.house_real_drift.is_none(),
            "accounted reference requires the declared unshifted market forecast"
        );
        let accounting = spec
            .accounting
            .context("accounted reference lacks nominal accounting")?;
        let sampled_market = super::run::resolve_market_spec(ctx.args);
        // Bind both policy preparation and deterministic control to the same
        // resolved observations, before generating any comparison worlds.
        strategy::conditional_plan::native::PreparedNative::for_market(
            spec.clone(),
            &sampled_market,
        )?;
        let world = match sampled_market {
            sim::MarketSpec::Dated { deck, .. } => {
                sim::reference_world::Control::from_dated(&deck, accounting.currency)
            }
            _ => sim::reference_world::Control::new(
                spec.market_forecast
                    .context("accounted reference lacks market forecast")?,
                accounting.currency,
            ),
        }
        .map_err(anyhow::Error::msg)?;
        let manifest = ctx
            .args
            .score_provenance
            .as_ref()
            .context("accounted reference requires retained, input-bound score provenance")?;
        ensure!(
            manifest["engine"]["executable_sha256"]
                .as_str()
                .is_some_and(|s| s.len() == 64)
                && manifest["household"]["inputs_sha256"]
                    .as_str()
                    .is_some_and(|s| s.len() == 64),
            "accounted reference requires actual engine and adopted input identities"
        );
        let risk = ctx
            .args
            .security_risk_model
            .as_ref()
            .map(|m| {
                m.validate().map_err(anyhow::Error::msg)?;
                Ok::<_, anyhow::Error>(sha256_hex(&serde_json::to_vec(m.as_ref())?))
            })
            .transpose()?;
        let inputs = json!({"schema_version":2, "engine":manifest["engine"],
            "adopted_household":manifest["household"], "policy":ctx.trial.params,
            "marked_opening":null,
            "prepared_policy":spec,
            "accounting_and_execution":manifest["binding"],
            "tax_mode":manifest["scoring"]["tax_mode"], "control_world":world,
            "security_model_sha256":risk,
            "source_data":if spec.dated_market_forecast.is_some() {
                "dated_market_observations_bound_by_policy_and_deck_receipt_tax_data_bound_by_executable"
            } else {
                "embedded_market_and_tax_data_bound_by_executable"
            },
            "reference_scope":"adopted_opening_before_proposed_trades"});
        let sha256 = sha256_hex(&serde_json::to_vec(&inputs)?);
        Ok(Some(Self {
            world,
            inputs,
            sha256,
            opening_snapshot: snapshot::Snapshot::capture(ctx.adopted_plan_log)?,
        }))
    }
    pub(crate) fn declaration(&self) -> Value {
        json!({"input_sha256":self.sha256,"inputs":self.inputs,
            "reference_worlds_generated":0,"scoring_futures_used":false})
    }
    pub(crate) fn attach<'a>(
        &self,
        ctx: &RunContext<'_>,
        reference_policy: NativePolicy<'a>,
        policy: NativePolicy<'a>,
    ) -> Result<(NativePolicy<'a>, Value)> {
        let (reference, receipt) = self.construct(ctx, reference_policy)?;
        Ok((
            policy.with_accounted_reference(&self.sha256, reference)?,
            receipt,
        ))
    }
    fn construct(
        &self,
        ctx: &RunContext<'_>,
        reference_policy: NativePolicy<'_>,
    ) -> Result<Completed> {
        let mut args: ScoreArgs = ctx.args.clone();
        // The residual panel is zero-alpha by contract. Retain per-security
        // book/lot accounting but use unit relative gross in this control.
        args.security_risk_model = args
            .security_risk_model
            .as_ref()
            .map(|m| m.neutral_reference().map(std::sync::Arc::new))
            .transpose()
            .map_err(anyhow::Error::msg)?;
        let trial: &TrialJson = ctx.trial;
        let horizon = sim::horizon::horizon_from_log(ctx.adopted_plan_log);
        let kind = args
            .sequencer
            .and_then(|m| m.sequencer())
            .context("accounted reference requires tax settlement")?;
        let setup = Setup::new(
            &reference_policy,
            kind,
            horizon.start_at,
            ctx.adopted_plan_log,
            trial,
            &args,
            ctx.initial_ca_loss_banks,
            ctx.initial_us_carryover,
        )?;
        let report_policy = setup
            .report_policy()
            .context("accounted reference requires a nominal accounting report")?;
        let turns = super::run::monthly_turns(horizon.start_at, horizon.len_months);
        let capture = reference_policy.capture_accounted_reference(self.sha256.clone())?;
        let runner = setup.runner(self.world.sampler(horizon.start_at), capture, &turns, &[])?;
        // Fixed event-identity namespace only. The control has no random draw
        // and never receives a seed from the study's exploration or holdout.
        let (result, state) = runner.run_path_with_rewriter_and_state(
            ctx.adopted_plan_log,
            0,
            &mut setup.rewriter_factory()(),
        )?;
        tax_optimize::nominal_report::replay_modeled(&result, &report_policy)
            .map_err(anyhow::Error::msg)?;
        let reference = state.into_inner().into_accounted_reference()?;
        let observation_sha256 = sha256_hex(&serde_json::to_vec(&reference)?);
        let mut receipt = self.declaration();
        receipt["reference_worlds_generated"] = json!(1);
        receipt["observation_sha256"] = json!(observation_sha256);
        receipt["months"] = json!(reference.financial_wealth().len());
        // Compiled logs contain invocation-local UUIDs. Keep their exact bytes
        // in the completed receipt/artifact, not in the semantic cache key.
        receipt["opening_snapshot"] = serde_json::to_value(&self.opening_snapshot)?;
        Ok((reference, receipt))
    }
}

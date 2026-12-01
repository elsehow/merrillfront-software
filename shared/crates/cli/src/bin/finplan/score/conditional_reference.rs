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
use std::{
    collections::BTreeMap,
    io::Write,
    path::Path,
    sync::{Arc, Mutex},
};
use strategy::conditional_plan::{
    native::{NativePolicy, NativeSpec},
    reference::AccountedReference,
};

type Completed = (AccountedReference, Value);
mod refresh;
mod snapshot;

/// Write once alongside the existing native audit. Keep the exact serialized
/// observation bytes so downstream transports do not reimplement Rust's float
/// serialization. This retains evidence; it does not load or adopt a reference.
fn retain(directory: &Path, reference: &AccountedReference, receipt: &Value) -> Result<Value> {
    let observations = serde_json::to_string(reference)?;
    snapshot::validate_receipt(receipt)?;
    ensure!(
        receipt["input_sha256"].as_str() == Some(reference.binding())
            && receipt["observation_sha256"] == sha256_hex(observations.as_bytes())
            && receipt["months"] == reference.financial_wealth().len()
            && receipt["reference_worlds_generated"] == 1
            && receipt["scoring_futures_used"] == false,
        "retained reference differs from its completed native receipt"
    );
    let artifact = json!({
        "schema_version":1,"kind":"conditional_accounted_reference",
        "receipt":receipt,"observations_json":observations,
    });
    let bytes = serde_json::to_vec_pretty(&artifact)?;
    let directory = directory.join("accounted-references");
    std::fs::create_dir_all(&directory)?;
    let path = directory.join(format!("{}.json", reference.binding()));
    if path.exists() {
        return retained_receipt(&std::fs::read(path)?, &artifact);
    }
    let mut temporary = tempfile::NamedTempFile::new_in(&directory)?;
    temporary.write_all(&bytes)?;
    temporary.as_file().sync_all()?;
    match temporary.persist_noclobber(&path) {
        Ok(_) => Ok(receipt.clone()),
        Err(error) if error.error.kind() == std::io::ErrorKind::AlreadyExists => {
            retained_receipt(&std::fs::read(path)?, &artifact)
        }
        Err(error) => Err(error.error.into()),
    }
}

/// Recompiling identical inputs assigns fresh UUIDs. For an identical completed
/// reference, keep the first archived opening evidence and return that receipt
/// to every consumer. Nothing on disk is overwritten or silently upgraded.
fn retained_receipt(bytes: &[u8], candidate: &Value) -> Result<Value> {
    let archived: Value = serde_json::from_slice(bytes)?;
    snapshot::validate_receipt(&archived["receipt"])?;
    let without_snapshot = |value: &Value| {
        let mut value = value.clone();
        if let Some(receipt) = value["receipt"].as_object_mut() {
            receipt.remove("opening_snapshot");
        }
        value
    };
    ensure!(
        without_snapshot(&archived) == without_snapshot(candidate),
        "retained reference changed"
    );
    Ok(archived["receipt"].clone())
}

#[cfg(test)]
mod retention_tests {
    use super::*;

    #[test]
    fn retained_observations_are_idempotent_and_never_silently_replaced() {
        let reference: AccountedReference = serde_json::from_value(json!({
            "binding":"a".repeat(64),"months":[{"source":0,"data":{
                "wealth_starting":1000.,"financial_wealth_starting":1000.,
                "elasticity_of_flexible_goals_wrt_wealth":1.,
                "elasticity_of_legacy_goals_wrt_wealth":1.,
            }}]
        }))
        .unwrap();
        let bytes = serde_json::to_vec(&reference).unwrap();
        let receipt = json!({"input_sha256":reference.binding(),
            "observation_sha256":sha256_hex(&bytes),"months":1,
            "reference_worlds_generated":1,"scoring_futures_used":false,
            "opening_snapshot":snapshot::fixture()});
        let directory = tempfile::tempdir().unwrap();
        retain(directory.path(), &reference, &receipt).unwrap();
        let path = directory
            .path()
            .join("accounted-references")
            .join(format!("{}.json", reference.binding()));
        let first = std::fs::read(&path).unwrap();
        let archived: Value = serde_json::from_slice(&first).unwrap();
        assert_eq!(
            archived["receipt"]["opening_snapshot"],
            receipt["opening_snapshot"]
        );
        retain(directory.path(), &reference, &receipt).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), first);
        let mut recompiled = receipt.clone();
        let snapshot = &mut recompiled["opening_snapshot"];
        let mut envelopes: Vec<events::EventEnvelope> =
            serde_json::from_str(snapshot["events_json"].as_str().unwrap()).unwrap();
        envelopes[0].id = domain::id::EventId::new();
        let raw = serde_json::to_string(&envelopes).unwrap();
        snapshot["events_sha256"] = json!(sha256_hex(raw.as_bytes()));
        snapshot["events_json"] = json!(raw);
        assert_ne!(recompiled["opening_snapshot"], receipt["opening_snapshot"]);
        assert_eq!(
            retain(directory.path(), &reference, &recompiled).unwrap(),
            receipt
        );
        assert_eq!(std::fs::read(&path).unwrap(), first);
        let mut corrupt = receipt.clone();
        corrupt["opening_snapshot"]["events_json"] = json!("[]");
        let empty_directory = tempfile::tempdir().unwrap();
        assert!(retain(empty_directory.path(), &reference, &corrupt).is_err());
        assert!(!empty_directory.path().join("accounted-references").exists());
        let mut changed = receipt.clone();
        changed["observation_sha256"] = json!("b".repeat(64));
        assert!(retain(directory.path(), &reference, &changed).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), first);
        std::fs::write(&path, b"changed").unwrap();
        assert!(retain(directory.path(), &reference, &receipt).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"changed");
    }
}

/// Invocation-local reuse of complete native references. No process-global or
/// disk cache, candidate state, scoring result or scoring-world seed is retained.
#[derive(Clone, Default)]
pub(crate) struct Cache(Arc<Mutex<BTreeMap<String, Completed>>>);
impl Cache {
    pub(super) fn get_or_build(
        &self,
        binding: &str,
        build: impl FnOnce() -> Result<Completed>,
    ) -> Result<Completed> {
        // Opening candidates are currently sequential. Holding the lock also
        // prevents duplicate construction if admission later becomes parallel.
        // Native path execution never calls this cache recursively.
        let mut entries = self
            .0
            .lock()
            .map_err(|_| anyhow::anyhow!("reference cache poisoned"))?;
        if let Some(completed) = entries.get(binding) {
            return Ok(completed.clone());
        }
        let completed = build()?;
        ensure!(
            completed.0.binding() == binding
                && completed.1["input_sha256"].as_str() == Some(binding),
            "constructed reference differs from its cache binding"
        );
        entries.insert(binding.to_owned(), completed.clone());
        Ok(completed)
    }
}

pub(crate) struct Bound {
    world: sim::reference_world::Control,
    inputs: Value,
    sha256: String,
    restored: Option<refresh::Restored>,
    opening_snapshot: snapshot::Snapshot,
}
impl Bound {
    pub(crate) fn new(ctx: &RunContext<'_>, spec: &NativeSpec) -> Result<Option<Self>> {
        if !spec.accounted_reference {
            ensure!(
                ctx.args.reference_refresh.is_none(),
                "reference refresh requires accounted_reference"
            );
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
        let mut inputs = json!({"schema_version":2, "engine":manifest["engine"],
            "adopted_household":manifest["household"], "policy":ctx.trial.params,
            "marked_opening":ctx.args.reference_opening_facts,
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
        if let Some(openings) = &ctx.args.pooled_openings {
            inputs["native_custody_sha256"] = json!(openings.comparison_identity()?.adopted_sha256);
            inputs["native_custody_identity_scope"] =
                json!(openings.comparison_identity()?.identity_scope);
        }
        let sha256 = sha256_hex(&serde_json::to_vec(&inputs)?);
        let restored = refresh::load(ctx.args, &inputs)?;
        Ok(Some(Self {
            world,
            inputs,
            sha256,
            restored,
            opening_snapshot: snapshot::Snapshot::capture(ctx.adopted_plan_log)?,
        }))
    }
    pub(crate) fn declaration(&self) -> Value {
        if let Some(restored) = &self.restored {
            let mut declaration = restored.completed.1.clone();
            declaration
                .as_object_mut()
                .unwrap()
                .remove("observation_sha256");
            declaration.as_object_mut().unwrap().remove("months");
            declaration
                .as_object_mut()
                .unwrap()
                .remove("opening_snapshot");
            declaration["reference_worlds_generated"] = json!(0);
            return declaration;
        }
        json!({"input_sha256":self.sha256,"inputs":self.inputs,
            "reference_worlds_generated":0,"scoring_futures_used":false})
    }
    pub(crate) fn refresh_declaration(&self) -> Option<&Value> {
        self.restored.as_ref().map(|r| &r.declaration)
    }
    pub(crate) fn attach<'a>(
        &self,
        ctx: &RunContext<'_>,
        reference_policy: NativePolicy<'a>,
        policy: NativePolicy<'a>,
    ) -> Result<(NativePolicy<'a>, Value)> {
        if let Some(restored) = &self.restored {
            let (reference, mut receipt) = restored.completed.clone();
            if let Some(directory) = &ctx.args.opening_audit_dir {
                receipt = retain(directory, &reference, &receipt)?;
            }
            let binding = reference.binding().to_owned();
            let policy =
                policy.with_continued_reference(&binding, reference, restored.coordinates)?;
            return Ok((policy, receipt));
        }
        let (reference, mut receipt) = ctx
            .args
            .reference_cache
            .get_or_build(&self.sha256, || self.construct(ctx, reference_policy))?;
        if let Some(directory) = &ctx.args.opening_audit_dir {
            receipt = retain(directory, &reference, &receipt)?;
        }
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
        args.pooled_openings = args
            .pooled_openings
            .as_ref()
            .map(sim::opening_sales::PairedOpening::for_reference);
        args.batch_replay = None;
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
        );
        tax_optimize::nominal_report::replay(&result, &report_policy)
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

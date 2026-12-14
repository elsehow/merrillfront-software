//! Bind recording to the resolved production inputs, independently of the
//! caller's continuation label. This is an identity check, not admission of
//! real-world observations or certification of the financial model.
use super::{PersistableRewriter, Setup};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sim::runner::checkpoint::{CheckpointRewriter, Context as CheckpointContext};
use sim::{Action, ActionRewriter, SimView};

#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Sources {
    schema_version: u32,
    run_manifest: Value,
    compiled_opening_sha256: String,
    runtime_inputs: Value,
}

impl Sources {
    fn contains_world(&self, context: &CheckpointContext<'_>) -> bool {
        self.runtime_inputs["seeds"]
            .as_array()
            .is_some_and(|seeds| seeds.iter().any(|seed| seed.as_u64() == Some(context.seed)))
    }

    pub(super) fn capture(setup: &Setup<'_>) -> Result<Self> {
        use super::super::output::{seed_digest, sha256_hex};
        use crate::score_provenance::hash_file;
        let manifest = setup
            .args
            .score_provenance
            .as_ref()
            .context("checkpoint recording requires resolved run provenance")?;
        ensure!(
            manifest["schema_version"] == 1
                && manifest["engine"]["executable_sha256"] == hash_file(&std::env::current_exe()?)?,
            "checkpoint provenance differs from the running executable"
        );
        ensure!(
            setup.trial.strategy == "conditional-plan"
                && manifest["decision"]["strategy"] == setup.trial.strategy
                && manifest["decision"]["params"] == setup.trial.params
                && manifest["scoring"]["tax_mode"] == setup.kind.as_str()
                && setup.accounting.is_some(),
            "checkpoint provenance differs from the native decision or accounting mode"
        );
        ensure!(
            manifest["binding"]["household_accounting"] == json!(setup.accounting)
                && manifest["futures"]["seed_count"] == setup.trial.seeds.len()
                && manifest["futures"]["seed_digest"] == seed_digest(&setup.trial.seeds)
                && manifest["compatibility"]["worlds"]
                    .as_object()
                    .is_some_and(|m| !m.is_empty()),
            "checkpoint provenance lacks matching accounting or world identities"
        );
        for field in ["inputs_sha256", "declared_inputs_sha256", "plan_sha256"] {
            ensure!(
                manifest["household"][field]
                    .as_str()
                    .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())),
                "checkpoint provenance lacks household source identity: {field}"
            );
        }
        ensure!(
            manifest["household"]["plan_sha256"] == hash_file(&setup.args.plan)?,
            "checkpoint plan source changed after resolution"
        );
        let market = setup
            .args
            .resolved_market_inputs
            .as_ref()
            .map(|m| m.receipt());
        ensure!(
            manifest["binding"]["market_inputs"] == json!(market),
            "checkpoint dated market differs from resolved provenance"
        );
        let opening = serde_json::to_vec(&setup.plan_log.iter().collect::<Vec<_>>())?;
        let custody = setup
            .args
            .pooled_openings
            .as_ref()
            .map(|p| p.comparison_identity())
            .transpose()?;
        let risk = setup
            .args
            .security_risk_model
            .as_ref()
            .map(|model| serde_json::to_vec(model.as_ref()).map(|bytes| sha256_hex(&bytes)))
            .transpose()?;
        Ok(Self {
            schema_version: 1,
            run_manifest: manifest.clone(),
            compiled_opening_sha256: sha256_hex(&opening),
            runtime_inputs: json!({"strategy":setup.trial.strategy,
                "params":setup.trial.params,"seeds":setup.trial.seeds,
                "tail_alpha":setup.trial.tail_alpha,"custody":custody,
                "security_model_sha256":risk,"accounting":setup.accounting,
                "opening_trade":setup.args.opening_trade_receipt}),
        })
    }
}

pub(super) struct Rewriter {
    inner: PersistableRewriter,
    sources: Sources,
}
impl Rewriter {
    pub(super) fn new(inner: PersistableRewriter, sources: Sources) -> Self {
        Self { inner, sources }
    }
}
impl ActionRewriter for Rewriter {
    fn needs_cashflow_prices(&self) -> bool {
        self.inner.needs_cashflow_prices()
    }
    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: domain::time::Timestamp,
    ) -> Result<Option<sim::tax_state::TaxForecast>, sim::Refused> {
        self.inner.project_tax(view, now)
    }
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        view: &SimView<'_>,
        now: domain::time::Timestamp,
    ) -> Vec<Action> {
        self.inner.rewrite(actions, view, now)
    }
    fn settle(
        &mut self,
        actions: Vec<Action>,
        view: &SimView<'_>,
        now: domain::time::Timestamp,
    ) -> Result<Vec<Action>, sim::Refused> {
        self.inner.settle(actions, view, now)
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Archive {
    sources: Sources,
    state: Value,
}
impl CheckpointRewriter for Rewriter {
    type Archive = Archive;
    fn capture(&self, context: &CheckpointContext<'_>) -> Result<Archive, String> {
        if !self.sources.contains_world(context) {
            return Err("checkpoint world is outside the declared run".into());
        }
        Ok(Archive {
            sources: self.sources.clone(),
            state: self.inner.capture(context)?,
        })
    }
    fn restore(
        &mut self,
        saved: &Archive,
        log: &events::EventLog,
        context: &CheckpointContext<'_>,
    ) -> Result<(), String> {
        if saved.sources != self.sources || !self.sources.contains_world(context) {
            return Err(
                "checkpoint executable, source inputs or resolved run manifest differ".into(),
            );
        }
        self.inner.restore(&saved.state, log, context)
    }
}

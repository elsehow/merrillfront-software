//! Nominal tax-rewriter checkpoint component. Its account payments, arrears and
//! source log belong to the enclosing native runner checkpoint. Restore must
//! occur only at that runner's complete-turn boundary, never between emitting
//! a tax payment action and applying it to the portfolio.
use super::*;
use serde::{Deserialize, Serialize};

impl sim::runner::checkpoint::CheckpointRewriter for TaxSettlementRewriter {
    type Archive = Archive;
    fn capture(&self, context: &sim::runner::checkpoint::Context<'_>) -> Result<Archive, String> {
        self.archive(context.binding)
    }
    fn restore(
        &mut self,
        saved: &Archive,
        log: &events::EventLog,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        self.restore_checkpoint(saved, log, context.binding)
    }
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Configuration {
    account_types: BTreeMap<AccountId, AccountType>,
    fx_pinned: bool,
    withholding_rates: BTreeMap<i32, f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    native_tax_evidence: Option<BTreeMap<i32, tax::engine::native::TaxEvidence>>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    modeled_native_tax: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    table_amendments: Vec<TableAmendment>,
    project_taxes: bool,
    forecast_sources: Option<String>,
    preview_consumption: bool,
    table_index: AnnualOpeningTableIndex,
    opening_tax_state: crate::threader::archive::Archive,
}
impl Configuration {
    fn capture(rewriter: &TaxSettlementRewriter) -> Result<Self, String> {
        let ledger::Ledger::Nominal {
            index, threader, ..
        } = &rewriter.ledger
        else {
            return Err("tax continuation requires nominal accounting".into());
        };
        Ok(Self {
            account_types: rewriter.account_types.clone(),
            fx_pinned: rewriter.fx_pinned,
            withholding_rates: rewriter.withholding_rates.clone(),
            native_tax_evidence: rewriter.native_tax_evidence.clone(),
            modeled_native_tax: rewriter.modeled_native_tax,
            table_amendments: rewriter.table_amendments.clone(),
            project_taxes: rewriter.project_taxes,
            forecast_sources: rewriter
                .forecast_sources
                .as_ref()
                .map(|s| s.binding_sha256())
                .transpose()
                .map_err(|e| e.to_string())?,
            preview_consumption: rewriter.preview_consumption,
            table_index: *index,
            opening_tax_state: threader.archive()?.opening(),
        })
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    continuation_binding: String,
    configuration: Configuration,
    ledger: super::ledger::archive::Archive,
    settled_years: BTreeSet<i32>,
}
fn valid_binding(binding: &str) -> bool {
    binding.len() == 64 && binding.bytes().all(|c| c.is_ascii_hexdigit())
}

impl TaxSettlementRewriter {
    /// Only resumable executions need a recording journal. Ordinary MC paths
    /// keep the existing unrecorded constructor and its memory/performance cost.
    pub fn new_nominal_recording(
        account_types: BTreeMap<AccountId, AccountType>,
        initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
        initial_us_loss_carryover: UsCapitalLossCarryover,
        table_index: AnnualOpeningTableIndex,
    ) -> Self {
        Self::from_ledger(
            account_types,
            ledger::Ledger::recording(
                initial_ca_loss_banks,
                initial_us_loss_carryover,
                table_index,
            ),
        )
    }

    pub fn archive(&self, binding: &str) -> Result<Archive, String> {
        if !valid_binding(binding) {
            return Err("tax checkpoint requires a bound continuation identity".into());
        }
        let ledger = self.ledger.archive()?;
        if ledger.assessed_years() != self.settled_years {
            return Err("tax checkpoint is between assessment and settlement bookkeeping".into());
        }
        Ok(Archive {
            schema_version: 1,
            continuation_binding: binding.into(),
            configuration: Configuration::capture(self)?,
            ledger,
            settled_years: self.settled_years.clone(),
        })
    }

    /// Atomically restore into the same configured accounting policy. Forecast
    /// projection is a read-only cache and is rebuilt from the retained sources
    /// and actual log on demand; it is never adopted as observed tax history.
    pub fn restore_checkpoint(
        &mut self,
        saved: &Archive,
        log: &events::EventLog,
        binding: &str,
    ) -> Result<(), String> {
        if saved.schema_version != 1
            || !valid_binding(binding)
            || saved.continuation_binding != binding
            || saved.configuration != Configuration::capture(self)?
        {
            return Err("tax checkpoint engine/input binding or configuration differs".into());
        }
        if saved.ledger.assessed_years() != saved.settled_years {
            return Err("tax checkpoint settled years differ from assessments".into());
        }
        if saved.configuration.table_index != saved.ledger.index()
            || saved.configuration.opening_tax_state != saved.ledger.opening()
        {
            return Err("tax checkpoint opening state or index differs from configuration".into());
        }
        let ledger = saved
            .ledger
            .restore(log, &saved.configuration.table_amendments)?;
        if !ledger.matches_native_tax_policy(
            saved.configuration.native_tax_evidence.as_ref(),
            saved.configuration.modeled_native_tax,
        ) {
            return Err("tax checkpoint assessment evidence differs from configuration".into());
        }
        self.ledger = ledger;
        self.settled_years = saved.settled_years.clone();
        self.forecast_projection = None;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::time::Date;
    use events::{Actor, EventEnvelope, EventLog, SystemActor};
    use sim::forecast_source::{ForecastSources, SourceTemplate};
    use std::{collections::HashMap, sync::Arc};
    use tax::numeraire::TableIndices;

    fn configured(account: AccountId, owner: MemberId) -> TaxSettlementRewriter {
        TaxSettlementRewriter::new_nominal_recording(
            BTreeMap::from([(account, AccountType::Cash)]),
            BTreeMap::from([(owner, CaLossCarryforward::new(Currency::zero()))]),
            Default::default(),
            AnnualOpeningTableIndex {
                bc_indexation: Default::default(),
                opening_year: 2026,
                opening_index: TableIndices::BASE,
            },
        )
        .with_tax_forecast(true)
    }
    fn sources(log: &EventLog, start: Timestamp, end: usize) -> Arc<ForecastSources> {
        Arc::new(ForecastSources {
            start,
            sources: vec![(
                end,
                SourceTemplate::new(log, log, &HashMap::new(), start.date()).unwrap(),
            )],
        })
    }

    #[test]
    fn restore_binds_initial_balances_settings_sources_and_remains_atomic_on_rejection() {
        let (account, owner) = (AccountId::new(), MemberId::new());
        let log = EventLog::in_memory();
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let binding = "a".repeat(64);
        let mut target =
            configured(account, owner).with_forecast_sources(Some(sources(&log, start, 24)));
        let saved = target.archive(&binding).unwrap();
        let bytes = serde_json::to_vec(&saved).unwrap();
        target
            .restore_checkpoint(&serde_json::from_slice(&bytes).unwrap(), &log, &binding)
            .unwrap();
        let value = serde_json::to_value(&saved).unwrap();
        for (path, replacement) in [
            ("/schema_version", serde_json::json!(2)),
            ("/settled_years", serde_json::json!([2026])),
            ("/configuration/project_taxes", serde_json::json!(false)),
            ("/configuration/fx_pinned", serde_json::json!(true)),
            ("/ledger/index/opening_year", serde_json::json!(2027)),
            (
                "/ledger/threader/initial_us_short_term",
                serde_json::json!("1000"),
            ),
            ("/ledger/cache/source_sha256", serde_json::json!("changed")),
        ] {
            let mut bad = value.clone();
            *bad.pointer_mut(path).unwrap() = replacement;
            let bad: Archive = serde_json::from_value(bad).unwrap();
            assert!(
                target.restore_checkpoint(&bad, &log, &binding).is_err(),
                "{path}"
            );
            assert_eq!(
                serde_json::to_vec(&target.archive(&binding).unwrap()).unwrap(),
                bytes
            );
        }
        assert!(
            target
                .restore_checkpoint(&saved, &log, &"b".repeat(64))
                .is_err()
        );
        assert!(target.archive("unbound").is_err());
        assert!(
            configured(AccountId::new(), owner)
                .restore_checkpoint(&saved, &log, &binding)
                .is_err()
        );
        assert!(
            configured(account, MemberId::new())
                .restore_checkpoint(&saved, &log, &binding)
                .is_err()
        );

        // The same active source with a different future boundary is not the
        // same continuation policy. Original envelope bytes/IDs matter too.
        for end in [23, 25] {
            let mut changed =
                configured(account, owner).with_forecast_sources(Some(sources(&log, start, end)));
            assert!(changed.restore_checkpoint(&saved, &log, &binding).is_err());
        }
        let mut changed_log = EventLog::in_memory();
        changed_log
            .append(EventEnvelope {
                id: domain::id::EventId::new(),
                occurred_at: start,
                recorded_at: start,
                actor: Actor::System(SystemActor::InitialPlanIngest),
                variant: "Fixture::Source".into(),
                schema_version: 1,
                payload: vec![42],
            })
            .unwrap();
        let mut changed = configured(account, owner).with_forecast_sources(Some(sources(
            &changed_log,
            start,
            24,
        )));
        assert!(
            changed
                .restore_checkpoint(&saved, &changed_log, &binding)
                .is_err()
        );
        let mut changed = configured(account, owner).with_forecast_sources(Some(sources(
            &log,
            Timestamp::from_date(Date::from_ymd(2026, 2, 1).unwrap()),
            24,
        )));
        assert!(changed.restore_checkpoint(&saved, &log, &binding).is_err());
    }
}

//! The production balance-only withdrawal policies have no mutable path state.
//! Their exact settings must match; income-sensitive caches remain unsupported.
use super::*;
use sim::runner::checkpoint::{CheckpointRewriter, Context};

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    policy_type: String,
    configuration: String,
}
impl<W: WithdrawalSequencer + serde::Serialize> SequencerRewriter<W> {
    fn configuration(&self) -> Result<String, String> {
        if self.cache.is_some() || self.sequencer.needs_year_to_date_returns() {
            return Err("income-sensitive sequencing needs its own checkpoint contract".into());
        }
        serde_json::to_string(&(
            &self.sequencer,
            &self.account_types,
            self.reserve_pre_fold_trades,
        ))
        .map_err(|e| e.to_string())
    }
    /// Read-only check, used before restoring any later component in a chain.
    pub(crate) fn validate_archive(&self, saved: &Archive) -> Result<(), String> {
        if saved.schema_version != 1
            || saved.policy_type != std::any::type_name::<W>()
            || saved.configuration != self.configuration()?
        {
            return Err("checkpoint withdrawal-sequencing policy differs".into());
        }
        Ok(())
    }
}
impl<W: WithdrawalSequencer + serde::Serialize> CheckpointRewriter for SequencerRewriter<W> {
    type Archive = Archive;
    fn capture(&self, _: &Context<'_>) -> Result<Archive, String> {
        Ok(Archive {
            schema_version: 1,
            policy_type: std::any::type_name::<W>().into(),
            configuration: self.configuration()?,
        })
    }
    fn restore(
        &mut self,
        saved: &Archive,
        _: &events::EventLog,
        _: &Context<'_>,
    ) -> Result<(), String> {
        self.validate_archive(saved)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sequencing::{ProportionalSequencer, TaxAwareSequencer};

    #[test]
    fn sequencing_restore_binds_both_account_maps_policy_kind_and_reservations() {
        let account = AccountId::new();
        let types = BTreeMap::from([(account, AccountType::Cash)]);
        let context = Context {
            binding: &"b".repeat(64),
            seed: 42,
            last_turn: None,
            previous_turn: None,
            terminated: false,
        };
        let source = SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone());
        let saved = source.capture(&context).unwrap();
        let changed = BTreeMap::from([(account, AccountType::RothIra)]);
        for mut target in [
            SequencerRewriter::new(TaxAwareSequencer::new(changed.clone()), types.clone()),
            SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), changed),
            SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone())
                .with_trade_reservations(),
        ] {
            let before = serde_json::to_vec(&target.capture(&context).unwrap()).unwrap();
            assert!(
                target
                    .restore(&saved, &events::EventLog::in_memory(), &context)
                    .is_err()
            );
            assert_eq!(
                before,
                serde_json::to_vec(&target.capture(&context).unwrap()).unwrap()
            );
        }
        let mut proportional = SequencerRewriter::new(ProportionalSequencer, types.clone());
        assert!(
            proportional
                .restore(&saved, &events::EventLog::in_memory(), &context)
                .is_err()
        );
        let mut target = SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types);
        target
            .restore(&saved, &events::EventLog::in_memory(), &context)
            .unwrap();
    }

    #[derive(serde::Serialize)]
    struct IncomeSensitive;
    impl WithdrawalSequencer for IncomeSensitive {
        fn sequence(
            &self,
            decision: sim::action::WithdrawalDecision,
            _: &sim::PortfolioState,
            _: &AnnualReturn<USD>,
            _: &AnnualReturn<CAD>,
            _: &SimView<'_>,
        ) -> sim::action::WithdrawalDecision {
            decision
        }
    }
    #[test]
    fn income_sensitive_caches_cannot_be_dropped_on_restore() {
        let rewriter = SequencerRewriter::new(IncomeSensitive, BTreeMap::new());
        let context = Context {
            binding: &"b".repeat(64),
            seed: 42,
            last_turn: None,
            previous_turn: None,
            terminated: false,
        };
        assert!(rewriter.capture(&context).is_err());
    }
}

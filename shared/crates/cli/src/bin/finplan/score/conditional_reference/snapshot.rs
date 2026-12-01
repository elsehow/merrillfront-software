//! Immutable opening evidence for a retained reference. This preserves the
//! adopted input log, not a simulated path or a continuation-state checkpoint.
use super::sha256_hex;
use anyhow::{Result, ensure};
use events::{EventEnvelope, EventLog};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Snapshot {
    schema_version: u32,
    event_count: usize,
    events_sha256: String,
    events_json: String,
}

/// Legacy receipts support only the existing same-date route. When present,
/// archived input bytes are part of the completed receipt and artifact hash.
/// They are not a semantic cache key: loading identical inputs creates fresh
/// envelope/member/account UUIDs in the current compiler.
pub(super) fn validate_receipt(receipt: &serde_json::Value) -> Result<()> {
    if let Some(value) = receipt.get("opening_snapshot") {
        serde_json::from_value::<Snapshot>(value.clone())?.restore()?;
    }
    Ok(())
}

impl Snapshot {
    pub(super) fn capture(log: &EventLog) -> Result<Self> {
        let events_json = serde_json::to_string(&log.iter().collect::<Vec<_>>())?;
        let snapshot = Self {
            schema_version: 1,
            event_count: log.len(),
            events_sha256: sha256_hex(events_json.as_bytes()),
            events_json,
        };
        snapshot.restore()?;
        Ok(snapshot)
    }

    /// Reconstruct exact envelope/payload bytes without consulting paths in the
    /// original plan. The usual native decoders still own their interpretation.
    /// Successful restoration alone grants no later-date adoption authority.
    pub(super) fn restore(&self) -> Result<EventLog> {
        ensure!(
            self.schema_version == 1,
            "unsupported reference opening snapshot"
        );
        ensure!(
            self.events_sha256 == sha256_hex(self.events_json.as_bytes()),
            "retained reference opening events changed"
        );
        let events: Vec<EventEnvelope> = serde_json::from_str(&self.events_json)?;
        ensure!(
            !events.is_empty() && events.len() == self.event_count,
            "retained reference opening event count differs"
        );
        let mut seen = BTreeSet::new();
        let mut log = EventLog::in_memory();
        for event in events {
            ensure!(
                seen.insert(event.id),
                "duplicate reference opening event identity"
            );
            ensure!(
                !event.variant.starts_with("OpeningExecution::"),
                "reference opening snapshot contains proposed trades"
            );
            log.append(event)?;
        }
        Ok(log)
    }
}

#[cfg(test)]
pub(super) fn fixture() -> serde_json::Value {
    serde_json::to_value(Snapshot::capture(&tests::log()).unwrap()).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::{
        id::EventId,
        time::{Date, Timestamp},
    };
    use events::{Actor, SystemActor};

    pub(super) fn log() -> EventLog {
        let mut log = EventLog::in_memory();
        let at = Timestamp::from_date(Date::from_ymd(2026, 10, 5).unwrap());
        for n in 0..2 {
            log.append(EventEnvelope {
                id: EventId::from_path_local(42, n),
                occurred_at: at,
                recorded_at: at,
                actor: Actor::System(SystemActor::InitialPlanIngest),
                variant: "Fixture::OpeningFact".into(),
                schema_version: 1,
                payload: vec![n as u8, 0, 255],
            })
            .unwrap();
        }
        log
    }

    #[test]
    fn retained_opening_survives_source_changes_and_preserves_exact_envelopes() {
        let mut source = log();
        let original = source.iter().cloned().collect::<Vec<_>>();
        let captured = Snapshot::capture(&source).unwrap();
        let bytes = serde_json::to_vec(&captured).unwrap();
        source.append(original[0].clone()).unwrap();
        drop(source);
        let restored: Snapshot = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(
            restored
                .restore()
                .unwrap()
                .iter()
                .cloned()
                .collect::<Vec<_>>(),
            original
        );
        assert_eq!(serde_json::to_vec(&restored).unwrap(), bytes);
    }

    #[test]
    fn opening_archive_rejects_changed_bytes_counts_and_identity() {
        let captured = Snapshot::capture(&log()).unwrap();
        let mut changed = captured.clone();
        changed.events_json.push(' ');
        assert!(changed.restore().is_err());
        let mut changed = captured.clone();
        changed.event_count += 1;
        assert!(changed.restore().is_err());
        let mut changed = captured;
        changed.schema_version += 1;
        assert!(changed.restore().is_err());
        let mut repeated = log();
        let event = repeated.iter().next().unwrap().clone();
        repeated.append(event).unwrap();
        assert!(Snapshot::capture(&repeated).is_err());
    }

    #[test]
    fn proposed_execution_and_missing_opening_facts_cannot_be_reference_inputs() {
        assert!(Snapshot::capture(&EventLog::in_memory()).is_err());
        for variant in ["OpeningExecution::Sale", "OpeningExecution::Purchase"] {
            let mut source = log();
            let mut event = source.iter().next().unwrap().clone();
            event.id = EventId::from_path_local(42, 2);
            event.variant = variant.into();
            source.append(event).unwrap();
            assert!(Snapshot::capture(&source).is_err());
        }
    }
}

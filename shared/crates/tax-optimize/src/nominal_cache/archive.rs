//! Rebuild the incremental cache by executing its original native operations
//! against the same source prefix. No cached tax totals are trusted or supplied.
//! Recording is opt-in; forecast clones explicitly forfeit archive eligibility.
use super::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::sync::Arc;

#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum Operation {
    Advance {
        cursor: usize,
    },
    Assemble {
        cursor: usize,
        year: i32,
        cutoff: Date,
    },
    DrainRevisions,
}

#[derive(Clone)]
struct Record {
    members: BTreeSet<MemberId>,
    prices: IncomeValuations,
    operations: Vec<Operation>,
    cursor: usize,
    digest: Sha256,
    invalid: bool,
}
#[derive(Clone)]
pub(super) struct Recorder(Arc<Record>);

fn hash_event(digest: &mut Sha256, event: &events::EventEnvelope) {
    // Length framing prevents concatenation ambiguity; the complete envelope
    // includes identity, timestamps, schema and original payload bytes.
    let bytes = serde_json::to_vec(event).expect("event envelope serialization");
    digest.update((bytes.len() as u64).to_le_bytes());
    digest.update(bytes);
}
fn digest_hex(digest: &Sha256) -> String {
    format!("{:x}", digest.clone().finalize())
}

impl Recorder {
    fn new(members: BTreeSet<MemberId>) -> Self {
        Self(Arc::new(Record {
            members,
            prices: BTreeMap::new(),
            operations: vec![],
            cursor: 0,
            digest: Sha256::new(),
            invalid: false,
        }))
    }
    pub(super) fn drain(&mut self) {
        let record = Arc::make_mut(&mut self.0);
        if record.operations.last() != Some(&Operation::DrainRevisions) {
            record.operations.push(Operation::DrainRevisions);
        }
    }
    pub(super) fn advance(
        &mut self,
        log: &EventLog,
        prices: &IncomeValuations,
        year: Option<(i32, Date)>,
    ) {
        let record = Arc::make_mut(&mut self.0);
        if log.len() < record.cursor {
            record.invalid = true;
            return;
        }
        for event in log.iter().skip(record.cursor) {
            hash_event(&mut record.digest, event);
        }
        record.cursor = log.len();
        for (month, price) in prices {
            if record
                .prices
                .insert(*month, *price)
                .is_some_and(|old| old != *price)
            {
                record.invalid = true;
            }
        }
        let operation = match year {
            None => Operation::Advance {
                cursor: record.cursor,
            },
            Some((year, cutoff)) => Operation::Assemble {
                cursor: record.cursor,
                year,
                cutoff,
            },
        };
        if record.operations.last() != Some(&operation) {
            record.operations.push(operation);
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    native_observations: bool,
    members: BTreeSet<MemberId>,
    prices: Vec<(YearMonth, CashflowValuation)>,
    operations: Vec<Operation>,
    source_events: usize,
    source_sha256: String,
}

impl NominalSettlementCache {
    pub fn new_recording(members: BTreeSet<MemberId>) -> Self {
        Self {
            archive: Some(Recorder::new(members.clone())),
            ..Self::new(members)
        }
    }
    /// A disposable forecast is not observed tax history. Disable recording
    /// before extending future prices or replacing forecast-only streams.
    pub(crate) fn discard_archive(&mut self) {
        self.archive = None;
    }

    pub fn archive(&self) -> Result<Archive, &'static str> {
        let record = &self
            .archive
            .as_ref()
            .ok_or("nominal cache was not recorded or is a forecast")?
            .0;
        if record.invalid {
            return Err("nominal cache source cursor or historical prices changed");
        }
        Ok(Archive {
            schema_version: 1,
            native_observations: self.inner.records_native_observations(),
            members: record.members.clone(),
            prices: record.prices.iter().map(|(m, p)| (*m, *p)).collect(),
            operations: record.operations.clone(),
            source_events: record.cursor,
            source_sha256: digest_hex(&record.digest),
        })
    }
}

impl Archive {
    pub(crate) fn validate_ledger(
        &self,
        members: &BTreeSet<MemberId>,
        prices: &IncomeValuations,
    ) -> Result<(), String> {
        if &self.members != members || self.prices.iter().any(|(m, p)| prices.get(m) != Some(p)) {
            return Err("annual cache members or occurrence prices differ from ledger".into());
        }
        Ok(())
    }
    /// The full checkpoint binds this archive to the engine/input identities.
    /// Restore additionally requires the exact consumed log prefix. A later
    /// suffix is allowed but remains unconsumed until the caller advances.
    pub fn restore(&self, source: &EventLog) -> Result<NominalSettlementCache, String> {
        if self.schema_version != 1 || self.source_events > source.len() {
            return Err("invalid nominal cache archive version or source length".into());
        }
        let mut digest = Sha256::new();
        for event in source.iter().take(self.source_events) {
            hash_event(&mut digest, event);
        }
        if digest_hex(&digest) != self.source_sha256 {
            return Err("nominal cache source prefix changed".into());
        }
        let mut prices = BTreeMap::new();
        for (month, price) in &self.prices {
            if prices.insert(*month, *price).is_some() {
                return Err("duplicate nominal cache price month".into());
            }
        }
        let mut cache = NominalSettlementCache::new(self.members.clone());
        if self.native_observations {
            cache.record_native_observations()?;
        }
        let mut prefix = EventLog::in_memory();
        let mut events = source.iter();
        for operation in &self.operations {
            let cursor = match operation {
                Operation::Advance { cursor } | Operation::Assemble { cursor, .. } => *cursor,
                Operation::DrainRevisions => prefix.len(),
            };
            if cursor < prefix.len() || cursor > self.source_events {
                return Err("invalid nominal cache operation cursor".into());
            }
            while prefix.len() < cursor {
                prefix
                    .append(
                        events
                            .next()
                            .ok_or("missing nominal cache source event")?
                            .clone(),
                    )
                    .map_err(|e| e.to_string())?;
            }
            match operation {
                Operation::Advance { .. } => {
                    cache.advance(&prefix, &prices).map_err(|e| e.to_string())?
                }
                Operation::Assemble { year, cutoff, .. } => {
                    cache
                        .settle_year(&prefix, *year, *cutoff, &prices)
                        .map_err(|e| e.to_string())?;
                }
                Operation::DrainRevisions => {
                    cache.take_revised_years();
                }
            }
        }
        if prefix.len() != self.source_events {
            return Err("incomplete nominal cache operation history".into());
        }
        cache.archive = Some(Recorder(Arc::new(Record {
            members: self.members.clone(),
            prices,
            operations: self.operations.clone(),
            cursor: self.source_events,
            digest,
            invalid: false,
        })));
        Ok(cache)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::{
        CashflowEvent, CategoryFacet, FacetBag, TaxFacet, accounting::AccountingValuation,
    };
    use domain::{currency::Currency, id::EventId, time::Timestamp};
    use events::{Actor, SystemActor};
    use rust_decimal::Decimal;

    fn append(log: &mut EventLog, member: MemberId, amount: f64) {
        let at = Date::from_ymd(2026, 12, 15).unwrap();
        log.append(cashflow::codec::encode_accounted(
            &CashflowEvent::IncomeObserved {
                id: "late correction".into(),
                category: "tax".into(),
                member,
                amount: Currency::from_f64(amount),
                at,
                facets: FacetBag {
                    category: CategoryFacet::TaxObservation,
                    tax: TaxFacet::EmploymentSalary,
                    path_dependence: cashflow::PathDependenceFacet::Independent,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            },
            AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            EventId::new(),
            Timestamp::from_date(at),
            Timestamp::from_date(Date::from_ymd(2027, 2, 1).unwrap()),
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    }
    fn restore(cache: &NominalSettlementCache, log: &EventLog) -> NominalSettlementCache {
        let bytes = serde_json::to_vec(&cache.archive().unwrap()).unwrap();
        serde_json::from_slice::<Archive>(&bytes)
            .unwrap()
            .restore(log)
            .unwrap()
    }
    #[test]
    fn revision_drains_survive_restoration_without_losing_or_repeating_reassessment() {
        let owner = MemberId::new();
        let mut log = EventLog::in_memory();
        let mut cache = NominalSettlementCache::new_recording(BTreeSet::from([owner]));
        cache
            .settle_year(
                &log,
                2026,
                Date::from_ymd(2026, 12, 31).unwrap(),
                &BTreeMap::new(),
            )
            .unwrap();
        append(&mut log, owner, -100.);
        cache.advance(&log, &BTreeMap::new()).unwrap();
        assert_eq!(
            restore(&cache, &log).take_revised_years(),
            BTreeSet::from([2026])
        );
        assert_eq!(cache.take_revised_years(), BTreeSet::from([2026]));
        let mut copy = restore(&cache, &log);
        assert!(copy.take_revised_years().is_empty());
        append(&mut log, owner, 40.);
        for current in [&mut cache, &mut copy] {
            current.advance(&log, &BTreeMap::new()).unwrap();
            assert_eq!(current.take_revised_years(), BTreeSet::from([2026]));
            assert!(restore(current, &log).take_revised_years().is_empty());
        }
        assert_eq!(
            cache.recorded_year(2026).0.as_nominal(),
            copy.recorded_year(2026).0.as_nominal()
        );
    }
}

//! Conditional forecasts reuse the native cashflow projection, with another
//! declared future and ONLY the observations that have already occurred.
//! The actual ledger is never replaced. Stable semantic stream identities let
//! an observed salary stop affect each source without disclosing a future choice.
use cashflow::{CashflowEvent, CashflowState};
use domain::{
    id::{MemberId, RecurringId},
    time::{Date, Timestamp},
};
use events::EventLog;
use std::collections::{BTreeMap, HashMap};

#[derive(Debug)]
pub struct SourceTemplate {
    prior: EventLog,
    actual_prior_len: usize,
}

#[derive(Debug)]
pub struct ForecastSources {
    pub start: Timestamp,
    /// Exclusive boundaries, with the final source covering the whole horizon.
    pub sources: Vec<(usize, SourceTemplate)>,
}
impl ForecastSources {
    /// Exact identity for continuation restoration, including each source's
    /// retained input envelopes and original actual-log boundary.
    pub fn binding_sha256(&self) -> Result<String, bincode::Error> {
        use sha2::{Digest, Sha256};
        let sources: Vec<_> = self
            .sources
            .iter()
            .map(|(end, source)| {
                (
                    *end,
                    source.actual_prior_len,
                    source.prior.iter().collect::<Vec<_>>(),
                )
            })
            .collect();
        let bytes = bincode::serialize(&("conditional-forecast-sources-v1", self.start, sources))?;
        Ok(format!("{:x}", Sha256::digest(bytes)))
    }
    pub fn active(&self, now: Timestamp) -> (usize, &SourceTemplate) {
        let m = ((now.year() - self.start.year()) * 12 + now.month() as i32
            - self.start.month() as i32) as usize;
        self.sources
            .iter()
            .enumerate()
            .find(|(_, (end, _))| m < *end)
            .map(|(i, (_, s))| (i, s))
            .expect("conditional source beyond horizon")
    }
    pub fn opening_log(&self) -> &EventLog {
        &self.sources[0].1.prior
    }
}

impl SourceTemplate {
    /// Both logs have been compiled by the same native loader. The caller maps
    /// named people across compilations; streams map by direction, category and
    /// person. Ambiguous duplicate names are rejected, never arbitrarily paired.
    pub fn new(
        actual: &EventLog,
        source: &EventLog,
        members: &HashMap<MemberId, MemberId>,
        through: Date,
    ) -> Result<Self, String> {
        let mut substitutions: HashMap<String, String> = members
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect();
        let mut actual_streams = BTreeMap::new();
        for env in actual.iter() {
            if let Ok(ev) = cashflow::codec::decode(env)
                && let Some((id, key)) = stream_key(&ev)
                && actual_streams.insert(key, id).is_some()
            {
                return Err("duplicate conditional stream identity".into());
            }
        }
        let mut source_keys = BTreeMap::new();
        for env in source.iter() {
            if let Ok(ev) = cashflow::codec::decode(env) {
                let remapped = remap(&ev, &substitutions);
                if let Some((id, key)) = stream_key(&remapped) {
                    if source_keys.insert(key.clone(), id).is_some() {
                        return Err("duplicate source stream identity".into());
                    }
                    if let Some(target) = actual_streams.get(&key) {
                        substitutions.insert(id.to_string(), target.to_string());
                    }
                }
            }
        }
        let mut prior = EventLog::in_memory();
        for env in actual.iter() {
            if !cashflow::codec::decode(env).is_ok_and(|e| is_declared_flow(&e)) {
                prior.append(env.clone()).expect("memory log");
            }
        }
        for env in source.iter() {
            if let Ok(ev) = cashflow::codec::decode(env)
                && is_declared_flow(&ev)
            {
                let mut envelope = env.clone();
                let ev = remap(&ev, &substitutions);
                // Use the standard codec so every facet and condition survives.
                envelope = cashflow::codec::encode(
                    &ev,
                    envelope.id,
                    envelope.occurred_at,
                    envelope.recorded_at,
                    envelope.actor,
                );
                prior.append(envelope).expect("memory log");
            }
        }
        // A source may differ in the future, never in already-shared history.
        // Compare semantic monthly flows, not random event UUIDs or row order.
        if history(actual, through) != history(&prior, through) {
            return Err(
                "conditional source differs from the selected life's shared cashflow history"
                    .into(),
            );
        }
        Ok(Self {
            prior,
            actual_prior_len: actual.len(),
        })
    }
    pub fn project(&self, actual: &EventLog) -> SourceProjection {
        assert!(
            actual.len() >= self.actual_prior_len,
            "missing conditional ledger prefix"
        );
        let mut log = EventLog::in_memory();
        for env in self.prior.iter() {
            log.append(env.clone()).expect("memory log");
        }
        let cashflow = CashflowState::from_log(&log);
        let mut projected = SourceProjection {
            log,
            cashflow,
            actual_len: self.actual_prior_len,
            last_actual_id: self
                .actual_prior_len
                .checked_sub(1)
                .and_then(|i| actual.iter().nth(i))
                .map(|e| e.id),
        };
        projected.advance(actual);
        projected
    }
}

pub struct SourceProjection {
    pub log: EventLog,
    pub cashflow: CashflowState,
    actual_len: usize,
    last_actual_id: Option<domain::id::EventId>,
}
impl SourceProjection {
    /// Advance the native cashflow cursor with only newly observed events.
    /// Owned by one path and one source; a fork gets a fresh projection. This
    /// preserves full replay semantics without copying the entire live history
    /// and rebuilding recurring streams at every monthly decision.
    pub fn advance(&mut self, actual: &EventLog) {
        assert!(actual.len() >= self.actual_len, "conditional ledger shrank");
        assert_eq!(
            self.actual_len
                .checked_sub(1)
                .and_then(|i| actual.iter().nth(i))
                .map(|e| e.id),
            self.last_actual_id,
            "conditional projection belongs to another ledger"
        );
        for env in actual.iter().skip(self.actual_len) {
            self.cashflow.fold(env);
            self.log.append(env.clone()).expect("memory log");
            self.last_actual_id = Some(env.id);
        }
        self.actual_len = actual.len();
    }
}

fn stream_key(ev: &CashflowEvent) -> Option<(RecurringId, (bool, String, MemberId))> {
    match ev {
        CashflowEvent::RecurringIncomeStarted {
            id,
            category,
            member,
            ..
        } => Some((*id, (true, category.to_string(), *member))),
        CashflowEvent::RecurringExpenseStarted {
            id,
            category,
            payer,
            ..
        } => Some((*id, (false, category.to_string(), *payer))),
        _ => None,
    }
}
fn is_declared_flow(ev: &CashflowEvent) -> bool {
    matches!(
        ev,
        CashflowEvent::IncomePlanned { .. }
            | CashflowEvent::ExpensePlanned { .. }
            | CashflowEvent::RecurringIncomeStarted { .. }
            | CashflowEvent::RecurringIncomeModified { .. }
            | CashflowEvent::RecurringIncomeStopped { .. }
            | CashflowEvent::RecurringExpenseStarted { .. }
            | CashflowEvent::RecurringExpenseModified { .. }
            | CashflowEvent::RecurringExpenseStopped { .. }
    )
}
fn remap(ev: &CashflowEvent, ids: &HashMap<String, String>) -> CashflowEvent {
    fn walk(value: &mut serde_json::Value, ids: &HashMap<String, String>) {
        match value {
            serde_json::Value::String(s) => {
                if let Some(to) = ids.get(s) {
                    *s = to.clone();
                }
            }
            serde_json::Value::Array(a) => {
                for v in a {
                    walk(v, ids);
                }
            }
            serde_json::Value::Object(a) => {
                for v in a.values_mut() {
                    walk(v, ids);
                }
            }
            _ => {}
        }
    }
    let mut value = serde_json::to_value(ev).expect("cashflow serialization");
    walk(&mut value, ids);
    serde_json::from_value(value).expect("typed identity substitution")
}
fn history(log: &EventLog, through: Date) -> BTreeMap<(i32, u32), Vec<String>> {
    let state = CashflowState::from_log(log);
    state
        .schedule
        .by_month
        .iter()
        .filter(|(ym, _)| (ym.year(), ym.month()) < (through.year(), through.month()))
        .map(|(ym, flows)| {
            let mut rows: Vec<_> = flows
                .iter()
                .map(|f| {
                    format!(
                        "{:?}|{:?}|{:?}|{:?}|{:?}",
                        f.member, f.condition, f.amount, f.facets, f.direction
                    )
                })
                .collect();
            rows.sort();
            ((ym.year(), ym.month()), rows)
        })
        .collect()
}

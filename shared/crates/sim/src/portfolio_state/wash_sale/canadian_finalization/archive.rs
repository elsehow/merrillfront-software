//! The unresolved queue and completion ledger are one continuation component.
use super::*;
use tax::ca::acb_book::Book;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Archive {
    policy_sha256: Option<String>,
    ledger: tax::ca::superficial_loss::finalize::archive::Archive,
    assumptions: Vec<CanadianTaxAssumption>,
    closed: Vec<(u64, CanadianWindowObservation)>,
    unbound: Vec<CanadianWindowObservation>,
}

impl State {
    pub(crate) fn archive(&self, book: &Book) -> Result<Archive, &'static str> {
        Ok(Archive {
            policy_sha256: self.policy_sha256.clone(),
            ledger: self.ledger.archive(book)?,
            assumptions: self.assumptions.values().cloned().collect(),
            closed: self
                .closed
                .iter()
                .map(|(id, o)| (*id, o.as_ref().clone()))
                .collect(),
            unbound: self.unbound.iter().map(|o| o.as_ref().clone()).collect(),
        })
    }
}

impl Archive {
    pub(crate) fn restore(&self, book: &Book) -> Result<State, &'static str> {
        if self
            .policy_sha256
            .as_ref()
            .is_some_and(|id| id.len() != 64 || !id.bytes().all(|c| c.is_ascii_hexdigit()))
        {
            return Err("invalid archived Canadian policy identity");
        }
        let ledger = self.ledger.restore(book)?;
        let mut assumptions = BTreeMap::new();
        let mut applied_dates = BTreeMap::new();
        for warning in &self.assumptions {
            let record = ledger
                .finalized_records()
                .find(|r| r.source.transaction == warning.transaction)
                .ok_or("archived assumption lacks a finalized sale")?;
            if warning.code.trim().is_empty()
                || warning.source_at != record.source.at
                || warning.applied_at <= warning.source_at
                || book
                    .accounting_date()
                    .is_none_or(|at| warning.applied_at > at)
                || record.assessment.map(|a| a.denied_nominal_cad)
                    != Some(warning.denied_nominal_cad)
                || applied_dates
                    .insert(warning.transaction, warning.applied_at)
                    .is_some_and(|prior| prior != warning.applied_at)
                || assumptions
                    .insert((warning.transaction, warning.code.clone()), warning.clone())
                    .is_some()
            {
                return Err("invalid or duplicate archived tax assumption");
            }
        }
        let mut closed = BTreeMap::new();
        for (id, observation) in &self.closed {
            validate_closed(observation, book)?;
            if observation.source_sale.acb_transaction != Some(*id)
                || ledger.is_finalized(*id)
                || closed.insert(*id, Arc::new(observation.clone())).is_some()
            {
                return Err("invalid or duplicate archived Canadian unresolved sale");
            }
            observation.accounted_sale(book)?;
        }
        for observation in &self.unbound {
            validate_closed(observation, book)?;
            if observation.source_sale.acb_transaction.is_some() {
                return Err("archived unbound sale has an accounting transaction");
            }
        }
        Ok(State {
            policy_sha256: self.policy_sha256.clone(),
            ledger,
            assumption_codes: assumptions.values().map(|w| w.code.clone()).collect(),
            assumptions: Arc::new(assumptions),
            closed: Arc::new(closed),
            unbound: Arc::new(self.unbound.iter().cloned().map(Arc::new).collect()),
        })
    }
}

fn validate_closed(
    observation: &CanadianWindowObservation,
    book: &Book,
) -> Result<(), &'static str> {
    let date = observation.disposed_at;
    let disposed = NaiveDate::from_ymd_opt(date.year(), date.month(), date.day())
        .ok_or("invalid archived disposition date")?;
    let (_, closes) = tax::replacement_window::Window::STATUTORY.bounds(disposed)?;
    use chrono::Datelike;
    let closes = Date::from_ymd(closes.year(), closes.month(), closes.day())
        .map_err(|_| "invalid archived closing date")?;
    if observation.closes_at != closes || book.accounting_date().is_none_or(|today| closes >= today)
    {
        return Err("archived unresolved sale lacks a completed closing day");
    }
    Ok(())
}

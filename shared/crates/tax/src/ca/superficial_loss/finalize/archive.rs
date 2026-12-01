//! Completed finalizations restored against the SAME dated Canadian Book.
//! Does not recreate emitted income, admit legal scope, or constitute a full
//! household checkpoint. The caller must bind these bytes, Book and income log
//! together with engine/policy/input identities before resuming execution.
use super::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    last_by_property: BTreeMap<String, u64>,
    completed: Vec<Completed>,
}

impl Ledger {
    /// Preserve ITA §54 assessments and ITA §53(1)(f) basis treatment together.
    /// Capture is read-only and checks the same invariants as restoration.
    pub fn archive(&self, book: &Book) -> Result<Archive, &'static str> {
        let saved = Archive {
            schema_version: 2,
            last_by_property: self.last_by_property.clone(),
            completed: self
                .completed
                .values()
                .map(|done| done.as_ref().clone())
                .collect(),
        };
        if saved.restore(book)? != *self {
            return Err("Canadian finalization archive differs from its ledger");
        }
        Ok(saved)
    }
}

impl Archive {
    /// Validate through the existing ITA §54 assessor and shared ITA §53 cost
    /// checks. No tax observation, basis addition or cash is posted on restore.
    pub fn restore(&self, book: &Book) -> Result<Ledger, &'static str> {
        if self.schema_version != 2 {
            return Err("unsupported Canadian finalization archive");
        }
        let Some(today) = book.accounting_date() else {
            return if self.last_by_property.is_empty() && self.completed.is_empty() {
                Ok(Ledger::default())
            } else {
                Err("completed finalization archive requires a dated Book")
            };
        };
        let today = NaiveDate::from_ymd_opt(today.year(), today.month(), today.day())
            .ok_or("invalid archived accounting date")?;
        let mut ledger = Ledger::default();
        let mut revisions = BTreeSet::new();
        for done in &self.completed {
            let transaction = done.source.transaction;
            let property = book
                .property_units(done.source.account, done.source.lot)?
                .0
                .to_owned();
            if ledger
                .completed
                .last_key_value()
                .is_some_and(|(id, _)| *id >= transaction)
                || book.next_sale_of_property_after(
                    &property,
                    ledger.last_by_property.get(&property).copied(),
                )? != Some(transaction)
                || done.evidence.transaction != transaction
                || done.evidence.observed_through > today
                || book.recorded_sale(transaction)? != done.source
            {
                return Err("archived finalization source, clock or chronology differs");
            }
            let assessment = match assess_evidence(book, &done.evidence)? {
                None => None,
                Some(crate::ca::superficial_loss::Outcome::Assessed(value)) => Some(value),
                Some(_) => return Err("archived finalization has unresolved evidence"),
            };
            if assessment != done.assessment {
                return Err("archived finalization differs from canonical assessment");
            }
            validate_treatment(book, &done.source, assessment.as_ref(), &done.treatment)?;
            for (index, destination) in done.treatment.destinations.iter().enumerate() {
                let id = format!("ca-superficial-{transaction}-{index}");
                let expected = BasisAddition {
                    id: id.clone(),
                    effective: destination.effective.clone(),
                    account: destination.account,
                    lot: destination.lot,
                    amount: destination.amount,
                };
                if book.basis_revision(&id) != Some(&expected) {
                    return Err("archived finalization differs from recorded basis revision");
                }
                revisions.insert(id);
            }
            ledger.last_by_property.insert(property, transaction);
            Arc::make_mut(&mut ledger.completed).insert(transaction, Arc::new(done.clone()));
        }
        let recorded = book
            .basis_revision_ids()
            .filter(|id| id.starts_with("ca-superficial-"))
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        if ledger.last_by_property != self.last_by_property || revisions != recorded {
            return Err("archived finalization prefix or recorded basis coverage differs");
        }
        Ok(ledger)
    }
}

//! Quantitative bridge into the single Canadian window finalizer. Legal scope
//! must be separately declared and bound by its producer; this module neither
//! infers affiliation from account names nor certifies supplied declarations.
use super::{AcquisitionHistory, property_window::AcquisitionWindow};
use chrono::{Datelike, NaiveDate};
use domain::{
    id::{AccountId, MemberId},
    time::Date,
};
use std::collections::BTreeSet;
use tax::ca::{
    acb_book::Book,
    superficial_loss::{ClosingOwnership, Purchases, finalize::Evidence},
};

/// A dated, property-specific declaration for this supported domain: these
/// explicitly bound custody accounts contain the complete affiliated-property scope, with no
/// omitted identical property/rights and no applicable statutory exception.
/// The upstream producer owns that determination and its immutable source.
/// Non-taxable custody must be separately bound to the dated book; observing it
/// does not establish a basis recipient or its legal treatment. External
/// custody/rights without evidence must still leave scope unresolved.
#[derive(Debug, Clone)]
pub struct DeclaredScope {
    pub source_member: MemberId,
    pub property: String,
    pub accounts: BTreeSet<AccountId>,
    pub from: Date,
    pub through: Date,
    pub source_sha256: String,
}

/// Exact unresolved source coverage for a particular disposition. This is
/// evidence provenance, not an assessment of eligibility or financial cost.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct HistoryGaps {
    pub requested_from: Date,
    pub through: Date,
    pub checkpoint: Date,
    pub accounts: std::collections::BTreeMap<AccountId, super::property_window::AccountPrefix>,
}

#[derive(Debug)]
pub enum WindowEvidence {
    MissingScope,
    Pending {
        closes_at: Date,
    },
    MissingHistory {
        /// Preserve independently observed closing custody while purchases
        /// remain unknown. The canonical assessor decides whether the known
        /// evidence is sufficient; this adapter never supplies a default zero.
        evidence: Evidence,
        observation: Box<AcquisitionWindow>,
    },
    Ready {
        evidence: Evidence,
        observation: Box<AcquisitionWindow>,
        scope_sha256: String,
    },
}

fn naive(at: Date) -> NaiveDate {
    NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).expect("valid native date")
}
fn native(at: NaiveDate) -> Date {
    Date::from_ymd(at.year(), at.month(), at.day()).expect("valid calendar date")
}

impl AcquisitionHistory {
    /// Derive quantities from original report prefixes and the exact dated
    /// custody journal. The existing tax crate supplies the statutory window;
    /// its finalizer still owns assessment, basis treatment and reassessment.
    /// Missing acquisition history never becomes a zero purchase quantity.
    pub fn canadian_window_evidence(
        &self,
        book: &Book,
        transaction: u64,
        scope: Option<&DeclaredScope>,
        today: Date,
    ) -> Result<WindowEvidence, &'static str> {
        let sale = book.recorded_sale(transaction)?;
        let (from, through) = tax::replacement_window::Window::STATUTORY.bounds(naive(sale.at))?;
        let Some(scope) = scope else {
            return Ok(WindowEvidence::MissingScope);
        };
        let (property, _) = book.property_units(sale.account, sale.lot)?;
        if scope.source_member != sale.member
            || scope.property != property
            || !scope.accounts.contains(&sale.account)
            || scope.from > native(from)
            || scope.through < native(through)
            || scope.source_sha256.len() != 64
            || !scope
                .source_sha256
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        {
            return Err(
                "Canadian evidence scope differs from the sale, property or complete window",
            );
        }
        if book.accounting_date() != Some(today) {
            return Err("Canadian evidence clock differs from the dated book");
        }
        // The current accounting day is unfinished; the close requires the
        // following boundary. Do not ask the book for unobserved future facts.
        if today <= native(through) {
            return Ok(WindowEvidence::Pending {
                closes_at: native(through),
            });
        }
        let observed = self.observe_property_acquisitions(
            book,
            transaction,
            &scope.accounts,
            native(from),
            native(through),
        )?;
        let units = observed.acquired_property_shares()?;
        let closing = observed.modeled.observed_closing_shares()?;
        let evidence = Evidence {
            transaction,
            observed_through: through,
            purchases: units.as_ref().map(|units| Purchases {
                from,
                through,
                units: units.clone(),
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: closing,
            }),
        };
        if units.is_none() {
            return Ok(WindowEvidence::MissingHistory {
                evidence,
                observation: Box::new(observed),
            });
        }
        Ok(WindowEvidence::Ready {
            evidence,
            observation: Box::new(observed),
            scope_sha256: scope.source_sha256.clone(),
        })
    }
}

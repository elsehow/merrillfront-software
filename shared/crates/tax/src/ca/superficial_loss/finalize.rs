//! One accounting transaction for an ALREADY ADMITTED ordinary capital loss.
//! This does not establish household affiliation, legal property equivalence,
//! complete acquisition coverage, statutory exceptions, or basis timing. The
//! evidence producer must establish those facts and supply the entitled basis
//! destinations. Unresolved instructions create no deduction/basis authority.
use super::{Assessment, ClosingOwnership, Purchases};
pub mod archive;
use crate::ca::acb_book::{
    Book,
    audit::{BasisAddition, GainCorrection, Point, RecordedSale},
};
use chrono::NaiveDate;
use domain::{
    currency::{CAD, Currency},
    id::{AccountId, LotId},
    quantity::Quantity,
};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    pub transaction: u64,
    pub observed_through: NaiveDate,
    pub purchases: Option<Purchases>,
    pub closing_ownership: Option<ClosingOwnership>,
}

/// Read-only assessment using the current recorded gain and the same rules as
/// finalization. None means no capital loss after the complete window. This
/// grants no basis, chronology or legal-scope authority; only Ledger commits.
/// Applies ITA §54 / §40(2)(g)(i) through the canonical assessor.
pub fn assess_evidence(
    book: &Book,
    evidence: &Evidence,
) -> Result<Option<super::Outcome>, &'static str> {
    let source = book.recorded_sale(evidence.transaction)?;
    let disposed_at = NaiveDate::from_ymd_opt(source.at.year(), source.at.month(), source.at.day())
        .ok_or("invalid sale date")?;
    let (_, closes_at) = crate::replacement_window::Window::STATUTORY.bounds(disposed_at)?;
    if evidence.observed_through < disposed_at {
        return Err("observation precedes sale");
    }
    if evidence.observed_through < closes_at {
        return Ok(Some(super::Outcome::Pending { closes_at }));
    }
    if source.gain.amount() >= Decimal::ZERO {
        return Ok(None);
    }
    super::assess(loss_request(book, evidence)?).map(Some)
}

/// Shared ITA §54 request coordinates; callers check loss/window eligibility
/// through assess_evidence before asking for a conditional diagnostic.
pub(super) fn loss_request(
    book: &Book,
    evidence: &Evidence,
) -> Result<super::Request, &'static str> {
    let source = book.recorded_sale(evidence.transaction)?;
    let disposed_at = NaiveDate::from_ymd_opt(source.at.year(), source.at.month(), source.at.day())
        .ok_or("invalid sale date")?;
    let units = book
        .historical_property_shares(source.account, source.lot, source.native_units.amount())?
        .amount();
    if units <= Decimal::ZERO {
        return Err("sale property units must be positive");
    }
    Ok(super::Request {
        disposed_at,
        disposed_units: Quantity::new(units),
        loss_nominal_cad: Currency::new(-source.gain.amount()),
        observed_through: evidence.observed_through,
        purchases: evidence.purchases.clone(),
        closing_ownership: evidence.closing_ownership.clone(),
    })
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Destination {
    pub account: AccountId,
    pub lot: LotId,
    pub effective: Point,
    pub amount: Currency<CAD>,
}

/// The caller establishes this treatment, including any permanent denial.
/// An empty/missing destination list cannot silently destroy deferred cost.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BasisTreatment {
    pub destinations: Vec<Destination>,
    pub uncapitalized: Currency<CAD>,
    pub uncapitalized_reason: Option<String>,
}
impl BasisTreatment {
    /// Empty bookkeeping treatment for ITA §53(1)(f); no denial is assumed.
    pub fn none() -> Self {
        Self {
            destinations: vec![],
            uncapitalized: Currency::zero(),
            uncapitalized_reason: None,
        }
    }
}

/// A correction to this exact recorded disposition. Accounting uses the source
/// ID to retain its original valuation; the later posting date is not its price.
#[derive(Debug, Clone, PartialEq)]
pub struct IncomeAdjustment {
    pub transaction: u64,
    pub event: cashflow::CashflowEvent,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Unresolved(super::Outcome),
    AlreadyFinalized,
    Finalized {
        assessment: Option<Assessment>,
        raw_gain_corrections: Vec<GainCorrection>,
        /// Append ALL these nominal CAD, original-year tax observations once.
        /// They do not create spendable cash or independently assess tax due.
        income: Vec<IncomeAdjustment>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Completed {
    evidence: Evidence,
    source: RecordedSale,
    assessment: Option<Assessment>,
    treatment: BasisTreatment,
}

/// Read-only view of a committed ledger entry, not an independent calculation.
/// Amounts retain nominal CAD and source dates; this is not a tax-saving claim.
#[derive(Debug, serde::Serialize)]
pub struct FinalizedRecord<'a> {
    pub numeraire: &'static str,
    pub source: &'a RecordedSale,
    pub evidence: &'a Evidence,
    pub assessment: Option<&'a Assessment>,
    pub treatment: &'a BasisTreatment,
}

/// Keep this ledger with its Book and emitted income. Reinitializing it is not
/// a supported way to replay a completed household. Processing is chronological
/// within each identical property, across owners. Independent properties may
/// proceed while another property's evidence remains unresolved.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Ledger {
    last_by_property: BTreeMap<String, u64>,
    // Ordinary portfolio transactions clone their rollback state. Share these
    // immutable receipts until a finalization boundary adds a new completion;
    // detaching the map copies handles, not a lifetime of evidence and amounts.
    completed: Arc<BTreeMap<u64, Arc<Completed>>>,
}

impl Ledger {
    /// Audit committed ITA §54 assessments and ITA §53(1)(f) cost treatment.
    /// Pending/unresolved sales are absent; callers must retain those statuses.
    pub fn finalized_records(&self) -> impl Iterator<Item = FinalizedRecord<'_>> {
        self.completed.values().map(|done| FinalizedRecord {
            numeraire: "nominal_cad",
            source: &done.source,
            evidence: &done.evidence,
            assessment: done.assessment.as_ref(),
            treatment: &done.treatment,
        })
    }

    /// Ledger status for ITA §54 finalization, not proof of legal eligibility.
    pub fn is_finalized(&self, transaction: u64) -> bool {
        self.completed.contains_key(&transaction)
    }

    /// Assess against the CURRENT raw gain, resolve established destinations,
    /// replay basis and prepare original-year corrections as one transaction.
    /// The resolver is called only after an assessment; it must not perform I/O
    /// or side effects. None means the sale currently has no capital loss.
    /// Accounts for ITA §40(2)(g)(i) denial and admitted ITA §53(1)(f) cost additions.
    pub fn finalize(
        &mut self,
        book: &mut Book,
        evidence: Evidence,
        resolve: impl FnOnce(Option<&Assessment>) -> std::result::Result<BasisTreatment, &'static str>,
    ) -> std::result::Result<Outcome, &'static str> {
        let source = book.recorded_sale(evidence.transaction)?;
        if let Some(done) = self.completed.get(&evidence.transaction) {
            if done.source != source
                || done.evidence != evidence
                || done.treatment != resolve(done.assessment.as_ref())?
            {
                return Err("finalized loss evidence, source gain or basis treatment changed");
            }
            return Ok(Outcome::AlreadyFinalized);
        }
        let property = book
            .property_units(source.account, source.lot)?
            .0
            .to_owned();
        if book
            .next_sale_of_property_after(&property, self.last_by_property.get(&property).copied())?
            != Some(evidence.transaction)
        {
            return Err("an earlier accounted sale has not been finalized");
        }
        let assessment = match assess_evidence(book, &evidence)? {
            None => None,
            Some(super::Outcome::Assessed(assessment)) => Some(assessment),
            Some(unresolved) => return Ok(Outcome::Unresolved(unresolved)),
        };
        let treatment = resolve(assessment.as_ref())?;
        validate_treatment(book, &source, assessment.as_ref(), &treatment)?;
        // A receipt without basis destinations changes only the ledger. Avoid
        // cloning the entire custody/history book for every such disposition.
        // Basis-changing treatments still stage and commit atomically below.
        let mut staged = None;
        let mut changes: BTreeMap<u64, GainCorrection> = BTreeMap::new();
        for (index, destination) in treatment.destinations.iter().enumerate() {
            let id = format!("ca-superficial-{}-{index}", source.transaction);
            let staged = staged.get_or_insert_with(|| book.clone());
            if staged.has_basis_revision(&id) {
                return Err("loss basis exists without its finalization ledger");
            }
            for correction in staged.revise_basis(BasisAddition {
                id,
                effective: destination.effective.clone(),
                account: destination.account,
                lot: destination.lot,
                amount: destination.amount,
            })? {
                if correction.transaction == source.transaction
                    || self.completed.contains_key(&correction.transaction)
                {
                    return Err("basis treatment changes an already finalized sale");
                }
                if let Some(prior) = changes.get_mut(&correction.transaction) {
                    if prior.after != correction.before {
                        return Err("basis corrections do not form one accounting chain");
                    }
                    prior.after = correction.after;
                } else {
                    changes.insert(correction.transaction, correction);
                }
            }
        }
        let mut income = Vec::new();
        if let Some(event) = assessment
            .as_ref()
            .and_then(|a| a.income_adjustment(source.member))
        {
            income.push(IncomeAdjustment {
                transaction: source.transaction,
                event,
            });
        }
        let changes: Vec<_> = changes.into_values().collect();
        for change in &changes {
            let delta = change
                .after
                .amount()
                .checked_sub(change.before.amount())
                .ok_or("gain correction overflow")?;
            if change.before.amount().checked_add(delta) != Some(change.after.amount()) {
                return Err("gain correction loses precision");
            }
            if let Some(event) = super::nominal_adjustment(
                change.member,
                change.at,
                Currency::new(delta),
                format!("ca_basis_gain_correction_{}", change.transaction),
            ) {
                income.push(IncomeAdjustment {
                    transaction: change.transaction,
                    event,
                });
            }
        }
        if let Some(staged) = staged {
            *book = staged;
        }
        self.last_by_property.insert(property, source.transaction);
        Arc::make_mut(&mut self.completed).insert(
            source.transaction,
            Arc::new(Completed {
                evidence,
                source,
                assessment: assessment.clone(),
                treatment,
            }),
        );
        Ok(Outcome::Finalized {
            assessment,
            raw_gain_corrections: changes,
            income,
        })
    }
}

fn validate_treatment(
    book: &Book,
    source: &RecordedSale,
    assessment: Option<&Assessment>,
    treatment: &BasisTreatment,
) -> Result<(), &'static str> {
    let denied = assessment.map_or(Decimal::ZERO, |a| a.denied_nominal_cad.amount());
    let mut total = treatment.uncapitalized.amount();
    if total < Decimal::ZERO
        || (total > Decimal::ZERO)
            != treatment
                .uncapitalized_reason
                .as_ref()
                .is_some_and(|r| !r.trim().is_empty())
        || (total == Decimal::ZERO && treatment.uncapitalized_reason.is_some())
    {
        return Err("uncapitalized denial requires an established positive amount and reason");
    }
    for destination in &treatment.destinations {
        let amount = destination.amount.amount();
        if amount <= Decimal::ZERO {
            return Err("deferred cost destination must be positive");
        }
        let next = total
            .checked_add(amount)
            .ok_or("deferred cost allocation overflow")?;
        if next - total != amount || next - amount != total {
            return Err("deferred cost allocation loses precision");
        }
        total = next;
        if !book.point_follows_sale(&destination.effective, source.transaction)? {
            return Err("loss deferral cannot change its own or an earlier source gain");
        }
        if book.property_units(destination.account, destination.lot)?.0
            != book.property_units(source.account, source.lot)?.0
        {
            return Err("deferred cost recipient is not the declared identical property");
        }
    }
    if total != denied {
        return Err("basis treatment does not conserve the denied loss");
    }
    Ok(())
}

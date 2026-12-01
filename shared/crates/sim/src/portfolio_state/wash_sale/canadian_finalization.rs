//! Native custody adapter for explicitly admitted Canadian closing evidence.
//! No ticker-only observation is promoted into household eligibility. This
//! replaces the legacy CA purchase matcher from the start of a path; the US
//! matcher is unchanged. The automatic legal evidence producer remains separate.
use super::{PortfolioState, canadian_window::CanadianWindowObservation};
use chrono::NaiveDate;
use domain::{
    id::{AccountId, LotId, MemberId},
    time::Date,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use tax::ca::superficial_loss::{
    Assessment,
    finalize::{BasisTreatment, Evidence, Ledger, Outcome},
};
pub(super) mod archive;

/// One read-only decision from the admitted evidence policy. Unresolved facts
/// remain explicit; a ready decision is still checked by the tax ledger before
/// any cost or income is committed.
#[derive(Debug)]
pub enum CanadianLossResolution {
    Unresolved(&'static str),
    /// Every assumption actually used by this decision, not merely enabled by
    /// its policy. Several independent assumptions can apply to one sale.
    Ready(Evidence, BasisTreatment, BTreeSet<&'static str>),
}

/// Read-only producer of admitted evidence and basis treatment. Implementations
/// must be deterministic and side-effect free. Resolve once against the current
/// book, then let the canonical ledger validate and commit that decision. Its
/// identity binds the configuration/evidence, not independent legal approval.
pub trait CanadianLossPolicy {
    fn identity(&self) -> &str;
    /// Existing native observation for unresolved basis attribution. This is
    /// diagnostic evidence, never a second assessment or permission to finalize.
    fn basis_window(
        &self,
        _book: &tax::ca::acb_book::Book,
        _observation: &CanadianWindowObservation,
        _today: Date,
    ) -> Result<
        Option<Box<crate::opening_sales::history::property_window::AcquisitionWindow>>,
        &'static str,
    > {
        Ok(None)
    }
    fn missing_history(
        &self,
        _book: &tax::ca::acb_book::Book,
        _observation: &CanadianWindowObservation,
        _today: Date,
    ) -> Result<Option<crate::opening_sales::history::canadian_evidence::HistoryGaps>, &'static str>
    {
        Ok(None)
    }
    fn missing_purchase_bounds(
        &self,
        _book: &tax::ca::acb_book::Book,
        _observation: &CanadianWindowObservation,
        _today: Date,
    ) -> Result<Option<tax::ca::superficial_loss::uncertainty::MissingPurchaseBounds>, &'static str>
    {
        Ok(None)
    }
    fn resolve(
        &self,
        book: &tax::ca::acb_book::Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<CanadianLossResolution, &'static str>;
}

/// Retained only after successful accounting. Amount is deferred loss, not
/// tax savings or a bound on household consequences. Multiple codes can apply
/// to the same disposition; their amounts must not be added together.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CanadianTaxAssumption {
    pub transaction: u64,
    pub source_at: Date,
    pub applied_at: Date,
    pub code: String,
    pub denied_nominal_cad: domain::currency::Currency<domain::currency::CAD>,
}

/// Execution diagnostics, not certification of legal scope or deductibility.
/// These count sale windows (including gains that a basis revision could change),
/// not dollars of loss or tax savings. An empty legacy queue proves nothing
/// about the completeness of household acquisition evidence.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianFinalizationStatus {
    pub mode: CanadianFinalizationMode,
    pub policy_sha256: Option<String>,
    pub open_sale_windows: usize,
    pub closed_unresolved_sales: usize,
    pub unbound_opening_sales: usize,
}

/// One property's first closed unresolved sale. Later same-property source
/// gains may change when it resolves. Amounts do not bound household effects.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianFinalizationBlocker {
    pub transaction: Option<u64>,
    pub at: Date,
    pub reason: &'static str,
    /// Current native raw gain, not a denied loss, tax saving or welfare bound.
    /// Unbound opening receipts cannot be attached to a guessed transaction.
    pub source: Option<tax::ca::acb_book::audit::RecordedSale>,
    pub property: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub missing_history: Option<crate::opening_sales::history::canadian_evidence::HistoryGaps>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub missing_purchase_bounds:
        Option<tax::ca::superficial_loss::uncertainty::MissingPurchaseBounds>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub basis_window:
        Option<Box<crate::opening_sales::history::property_window::AcquisitionWindow>>,
}

/// One dependency group, including its head in the count. No sum of raw gains
/// is presented as a tax saving or bound on future household consequences.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianPropertyBlocker {
    pub pending_sales: usize,
    pub first: CanadianFinalizationBlocker,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CanadianFinalizationMode {
    LegacyMatcher,
    WindowEvidenceOnly,
    BoundWindowPolicy,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ValuedCorrection {
    pub event: cashflow::CashflowEvent,
    pub valuation: cashflow::accounting::AccountingValuation,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct State {
    policy_sha256: Option<String>,
    ledger: Ledger,
    assumptions: Arc<BTreeMap<(u64, String), CanadianTaxAssumption>>,
    // Derived from retained records on restore; one log warning per used code.
    assumption_codes: BTreeSet<String>,
    // Portfolio transactions share immutable evidence. Only queue membership
    // changes; detaching a queue copies handles, never historical observations.
    closed: Arc<BTreeMap<u64, Arc<CanadianWindowObservation>>>,
    // Opening receipts cannot be attached to arbitrary later operation IDs.
    unbound: Arc<Vec<Arc<CanadianWindowObservation>>>,
}

impl State {
    pub(super) fn accounts_for(&self, id: u64) -> usize {
        usize::from(self.ledger.is_finalized(id)) + usize::from(self.closed.contains_key(&id))
    }
    pub(super) fn retain_closed(&mut self, observations: &[CanadianWindowObservation]) {
        for observation in observations {
            if let Some(id) = observation.source_sale.acb_transaction {
                if let Some(prior) = self.closed.get(&id) {
                    assert_eq!(prior.as_ref(), observation, "closing evidence changed");
                } else {
                    Arc::make_mut(&mut self.closed).insert(id, Arc::new(observation.clone()));
                }
            } else {
                Arc::make_mut(&mut self.unbound).push(Arc::new(observation.clone()));
            }
        }
    }

    pub(super) fn has_unresolved_owner(&self, owner: MemberId) -> bool {
        self.closed
            .values()
            .chain(self.unbound.iter())
            .any(|o| o.member == owner)
    }
}

impl PortfolioState {
    pub fn canadian_finalization_blocker(
        &self,
        policy: Option<&dyn CanadianLossPolicy>,
    ) -> Result<Option<CanadianFinalizationBlocker>, &'static str> {
        let Some(state) = &self.replacement_journal.canadian_finalization else {
            return Ok(None);
        };
        let Some(observation) = state
            .unbound
            .first()
            .or_else(|| state.closed.values().next())
        else {
            return Ok(None);
        };
        self.canadian_blocker_for(observation, policy).map(Some)
    }

    /// Assess the first unresolved sale in EVERY independent property, using
    /// the same policy as execution. Unlike the headline first blocker this
    /// reveals simultaneous missing facts and tax-rule limitations. Unbound
    /// opening receipts remain a global blocker in the separate status.
    pub fn canadian_property_blockers(
        &self,
        policy: Option<&dyn CanadianLossPolicy>,
    ) -> Result<Vec<CanadianPropertyBlocker>, &'static str> {
        let Some(state) = &self.replacement_journal.canadian_finalization else {
            return Ok(vec![]);
        };
        if !state.unbound.is_empty() || state.closed.is_empty() {
            return Ok(vec![]);
        }
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("Canadian diagnostic lacks custody book")?;
        let mut groups: BTreeMap<&str, (usize, &CanadianWindowObservation)> = BTreeMap::new();
        for observation in state.closed.values() {
            let property = book
                .property_units(observation.account, observation.source_sale.lot_id)?
                .0;
            let group = groups.entry(property).or_insert((0, observation));
            group.0 += 1;
        }
        groups
            .into_values()
            .map(|(pending_sales, first)| {
                Ok(CanadianPropertyBlocker {
                    pending_sales,
                    first: self.canadian_blocker_for(first, policy)?,
                })
            })
            .collect()
    }

    fn canadian_blocker_for(
        &self,
        observation: &CanadianWindowObservation,
        policy: Option<&dyn CanadianLossPolicy>,
    ) -> Result<CanadianFinalizationBlocker, &'static str> {
        let state = self
            .replacement_journal
            .canadian_finalization
            .as_ref()
            .ok_or("Canadian diagnostic lacks finalization state")?;
        let reason = |observation: &CanadianWindowObservation, reason| {
            let source = if observation.source_sale.acb_transaction.is_some() {
                Some(
                    observation.accounted_sale(
                        self.pooled_book
                            .as_ref()
                            .ok_or("Canadian diagnostic lacks custody book")?,
                    )?,
                )
            } else {
                None
            };
            let property = source
                .as_ref()
                .map(|sale| {
                    self.pooled_book
                        .as_ref()
                        .unwrap()
                        .property_units(sale.account, sale.lot)
                        .map(|(property, _)| property.to_owned())
                })
                .transpose()?;
            let missing_history = if reason == "incomplete_replacement_evidence" {
                let book = self.pooled_book.as_ref().ok_or("missing custody book")?;
                policy.ok_or("missing evidence policy")?.missing_history(
                    book,
                    observation,
                    book.accounting_date().ok_or("missing evidence date")?,
                )?
            } else {
                None
            };
            let basis_window = if matches!(
                reason,
                "unsupported_basis_recipient_or_ownership_change"
                    | "intervening_pool_reduction_basis_timing"
                    | "missing_basis_destination"
                    | "non_taxable_replacement_treatment_unresolved"
            ) {
                let book = self.pooled_book.as_ref().ok_or("missing custody book")?;
                policy.ok_or("missing evidence policy")?.basis_window(
                    book,
                    observation,
                    book.accounting_date().ok_or("missing evidence date")?,
                )?
            } else {
                None
            };
            let missing_purchase_bounds = if reason == "incomplete_replacement_evidence" {
                let book = self.pooled_book.as_ref().ok_or("missing custody book")?;
                policy
                    .ok_or("missing evidence policy")?
                    .missing_purchase_bounds(
                        book,
                        observation,
                        book.accounting_date().ok_or("missing evidence date")?,
                    )?
            } else {
                None
            };
            Ok(CanadianFinalizationBlocker {
                transaction: observation.source_sale.acb_transaction,
                at: observation.disposed_at,
                reason,
                source,
                property,
                missing_history,
                missing_purchase_bounds,
                basis_window,
            })
        };
        if let Some(observation) = state.unbound.first() {
            return reason(observation, "unbound_opening_sale");
        }
        let Some(policy) = policy else {
            return reason(observation, "no_bound_policy");
        };
        if state.policy_sha256.as_deref() != Some(policy.identity()) {
            return Err("Canadian diagnostic policy differs from the admitted opening");
        }
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("Canadian diagnostic lacks custody book")?;
        let today = book
            .accounting_date()
            .ok_or("Canadian diagnostic lacks accounting date")?;
        reason(
            observation,
            match policy.resolve(book, observation, today)? {
                CanadianLossResolution::Unresolved(reason) => reason,
                CanadianLossResolution::Ready(..) => "ready_pending_finalization",
            },
        )
    }

    /// Completed records from the same finalization ledger that posted tax
    /// income and basis. Empty legacy or unresolved records prove no coverage;
    /// use together with canadian_finalization_status, never as a replacement.
    pub fn canadian_finalization_records(
        &self,
    ) -> impl Iterator<Item = tax::ca::superficial_loss::finalize::FinalizedRecord<'_>> {
        self.replacement_journal
            .canadian_finalization
            .iter()
            .flat_map(|state| state.ledger.finalized_records())
    }

    pub fn canadian_tax_assumptions(&self) -> impl Iterator<Item = &CanadianTaxAssumption> {
        self.replacement_journal
            .canadian_finalization
            .iter()
            .flat_map(|state| state.assumptions.values())
    }

    /// Inspect the actually installed accounting path and its current queues.
    /// No state changes, inferred evidence, or tax authority are created here.
    pub fn canadian_finalization_status(&self) -> CanadianFinalizationStatus {
        let state = self.replacement_journal.canadian_finalization.as_ref();
        CanadianFinalizationStatus {
            mode: match state {
                None => CanadianFinalizationMode::LegacyMatcher,
                Some(s) if s.policy_sha256.is_some() => CanadianFinalizationMode::BoundWindowPolicy,
                Some(_) => CanadianFinalizationMode::WindowEvidenceOnly,
            },
            policy_sha256: state.and_then(|s| s.policy_sha256.clone()),
            open_sale_windows: self.replacement_journal.canadian_windows.pending_count(),
            closed_unresolved_sales: state.map_or(0, |s| s.closed.len()),
            unbound_opening_sales: state.map_or(0, |s| s.unbound.len()),
        }
    }

    /// Select window-close Canadian accounting BEFORE any path execution.
    /// Switching an already-running legacy path would retain its old basis and
    /// income adjustments and double-count denial. This mode does not certify
    /// legal scope or enable recommendation publication. Unresolved cases still
    /// require a producer of complete, independently admitted evidence.
    pub fn begin_canadian_window_finalization(&mut self) -> Result<(), &'static str> {
        if self
            .pooled_book
            .as_ref()
            .is_some_and(|book| book.accounting_date().is_some())
        {
            return Err("Canadian finalization must be selected before path execution");
        }
        self.select_canadian_finalization(None)
    }

    /// Used only after opening receipts have been validated, and before their
    /// replacement journal is seeded. Repeat prefix validation at this boundary.
    pub(crate) fn begin_canadian_finalization_from_opening(
        &mut self,
        policy_sha256: Option<&str>,
        at: Date,
        sales: &[u64],
        purchases: &[(AccountId, LotId)],
    ) -> Result<(), &'static str> {
        if policy_sha256
            .is_some_and(|id| id.len() != 64 || !id.bytes().all(|c| c.is_ascii_hexdigit()))
        {
            return Err("Canadian finalization requires its configured policy SHA-256");
        }
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("pooled book is not installed")?;
        if book.accounting_date().is_some() {
            book.validate_opening_execution(at, sales, purchases)?;
        } else if !sales.is_empty() || !purchases.is_empty() {
            return Err("opening finalization requires audited execution receipts");
        }
        self.select_canadian_finalization(policy_sha256.map(str::to_owned))
    }

    fn select_canadian_finalization(
        &mut self,
        policy_sha256: Option<String>,
    ) -> Result<(), &'static str> {
        if self.pooled_book.is_none() {
            return Err("pooled book is not installed");
        }
        let journal = &mut self.replacement_journal;
        if journal.canadian_finalization.is_some()
            || journal.opening_seeded
            || !journal.sales.is_empty()
            || !journal.acquisitions.is_empty()
            || !journal.parts.is_empty()
            || !journal.pending_reversals.is_empty()
            || !journal.inherited_losses.is_empty()
            || !journal.closed_inherited_losses.is_empty()
            || journal.canadian_windows != Default::default()
        {
            return Err("Canadian finalization must be selected before path execution");
        }
        journal.canadian_finalization = Some(State {
            policy_sha256,
            ..State::default()
        });
        Ok(())
    }

    /// Actual native closing observations awaiting complete legal evidence.
    /// These retain their explicitly limited same-account/symbol scope.
    pub fn pending_canadian_finalizations(
        &self,
    ) -> impl Iterator<Item = &CanadianWindowObservation> {
        self.replacement_journal
            .canadian_finalization
            .iter()
            .flat_map(|s| s.closed.values().chain(s.unbound.iter()))
            .map(Arc::as_ref)
    }

    /// Finalize one native sale against an actual observed window close. The
    /// caller establishes whole-scope eligibility and basis destinations; this
    /// adapter checks execution identity and chronology, not those legal facts.
    ///
    /// On Finalized, the runner MUST append every returned income event exactly
    /// once, at this boundary, through its accounted tax-observation emitter.
    /// They have original-year nominal CAD attribution and do not fund spending.
    /// Keep returned events with this state; retrying cannot regenerate them.
    /// The shared runner invokes this accounting through a bound policy; this
    /// primitive alone does not enable a production legal-evidence producer.
    pub fn finalize_canadian_loss(
        &mut self,
        evidence: Evidence,
        resolve: impl FnOnce(Option<&Assessment>) -> Result<BasisTreatment, &'static str>,
    ) -> Result<Outcome, &'static str> {
        self.pooled_state_transaction(|staged| {
            staged.finalize_canadian_loss_staged(evidence, resolve)
        })
    }

    fn finalize_canadian_loss_staged(
        &mut self,
        evidence: Evidence,
        resolve: impl FnOnce(Option<&Assessment>) -> Result<BasisTreatment, &'static str>,
    ) -> Result<Outcome, &'static str> {
        let book = self.pooled_book.as_mut().expect("validated pooled state");
        let state = self
            .replacement_journal
            .canadian_finalization
            .as_mut()
            .ok_or("Canadian window finalization is not selected")?;
        let today = book
            .accounting_date()
            .ok_or("accounting clock has not started")?;
        let today = NaiveDate::from_ymd_opt(today.year(), today.month(), today.day())
            .ok_or("invalid accounting date")?;
        if evidence.observed_through >= today {
            return Err("closing evidence extends beyond the last completed model day");
        }
        if !state.unbound.is_empty() {
            return Err("an opening loss has no bound accounting history");
        }
        if !state.ledger.is_finalized(evidence.transaction) {
            let observation = state
                .closed
                .get(&evidence.transaction)
                .ok_or("native closing observation is not available")?;
            observation.accounted_sale(book)?;
            let closed = NaiveDate::from_ymd_opt(
                observation.closes_at.year(),
                observation.closes_at.month(),
                observation.closes_at.day(),
            )
            .ok_or("invalid native closing date")?;
            if evidence.observed_through < closed {
                return Err("admitted evidence does not reach the native window close");
            }
        }
        let id = evidence.transaction;
        let result = state.ledger.finalize(book, evidence, resolve)?;
        if matches!(result, Outcome::Finalized { .. }) {
            Arc::make_mut(&mut state.closed).remove(&id);
        }
        Ok(result)
    }

    /// Financial changes across this entire boundary commit together. Unknown
    /// evidence stops that property's chronological prefix; a failure rolls back all basis
    /// and completion changes, with no income returned for partial application.
    pub(crate) fn finalize_closed_canadian_losses(
        &mut self,
        today: Date,
        policy: Option<&dyn CanadianLossPolicy>,
    ) -> Result<Vec<ValuedCorrection>, &'static str> {
        let Some(state) = &self.replacement_journal.canadian_finalization else {
            return if policy.is_none() {
                Ok(vec![])
            } else {
                Err("Canadian finalizer cannot run with the legacy matcher")
            };
        };
        let Some(expected) = &state.policy_sha256 else {
            return if policy.is_none() {
                Ok(vec![])
            } else {
                Err("automatic finalization has no bound policy identity")
            };
        };
        let policy = policy.ok_or("the bound Canadian finalization policy is missing")?;
        if policy.identity() != expected {
            return Err("Canadian finalization policy differs from the admitted opening");
        }
        if state.closed.is_empty() || !state.unbound.is_empty() {
            return Ok(vec![]);
        }
        let already_warned = state.assumption_codes.clone();
        let result = self.pooled_state_transaction(|staged| {
            let mut income = vec![];
            let pending: Vec<_> = staged.replacement_journal.canadian_finalization
                .as_ref().unwrap().closed.values().cloned().collect();
            let mut blocked_properties = std::collections::BTreeSet::new();
            for observation in pending {
                let book = staged.pooled_book.as_ref().unwrap();
                // Retained lot bindings identify the dependency without replaying
                // every blocked sale's gain. Any attempted finalization still
                // validates its full source receipt against the current book.
                let property = book
                    .property_units(observation.account, observation.source_sale.lot_id)?
                    .0.to_owned();
                if blocked_properties.contains(&property) {
                    continue;
                }
                // Shared by the policy, evidence assessor and ledger. Basis
                // replay invalidates it; the next iteration rebuilds if needed.
                staged.pooled_book.as_mut().unwrap().prepare_sale_lookup();
                let CanadianLossResolution::Ready(evidence, treatment, assumptions) =
                    policy.resolve(staged.pooled_book.as_ref().unwrap(), &observation, today)?
                else {
                    blocked_properties.insert(property);
                    continue;
                };
                if Some(evidence.transaction) != observation.source_sale.acb_transaction {
                    return Err("finalization policy selected a different closing sale");
                }
                match staged.finalize_canadian_loss_staged(evidence, |_| Ok(treatment))? {
                    Outcome::Finalized {
                        assessment,
                        income: corrections,
                        ..
                    } => {
                        for code in assumptions {
                            let assessment = assessment.as_ref().ok_or("assumption lacks a loss assessment")?;
                            let transaction = observation.source_sale.acb_transaction.unwrap();
                            let state = staged.replacement_journal.canadian_finalization.as_mut().unwrap();
                            state.assumption_codes.insert(code.to_owned());
                            Arc::make_mut(&mut state.assumptions).insert((transaction, code.to_owned()), CanadianTaxAssumption {
                                    transaction, source_at: observation.disposed_at,
                                    applied_at: today, code: code.to_owned(),
                                    denied_nominal_cad: assessment.denied_nominal_cad,
                                });
                        }
                        for correction in corrections {
                            let journal = &staged.replacement_journal;
                            let original = if Some(correction.transaction) == observation.source_sale.acb_transaction {
                                observation.as_ref()
                            } else {
                                journal.canadian_finalization.as_ref().unwrap().closed.get(&correction.transaction).map(Arc::as_ref)
                                    .or_else(|| journal.canadian_windows.source_sale(correction.transaction))
                                    .ok_or("tax correction has no bound source valuation")?
                            };
                            // Re-read after basis replay: current gain may have
                            // changed, but source identity, units, proceeds and
                            // valuation must still agree with the original sale.
                            let recorded = original.accounted_sale(staged.pooled_book.as_ref().unwrap())?;
                            if !matches!(&correction.event, cashflow::CashflowEvent::IncomeObserved { member, at, .. }
                                if *member == recorded.member && *at == recorded.at) {
                                return Err("tax correction differs from its source attribution");
                            }
                            income.push(ValuedCorrection { event: correction.event, valuation: original.source_valuation });
                        }
                    }
                    Outcome::Unresolved(_) => { blocked_properties.insert(property); },
                    Outcome::AlreadyFinalized => {
                        return Err("completed sale remained in the pending closing queue");
                    }
                }
            }
            Ok(income)
        });
        if result.is_ok() {
            let state = self
                .replacement_journal
                .canadian_finalization
                .as_ref()
                .unwrap();
            for code in state.assumption_codes.difference(&already_warned) {
                eprintln!(
                    "WARN {code}: unverified tax accounting assumption used; affected dispositions are retained in the native tax audit"
                );
            }
        }
        result
    }
}

#[cfg(test)]
mod tests;

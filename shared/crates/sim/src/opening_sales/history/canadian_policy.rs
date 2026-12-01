//! Canonical window assessment with a checked, limited basis resolver.
//! A denied loss belongs to the substituted property's owner (ITA 53(1)(f)).
//! This resolver admits only the seller's ordinary taxable replacement pool
//! with no intervening reduction or outgoing seller/purchaser transfer. Other affiliated owners
//! may retain older holdings, but cannot be replacement purchasers, and the
//! seller must hold enough units to cover the entire assessed denial. Adding cost at
//! the completed window commutes with the intervening acquisitions: no sale or
//! removal can consume it earlier. Other timing/recipient cases stay unresolved.
//! Explicit assumed-window-close mode may admit an intervening reduction for
//! scenario analysis. It retains an execution warning rather than certifying
//! that timing. Household scope and ownership requirements remain separate.
//! Explicit affiliated-owner mode additionally admits owner-capped acquisition
//! weights through the SAME tax allocator and ledger. It warns on actual use;
//! outgoing seller/purchaser transfers and insufficient recipient capacity remain unresolved.
//! A separately declared relative-weight mode admits positive weights smaller
//! than household affected units, preserving the full denial and warning on
//! actual normalization. It does not establish statutory recipient entitlement.
//! A modeled ownership carry before the sale AND every window purchase has
//! already established their owners. It does not transfer their deferred cost.
//! Incoming older holdings also leave the seller/purchaser's ownership intact;
//! canonical cost carryover and the separate reduction/timing gate still apply.
//! A further explicit assumption follows modeled purchase weights through
//! recorded taxable-pool carries and declared sheltered-account retitles.
//! Imported purchase ordering and missing household history remain unresolved.
//! This is not a claim that window close is the universal statutory basis date.
use super::{
    AcquisitionHistory,
    canadian_evidence::{DeclaredScope, WindowEvidence},
};
use crate::portfolio_state::{
    CanadianLossPolicy, CanadianLossResolution as Resolution, CanadianWindowObservation,
};
use chrono::NaiveDate;
use domain::{id::AccountId, time::Date};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::{
    acb_book::Book,
    superficial_loss::{
        basis::{OwnerReplacement, ReplacementRecipient, mixed_capped_at_close},
        finalize::{BasisTreatment, Evidence, assess_evidence},
    },
};
use tax::quantity::ExactUnits;

pub const METHOD: &str = "single-owner-undiminished-window-v1";
pub const ASSUMED_CLOSE_METHOD: &str = "single-owner-assumed-window-close-v1";
pub const AFFILIATED_CLOSE_METHOD: &str = "affiliated-owners-assumed-window-close-v1";
pub const NORMALIZED_CLOSE_METHOD: &str = "affiliated-relative-weights-assumed-window-close-v1";
pub const CARRIED_CLOSE_METHOD: &str = "affiliated-carried-weights-assumed-window-close-v1";
pub const CARRY_ASSUMPTION: &str =
    "ca_superficial_loss_basis_assumed_recorded_carries_at_window_close";
pub const NORMALIZATION_ASSUMPTION: &str =
    "ca_superficial_loss_basis_assumed_normalized_positive_owner_weights";
pub const RECIPIENT_ASSUMPTION: &str =
    "ca_superficial_loss_basis_assumed_owner_capped_acquisitions_at_window_close";
pub const TIMING_ASSUMPTION: &str = "ca_superficial_loss_basis_assumed_at_window_close";
pub const NO_USABLE_BASIS_ASSUMPTION: &str =
    "ca_superficial_loss_assumed_no_usable_basis_in_declared_sheltered_accounts";

#[derive(Clone)]
pub struct Policy {
    identity: String,
    history: AcquisitionHistory,
    scopes: Vec<DeclaredScope>,
    assume_window_close: bool,
    assume_affiliated_owners: bool,
    normalize_owner_weights: bool,
    assume_recorded_carries: bool,
    no_usable_basis_accounts: BTreeSet<AccountId>,
}

fn digest(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

impl Policy {
    /// The source producer binds named declarations and original reports into
    /// identity. These declarations are not independently verified by this type.
    /// An empty scope list makes no household completeness claim: the canonical
    /// assessor can finalize nonlosses, but losses still require their scope.
    pub fn new(
        identity: String,
        history: AcquisitionHistory,
        scopes: Vec<DeclaredScope>,
    ) -> Result<Self, &'static str> {
        if !digest(&identity) {
            return Err("Canadian policy requires a bound identity");
        }
        let mut unique = BTreeSet::new();
        for scope in &scopes {
            if scope.property.trim().is_empty()
                || scope.accounts.is_empty()
                || scope.from > scope.through
                || !digest(&scope.source_sha256)
                || !unique.insert((scope.source_member, scope.property.as_str()))
            {
                return Err("invalid or ambiguous Canadian property scope");
            }
        }
        Ok(Self {
            identity,
            history,
            scopes,
            assume_window_close: false,
            assume_affiliated_owners: false,
            normalize_owner_weights: false,
            assume_recorded_carries: false,
            no_usable_basis_accounts: BTreeSet::new(),
        })
    }

    /// Explicit modeling assumption, not a verified interpretation of CRA
    /// timing. Callers must bind this mode into a distinct policy identity.
    pub fn assuming_window_close(mut self) -> Self {
        self.assume_window_close = true;
        self
    }

    /// Explicit cross-owner approximation. Attribution is proportional to each
    /// owner's window purchases capped by their closing units; posting occurs
    /// at window close. No ownership transfer or missing history is inferred.
    /// An observed carry before all relevant operations is already accounted.
    /// Bind a distinct identity and retain every actual-use warning.
    pub fn assuming_affiliated_owners_at_window_close(mut self) -> Self {
        self.assume_window_close = true;
        self.assume_affiliated_owners = true;
        self
    }

    /// Explicit additional approximation for the case where household affected
    /// units exceed the sum of capped owner weights. Keep the household denial
    /// unchanged and normalize positive weights; never invent an empty recipient.
    /// Requires a distinct policy identity and an actual-use assumption warning.
    pub fn assuming_relative_owner_weights_at_window_close(mut self) -> Self {
        self = self.assuming_affiliated_owners_at_window_close();
        self.normalize_owner_weights = true;
        self
    }

    /// Scenario assumption: carry modeled purchase weights through recorded
    /// taxable-pool ownership changes, and through account-specific retitles
    /// only for explicitly declared no-usable-basis accounts. No transfer is
    /// counted as a purchase. This does not certify post-death entitlement or
    /// resolve the intraday order of imported historical purchases.
    pub fn assuming_recorded_carries_at_window_close(mut self) -> Self {
        self = self.assuming_relative_owner_weights_at_window_close();
        self.assume_recorded_carries = true;
        self
    }

    /// Explicit account-specific scenario assumption, not a classification of
    /// every non-taxable account or verification of Canadian Roth treatment.
    /// Bind the named accounts into the policy identity. Their capped purchase/
    /// holding weights remain separate from their owner's taxable property pool.
    pub fn assuming_no_usable_basis_for_accounts(mut self, accounts: BTreeSet<AccountId>) -> Self {
        self.no_usable_basis_accounts = accounts;
        self
    }

    fn window_evidence(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<WindowEvidence, &'static str> {
        let sale = observation.accounted_sale(book)?;
        let naive = |at: Date| NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).unwrap();
        let (from, through) = tax::replacement_window::Window::STATUTORY.bounds(naive(sale.at))?;
        let property = book.property_units(sale.account, sale.lot)?.0;
        let scope = self.scopes.iter().find(|s| {
            s.source_member == sale.member
                && s.property == property
                && naive(s.from) <= from
                && naive(s.through) >= through
        });
        self.history
            .canadian_window_evidence(book, sale.transaction, scope, today)
    }

    fn resolve_window(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<Resolution, &'static str> {
        let sale = observation.accounted_sale(book)?;
        if book.accounting_date() != Some(today) {
            return Err("Canadian evidence clock differs from the dated book");
        }
        let naive = |at: Date| {
            NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).expect("valid native date")
        };
        let (_, through) = tax::replacement_window::Window::STATUTORY.bounds(naive(sale.at))?;
        // The current day is unfinished. Retain the same closing boundary even
        // for gains: earlier identical-property basis corrections can turn an
        // original gain into a loss. That property's ledger stays in source order.
        if naive(today) <= through {
            return Ok(Resolution::Unresolved("window_not_complete"));
        }
        let without_replacement_facts = Evidence {
            transaction: sale.transaction,
            observed_through: through,
            purchases: None,
            closing_ownership: None,
        };
        // ITA §54 defines a superficial LOSS. Use the canonical assessor's
        // current-gain decision, not a copy of its formula or the original
        // SellLine gain. No acquisition/affiliation facts are invented here.
        // Ledger::finalize still prevents skipping an earlier same-property loss.
        if assess_evidence(book, &without_replacement_facts)?.is_none() {
            return Ok(Resolution::Ready(
                without_replacement_facts,
                BasisTreatment::none(),
                Default::default(),
            ));
        }
        let (evidence, window) = match self.window_evidence(book, observation, today)? {
            WindowEvidence::Ready {
                evidence,
                observation,
                ..
            }
            | WindowEvidence::MissingHistory {
                evidence,
                observation,
            } => (evidence, observation),
            WindowEvidence::MissingScope => {
                return Ok(Resolution::Unresolved("missing_declared_property_scope"));
            }
            WindowEvidence::Pending { .. } => {
                return Ok(Resolution::Unresolved("window_not_complete"));
            }
        };
        // Missing purchases remain None. The single tax assessor can still
        // resolve a required condition from independently observed custody;
        // positive closing holdings with unknown purchases remain unresolved.
        let assessment = match assess_evidence(book, &evidence)? {
            None => {
                return Ok(Resolution::Ready(
                    evidence,
                    BasisTreatment::none(),
                    Default::default(),
                ));
            }
            Some(tax::ca::superficial_loss::Outcome::Assessed(value)) => value,
            Some(_) => return Ok(Resolution::Unresolved("incomplete_replacement_evidence")),
        };
        if assessment.denied_nominal_cad.amount() == Decimal::ZERO {
            return Ok(Resolution::Ready(
                evidence,
                BasisTreatment::none(),
                Default::default(),
            ));
        }
        let modeled = &window.modeled;
        // Custody coverage is not a basis-entitlement rule. In particular a
        // retirement replacement must not receive cost in its owner's taxable
        // pool merely because both accounts belong to the same person.
        if modeled.acquisitions.iter().any(|p| {
            modeled.non_taxable_accounts.contains(&p.account)
                && !self.no_usable_basis_accounts.contains(&p.account)
        }) || window.reported.iter().any(|p| {
            modeled.non_taxable_accounts.contains(&p.account)
                && !self.no_usable_basis_accounts.contains(&p.account)
        }) {
            return Ok(Resolution::Unresolved(
                "non_taxable_replacement_treatment_unresolved",
            ));
        }
        let timing_matters = !modeled.pool_reductions_after_sale.is_empty();
        if timing_matters && !self.assume_window_close {
            return Ok(Resolution::Unresolved(
                "intervening_pool_reduction_basis_timing",
            ));
        }
        let different_buyer = modeled.acquisitions.iter().any(|p| p.member != sale.member)
            || window.reported.iter().any(|p| p.member != sale.member);
        // Inspect whose ownership changed, in recorded same-day order. A
        // surviving seller/acquirer receiving an older pool does not transfer
        // their own source loss or replacement acquisition to another owner.
        // Canonical carry accounting already merged the incoming pooled cost;
        // the separate reduction/timing gate still applies. A seller/acquirer
        // transferring OUT after their operation remains unresolved: no claim
        // about inheritance of deferred cost is made here. Reported purchases
        // have no comparable journal order, so an outgoing reported purchaser
        // remains unresolved even if the modeled carry precedes this sale.
        let intervening =
            |transfer: &&tax::ca::acb_book::audit::property_window::OwnershipTransfer| {
                (transfer.from == sale.member && transfer.transaction >= sale.transaction)
                    || modeled.acquisitions.iter().any(|purchase| {
                        purchase.member == transfer.from
                            && purchase.transaction <= transfer.transaction
                    })
                    || window
                        .reported
                        .iter()
                        .any(|purchase| purchase.member == transfer.from)
            };
        let intervening_transfer = modeled.ownership_transfers.iter().any(|t| intervening(&t));
        use tax::ca::acb_book::audit::property_window::OwnershipTransferKind;
        let unsupported_transfer =
            modeled
                .ownership_transfers
                .iter()
                .filter(intervening)
                .any(|t| {
                    !self.assume_recorded_carries
                        || window.reported.iter().any(|p| p.member == t.from)
                        || match t.scope {
                            OwnershipTransferKind::TaxablePoolCarry => false,
                            OwnershipTransferKind::ObservedAccountRetitle { account } => {
                                !self.no_usable_basis_accounts.contains(&account)
                            }
                        }
                });
        if unsupported_transfer || (different_buyer && !self.assume_affiliated_owners) {
            return Ok(Resolution::Unresolved(
                "unsupported_basis_recipient_or_ownership_change",
            ));
        }
        // Observe owner pools once; the tax crate owns recipient weights and
        // monetary allocation. A lot only identifies its common Canadian pool.
        // Older affiliate holdings with no window purchase receive no weight.
        let recipient_key = |member, account| {
            (
                member,
                modeled
                    .non_taxable_accounts
                    .contains(&account)
                    .then_some(account),
            )
        };
        let mut owners: BTreeMap<_, OwnerReplacement> = BTreeMap::new();
        for held in modeled.closing_positions.iter().filter(|p| {
            !modeled.non_taxable_accounts.contains(&p.account)
                || self.no_usable_basis_accounts.contains(&p.account)
        }) {
            let owner = owners
                .entry(recipient_key(held.member, held.account))
                .or_insert_with(|| OwnerReplacement {
                    acquired: ExactUnits::default(),
                    held: ExactUnits::default(),
                    account: held.account,
                    lot: held.lot,
                });
            owner.held = owner
                .held
                .add(&ExactUnits::from_decimal(held.property_shares.amount()));
        }
        for (member, account, units) in modeled
            .acquisitions
            .iter()
            .map(|p| {
                let mut member = p.member;
                if self.assume_recorded_carries {
                    for t in &modeled.ownership_transfers {
                        let affects_account = match t.scope {
                            OwnershipTransferKind::TaxablePoolCarry => {
                                !modeled.non_taxable_accounts.contains(&p.account)
                            }
                            OwnershipTransferKind::ObservedAccountRetitle { account } => {
                                account == p.account
                            }
                        };
                        if affects_account && t.from == member && t.transaction >= p.transaction {
                            member = t.to;
                        }
                    }
                }
                (member, p.account, p.property_shares.amount())
            })
            .chain(
                window
                    .reported
                    .iter()
                    .map(|p| (p.member, p.account, p.property_shares.amount())),
            )
        {
            if let Some(owner) = owners.get_mut(&recipient_key(member, account)) {
                owner.acquired = owner.acquired.add(&ExactUnits::from_decimal(units));
            }
        }
        let allocation = mixed_capped_at_close(
            &assessment,
            owners
                .into_iter()
                .map(|((_, sheltered), replacement)| ReplacementRecipient {
                    replacement,
                    usable_basis: sheltered.is_none(),
                })
                .collect(),
            modeled.closing_point.clone(),
            self.normalize_owner_weights,
            NO_USABLE_BASIS_ASSUMPTION,
        )?;
        let Some(allocation) = allocation else {
            return Ok(Resolution::Unresolved(
                "unsupported_basis_recipient_or_ownership_change",
            ));
        };
        let no_usable_basis = allocation.treatment.uncapitalized.amount() > Decimal::ZERO;
        Ok(Resolution::Ready(
            evidence,
            allocation.treatment,
            [
                allocation
                    .normalized_shortfall
                    .then_some(NORMALIZATION_ASSUMPTION),
                different_buyer.then_some(RECIPIENT_ASSUMPTION),
                timing_matters.then_some(TIMING_ASSUMPTION),
                no_usable_basis.then_some(NO_USABLE_BASIS_ASSUMPTION),
                intervening_transfer.then_some(CARRY_ASSUMPTION),
            ]
            .into_iter()
            .flatten()
            .collect(),
        ))
    }
}

impl CanadianLossPolicy for Policy {
    fn identity(&self) -> &str {
        &self.identity
    }

    fn missing_purchase_bounds(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<Option<tax::ca::superficial_loss::uncertainty::MissingPurchaseBounds>, &'static str>
    {
        let WindowEvidence::MissingHistory {
            evidence,
            observation,
        } = self.window_evidence(book, observation, today)?
        else {
            return Ok(None);
        };
        tax::ca::superficial_loss::uncertainty::evidence_bounds(
            book,
            &evidence,
            observation.observed_acquisitions_lower_bound()?,
        )
    }

    fn basis_window(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<Option<Box<super::property_window::AcquisitionWindow>>, &'static str> {
        Ok(match self.window_evidence(book, observation, today)? {
            WindowEvidence::Ready { observation, .. }
            | WindowEvidence::MissingHistory { observation, .. } => Some(observation),
            WindowEvidence::MissingScope | WindowEvidence::Pending { .. } => None,
        })
    }

    fn missing_history(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<Option<super::canadian_evidence::HistoryGaps>, &'static str> {
        let WindowEvidence::MissingHistory { observation, .. } =
            self.window_evidence(book, observation, today)?
        else {
            return Ok(None);
        };
        Ok(Some(super::canadian_evidence::HistoryGaps {
            requested_from: observation.modeled.requested_from,
            through: observation.modeled.through,
            checkpoint: observation.modeled.checkpoint_date,
            accounts: observation
                .prefixes
                .into_iter()
                .filter(|(_, p)| !p.gaps.is_empty())
                .collect(),
        }))
    }

    fn resolve(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<Resolution, &'static str> {
        self.resolve_window(book, observation, today)
    }
}

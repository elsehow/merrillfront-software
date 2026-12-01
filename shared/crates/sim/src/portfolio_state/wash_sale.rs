//! Shared native replacement-loss state. This increment replaces aggregate
//! sleeve/dollar matching with per-lot losses and consumed share capacity.
//!
//! Household US mode matches admitted same-owner and plan-spouse purchases by
//! declared property. Spouse-IRA permanent denial is an explicit assumption;
//! the legacy mode is account/symbol local. Neither certifies deductibility.
//! Imported prior capacity, other related parties, legal property equivalence,
//! Canada's end-window ownership,
//! independent tax-reference validation and legacy account-local source-year
//! attribution remain unfinished. Native household US reversals retain the sale
//! date and match-time valuation for the shared annual reassessment engine.
//! Explicitly admitted window finalization can replace the
//! legacy CA matcher through `begin_canadian_window_finalization`; it delegates
//! assessment, historical basis replay and nominal income to the tax crate.
//! Publication stays gated; synthetic symbols are model coordinates, not proof
//! of legal property identity. Calendar screening comes from the tax crate.

use cashflow::{TaxFacet, accounting::AccountingValuation};
use domain::asset_class::AssetClass;
use domain::id::{AccountId, LotId, MemberId};
use domain::symbol::Symbol;
use domain::time::Date;
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

use super::{PortfolioState, RuntimeAccount, RuntimeLot};
use crate::realization::SellLine;
use tax::quantity::ExactUnits;
pub(super) mod archive;
pub(super) mod canadian_finalization;
pub(super) mod canadian_window;
mod household;
pub(super) mod inheritance;
mod lineage;
mod prior;
pub mod spousal;

#[derive(Debug, Clone, Default)]
pub(crate) struct DeferredBasis {
    pub us: f64,
    pub ca: f64,
    acquisition: Option<(AccountId, LotId)>,
    segments: Vec<MatchedShares>,
}

/// Posting destination after the shared matcher establishes a US denial.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UsReplacementTreatment {
    TaxableBasis,
    /// Rev. Rul. 2008-5: denial without an IRA basis increase. This posting
    /// destination does not establish purchase eligibility or legal ownership.
    IraPermanentDenial,
}

#[derive(Debug, Clone)]
/// Half-open coordinates within the original acquisition. Separate US/CA
/// matches may overlap; splitting at all endpoints preserves both bases.
pub struct MatchedShares {
    pub us_treatment: UsReplacementTreatment,
    /// Authoritative native acquisition coordinates, when matched from exact
    /// sale custody. Display endpoints may coincide without an empty interval.
    pub exact_span: Option<(ExactUnits, ExactUnits)>,
    pub start: f64,
    pub end: f64,
    /// Already-established US denied loss in current real USD. Its destination
    /// determines whether it also increases the replacement's basis.
    pub us: f64,
    /// Already-established deferred cost in current real CAD.
    pub ca: f64,
    pub holding_start: Option<Date>,
}

impl MatchedShares {
    fn us_basis_increase(&self) -> f64 {
        match self.us_treatment {
            UsReplacementTreatment::TaxableBasis => self.us,
            UsReplacementTreatment::IraPermanentDenial => 0.,
        }
    }
}

const WINDOW: tax::replacement_window::Window = tax::replacement_window::Window::STATUTORY;

/// A jurisdiction's unmatched shares and associated loss in current real
/// native currency. Price-level changes affect dollars, never share capacity.
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
struct LossBalance {
    shares: f64,
    loss: f64,
    #[serde(default)]
    exact_shares: Option<ExactUnits>,
}
impl LossBalance {
    fn from_gain(shares: f64, gain: f64, scale: f64) -> Self {
        if gain < 0. {
            Self {
                shares,
                loss: -gain * scale,
                exact_shares: None,
            }
        } else {
            Self::default()
        }
    }
    fn with_custody(mut self, sale: &SellLine) -> Self {
        if self.shares > 0. {
            self.exact_shares = sale
                .exact_quantity
                .map(|q| ExactUnits::from_decimal(q.amount()));
            if let Some(exact) = &self.exact_shares {
                self.shares = display_units(exact).expect("native sale quantity is displayable");
            }
        }
        self
    }
    #[cfg(test)]
    fn consume(&mut self, cursor: &mut f64, purchased: f64) -> f64 {
        self.consume_admitted(cursor, purchased, false, |_, _| true)
    }
    fn consume_admitted(
        &mut self,
        cursor: &mut f64,
        purchased: f64,
        exact_custody: bool,
        admissible: impl FnOnce(f64, f64) -> bool,
    ) -> f64 {
        // Select a supported custody partition before spending loss capacity.
        // Store its endpoint and consume only the admitted quantity.
        let endpoint = if exact_custody {
            Self::matching_end
        } else {
            Self::floating_matching_end
        };
        let Some(end) = endpoint(self.shares, *cursor, purchased) else {
            return 0.;
        };
        let shares = end - *cursor;
        let remaining_shares = self.shares - shares;
        let Some((loss, remaining_loss)) = self.allocate(shares, remaining_shares) else {
            return 0.;
        };
        if !admissible(*cursor, end) {
            return 0.;
        }
        assert!(
            self.exact_shares.is_none(),
            "exact sale requires exact matching"
        );
        self.shares = remaining_shares;
        self.loss = remaining_loss;
        *cursor = end;
        loss
    }

    /// One monetary split for both coordinate representations. Geometry is
    /// admitted before committing either remaining shares or deferred dollars.
    fn allocate(&self, shares: f64, remaining_shares: f64) -> Option<(f64, f64)> {
        let proportional_loss = |quantity| {
            let fraction = quantity / self.shares;
            if fraction == 0. {
                // The ratio can underflow even when the allocated dollars are
                // representable. In that case the denominator is large enough
                // that dividing the finite loss first cannot overflow.
                (self.loss / self.shares) * quantity
            } else {
                self.loss * fraction
            }
        };
        // Calculate the SMALLER piece directly. Subtracting an almost-full
        // allocation from the original loss destroys relative precision in
        // its tiny remainder. Matching that remainder later would invent a
        // different unit basis and propagate new tax cohorts at each sale.
        let (loss, remaining_loss) = if remaining_shares == 0. {
            (self.loss, 0.)
        } else if shares <= remaining_shares {
            let loss = proportional_loss(shares);
            (loss, self.loss - loss)
        } else {
            let remaining_loss = proportional_loss(remaining_shares);
            (self.loss - remaining_loss, remaining_loss)
        };
        // A share match must have a representable monetary adjustment. Never
        // spend capacity for a zero-dollar segment (which has no used flag),
        // or leave outstanding shares with a loss rounded down to zero. Keep
        // the original balance pending for a later representable match.
        if loss <= 0. || (remaining_shares > 0. && (remaining_loss <= 0. || loss >= self.loss)) {
            return None;
        }
        Some((loss, remaining_loss))
    }

    fn consume_exact(
        &mut self,
        cursor: &mut ExactUnits,
        purchased: &ExactUnits,
        admissible: impl FnOnce(&ExactUnits, &ExactUnits) -> bool,
    ) -> Option<(f64, (ExactUnits, ExactUnits))> {
        let available = purchased.checked_sub(cursor)?;
        let outstanding = self.exact_shares.as_ref()?;
        let matched = outstanding.min(&available);
        if matched.is_zero() {
            return None;
        }
        let end = cursor.add(matched);
        let remainder = outstanding.checked_sub(matched)?;
        let remaining_shares = display_units(&remainder)?;
        let (loss, remaining_loss) = self.allocate(display_units(matched)?, remaining_shares)?;
        if !admissible(cursor, &end) {
            return None;
        }
        let span = (cursor.clone(), end.clone());
        self.exact_shares = Some(remainder);
        self.shares = remaining_shares;
        self.loss = remaining_loss;
        *cursor = end;
        Some((loss, span))
    }

    fn consume_bound(
        &mut self,
        cursor: &mut f64,
        purchased: f64,
        native: Option<(
            &mut ExactUnits,
            &mut crate::realization::pooled::ReplacementPartition,
        )>,
        legacy_admissible: impl FnOnce(f64, f64) -> bool,
    ) -> (f64, Option<lineage::ExactSpan>) {
        let Some((exact_cursor, partition)) = native else {
            return (
                self.consume_admitted(cursor, purchased, false, legacy_admissible),
                None,
            );
        };
        if self.exact_shares.is_some() {
            let quantity = partition.quantity();
            let result =
                self.consume_exact(exact_cursor, &quantity, |a, b| partition.admit_exact(a, b));
            let Some((loss, span)) = result else {
                return (0., None);
            };
            *cursor = display_units(exact_cursor).expect("admitted acquisition coordinate");
            (loss, Some(span))
        } else {
            // Legacy/synthetic sale receipts have no exact custody authority.
            // Preserve their conservative admission; do not invent source units.
            if partition.coordinate(*cursor).as_ref() != Some(exact_cursor) {
                return (0., None);
            }
            let start = exact_cursor.clone();
            let loss = self.consume_admitted(cursor, purchased, true, |a, b| partition.admit(a, b));
            if loss == 0. {
                return (0., None);
            }
            *exact_cursor = partition
                .coordinate(*cursor)
                .expect("admitted legacy coordinate");
            (loss, Some((start, exact_cursor.clone())))
        }
    }

    /// Monotone in available sale shares: the largest possible match endpoint
    /// at this cursor, rounded down rather than consuming excess capacity.
    /// Candidate indexes may use it to rule out whole groups of impossible
    /// matches; the monetary and exact-custody checks still run on every match.
    fn matching_end(shares: f64, cursor: f64, purchased: f64) -> Option<f64> {
        let requested = shares.min(purchased - cursor);
        if requested <= 0. {
            return None;
        }
        let mut end = (cursor + requested).min(purchased);
        // Round toward available shares: never deny a loss on more shares
        // than the sale contains. Sub-ULP residues stay pending, not consumed
        // against a zero-width interval or discarded by a dollar threshold.
        if end - cursor > requested {
            // Positive finite endpoint: its preceding IEEE-754 value is one
            // bit step toward zero (also supported by the workspace MSRV).
            end = f64::from_bits(end.to_bits() - 1);
        }
        (end > cursor).then_some(end)
    }

    /// A floating-custody cut must also leave a representable remainder. A
    /// tiny prefix followed by an unchanged original quantity would mint
    /// shares: rounded addition hides that error, but subsequent pro-rata
    /// sales keep disposing and replacing the invented prefix. Round the cut
    /// DOWN to the purchase's representable partition, leaving unmatched
    /// loss/capacity pending. This is quantity geometry, not a money cutoff.
    /// Exact Decimal custody uses its own partition admission instead.
    fn floating_matching_end(shares: f64, cursor: f64, purchased: f64) -> Option<f64> {
        let proposed = Self::matching_end(shares, cursor, purchased)?;
        let mut remaining = purchased - proposed;
        let mut end = purchased - remaining;
        if end > proposed {
            remaining = f64::from_bits(remaining.to_bits() + 1);
            end = purchased - remaining;
        }
        (end > cursor).then_some(end)
    }
}

fn display_units(units: &ExactUnits) -> Option<f64> {
    // Monotone derived coordinate for candidate indexes and journal displays.
    // Runtime Decimal display conversion is a separate ledger adapter; it can
    // vary with stored scale and must not determine remaining matching capacity.
    units.to_f64()
}

/// Immutable sale facts survive disposal and income-bucket netting. Monetary
/// balances below, rather than the historical source receipt, are re-expressed
/// when the model's real-dollar coordinate advances.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct LossSale {
    at: Date,
    member: MemberId,
    source: SellLine,
    valuation: AccountingValuation,
    /// Present only in the household matcher: US capacity is in declared
    /// property shares, while the immutable sale retains native custody units.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    us_property_scale: Option<rust_decimal::Decimal>,
    us: LossBalance,
    ca: LossBalance,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct AcquisitionCapacity {
    /// Known simulation execution order within a date, not UUID ordering.
    order: u64,
    /// An inherited holding is not a purchase by the recipient under §1091.
    /// Keep its original lineage and Canadian state, but exclude US matching.
    us_purchase_eligible: bool,
    at: Date,
    symbol: Symbol,
    purchased_shares: f64,
    /// Creation-time cursors only. Later before-sale US matching consumes live
    /// AcquisitionPart flags; it cannot reuse or replenish these shares.
    us_used: f64,
    ca_used: f64,
    #[serde(default)]
    exact: Option<ExactCapacity>,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct ExactCapacity {
    purchased: ExactUnits,
    us_used: ExactUnits,
    ca_used: ExactUnits,
}

/// A tax lot originates in this slice of one purchase, even if no loss was
/// waiting when it was bought. Subsequent disposals may reduce the live lot's
/// quantity; this is lineage, not evidence of currently owned/unused shares.
/// Its lot ID never establishes another acquisition or replenishes capacity.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct AcquisitionPart {
    /// Immutable local quantity when this part was cut, before translating
    /// its lineage endpoints. Endpoint subtraction can lose residual shares.
    pub(crate) partition_quantity: f64,
    /// Exact original-acquisition coordinates for native pooled custody.
    pub(crate) exact_span: Option<lineage::ExactSpan>,
    acquisition: LotId,
    pub(crate) start: f64,
    pub(crate) end: f64,
    // Consumption of this purchase's capacity is independent of its basis:
    // adding a tiny deferred loss can round to the unchanged unit cost.
    us_matched: bool,
    ca_matched: bool,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct AcquisitionReversal {
    pub member: MemberId,
    pub facet: TaxFacet,
    pub amount: f64,
    pub at: Date,
    /// Tax-effective sale date, distinct from the turn that discovers a match.
    /// Older account-local receipts did not retain this date. Native household
    /// receipts must have it; archive admission rejects missing provenance.
    #[serde(default)]
    pub source_at: Option<Date>,
    pub valuation: AccountingValuation,
}

impl AcquisitionReversal {
    pub(crate) fn income_event(&self) -> cashflow::CashflowEvent {
        cashflow::CashflowEvent::IncomeObserved {
            id: "wash_sale_reversal".into(),
            category: "capital_gains".into(),
            member: self.member,
            amount: domain::currency::Currency::from_f64(self.amount),
            at: self.source_at.unwrap_or(self.at),
            facets: cashflow::FacetBag {
                category: cashflow::CategoryFacet::TaxObservation,
                path_dependence: cashflow::PathDependenceFacet::Independent,
                tax: self.facet,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: crate::realization::gain_currency(self.facet),
            },
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct ReplacementJournal {
    household_us: bool,
    spousal_scope: Option<Vec<spousal::Marriage>>,
    us_assumptions: std::collections::BTreeSet<String>,
    inherited_losses: Vec<inheritance::InheritedLossWindow>,
    spousal_death_loss_convention: bool,
    closed_inherited_losses: Vec<inheritance::InheritedLossWindow>,
    canadian_windows: canadian_window::Windows,
    canadian_finalization: Option<canadian_finalization::State>,
    next_acquisition_order: u64,
    original_history: Option<crate::opening_sales::history::AcquisitionHistory>,
    prior_windows: Vec<PriorPurchaseWindow>,
    pending_reversals: Vec<AcquisitionReversal>,
    opening_seeded: bool,
    sales: BTreeMap<AccountId, Vec<LossSale>>,
    acquisitions: BTreeMap<(AccountId, LotId), AcquisitionCapacity>,
    parts: BTreeMap<(AccountId, LotId), AcquisitionPart>,
}

/// A supported post-sale match must not erase an unresolved earlier acquisition.
/// Indexes point into immutable original evidence, never into current holdings.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct PriorPurchaseWindow {
    sale_owner: MemberId,
    sale_account: AccountId,
    sale_lot: LotId,
    sold_at: Date,
    purchase_account: AccountId,
    purchase_index: usize,
}
impl ReplacementJournal {
    pub(super) fn exclude_inherited_us_capacity(&mut self, account: AccountId) {
        for ((id, _), acquisition) in &mut self.acquisitions {
            if *id == account {
                acquisition.us_purchase_eligible = false;
            }
        }
    }
    pub(super) fn reexpress(&mut self, price_factor: f64) {
        for sale in self.sales.values_mut().flatten() {
            sale.us.loss /= price_factor;
            sale.ca.loss /= price_factor;
        }
    }
    fn record(
        &mut self,
        account: AccountId,
        member: MemberId,
        sales: &[SellLine],
        at: Date,
        valuation: AccountingValuation,
        current_price_level: f64,
    ) {
        let scale = valuation.usd_price_level().to_f64().unwrap() / current_price_level;
        assert!(
            scale.is_finite() && scale > 0.,
            "invalid loss valuation scale"
        );
        for sale in sales {
            // A historical cost revision can turn a native gain into a loss.
            // Keep its closing-window evidence before filtering the existing
            // US/legacy-CA loss-capacity journal.
            self.canadian_windows
                .record_sale(account, member, sale, at, valuation);
            if sale.tax.us_gain >= 0.
                && (self.canadian_finalization.is_some() || sale.tax.ca_gain >= 0.)
            {
                continue;
            }
            assert!(sale.quantity.is_finite() && sale.quantity > 0.);
            assert!(sale.tax.valid_us_character() && sale.tax.ca_gain.is_finite());
            if let Some(history) = &self.original_history {
                for (purchase_account, evidence) in history.accounts() {
                    // Once this report is outside the window, none of its
                    // executions can screen a new loss; don't rescan it each
                    // month for the rest of the household's lifetime.
                    if !WINDOW.contains_delta(evidence.opening().observed_through.days_until(&at)) {
                        continue;
                    }
                    for (purchase_index, purchase) in
                        evidence.inventory().purchases.iter().enumerate()
                    {
                        if purchase.purchased_at <= at
                            && WINDOW.contains_delta(purchase.purchased_at.days_until(&at))
                            && purchase.security.symbol.as_deref() == Some(sale.tax.symbol.as_str())
                        {
                            self.prior_windows.push(PriorPurchaseWindow {
                                sale_owner: member,
                                sale_account: account,
                                sale_lot: sale.lot_id,
                                sold_at: at,
                                purchase_account,
                                purchase_index,
                            });
                        }
                    }
                }
            }
            self.sales.entry(account).or_default().push(LossSale {
                us_property_scale: None,
                at,
                member,
                source: sale.clone(),
                valuation,
                us: LossBalance::from_gain(sale.quantity, sale.tax.us_gain, scale)
                    .with_custody(sale),
                ca: if self.canadian_finalization.is_some() {
                    LossBalance::default()
                } else {
                    LossBalance::from_gain(sale.quantity, sale.tax.ca_gain, scale)
                        .with_custody(sale)
                },
            });
        }
    }
    pub(super) fn record_withdrawal(
        &mut self,
        account: AccountId,
        owner: MemberId,
        receipt: &crate::realization::AccountWithdrawal,
        at: Date,
        valuation: AccountingValuation,
    ) {
        for realized in [&receipt.equity, &receipt.bond] {
            self.record(
                account,
                owner,
                &realized.sells,
                at,
                valuation,
                valuation.usd_price_level().to_f64().unwrap(),
            );
        }
    }

    fn match_acquisition(
        &mut self,
        account: AccountId,
        lot: LotId,
        symbol: Symbol,
        at: Date,
        shares: f64,
    ) -> (Vec<(MemberId, TaxFacet, f64)>, DeferredBasis) {
        self.match_bound_acquisition(account, lot, symbol, at, shares, None)
    }
    fn register_bound_acquisition(
        &mut self,
        account: AccountId,
        lot: LotId,
        symbol: Symbol,
        at: Date,
        shares: f64,
        exact_shares: Option<crate::realization::pooled::ReplacementCustody>,
    ) {
        assert!(shares.is_finite() && shares > 0.);
        assert!(
            !self.parts.contains_key(&(account, lot)),
            "a partitioned tax lot is not a new acquisition"
        );
        let acquisition =
            self.acquisitions
                .entry((account, lot))
                .or_insert_with(|| AcquisitionCapacity {
                    us_purchase_eligible: true,
                    order: {
                        let order = self.next_acquisition_order;
                        self.next_acquisition_order =
                            order.checked_add(1).expect("acquisition order overflow");
                        order
                    },
                    at,
                    symbol: symbol.clone(),
                    purchased_shares: exact_shares.map_or(shares, |c| {
                        display_units(&ExactUnits::from_decimal(c.units)).unwrap()
                    }),
                    us_used: 0.,
                    ca_used: 0.,
                    exact: exact_shares.map(|custody| ExactCapacity {
                        purchased: ExactUnits::from_decimal(custody.units),
                        us_used: ExactUnits::default(),
                        ca_used: ExactUnits::default(),
                    }),
                });
        // Repeated processing can consume only unused capacity. A caller must
        // supply the immutable acquisition, never the lot's later remainder.
        assert_eq!(acquisition.at, at, "acquisition identity changed");
        assert_eq!(acquisition.symbol, symbol, "acquisition property changed");
        if exact_shares.is_none() {
            assert_eq!(
                acquisition.purchased_shares, shares,
                "acquisition quantity changed"
            );
        }
        assert_eq!(
            acquisition.exact.as_ref().map(|c| &c.purchased),
            exact_shares
                .map(|c| ExactUnits::from_decimal(c.units))
                .as_ref(),
            "acquisition exact custody changed"
        );
        if let Some(custody) = exact_shares {
            self.canadian_windows
                .record_purchase(account, lot, symbol.clone(), at, custody.units);
        }
    }

    fn match_bound_acquisition(
        &mut self,
        account: AccountId,
        lot: LotId,
        symbol: Symbol,
        at: Date,
        shares: f64,
        exact_shares: Option<crate::realization::pooled::ReplacementCustody>,
    ) -> (Vec<(MemberId, TaxFacet, f64)>, DeferredBasis) {
        self.register_bound_acquisition(account, lot, symbol.clone(), at, shares, exact_shares);
        let acquisition = self.acquisitions.get_mut(&(account, lot)).unwrap();
        let mut reversals: Vec<(MemberId, TaxFacet, f64)> = Vec::new();
        let mut deferred = DeferredBasis {
            acquisition: Some((account, lot)),
            ..DeferredBasis::default()
        };
        let mut partition = exact_shares
            .map(|custody| crate::realization::pooled::ReplacementPartition::new(custody, shares));
        if let Some(sales) = self.sales.get_mut(&account) {
            for sale in sales.iter_mut() {
                if sale.source.tax.symbol != symbol
                    || !WINDOW.contains_delta(sale.at.days_until(&at))
                {
                    continue;
                }
                let us_start = acquisition.us_used;
                let ca_start = acquisition.ca_used;
                let (us, us_span) = sale.us.consume_bound(
                    &mut acquisition.us_used,
                    shares,
                    acquisition
                        .exact
                        .as_mut()
                        .zip(partition.as_mut())
                        .map(|(c, p)| (&mut c.us_used, p)),
                    |_, _| true,
                );
                if us > 0. {
                    deferred.segments.push(MatchedShares {
                        us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                        exact_span: us_span,
                        start: us_start,
                        end: acquisition.us_used,
                        us,
                        ca: 0.,
                        holding_start: Some(transferred_holding_start(sale, at)),
                    });
                }
                let (ca, ca_span) = sale.ca.consume_bound(
                    &mut acquisition.ca_used,
                    shares,
                    acquisition
                        .exact
                        .as_mut()
                        .zip(partition.as_mut())
                        .map(|(c, p)| (&mut c.ca_used, p)),
                    |_, _| true,
                );
                if ca > 0. {
                    deferred.segments.push(MatchedShares {
                        us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                        exact_span: ca_span,
                        start: ca_start,
                        end: acquisition.ca_used,
                        us: 0.,
                        ca,
                        holding_start: None,
                    });
                }
                deferred.us += us;
                deferred.ca += ca;
                let [long, short] = sale.source.tax.us_loss_reversal(us);
                for (facet, amount) in [
                    (long.facet, long.amount),
                    (short.facet, short.amount),
                    (TaxFacet::RealizedGainCA, ca),
                ] {
                    if amount <= 0. {
                        continue;
                    }
                    if let Some(line) = reversals
                        .iter_mut()
                        .find(|(m, f, _)| *m == sale.member && *f == facet)
                    {
                        line.2 += amount;
                    } else {
                        reversals.push((sale.member, facet, amount));
                    }
                }
            }
            sales.retain(|sale| sale.us.shares > 0. || sale.ca.shares > 0.);
            if sales.is_empty() {
                self.sales.remove(&account);
            }
        }
        (reversals, deferred)
    }
    pub(super) fn has_owner_loss_window(&self, owner: MemberId) -> bool {
        (self.canadian_finalization.is_some()
            && (self.canadian_windows.has_owner_window(owner)
                || self
                    .canadian_finalization
                    .as_ref()
                    .is_some_and(|s| s.has_unresolved_owner(owner))))
            || self.prior_windows.iter().any(|p| p.sale_owner == owner)
            || self
                .sales
                .values()
                .flatten()
                .any(|sale| sale.member == owner)
    }

    pub(super) fn prune(&mut self, today: Date) {
        self.prior_windows
            .retain(|p| WINDOW.contains_delta(p.sold_at.days_until(&today)));
        self.sales.retain(|_, sales| {
            sales.retain(|sale| WINDOW.contains_delta(sale.at.days_until(&today)));
            !sales.is_empty()
        });
        self.acquisitions
            .retain(|_, acquisition| WINDOW.contains_delta(acquisition.at.days_until(&today)));
        self.parts.retain(|(account, _), part| {
            self.acquisitions
                .contains_key(&(*account, part.acquisition))
        });
    }
}

impl PortfolioState {
    /// Supplied original history is immutable across execution, inflation and
    /// path cloning. Installing it does not populate known available capacity.
    pub(crate) fn install_original_acquisition_history(
        &mut self,
        history: crate::opening_sales::history::AcquisitionHistory,
    ) -> Result<(), &'static str> {
        let journal = &mut self.replacement_journal;
        if journal.original_history.is_some()
            || journal.opening_seeded
            || !journal.sales.is_empty()
            || !journal.acquisitions.is_empty()
            || !journal.parts.is_empty()
            || !journal.pending_reversals.is_empty()
            || !journal.prior_windows.is_empty()
            || !journal.inherited_losses.is_empty()
            || !journal.closed_inherited_losses.is_empty()
        {
            return Err("original acquisition history requires an uninitialized journal");
        }
        journal.original_history = Some(history);
        Ok(())
    }

    pub fn original_acquisition_history(
        &self,
    ) -> Option<&crate::opening_sales::history::AcquisitionHistory> {
        self.replacement_journal.original_history.as_ref()
    }

    /// Unresolved original purchases observed when losses were recorded. Search
    /// covers supplied accounts without inferring ownership relationships. Even
    /// sold-out or previously adjusted acquisitions retain their original facts;
    /// absence of a hit cannot clear missing history or other equivalent property.
    pub fn prior_acquisition_candidates(
        &self,
    ) -> Vec<crate::opening_sales::history::PriorAcquisitionCandidate<'_>> {
        let journal = &self.replacement_journal;
        let Some(history) = &journal.original_history else {
            return vec![];
        };
        let mut candidates = vec![];
        for window in &journal.prior_windows {
            let evidence = history
                .accounts()
                .find(|(id, _)| *id == window.purchase_account)
                .expect("journal retains original history")
                .1;
            candidates.push(crate::opening_sales::history::PriorAcquisitionCandidate {
                sale_account: window.sale_account,
                sale_lot: window.sale_lot,
                sold_at: window.sold_at,
                purchase_account: window.purchase_account,
                purchase: &evidence.inventory().purchases[window.purchase_index],
                unused_replacement_capacity: None,
            });
        }
        candidates
    }

    /// Capture newly minted taxable lots with the shared replacement matcher,
    /// committing custody, pooled basis, original capacity and pending reversals
    /// together. Native eligibility uses declared property and bound household
    /// scope; legacy mode is account/symbol-local. Neither certifies tax law.
    /// Each acquisition must be passed exactly once, before disposal or growth.
    pub fn capture_pooled_acquisitions(
        &mut self,
        account_id: AccountId,
        acquired: impl IntoIterator<Item = (AssetClass, LotId)>,
        at: Date,
        valuation: AccountingValuation,
        book: &mut tax::ca::acb_book::Book,
    ) -> Result<(), &'static str> {
        self.pooled_account_transaction(account_id, valuation, book, |account, journal, book| {
            journal.capture_staged(account_id, account, acquired, at, valuation, Some(book))
        })
    }

    /// Credit already-funded purchases and capture their original replacement
    /// capacity in one transaction. Funding belongs to the caller; a failed
    /// adjustment cannot leave a purchase credited without its tax history.
    pub fn credit_pooled_purchase(
        &mut self,
        account_id: AccountId,
        request: crate::realization::pooled::Purchase,
        book: &mut tax::ca::acb_book::Book,
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
        self.pooled_account_transaction(
            account_id,
            request.valuation,
            book,
            |account, journal, book| {
                let bought = crate::realization::pooled::credit_purchase_staged(
                    account_id, account, &request, book,
                )?;
                journal.capture_staged(
                    account_id,
                    account,
                    bought.iter().map(|buy| (request.asset, buy.lot_id)),
                    request.at,
                    request.valuation,
                    Some(book),
                )?;
                Ok(bought)
            },
        )
    }

    /// Execute an existing rebalance plan and post its sale/purchase history
    /// through the same journal as funded credits. Returned sale receipts have
    /// already been drained and must be emitted without another custody debit.
    pub fn rebalance_pooled(
        &mut self,
        account_id: AccountId,
        request: crate::realization::pooled::Rebalance,
        book: &mut tax::ca::acb_book::Book,
    ) -> Result<crate::realization::pooled::Rebalanced, &'static str> {
        let at = request.at;
        let valuation = request.valuation;
        let bought_asset = if request.plan.equity_sell > 0. {
            AssetClass::Bond
        } else {
            AssetClass::Equity
        };
        self.pooled_account_transaction(account_id, valuation, book, |account, journal, book| {
            let result =
                crate::realization::pooled::rebalance_staged(account_id, account, request, book)?;
            if let Ok(owner) = book.tax_owner(account_id) {
                journal.record(
                    account_id,
                    owner,
                    &result.sale.sells,
                    at,
                    valuation,
                    valuation.usd_price_level().to_f64().unwrap(),
                );
            }
            journal.match_prior_us_staged(account_id, account, at, valuation, Some(book))?;
            journal.capture_staged(
                account_id,
                account,
                result
                    .purchases
                    .iter()
                    .map(|buy| (bought_asset, buy.lot_id)),
                at,
                valuation,
                Some(book),
            )?;
            Ok(result)
        })
    }

    /// Fund consumption/gifts and retain only actual sale losses in the shared
    /// journal. The returned withdrawal has already changed custody and wealth.
    pub fn withdraw_pooled_for_consumption(
        &mut self,
        account_id: AccountId,
        request: crate::realization::pooled::Withdrawal,
        book: &mut tax::ca::acb_book::Book,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        self.pooled_account_transaction(
            account_id,
            request.valuation,
            book,
            |account, journal, book| {
                let result = crate::realization::pooled::withdraw_for_consumption_staged(
                    account_id, account, &request, book,
                )?;
                if let Ok(owner) = book.tax_owner(account_id) {
                    journal.record_withdrawal(
                        account_id,
                        owner,
                        &result,
                        request.at,
                        request.valuation,
                    );
                }
                journal.match_prior_us_staged(
                    account_id,
                    account,
                    request.at,
                    request.valuation,
                    Some(book),
                )?;
                Ok(result)
            },
        )
    }

    /// Fund a tax payment with the same custody/loss transaction as consumption,
    /// retaining the shared native Decimal payment and sourcing policy.
    pub fn withdraw_pooled_for_tax(
        &mut self,
        account_id: AccountId,
        payment: domain::currency::Currency<domain::currency::USD>,
        at: Date,
        valuation: AccountingValuation,
        book: &mut tax::ca::acb_book::Book,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        self.pooled_account_transaction(account_id, valuation, book, |account, journal, book| {
            let result = crate::realization::pooled::withdraw_for_tax_staged(
                account_id, account, payment, at, valuation, book,
            )?;
            if let Ok(owner) = book.tax_owner(account_id) {
                journal.record_withdrawal(account_id, owner, &result, at, valuation);
            }
            journal.match_prior_us_staged(account_id, account, at, valuation, Some(book))?;
            Ok(result)
        })
    }

    // One transaction boundary for runtime custody, shared loss state and the
    // owner-wide cost book. Suboperations do not clone the household/book again.
    pub(super) fn pooled_account_transaction<T>(
        &mut self,
        account_id: AccountId,
        valuation: AccountingValuation,
        book: &mut tax::ca::acb_book::Book,
        apply: impl FnOnce(
            &mut RuntimeAccount,
            &mut ReplacementJournal,
            &mut tax::ca::acb_book::Book,
        ) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        self.pooled_accounts_transaction(valuation, book, |accounts, journal, book| {
            let account = accounts
                .get_mut(&account_id)
                .ok_or("replacement account is missing")?;
            apply(account, journal, book)
        })
    }

    /// Stage all accounts with the shared loss journal and custody book. A
    /// matching event may affect a different account from the funding source.
    pub(super) fn pooled_accounts_transaction<T>(
        &mut self,
        valuation: AccountingValuation,
        book: &mut tax::ca::acb_book::Book,
        apply: impl FnOnce(
            &mut BTreeMap<AccountId, RuntimeAccount>,
            &mut ReplacementJournal,
            &mut tax::ca::acb_book::Book,
        ) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        use super::pooled::validate_bound_accounts;
        if self.pooled_book.is_some() {
            return Err("use the installed pooled transaction");
        }
        // Compare the canonical source-valued representation directly. A
        // Decimal -> f64 round trip can move even our own price by one ULP.
        if valuation.usd_price_level() != self.accounting_valuation().usd_price_level() {
            return Err("replacement capture price level differs from loss journal");
        }
        validate_bound_accounts(&self.accounts, &self.accounts, book)?;
        let mut accounts = self.accounts.clone();
        let mut journal = self.replacement_journal.clone();
        let mut staged_book = book.clone();
        let result = apply(&mut accounts, &mut journal, &mut staged_book)?;
        if journal.household_us {
            let at = staged_book
                .accounting_date()
                .ok_or("household matching requires an accounting date")?;
            journal.match_household_us_staged(&mut accounts, at, valuation, &mut staged_book)?;
        }
        validate_bound_accounts(&self.accounts, &accounts, &staged_book)?;
        self.accounts = accounts;
        self.replacement_journal = journal;
        *book = staged_book;
        self.recompute_aggregate_cache();
        Ok(result)
    }

    /// Opening receipts have already booked their income. Initialize their
    /// loss balances once; later acquisition matching owns any reversals.
    pub(crate) fn initialize_opening_executions(
        &mut self,
        records: &[(crate::opening_sales::OpeningSale, Date)],
        purchases: &[(crate::opening_sales::OpeningPurchase, Date)],
    ) -> Result<(), &'static str> {
        if self.pooled_book.is_some() {
            return self.pooled_state_transaction(|state| {
                state.seed_opening_executions_staged(records, purchases)
            });
        }
        // Legacy and pooled modes share the same one-time capture ordering.
        // Stage even the legacy path so a bad later purchase cannot retain an
        // earlier sale or basis adjustment.
        let mut state = self.clone();
        state.seed_opening_executions_staged(records, purchases)?;
        *self = state;
        Ok(())
    }

    fn seed_opening_executions_staged(
        &mut self,
        records: &[(crate::opening_sales::OpeningSale, Date)],
        purchases: &[(crate::opening_sales::OpeningPurchase, Date)],
    ) -> Result<(), &'static str> {
        if self.replacement_journal.opening_seeded
            || !self.replacement_journal.sales.is_empty()
            || !self.replacement_journal.acquisitions.is_empty()
            || !self.replacement_journal.parts.is_empty()
            || !self.replacement_journal.pending_reversals.is_empty()
            || !self.replacement_journal.prior_windows.is_empty()
        {
            return Err("opening replacement-loss journal must be uninitialized");
        }
        if let Some(book) = &self.pooled_book {
            for (sale, _) in records {
                if book.tax_owner(sale.account)? != sale.owner
                    || book.native_position(sale.account, sale.line.lot_id)?.0
                        != &sale.line.tax.symbol
                    || sale.line.exact_quantity.is_none()
                    || sale.valuation.usd_price_level()
                        != self.accounting_valuation().usd_price_level()
                    || sale.valuation.cad_to_usd().to_f64() != Some(self.tax_cad_to_usd())
                {
                    return Err(
                        "pooled opening sale requires retained custody identity, exact shares and source valuation",
                    );
                }
            }
            for (buy, _) in purchases {
                if buy.valuation.usd_price_level() != self.accounting_valuation().usd_price_level()
                    || buy.valuation.cad_to_usd().to_f64() != Some(self.tax_cad_to_usd())
                {
                    return Err("pooled opening purchase valuation differs from the source book");
                }
            }
        }
        for (sale, at) in records {
            self.record_sales_staged(
                sale.account,
                sale.owner,
                std::slice::from_ref(&sale.line),
                *at,
                sale.valuation,
            )?;
        }
        for (buy, at) in purchases {
            let account = self
                .accounts
                .get_mut(&buy.account)
                .ok_or("opening purchase account is missing")?;
            self.replacement_journal.capture_staged(
                buy.account,
                account,
                [(AssetClass::classify_symbol(&buy.symbol), buy.lot_id)],
                *at,
                buy.valuation,
                self.pooled_book.as_mut(),
            )?;
            if self.replacement_journal.household_us {
                self.replacement_journal.match_household_us_staged(
                    &mut self.accounts,
                    *at,
                    buy.valuation,
                    self.pooled_book
                        .as_mut()
                        .ok_or("household matching requires its book")?,
                )?;
            }
        }
        self.replacement_journal.opening_seeded = true;
        Ok(())
    }

    /// One adapter for turnover, consumption, tax payment and buffer sales.
    /// Uses the realization's already-computed per-lot gains; never recomputes
    /// tax basis or drops a loss because a different lot had an offsetting gain.
    pub(crate) fn record_sales(
        &mut self,
        account: AccountId,
        member: MemberId,
        sales: &[SellLine],
        at: Date,
        valuation: AccountingValuation,
    ) {
        self.record_sales_staged(account, member, sales, at, valuation)
            .expect("supported prior replacement accounting");
    }

    /// Pooled callers already own an outer transaction and propagate admission
    /// failure instead of retaining partial basis or consumed capacity.
    fn record_sales_staged(
        &mut self,
        account: AccountId,
        member: MemberId,
        sales: &[SellLine],
        at: Date,
        valuation: AccountingValuation,
    ) -> Result<(), &'static str> {
        let price_level = self.basis_price_level();
        self.replacement_journal
            .record(account, member, sales, at, valuation, price_level);
        let current_valuation = self.accounting_valuation();
        if self.replacement_journal.household_us {
            return self.replacement_journal.match_household_us_staged(
                &mut self.accounts,
                at,
                current_valuation,
                self.pooled_book
                    .as_mut()
                    .ok_or("household matching requires its book")?,
            );
        }
        self.replacement_journal.match_prior_us_staged(
            account,
            self.accounts
                .get_mut(&account)
                .ok_or("loss account missing")?,
            at,
            current_valuation,
            self.pooled_book.as_mut(),
        )
    }

    /// The ordinary rebalance has just minted this lot. Match its immutable
    /// acquisition quantity, independently for US and Canadian loss balances.
    #[cfg(test)]
    pub(crate) fn match_wash_repurchase(
        &mut self,
        account: AccountId,
        asset: AssetClass,
        at: Date,
    ) -> (Vec<(MemberId, TaxFacet, f64)>, DeferredBasis) {
        let a = &self.accounts[&account];
        let sleeve = if asset == AssetClass::Bond {
            &a.bond
        } else {
            &a.equity
        };
        let lot_id = sleeve
            .lots
            .last()
            .expect("repurchase requires a minted lot")
            .id;
        self.match_wash_acquisition(account, asset, lot_id, at)
    }

    pub(crate) fn match_wash_acquisition(
        &mut self,
        account: AccountId,
        asset: AssetClass,
        lot_id: LotId,
        at: Date,
    ) -> (Vec<(MemberId, TaxFacet, f64)>, DeferredBasis) {
        let a = &self.accounts[&account];
        let sleeve = match asset {
            AssetClass::Bond => &a.bond,
            _ => &a.equity,
        };
        let lot = sleeve
            .lots
            .iter()
            .find(|lot| lot.id == lot_id)
            .expect("repurchase requires a minted lot");
        assert_eq!(
            lot.purchased_at,
            Some(at),
            "repurchase is not this acquisition"
        );
        self.replacement_journal.match_acquisition(
            account,
            lot.id,
            lot.symbol.clone(),
            at,
            lot.quantity,
        )
    }

    /// Apply each jurisdiction's deferred basis to the exact replacement
    /// shares. Actual purchase date, unit quote and total holdings are retained.
    pub(crate) fn apply_wash_replacement(
        &mut self,
        account_id: &AccountId,
        asset_class: AssetClass,
        deferred: DeferredBasis,
        seed: u64,
        event_id_counter: &mut u64,
    ) {
        let account = self
            .accounts
            .get_mut(account_id)
            .expect("replacement account exists");
        apply_replacement(
            account_id,
            account,
            &mut self.replacement_journal,
            asset_class,
            deferred,
            seed,
            event_id_counter,
        );
    }

    pub(crate) fn take_acquisition_reversals(&mut self) -> Vec<AcquisitionReversal> {
        std::mem::take(&mut self.replacement_journal.pending_reversals)
    }

    pub(crate) fn prune_recent_loss_sales(&mut self, today: Date) {
        self.replacement_journal.prune(today);
    }
}

// Both creation-time purchases and runner-owned rebalances use this one basis
// mutation. The caller chooses deterministic identities, not another tax rule.
fn apply_replacement(
    account_id: &AccountId,
    account: &mut RuntimeAccount,
    journal: &mut ReplacementJournal,
    asset_class: AssetClass,
    deferred: DeferredBasis,
    seed: u64,
    event_id_counter: &mut u64,
) {
    if deferred.segments.is_empty() {
        assert_eq!(deferred.us, 0.);
        assert_eq!(deferred.ca, 0.);
    }
    // An unmatched purchase still needs its original interval. Otherwise a
    // later remainder can be mistaken for an unprocessed acquisition.
    let (source_account, acquisition_id) = deferred
        .acquisition
        .expect("replacement basis requires its acquisition identity");
    assert_eq!(*account_id, source_account, "replacement account changed");
    let acquisition = &journal.acquisitions[&(source_account, acquisition_id)];
    let sleeve = match asset_class {
        AssetClass::Bond => &mut account.bond,
        _ => &mut account.equity,
    };
    let index = sleeve
        .lots
        .iter()
        .position(|lot| lot.id == acquisition_id)
        .expect("replacement acquisition lot exists");
    let original = sleeve.lots[index].clone();
    assert_eq!(
        original.quantity, acquisition.purchased_shares,
        "replacement shares changed"
    );
    assert_eq!(
        original.symbol, acquisition.symbol,
        "replacement property changed"
    );
    assert_eq!(
        original.purchased_at,
        Some(acquisition.at),
        "replacement purchase date changed"
    );
    if deferred.segments.is_empty() {
        assert!(
            !journal.parts.contains_key(&(*account_id, acquisition_id)),
            "replacement part identity reused"
        );
        // No split or tax adjustment is needed. Avoid scanning every live ID
        // and rebuilding the sleeve for the common no-pending-loss purchase.
        journal.parts.insert(
            (*account_id, acquisition_id),
            AcquisitionPart {
                partition_quantity: original.quantity,
                exact_span: None,
                acquisition: acquisition_id,
                start: 0.,
                end: original.quantity,
                us_matched: false,
                ca_matched: false,
            },
        );
        return;
    }
    let parts = replacement_parts(original, &deferred.segments, seed, event_id_counter)
        .expect("validated matched replacement intervals");
    let live_ids: std::collections::BTreeSet<_> = sleeve.lots.iter().map(|lot| lot.id).collect();
    for (lot, _) in &parts {
        assert!(
            lot.id == acquisition_id || !live_ids.contains(&lot.id),
            "replacement part collides with a live lot"
        );
        assert!(
            !journal.parts.contains_key(&(*account_id, lot.id)),
            "replacement part identity reused"
        );
        assert!(
            lot.id == acquisition_id || !journal.acquisitions.contains_key(&(*account_id, lot.id)),
            "replacement part collides with another acquisition"
        );
    }
    for (lot, part) in &parts {
        journal.parts.insert((*account_id, lot.id), part.clone());
    }
    sleeve
        .lots
        .splice(index..=index, parts.into_iter().map(|(lot, _)| lot));
}

impl ReplacementJournal {
    /// Unbound-account flow, directly after minting. Household mode consults
    /// the book's admission scope; legacy mode retains its local journal.
    pub(super) fn capture(
        &mut self,
        account_id: AccountId,
        account: &mut RuntimeAccount,
        acquired: impl IntoIterator<Item = (AssetClass, LotId)>,
        at: Date,
        valuation: AccountingValuation,
        book: Option<&mut tax::ca::acb_book::Book>,
    ) -> Result<(), &'static str> {
        let scope = if self.household_us { book } else { None };
        self.capture_staged(account_id, account, acquired, at, valuation, scope)
    }

    // Caller owns transaction rollback when a pooled book is supplied.
    pub(super) fn capture_staged(
        &mut self,
        account_id: AccountId,
        account: &mut RuntimeAccount,
        acquired: impl IntoIterator<Item = (AssetClass, LotId)>,
        at: Date,
        valuation: AccountingValuation,
        mut book: Option<&mut tax::ca::acb_book::Book>,
    ) -> Result<(), &'static str> {
        use std::hash::{DefaultHasher, Hash, Hasher};
        if matches!(
            account.account_type,
            domain::AccountType::Cash
                | domain::AccountType::Ucrp
                | domain::AccountType::InsuranceCashValue
        ) {
            return Ok(());
        }
        // The book explicitly lists admitted custody. Other retirement
        // accounts can still grow, but their modeled dollar units are not
        // evidence of replacement shares. Their source receipt retains the
        // missing custody scope; do not create matchable journal capacity.
        if self.household_us
            && book
                .as_deref()
                .is_some_and(|b| b.custody_owner(account_id).is_err())
            && !matches!(
                account.account_type,
                domain::AccountType::Taxable | domain::AccountType::CaNonRegistered
            )
        {
            return Ok(());
        }
        self.match_prior_us_staged(account_id, account, at, valuation, book.as_deref_mut())?;
        for (asset, id) in acquired {
            if self.household_us && book.as_deref().and_then(|b| b.accounting_date()) != Some(at) {
                return Err("household purchase date differs from accounting clock");
            }
            let sleeve = match asset {
                AssetClass::Bond => &account.bond,
                AssetClass::Equity => &account.equity,
                _ => return Err("unsupported acquisition sleeve"),
            };
            let lot = sleeve
                .lots
                .iter()
                .find(|lot| lot.id == id)
                .ok_or("new acquisition must exist before disposal")?
                .clone();
            if lot.purchased_at != Some(at)
                || !lot.quantity.is_finite()
                || lot.quantity <= 0.
                || self.parts.contains_key(&(account_id, id))
                || self.acquisitions.contains_key(&(account_id, id))
            {
                return Err("capture requires an unprocessed original acquisition");
            }
            if let Some(book) = book.as_deref()
                && (self.household_us || book.observed_accounts().any(|(id, _)| id == account_id))
            {
                crate::realization::pooled::validate_custody_account(account_id, account, book)?;
                crate::realization::pooled::validate_result(account_id, account, account, book)?;
                if book.tax_owner(account_id).is_err()
                    && self
                        .sales
                        .get(&account_id)
                        .is_some_and(|sales| !sales.is_empty())
                {
                    return Err("observed retirement custody cannot carry taxable loss sales");
                }
                let custody = crate::realization::pooled::ReplacementCustody::from_book(
                    book, account_id, id,
                )?;
                self.register_bound_acquisition(
                    account_id,
                    id,
                    lot.symbol.clone(),
                    at,
                    lot.quantity,
                    Some(custody),
                );
                // Household mode admits same-owner taxable/IRA destinations;
                // other observed wrappers remain evidence only. Inheritance
                // can subsequently exclude this purchase without losing lineage.
                self.acquisitions
                    .get_mut(&(account_id, id))
                    .unwrap()
                    .us_purchase_eligible = self.household_us
                    && matches!(
                        account.account_type,
                        domain::AccountType::Taxable
                            | domain::AccountType::CaNonRegistered
                            | domain::AccountType::RothIra
                            | domain::AccountType::TraditionalIra
                    );
                let parts = partition::exact_parts(
                    lot,
                    ExactUnits::from_decimal(custody.units),
                    &[],
                    partition::ExactGeometry {
                        spans: &[],
                        cuts: &[],
                    },
                    0,
                    &mut 0,
                    |_, _| true,
                )?;
                for (lot, part) in parts {
                    self.parts.insert((account_id, lot.id), part);
                }
                continue;
            }
            if let Some(book) = book.as_deref() {
                let acquired_binding = book.property_units(account_id, id)?;
                let owner = book.tax_owner(account_id)?;
                for sale in self
                    .sales
                    .get(&account_id)
                    .into_iter()
                    .flatten()
                    .filter(|sale| {
                        sale.source.tax.symbol == lot.symbol
                            && WINDOW.contains_delta(sale.at.days_until(&at))
                    })
                {
                    if sale.member != owner
                        || book.property_units(account_id, sale.source.lot_id)? != acquired_binding
                    {
                        return Err(
                            "replacement matching requires the same bound owner, property and native units",
                        );
                    }
                }
            }
            let exact_shares = book
                .as_deref()
                .map(|book| {
                    crate::realization::pooled::ReplacementCustody::from_book(book, account_id, id)
                })
                .transpose()?;
            let (reversals, deferred) = self.match_bound_acquisition(
                account_id,
                id,
                lot.symbol,
                at,
                lot.quantity,
                exact_shares,
            );
            self.pending_reversals
                .extend(
                    reversals
                        .into_iter()
                        .map(|(member, facet, amount)| AcquisitionReversal {
                            member,
                            facet,
                            amount,
                            at,
                            source_at: None,
                            valuation,
                        }),
                );
            // Creation-time accounting has no runner event counter. Derive a
            // separate identity namespace from the immutable acquisition ID.
            let mut hasher = DefaultHasher::new();
            ("replacement-parts", account_id, id).hash(&mut hasher);
            if let Some(book) = book.as_deref_mut() {
                let parts = crate::realization::pooled::apply_replacement_staged(
                    account_id,
                    account,
                    crate::realization::pooled::Replacement {
                        source: id,
                        segments: deferred.segments,
                        valuation,
                        seed: hasher.finish(),
                    },
                    &mut 0,
                    book,
                )?;
                for (part_id, part) in parts {
                    if self.parts.contains_key(&(account_id, part_id))
                        || (part_id != id && self.acquisitions.contains_key(&(account_id, part_id)))
                    {
                        return Err("replacement part reuses journal identity");
                    }
                    self.parts.insert((account_id, part_id), part);
                }
            } else {
                apply_replacement(
                    &account_id,
                    account,
                    self,
                    asset,
                    deferred,
                    hasher.finish(),
                    &mut 0,
                );
            }
        }
        Ok(())
    }
}

/// Delegate holding-period arithmetic to the tax implementation. This journal
/// includes the old duration for admitted before- or after-sale replacements.
fn transferred_holding_start(sale: &LossSale, purchased: Date) -> Date {
    use chrono::{Datelike, NaiveDate};
    let naive = |d: Date| NaiveDate::from_ymd_opt(d.year(), d.month(), d.day()).unwrap();
    let start = tax::us::cap_gains::replacement_holding_start(
        naive(sale.source.tax.acquired_at),
        naive(sale.at),
        naive(purchased),
    )
    .expect("replacement journal requires supported holding periods");
    Date::from_ymd(start.year(), start.month(), start.day()).unwrap()
}

/// Shared partition policy. Matching/eligibility is external; reject malformed
/// or overlapping coordinates before the caller can mutate custody.
pub(crate) fn replacement_parts(
    original: RuntimeLot,
    segments: &[MatchedShares],
    seed: u64,
    counter: &mut u64,
) -> Result<Vec<(RuntimeLot, AcquisitionPart)>, &'static str> {
    replacement_parts_with_custody(original, segments, seed, counter, |_, _| true)
}

pub(crate) mod partition;
use partition::replacement_parts_with_custody;
#[cfg(test)]
use partition::{compact_replacement_parts, split_replacement_lot};

#[cfg(test)]
mod tests {
    #[test]
    fn unresolved_original_purchase_keeps_inheritance_guard_after_post_sale_matching() {
        use super::*;
        let owner = MemberId::new();
        // The supported matcher has no remaining loss balance. Its completion
        // is not a resolution of independently observed earlier purchases.
        let mut journal = ReplacementJournal::default();
        journal.prior_windows.push(PriorPurchaseWindow {
            sale_owner: owner,
            sale_account: AccountId::new(),
            sale_lot: LotId::new(),
            sold_at: Date::from_ymd(2026, 10, 5).unwrap(),
            purchase_account: AccountId::new(),
            purchase_index: 0,
        });
        assert!(journal.sales.is_empty());
        assert!(journal.has_owner_loss_window(owner));
        assert!(!journal.has_owner_loss_window(MemberId::new()));
        journal.prune(Date::from_ymd(2026, 11, 4).unwrap());
        assert!(journal.has_owner_loss_window(owner));
        journal.prune(Date::from_ymd(2026, 11, 5).unwrap());
        assert!(!journal.has_owner_loss_window(owner));
    }

    use super::*;
    use crate::realization::SoldLotTax;

    fn reference_split(
        original: RuntimeLot,
        segments: &[MatchedShares],
        seed: u64,
        counter: &mut u64,
    ) -> Vec<(RuntimeLot, AcquisitionPart)> {
        let mut cuts = vec![0., original.quantity];
        for segment in segments {
            assert!(
                segment.start.is_finite()
                    && segment.end.is_finite()
                    && segment.start >= 0.
                    && segment.end <= original.quantity
                    && segment.end > segment.start,
                "unrepresentable replacement share interval"
            );
            cuts.extend([segment.start, segment.end]);
        }
        cuts.sort_by(f64::total_cmp);
        cuts.dedup();
        let mut lots = Vec::with_capacity(cuts.len() - 1);
        for range in cuts.windows(2) {
            let mut lot = original.clone();
            lot.quantity = range[1] - range[0];
            if !lots.is_empty() {
                lot.id = LotId::from_path_local(seed, *counter);
                *counter += 1;
            }
            let mut holding = None;
            let mut us_matched = false;
            let mut ca_matched = false;
            for segment in segments {
                if range[0] >= segment.start && range[1] <= segment.end {
                    us_matched |= segment.us != 0. || segment.holding_start.is_some();
                    ca_matched |= segment.ca != 0.;
                    let shares = segment.end - segment.start;
                    lot.basis.us_per_unit += segment.us_basis_increase() / shares;
                    lot.basis.ca_per_unit += segment.ca / shares;
                    if let Some(start) = segment.holding_start {
                        assert!(holding.is_none(), "replacement shares matched twice in US");
                        holding = Some(start);
                    }
                }
            }
            if let Some(start) = holding {
                lot.acquired_at = start;
            }
            lots.push((
                lot,
                AcquisitionPart {
                    partition_quantity: (range[1]) - (range[0]),
                    exact_span: None,
                    acquisition: original.id,
                    start: range[0],
                    end: range[1],
                    us_matched,
                    ca_matched,
                },
            ));
        }
        lots
    }

    fn valuation() -> AccountingValuation {
        AccountingValuation::new(rust_decimal::Decimal::ONE, rust_decimal::Decimal::ONE).unwrap()
    }
    fn date(day: u32) -> Date {
        Date::from_ymd(2026, 6, day).unwrap()
    }
    fn sale(symbol: &str, quantity: f64, us_gain: f64, ca_gain: f64) -> SellLine {
        SellLine {
            lot_id: LotId::new(),
            exact_quantity: None,
            acb_transaction: None,
            quantity,
            unit_proceeds: 98.,
            tax: SoldLotTax {
                symbol: Symbol::new(symbol),
                acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                purchased_at: Some(Date::from_ymd(2020, 1, 1).unwrap()),
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain,
                ca_gain,
            },
        }
    }
    fn near(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-10, "{a} != {b}");
    }

    #[test]
    fn interval_sweep_matches_exhaustive_partition_without_money_rounding() {
        use rand::{Rng, SeedableRng, seq::SliceRandom};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(9117);
        let book = PortfolioState::new(1000., 1.);
        let mut original = book.accounts.values().next().unwrap().equity.lots[0].clone();
        original.quantity = 100.;
        for _ in 0..200 {
            let mut segments = Vec::new();
            for channel in 0..2 {
                let mut cursor = 0.;
                for _ in 0..30 {
                    let start = cursor + rng.gen_range(0.001..0.5);
                    let end = start + rng.gen_range(0.001..2.0);
                    cursor = end;
                    let amount = rng.gen_range(0.001..30.0);
                    segments.push(MatchedShares {
                        us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                        exact_span: None,
                        start,
                        end,
                        us: if channel == 0 { amount } else { 0. },
                        ca: if channel == 1 { amount } else { 0. },
                        holding_start: (channel == 0).then_some(date(1)),
                    });
                }
            }
            segments.shuffle(&mut rng);
            let (mut expected_counter, mut actual_counter) = (17, 17);
            let expected = reference_split(original.clone(), &segments, 71, &mut expected_counter);
            let actual =
                split_replacement_lot(original.clone(), &segments, 71, &mut actual_counter);
            assert_eq!(actual, expected);
            assert_eq!(actual_counter, expected_counter);
            let compact = compact_replacement_parts(actual, |_, _| true);
            // The independent exhaustive partition must be a refinement of
            // the compact representation, with identical tax facts at every
            // original interval, including crossed jurisdiction boundaries.
            for (fine, interval) in &expected {
                let (coarse, span) = compact
                    .iter()
                    .find(|(_, span)| span.start <= interval.start && span.end >= interval.end)
                    .expect("every original share interval remains represented");
                assert_eq!(fine.basis, coarse.basis);
                assert_eq!(fine.price_weight, coarse.price_weight);
                assert_eq!(fine.acquired_at, coarse.acquired_at);
                assert_eq!(fine.purchased_at, coarse.purchased_at);
                assert_eq!(fine.symbol, coarse.symbol);
                assert_eq!(interval.us_matched, span.us_matched);
                assert_eq!(interval.ca_matched, span.ca_matched);
            }
            assert_eq!(compact.first().unwrap().1.start, 0.);
            assert_eq!(compact.last().unwrap().1.end, original.quantity);
            assert!(compact.windows(2).all(|w| w[0].1.end == w[1].1.start));
            near(
                compact.iter().map(|(l, _)| l.quantity).sum(),
                original.quantity,
            );
        }
    }

    #[test]
    fn large_crossed_partitions_preserve_shares_and_each_jurisdictions_basis() {
        let book = PortfolioState::new(1000., 1.);
        let mut original = book.accounts.values().next().unwrap().equity.lots[0].clone();
        let n = 20_000;
        original.quantity = n as f64;
        let mut segments = Vec::with_capacity(n * 2);
        for i in 0..n {
            segments.push(MatchedShares {
                us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: i as f64,
                end: i as f64 + 0.75,
                us: 1.5,
                ca: 0.,
                holding_start: Some(date(1)),
            });
            segments.push(MatchedShares {
                us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: i as f64 + 0.25,
                end: i as f64 + 1.,
                us: 0.,
                ca: 2.25,
                holding_start: None,
            });
        }
        let parts = split_replacement_lot(original.clone(), &segments, 712, &mut 0);
        near(
            parts.iter().map(|(lot, _)| lot.quantity).sum(),
            original.quantity,
        );
        near(
            parts
                .iter()
                .map(|(lot, _)| lot.quantity * (lot.basis.us_per_unit - original.basis.us_per_unit))
                .sum(),
            n as f64 * 1.5,
        );
        near(
            parts
                .iter()
                .map(|(lot, _)| lot.quantity * (lot.basis.ca_per_unit - original.basis.ca_per_unit))
                .sum(),
            n as f64 * 2.25,
        );
        assert_eq!(parts.len(), n * 3);
    }

    #[test]
    fn ten_replacement_shares_match_ten_percent_of_a_hundred_share_loss_once() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let lot = LotId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            owner,
            &[sale("A", 100., -200., -300.)],
            date(1),
            valuation(),
            1.,
        );
        let (lines, basis) =
            journal.match_acquisition(account, lot, Symbol::new("A"), date(2), 10.);
        near(basis.us, 20.);
        near(basis.ca, 30.);
        assert_eq!(lines.len(), 2);
        // A $980 purchase cannot deny a $200 loss on 100 shares: it acquired
        // only ten shares. Processing the acquisition twice cannot reuse them.
        let (again, basis) =
            journal.match_acquisition(account, lot, Symbol::new("A"), date(2), 10.);
        assert!(again.is_empty());
        near(basis.us, 0.);
        near(basis.ca, 0.);
        near(journal.sales[&account][0].us.shares, 90.);
        near(journal.sales[&account][0].us.loss, 180.);
    }

    #[test]
    fn native_matching_consumes_the_full_source_after_a_large_cursor_without_residue() {
        use rust_decimal::Decimal;
        let account = AccountId::new();
        let mut journal = ReplacementJournal::default();
        let source_units: Decimal = "170.76684729037424".parse().unwrap();
        let mut first = sale("A", 10000.5, -1., 0.);
        first.exact_quantity = Some(domain::quantity::Quantity::new(Decimal::new(100005, 1)));
        let mut second = sale(
            "A",
            source_units.to_f64().unwrap(),
            -0.11391843344701394,
            0.,
        );
        second.exact_quantity = Some(domain::quantity::Quantity::new(source_units));
        journal.record(
            account,
            MemberId::new(),
            &[first, second],
            date(1),
            valuation(),
            1.,
        );
        let purchased: Decimal = "16913.327358194423".parse().unwrap();
        let id = LotId::new();
        let (_, deferred) = journal.match_bound_acquisition(
            account,
            id,
            Symbol::new("A"),
            date(2),
            purchased.to_f64().unwrap(),
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                purchased,
            )),
        );
        assert_eq!(deferred.segments.len(), 2);
        assert_eq!(deferred.segments[1].us, 0.11391843344701394);
        assert_eq!(
            deferred.segments[1].exact_span,
            Some((
                "10000.5".parse().unwrap(),
                "10171.26684729037424".parse().unwrap()
            ))
        );
        assert!(!journal.sales.contains_key(&account));
        let (again, next) = journal.match_bound_acquisition(
            account,
            id,
            Symbol::new("A"),
            date(2),
            purchased.to_f64().unwrap(),
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                purchased,
            )),
        );
        assert!(again.is_empty() && next.segments.is_empty());
    }

    #[test]
    fn native_matching_keeps_distinct_share_intervals_with_identical_display_endpoints() {
        use rust_decimal::Decimal;
        let account = AccountId::new();
        let mut journal = ReplacementJournal::default();
        let tiny = Decimal::new(1, 28);
        let mut first = sale("A", 10., -10., 0.);
        first.exact_quantity = Some(domain::quantity::Quantity::new(Decimal::TEN));
        let mut second = sale("A", tiny.to_f64().unwrap(), -1e-28, 0.);
        second.exact_quantity = Some(domain::quantity::Quantity::new(tiny));
        journal.record(
            account,
            MemberId::new(),
            &[first, second],
            date(1),
            valuation(),
            1.,
        );
        let id = LotId::new();
        let (_, deferred) = journal.match_bound_acquisition(
            account,
            id,
            Symbol::new("A"),
            date(2),
            10.1,
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                Decimal::new(101, 1),
            )),
        );
        assert_eq!(deferred.segments.len(), 2);
        let segment = &deferred.segments[1];
        assert_eq!(segment.start, segment.end);
        let (start, end) = segment.exact_span.as_ref().unwrap();
        assert_eq!(end.checked_sub(start).unwrap(), tiny);
        assert_eq!(segment.us, 1e-28);
        assert!(!journal.sales.contains_key(&account));
        assert_eq!(
            journal.acquisitions[&(account, id)]
                .exact
                .as_ref()
                .unwrap()
                .us_used,
            *end
        );
    }

    #[test]
    fn native_loss_capacity_survives_many_partial_matches_and_serialization() {
        use rust_decimal::Decimal;
        let mut source = sale("A", 45., -90., 0.);
        source.exact_quantity = Some(domain::quantity::Quantity::new(Decimal::from(45)));
        let mut balance = LossBalance::from_gain(45., -90., 1.).with_custody(&source);
        let purchased = ExactUnits::from_decimal(Decimal::new(1, 1));
        let mut total = 0.;
        for n in 0..450 {
            let (loss, span) = balance
                .consume_exact(&mut ExactUnits::default(), &purchased, |_, _| true)
                .unwrap();
            assert_eq!(span.1.checked_sub(&span.0).unwrap(), purchased);
            total += loss;
            assert_eq!(
                balance.exact_shares.as_ref().unwrap(),
                &ExactUnits::from_decimal(Decimal::new(449 - n, 1))
            );
            near(total + balance.loss, 90.);
            if n % 37 == 0 {
                let encoded = serde_json::to_string(&balance).unwrap();
                balance = serde_json::from_str(&encoded).unwrap();
            }
        }
        assert_eq!(balance.shares, 0.);
        assert_eq!(balance.loss, 0.);
        assert!(
            balance
                .consume_exact(&mut ExactUnits::default(), &purchased, |_, _| true)
                .is_none()
        );
    }

    #[test]
    fn pooled_matching_keeps_subdecimal_residues_pending_without_blocking_real_shares() {
        let account = AccountId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            MemberId::new(),
            &[
                sale("A", 1.2037062152420224e-34, -6.82231592373276e-48, 0.),
                sale("A", 0.01, -0.001, -0.002),
            ],
            date(1),
            valuation(),
            1.,
        );
        let residue = journal.sales[&account][0].clone();
        let (_, deferred) = journal.match_bound_acquisition(
            account,
            LotId::new(),
            Symbol::new("A"),
            date(2),
            0.04,
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                rust_decimal::Decimal::new(4, 2),
            )),
        );
        assert_eq!(deferred.segments.len(), 2);
        assert!(
            deferred
                .segments
                .iter()
                .all(|s| s.start == 0. && s.end == 0.01)
        );
        assert_eq!(deferred.us, 0.001);
        assert_eq!(deferred.ca, 0.002);
        assert_eq!(journal.sales[&account], vec![residue]);
    }

    #[test]
    fn pooled_matching_checks_the_combined_jurisdiction_partition_before_consuming() {
        let account = AccountId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            MemberId::new(),
            &[
                sale("A", 0.1, -1., 0.),
                sale("A", 0.10000000000000002, 0., -2.),
            ],
            date(1),
            valuation(),
            1.,
        );
        let pending = journal.sales[&account][1].clone();
        let (_, deferred) = journal.match_bound_acquisition(
            account,
            LotId::new(),
            Symbol::new("A"),
            date(2),
            1.,
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                rust_decimal::Decimal::ONE,
            )),
        );
        assert_eq!(deferred.segments.len(), 1);
        assert_eq!(deferred.us, 1.);
        assert_eq!(deferred.ca, 0.);
        assert_eq!(journal.sales[&account], vec![pending]);
    }

    #[test]
    fn offsetting_other_lot_gain_cannot_erase_a_loss_or_supply_replacement_capacity() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            owner,
            &[sale("A", 100., -200., 300.), sale("B", 100., 200., -600.)],
            date(1),
            valuation(),
            1.,
        );
        let (_, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("A"), date(2), 10.);
        near(basis.us, 20.);
        near(basis.ca, 0.);
        let (_, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("B"), date(2), 10.);
        near(basis.us, 0.);
        near(basis.ca, 60.);
        let (_, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("C"), date(2), 10000.);
        near(basis.us, 0.);
        near(basis.ca, 0.);
    }

    #[test]
    fn jurisdiction_capacities_are_independent_but_not_reused_within_one_jurisdiction() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            owner,
            &[sale("A", 10., -100., 100.), sale("A", 10., -200., -300.)],
            date(1),
            valuation(),
            1.,
        );
        let (_, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("A"), date(2), 15.);
        near(basis.us, 200.); // 10 at $10 loss, then 5 at $20 loss.
        near(basis.ca, 300.); // First lot has no Canadian loss.
        near(journal.sales[&account][0].us.shares, 5.);
        near(journal.sales[&account][0].ca.shares, 0.);
    }

    #[test]
    fn mixed_loss_character_survives_partial_matches_inflation_and_journal_restore() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let mut source = sale("FUND", 100., -250., 40.);
        source.tax.us_facet = TaxFacet::RealizedSTCGUS;
        source.tax.us_short_term_loss_as_long_term = 200.;
        let [long, short] = source.tax.us_income();
        assert_eq!((long.amount, short.amount), (-200., -50.));
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            owner,
            &[source.clone()],
            date(1),
            valuation(),
            1.25,
        );
        journal.reexpress(2.);
        let (first, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("FUND"), date(2), 25.);
        let amount = |rows: &[(MemberId, TaxFacet, f64)], facet| {
            rows.iter()
                .filter(|r| r.1 == facet)
                .map(|r| r.2)
                .sum::<f64>()
        };
        near(amount(&first, TaxFacet::RealizedLTCGUS), 20.);
        near(amount(&first, TaxFacet::RealizedSTCGUS), 5.);
        near(basis.us, 25.);
        assert_eq!(journal.sales[&account][0].source, source);
        assert_eq!(journal.sales[&account][0].us.shares, 75.);
        let saved = journal.archive(None).unwrap();
        // Restore needs the same live account inventory, even in legacy mode.
        let mut account_state = PortfolioState::new(1000., 1.)
            .accounts
            .into_values()
            .next()
            .unwrap();
        account_state.bond.lots.clear();
        account_state.equity.lots.clear();
        let accounts = BTreeMap::from([(account, account_state)]);
        let mut restored = saved.restore(None, None, &accounts).unwrap();
        assert_eq!(restored, journal);
        let (rest, basis) =
            restored.match_acquisition(account, LotId::new(), Symbol::new("FUND"), date(3), 100.);
        near(amount(&rest, TaxFacet::RealizedLTCGUS), 60.);
        near(amount(&rest, TaxFacet::RealizedSTCGUS), 15.);
        near(basis.us, 75.);
        assert!(!restored.sales.contains_key(&account));
        let (again, basis) =
            restored.match_acquisition(account, LotId::new(), Symbol::new("FUND"), date(4), 100.);
        assert!(again.is_empty());
        near(basis.us, 0.);
    }

    #[test]
    fn inflation_changes_loss_dollars_not_matched_shares() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let mut journal = ReplacementJournal::default();
        // Receipt predates a 25% price-level change in the consuming fold.
        journal.record(
            account,
            owner,
            &[sale("A", 100., -200., -400.)],
            date(1),
            valuation(),
            1.25,
        );
        journal.reexpress(2.);
        let (_, basis) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("A"), date(2), 10.);
        near(basis.us, 8.);
        near(basis.ca, 16.);
        near(journal.sales[&account][0].us.shares, 90.);
        assert_eq!(journal.sales[&account][0].source.tax.us_gain, -200.);
        assert_eq!(journal.sales[&account][0].valuation, valuation());
    }

    #[test]
    fn window_boundary_and_account_scope_are_explicit() {
        let account = AccountId::new();
        let owner = MemberId::new();
        let mut journal = ReplacementJournal::default();
        journal.record(
            account,
            owner,
            &[sale("A", 100., -200., -300.)],
            date(1),
            valuation(),
            1.,
        );
        let (_, other) = journal.match_acquisition(
            AccountId::new(),
            LotId::new(),
            Symbol::new("A"),
            date(2),
            100.,
        );
        near(other.us, 0.); // Cross-account eligibility is not implemented here.
        let last = Date::from_ymd(2026, 7, 1).unwrap();
        journal.prune(last);
        let (_, edge) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("A"), last, 10.);
        near(edge.us, 20.);
        journal.prune(Date::from_ymd(2026, 7, 2).unwrap());
        assert!(journal.sales.is_empty());
        assert_eq!(journal.acquisitions.len(), 2); // June2 and July1 still in range.
    }

    fn replacement_book() -> (PortfolioState, AccountId) {
        let mut p = PortfolioState::new(980., 1.);
        let id = *p.accounts.keys().next().unwrap();
        let lot = &mut p.accounts.get_mut(&id).unwrap().equity.lots[0];
        lot.quantity = 10.;
        lot.price_weight = 1.;
        lot.basis = portfolio::LotBasis::uniform(98.);
        lot.acquired_at = date(2);
        lot.purchased_at = Some(date(2));
        (p, id)
    }

    pub(super) fn pooled_replacement_book() -> (
        PortfolioState,
        tax::ca::acb_book::Book,
        AccountId,
        MemberId,
        portfolio::Holdings,
    ) {
        pooled_replacement_book_with_owners(false)
    }

    pub(super) fn pooled_replacement_book_with_owners(
        separate_owners: bool,
    ) -> (
        PortfolioState,
        tax::ca::acb_book::Book,
        AccountId,
        MemberId,
        portfolio::Holdings,
    ) {
        use domain::{
            AccountType,
            currency::{Currency, CurrencyFacet},
            quantity::Quantity,
            tax_attribution::TaxAttribution,
        };
        use portfolio::{Account, AccountHoldings, Holdings, Lot, LotBasis};
        use rust_decimal::Decimal;
        let owner = MemberId::new();
        let mut accounts = BTreeMap::new();
        let mut holdings = Holdings::default();
        let mut bindings = vec![];
        let mut first = None;
        for (index, cost) in [98., 50.].into_iter().enumerate() {
            let account_owner = if separate_owners && index == 1 {
                MemberId::new()
            } else {
                owner
            };
            let account = AccountId::new();
            let id = LotId::new();
            first.get_or_insert(account);
            accounts.insert(
                account,
                Account {
                    id: account,
                    legal_owners: [account_owner].into(),
                    tax_attribution: TaxAttribution::SoleOwner(account_owner),
                    account_type: AccountType::Taxable,
                    brokerage: None,
                    opened_at: date(1),
                    closed_at: None,
                    currency: CurrencyFacet::Usd,
                },
            );
            holdings.per_account.insert(
                account,
                AccountHoldings {
                    balance: Currency::from_f64(980.),
                    lots: vec![Lot {
                        id,
                        symbol: Symbol::new("A"),
                        quantity: Quantity::new(Decimal::from(10)),
                        basis: LotBasis {
                            us_per_unit: Currency::from_f64(cost),
                            ca_per_unit: Currency::from_f64(cost),
                        },
                        market_unit_price: Currency::from_f64(98.),
                        acquired_at: date(2),
                        purchased_at: Some(date(2)),
                    }],
                },
            );
            bindings.push(tax::ca::acb_book::PropertyBinding {
                account,
                lot: id,
                property: "A-property".into(),
                shares_per_native_unit: Decimal::ONE,
            });
        }
        let book = tax::ca::acb_book::Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
        (
            PortfolioState::from_holdings_with_accounts(&holdings, &accounts),
            book,
            first.unwrap(),
            owner,
            holdings,
        )
    }

    fn seed_pooled_losses(
        p: &mut PortfolioState,
        book: &mut tax::ca::acb_book::Book,
        account: AccountId,
        owner: MemberId,
    ) {
        use domain::currency::Currency;
        use rust_decimal::Decimal;
        let mut first = sale("A", 4., -8., -20.);
        first.unit_proceeds = 69.;
        let mut second = sale("A", 5., 100., -30.);
        second.unit_proceeds = 68.;
        // Keep explicit retired custody bindings for both historical sales.
        // Acquiring at the existing pooled cost leaves its unit cost unchanged.
        for source in [&first, &second] {
            let quantity = Decimal::from_f64_retain(source.quantity).unwrap();
            book.acquire(
                tax::ca::acb_book::PropertyBinding {
                    account,
                    lot: source.lot_id,
                    property: "A-property".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
                Symbol::new("A"),
                quantity,
                Currency::from_f64(source.quantity * 74.),
            )
            .unwrap();
            let realized = book
                .dispose(
                    account,
                    source.lot_id,
                    quantity,
                    Currency::from_f64(source.quantity * source.unit_proceeds),
                )
                .unwrap();
            near(realized.gain.amount().to_f64().unwrap(), source.tax.ca_gain);
        }
        p.record_sales(account, owner, &[first, second], date(1), valuation());
    }

    #[test]
    fn prior_purchase_matches_only_owned_unused_shares_and_full_exit_recovers_loss() {
        use crate::realization::pooled::Withdrawal;
        use crate::withdrawal_sourcing::SleevePriority;
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let id = p.accounts[&account].equity.lots[0].id;
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, id)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        let mut recognized = 0.;
        for (day, amount, denied) in [(3, 98., 98.), (4, 196., 196.), (5, 196., 0.)] {
            let receipt = p
                .withdraw_pooled_for_consumption(
                    account,
                    Withdrawal {
                        amount,
                        priority: SleevePriority::ProRata,
                        at: date(day),
                        valuation: valuation(),
                        charitable_inkind: 0.,
                    },
                    &mut book,
                )
                .unwrap();
            let us: f64 = receipt.equity.sells.iter().map(|s| s.tax.us_gain).sum();
            let reversals = p.take_acquisition_reversals();
            near(reversals.iter().map(|r| r.amount).sum(), denied);
            assert!(
                reversals
                    .iter()
                    .all(|r| r.facet == TaxFacet::RealizedSTCGUS)
            );
            recognized += us + denied;
            let shares: f64 = p.accounts[&account]
                .equity
                .lots
                .iter()
                .map(|l| l.quantity)
                .sum();
            near(
                shares,
                match day {
                    3 => 8.,
                    4 => 4.,
                    _ => 0.,
                },
            );
            if day == 3 {
                let lot = &p.accounts[&account].equity.lots[0];
                assert_eq!(lot.purchased_at, Some(date(2)));
                assert_eq!(lot.acquired_at, date(1));
                near(lot.quantity, 2.);
                near(lot.basis.us_per_unit, 147.);
                // US adjustments don't preempt Canada's separate end-window test.
                near(
                    book.basis_for_lot(account, lot.id)
                        .unwrap()
                        .amount()
                        .to_f64()
                        .unwrap(),
                    74.,
                );
            }
        }
        near(recognized, -490.);
        near(
            book.native_position(account, id)
                .unwrap()
                .1
                .to_f64()
                .unwrap(),
            0.,
        );
    }

    #[test]
    fn prior_purchase_order_is_execution_order_not_current_lot_order() {
        use crate::realization::pooled::Withdrawal;
        use crate::withdrawal_sourcing::SleevePriority;
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let first = p.accounts[&account].equity.lots[0].id;
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, first)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        let buy = pooled_purchase(&mut p, account);
        let second = p.credit_pooled_purchase(account, buy, &mut book).unwrap()[0].lot_id;
        p.accounts.get_mut(&account).unwrap().equity.lots.reverse();
        p.accounts.get_mut(&account).unwrap().equity.set_value(980.);
        p.recompute_aggregate_cache();
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 196.,
                priority: SleevePriority::ProRata,
                at: date(3),
                valuation: valuation(),
                charitable_inkind: 0.,
            },
            &mut book,
        )
        .unwrap();
        let mut matched = BTreeMap::<LotId, f64>::new();
        for lot in &p.accounts[&account].equity.lots {
            let part = &p.replacement_journal.parts[&(account, lot.id)];
            if part.us_matched {
                *matched.entry(part.acquisition).or_default() += lot.quantity;
            }
        }
        near(matched[&first], 4.);
        assert!(!matched.contains_key(&second));
    }

    #[test]
    fn inheritance_does_not_turn_decedent_purchase_into_recipient_replacement() {
        use crate::realization::pooled::Withdrawal;
        use crate::withdrawal_sourcing::SleevePriority;
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let id = p.accounts[&account].equity.lots[0].id;
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, id)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        p.step_up_us_basis_to_fmv(&account, date(3));
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 98.,
                priority: SleevePriority::ProRata,
                at: date(4),
                valuation: valuation(),
                charitable_inkind: 0.,
            },
            &mut book,
        )
        .unwrap();
        assert!(p.take_acquisition_reversals().is_empty());
        assert!(!p.replacement_journal.acquisitions[&(account, id)].us_purchase_eligible);
    }

    #[test]
    fn native_checkpoint_rejects_missing_or_inconsistent_matching_capacity() {
        use crate::realization::pooled::Withdrawal;
        use crate::withdrawal_sourcing::SleevePriority;
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let id = p.accounts[&account].equity.lots[0].id;
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, id)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 392.,
                priority: SleevePriority::ProRata,
                at: date(3),
                valuation: valuation(),
                charitable_inkind: 0.,
            },
            &mut book,
        )
        .unwrap();
        let saved =
            serde_json::to_value(p.replacement_journal.archive(Some(&book)).unwrap()).unwrap();
        let restored: archive::Archive = serde_json::from_value(saved.clone()).unwrap();
        assert_eq!(
            restored.restore(Some(&book), None, &p.accounts).unwrap(),
            p.replacement_journal
        );
        assert_eq!(saved["sales"][0][1][0]["us"]["exact_shares"], "6");
        for (path, bad) in [
            ("/acquisitions/0/1/exact", serde_json::Value::Null),
            ("/acquisitions/0/1/exact/us_used", serde_json::json!("11")),
            ("/sales/0/1/0/us/exact_shares", serde_json::Value::Null),
            ("/sales/0/1/0/us/exact_shares", serde_json::json!("7")),
        ] {
            let mut corrupted = saved.clone();
            *corrupted.pointer_mut(path).expect("field exists") = bad;
            let corrupted: archive::Archive = serde_json::from_value(corrupted).unwrap();
            assert!(
                corrupted.restore(Some(&book), None, &p.accounts).is_err(),
                "{path}"
            );
        }
        // Old native snapshots lack irrecoverable remaining-capacity facts.
        let mut old = saved;
        old["schema_version"] = 2.into();
        old["acquisitions"][0][1]
            .as_object_mut()
            .unwrap()
            .remove("exact");
        let old: archive::Archive = serde_json::from_value(old).unwrap();
        assert!(old.restore(Some(&book), None, &p.accounts).is_err());
    }

    #[test]
    fn fractional_prior_replacements_conserve_exact_lineage_and_total_loss() {
        use crate::realization::pooled::Withdrawal;
        use crate::withdrawal_sourcing::SleevePriority;
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let id = p.accounts[&account].equity.lots[0].id;
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, id)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        // Previous Decimal-coordinate archives remain readable when exact.
        let mut old =
            serde_json::to_value(p.replacement_journal.archive(Some(&book)).unwrap()).unwrap();
        old["schema_version"] = 1.into();
        let old: archive::Archive = serde_json::from_value(old).unwrap();
        assert_eq!(
            old.restore(Some(&book), None, &p.accounts).unwrap().parts,
            p.replacement_journal.parts
        );
        let mut recognized = 0.;
        for (index, shares) in [0.1, 0.2, 0.3, 0.7, 1.1, 0.].into_iter().enumerate() {
            let amount = if shares == 0. {
                p.accounts[&account].equity.value()
            } else {
                49. * shares
            };
            let receipt = p
                .withdraw_pooled_for_consumption(
                    account,
                    Withdrawal {
                        amount,
                        priority: SleevePriority::ProRata,
                        at: date(3 + index as u32),
                        valuation: valuation(),
                        charitable_inkind: 0.,
                    },
                    &mut book,
                )
                .unwrap_or_else(|e| panic!("{e} at step {index}"));
            recognized += receipt
                .equity
                .sells
                .iter()
                .map(|s| s.tax.us_gain)
                .sum::<f64>();
            recognized += p
                .take_acquisition_reversals()
                .iter()
                .filter(|r| r.facet == TaxFacet::RealizedSTCGUS)
                .map(|r| r.amount)
                .sum::<f64>();
            let value =
                serde_json::to_value(p.replacement_journal.archive(Some(&book)).unwrap()).unwrap();
            assert_eq!(value["schema_version"], 3);
            let saved: archive::Archive = serde_json::from_value(value).unwrap();
            p.replacement_journal = saved.restore(Some(&book), None, &p.accounts).unwrap();
            for lot in p.accounts[&account].lots_iter().filter(|l| l.quantity > 0.) {
                let (start, end) = p.replacement_journal.parts[&(account, lot.id)]
                    .exact_span
                    .as_ref()
                    .unwrap();
                assert!(
                    end.checked_sub(start).unwrap()
                        >= book.native_position(account, lot.id).unwrap().1
                );
                let mut bad = p.replacement_journal.clone();
                bad.parts.get_mut(&(account, lot.id)).unwrap().exact_span =
                    Some((start.clone(), start.clone()));
                assert!(
                    bad.archive(Some(&book))
                        .unwrap()
                        .restore(Some(&book), None, &p.accounts)
                        .is_err()
                );
                assert!(
                    book.disposition_shares(
                        account,
                        lot.id,
                        book.native_position(account, lot.id).unwrap().1
                    )
                    .unwrap()
                    .is_some()
                );
            }
        }
        near(recognized, -490.);
        near(p.accounts[&account].equity.value(), 0.);
    }

    fn pooled_purchase(
        p: &mut PortfolioState,
        account: AccountId,
    ) -> crate::realization::pooled::Purchase {
        use super::super::purchases::{Instrument, PurchasePolicy};
        let policy = PurchasePolicy {
            equity: [(
                Symbol::new("A"),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 98.,
                },
            )]
            .into(),
            bond: [(
                Symbol::new("BND"),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 100.,
                },
            )]
            .into(),
        };
        p.install_purchase_policies(&[(account, policy)].into())
            .unwrap();
        crate::realization::pooled::Purchase {
            asset: AssetClass::Equity,
            amount: 980.,
            at: date(2),
            valuation: valuation(),
            bindings: [(
                Symbol::new("A"),
                tax::ca::acb_book::PropertyBinding {
                    account,
                    lot: LotId::new(),
                    property: "A-property".into(),
                    shares_per_native_unit: rust_decimal::Decimal::ONE,
                },
            )]
            .into(),
        }
    }

    fn pooled_rebalance_request(
        account: AccountId,
        derisk: bool,
        at: Date,
    ) -> crate::realization::pooled::Rebalance {
        let (symbol, property) = if derisk {
            ("BND", "BND-property")
        } else {
            ("A", "A-property")
        };
        crate::realization::pooled::Rebalance {
            plan: if derisk {
                crate::rebalance::RebalancePlan {
                    equity_sell: 490.,
                    bond_buy: 490.,
                    ..Default::default()
                }
            } else {
                crate::rebalance::RebalancePlan {
                    bond_sell: 490.,
                    equity_buy: 490.,
                    ..Default::default()
                }
            },
            at,
            valuation: valuation(),
            bindings: [(
                Symbol::new(symbol),
                tax::ca::acb_book::PropertyBinding {
                    account,
                    lot: LotId::new(),
                    property: property.into(),
                    shares_per_native_unit: rust_decimal::Decimal::ONE,
                },
            )]
            .into(),
        }
    }

    #[test]
    fn pooled_consumption_and_tax_sales_feed_later_replacement_capture() {
        for tax_payment in [false, true] {
            let (mut p, mut book, account, _, _) = pooled_replacement_book();
            let mut buy = pooled_purchase(&mut p, account);
            p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
            p.recompute_aggregate_cache();
            let before = p.total_balance();
            let receipt = if tax_payment {
                p.withdraw_pooled_for_tax(
                    account,
                    domain::currency::Currency::from_f64(245.),
                    date(3),
                    valuation(),
                    &mut book,
                )
            } else {
                p.withdraw_pooled_for_consumption(
                    account,
                    crate::realization::pooled::Withdrawal {
                        amount: 245.,
                        priority: crate::withdrawal_sourcing::SleevePriority::EquityFirst,
                        at: date(3),
                        valuation: valuation(),
                        charitable_inkind: 0.,
                    },
                    &mut book,
                )
            }
            .unwrap();
            near(p.total_balance(), before - 245.);
            near(
                receipt.equity.sells.iter().map(|s| s.tax.us_gain).sum(),
                -245.,
            );
            near(
                receipt.equity.sells.iter().map(|s| s.tax.ca_gain).sum(),
                -125.,
            );
            assert!(p.take_acquisition_reversals().is_empty());
            buy.amount = 245.;
            buy.at = date(4);
            let purchased = p.credit_pooled_purchase(account, buy, &mut book).unwrap();
            assert_eq!(
                purchased[0].quantity.amount(),
                rust_decimal::Decimal::from(5)
            );
            let acquired = &p.replacement_journal.acquisitions[&(account, purchased[0].lot_id)];
            assert_eq!(
                (
                    acquired.purchased_shares,
                    acquired.us_used,
                    acquired.ca_used
                ),
                (5., 5., 5.)
            );
            let reversals = p.take_acquisition_reversals();
            near(
                reversals
                    .iter()
                    .filter(|r| r.facet == TaxFacet::RealizedSTCGUS)
                    .map(|r| r.amount)
                    .sum(),
                245.,
            );
            near(
                reversals
                    .iter()
                    .filter(|r| r.facet == TaxFacet::RealizedGainCA)
                    .map(|r| r.amount)
                    .sum(),
                125.,
            );
            near(p.total_balance(), before);
        }
    }

    #[test]
    fn pooled_rebalance_sale_and_later_repurchase_use_the_shared_journal() {
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let _ = pooled_purchase(&mut p, account); // Install the named baskets.
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        let value = p.total_balance();
        let result = p
            .rebalance_pooled(
                account,
                pooled_rebalance_request(account, true, date(3)),
                &mut book,
            )
            .unwrap();
        assert_eq!(result.sale.sells.len(), 1);
        near(result.sale.sells[0].tax.us_gain, -490.);
        near(result.sale.sells[0].tax.ca_gain, -250.);
        assert!(p.take_acquisition_reversals().is_empty());
        near(p.total_balance(), value);
        near(p.accounts[&account].bond.value(), 490.);
        near(p.accounts[&account].equity.value(), 0.);
        let result = p
            .rebalance_pooled(
                account,
                pooled_rebalance_request(account, false, date(4)),
                &mut book,
            )
            .unwrap();
        near(p.total_balance(), value);
        near(p.accounts[&account].equity.value(), 490.);
        near(p.accounts[&account].bond.value(), 0.);
        assert_eq!(
            result.purchases[0].quantity.amount(),
            rust_decimal::Decimal::from(10)
        );
        let bought = result.purchases[0].lot_id;
        let capacity = &p.replacement_journal.acquisitions[&(account, bought)];
        assert_eq!(
            (
                capacity.purchased_shares,
                capacity.us_used,
                capacity.ca_used
            ),
            (10., 10., 10.)
        );
        let reversals = p.take_acquisition_reversals();
        near(
            reversals
                .iter()
                .filter(|r| r.facet == TaxFacet::RealizedSTCGUS)
                .map(|r| r.amount)
                .sum(),
            490.,
        );
        near(
            reversals
                .iter()
                .filter(|r| r.facet == TaxFacet::RealizedGainCA)
                .map(|r| r.amount)
                .sum(),
            250.,
        );
        near(p.accounts[&account].equity.lots[0].basis.us_per_unit, 98.);
        near(
            book.basis_for_lot(account, bought)
                .unwrap()
                .amount()
                .to_f64()
                .unwrap(),
            74.,
        );
    }

    #[test]
    fn rebalance_capture_failure_restores_funding_sale_and_its_loss_record() {
        let (mut p, mut book, account, _, holdings) = pooled_replacement_book();
        let _ = pooled_purchase(&mut p, account);
        p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
        p.recompute_aggregate_cache();
        let request = pooled_rebalance_request(account, true, date(3));
        let bought = request.bindings[&Symbol::new("BND")].lot;
        p.replacement_journal.parts.insert(
            (account, bought),
            AcquisitionPart {
                partition_quantity: 1.,
                exact_span: None,
                acquisition: bought,
                start: 0.,
                end: 1.,
                us_matched: false,
                ca_matched: false,
            },
        );
        let before = p.clone();
        let basis = book.rebase_holdings(&holdings).unwrap();
        assert!(p.rebalance_pooled(account, request, &mut book).is_err());
        assert_eq!(p, before);
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), basis);
        assert!(book.native_position(account, bought).is_err());
    }

    #[test]
    fn pooled_purchase_and_loss_capture_commit_as_one_credit() {
        let (mut p, mut book, account, owner, _) = pooled_replacement_book();
        seed_pooled_losses(&mut p, &mut book, account, owner);
        let request = pooled_purchase(&mut p, account);
        let acquisition = request.bindings[&Symbol::new("A")].lot;
        let value = p.total_balance();
        let purchases = p
            .credit_pooled_purchase(account, request, &mut book)
            .unwrap();
        assert_eq!(purchases.len(), 1);
        assert_eq!(purchases[0].lot_id, acquisition);
        assert_eq!(
            purchases[0].quantity.amount(),
            rust_decimal::Decimal::from(10)
        );
        near(p.total_balance(), value + 980.);
        near(p.accounts[&account].balance(), 1960.);
        let capacity = &p.replacement_journal.acquisitions[&(account, acquisition)];
        assert_eq!(
            (
                capacity.purchased_shares,
                capacity.us_used,
                capacity.ca_used
            ),
            (10., 4., 9.)
        );
        let acquisition_parts: Vec<_> = p
            .replacement_journal
            .parts
            .iter()
            .filter(|((a, _), part)| *a == account && part.acquisition == acquisition)
            .collect();
        assert_eq!(acquisition_parts.len(), 3);
        let new_shares: rust_decimal::Decimal = acquisition_parts
            .iter()
            .map(|((_, id), _)| book.native_position(account, *id).unwrap().1)
            .sum();
        assert_eq!(new_shares, rust_decimal::Decimal::from(10));
        near(
            p.take_acquisition_reversals()
                .iter()
                .map(|r| r.amount)
                .sum(),
            58.,
        );
        near(
            book.basis_for_lot(account, acquisition)
                .unwrap()
                .amount()
                .to_f64()
                .unwrap(),
            2510. / 30.,
        );
    }

    #[test]
    fn pooled_matching_rejects_unbound_or_incompatible_sale_identities_atomically() {
        for mismatch in ["property", "units", "owner", "missing sale"] {
            let (mut p, mut book, account, owner, holdings) = pooled_replacement_book();
            seed_pooled_losses(&mut p, &mut book, account, owner);
            let mut request = pooled_purchase(&mut p, account);
            let binding = request.bindings.get_mut(&Symbol::new("A")).unwrap();
            let purchased = binding.lot;
            match mismatch {
                "property" => binding.property = "different-property".into(),
                "units" => binding.shares_per_native_unit = rust_decimal::Decimal::new(5, 1),
                "owner" => {
                    p.replacement_journal.sales.get_mut(&account).unwrap()[0].member =
                        MemberId::new()
                }
                "missing sale" => {
                    p.replacement_journal.sales.get_mut(&account).unwrap()[0]
                        .source
                        .lot_id = LotId::new()
                }
                _ => unreachable!(),
            }
            let before = p.clone();
            let basis = book.rebase_holdings(&holdings).unwrap();
            assert!(
                p.credit_pooled_purchase(account, request, &mut book)
                    .is_err(),
                "{mismatch}"
            );
            assert_eq!(p, before);
            assert_eq!(book.rebase_holdings(&holdings).unwrap(), basis);
            assert!(book.native_position(account, purchased).is_err());
        }
    }

    #[test]
    fn failed_capture_cannot_leave_a_new_purchase_or_spend_loss_capacity() {
        let (mut p, mut book, account, owner, holdings) = pooled_replacement_book();
        seed_pooled_losses(&mut p, &mut book, account, owner);
        let request = pooled_purchase(&mut p, account);
        let acquisition = request.bindings[&Symbol::new("A")].lot;
        // A historical journal identity cannot be recycled even when it is no
        // longer a live lot in either runtime custody or the pooled book.
        p.replacement_journal.parts.insert(
            (account, acquisition),
            AcquisitionPart {
                partition_quantity: 1.,
                exact_span: None,
                acquisition,
                start: 0.,
                end: 1.,
                us_matched: false,
                ca_matched: false,
            },
        );
        let before = p.clone();
        let basis = book.rebase_holdings(&holdings).unwrap();
        assert!(
            p.credit_pooled_purchase(account, request, &mut book)
                .is_err()
        );
        assert_eq!(p, before);
        assert!(book.native_position(account, acquisition).is_err());
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), basis);
        let request = pooled_purchase(&mut p, account);
        p.credit_pooled_purchase(account, request, &mut book)
            .unwrap();
        near(
            p.take_acquisition_reversals()
                .iter()
                .map(|r| r.amount)
                .sum(),
            58.,
        );
    }

    #[test]
    fn pooled_capture_commits_capacity_lineage_reversals_and_owner_basis_together() {
        use domain::currency::Currency;
        let (mut p, mut book, account, owner, holdings) = pooled_replacement_book();
        let original = p.accounts[&account].equity.lots[0].id;
        seed_pooled_losses(&mut p, &mut book, account, owner);
        let value = p.total_balance();
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, original)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        assert_eq!(p.total_balance(), value);
        let acquired = &p.replacement_journal.acquisitions[&(account, original)];
        assert_eq!(
            (
                acquired.purchased_shares,
                acquired.us_used,
                acquired.ca_used
            ),
            (10., 4., 9.)
        );
        assert_eq!(p.accounts[&account].equity.lots.len(), 3);
        near(
            p.accounts[&account]
                .equity
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum(),
            988.,
        );
        for lot in &p.accounts[&account].equity.lots {
            let part = &p.replacement_journal.parts[&(account, lot.id)];
            assert_eq!(part.acquisition, original);
            assert_eq!(part.us_matched, part.start < 4.);
            assert_eq!(part.ca_matched, part.start < 9.);
            assert_eq!(
                book.basis_for_lot(account, lot.id).unwrap(),
                Currency::from_f64(76.5)
            );
            assert_eq!(
                book.native_position(account, lot.id).unwrap().1.to_f64(),
                Some(lot.quantity)
            );
        }
        let reversed = p.take_acquisition_reversals();
        assert_eq!(reversed.len(), 2);
        for (facet, amount) in [
            (TaxFacet::RealizedLTCGUS, 8.),
            (TaxFacet::RealizedGainCA, 50.),
        ] {
            let reversal = reversed.iter().find(|r| r.facet == facet).unwrap();
            assert_eq!(reversal.member, owner);
            near(reversal.amount, amount);
            assert_eq!(reversal.valuation, valuation());
        }
        assert!(p.take_acquisition_reversals().is_empty());
        for (other, held) in &holdings.per_account {
            if *other != account {
                assert_eq!(
                    book.basis_for_lot(*other, held.lots[0].id).unwrap(),
                    Currency::from_f64(76.5)
                );
            }
        }
        let before = p.clone();
        assert!(
            p.capture_pooled_acquisitions(
                account,
                [(AssetClass::Equity, original)],
                date(2),
                valuation(),
                &mut book
            )
            .is_err()
        );
        assert_eq!(p, before);
    }

    #[test]
    fn failed_pooled_capture_restores_consumed_losses_and_pending_reversals() {
        let (mut p, mut book, account, owner, holdings) = pooled_replacement_book();
        let original = p.accounts[&account].equity.lots[0].id;
        seed_pooled_losses(&mut p, &mut book, account, owner);
        let before = p.clone();
        let prior_basis = book.rebase_holdings(&holdings).unwrap();
        assert!(
            p.capture_pooled_acquisitions(
                account,
                [
                    (AssetClass::Equity, original),
                    (AssetClass::Bond, LotId::new())
                ],
                date(2),
                valuation(),
                &mut book
            )
            .is_err()
        );
        assert_eq!(p, before);
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), prior_basis);
        // A valid retry still has all original loss and purchase capacity.
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, original)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        near(
            p.take_acquisition_reversals()
                .iter()
                .map(|r| r.amount)
                .sum(),
            58.,
        );
    }

    #[test]
    fn pooled_capture_accepts_its_own_exact_price_level_without_float_roundtrip() {
        let (mut p, mut book, account, _, _) = pooled_replacement_book();
        let original = p.accounts[&account].equity.lots[0].id;
        // Captured from the native rebalancing path. Decimal -> f64 currently
        // rounds this retained binary price one ULP below its original value.
        let level = 0.998_804_792_175_642_9;
        p.basis_price_level =
            crate::inflation::AccountingPriceLevel::from_checkpoint(level).unwrap();
        let valued = p.accounting_valuation();
        assert_ne!(valued.usd_price_level().to_f64(), Some(level));
        let before = p.clone();
        let original_units = book.native_position(account, original).unwrap().1;
        let original_cost = book.basis_for_lot(account, original).unwrap();
        let other = AccountingValuation::new(
            rust_decimal::Decimal::from_f64_retain(f64::from_bits(level.to_bits() + 1)).unwrap(),
            valued.cad_to_usd(),
        )
        .unwrap();
        assert!(
            p.capture_pooled_acquisitions(
                account,
                [(AssetClass::Equity, original)],
                date(2),
                other,
                &mut book
            )
            .is_err()
        );
        assert_eq!(p, before);
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, original)],
            date(2),
            valued,
            &mut book,
        )
        .unwrap();
        assert!(p.take_acquisition_reversals().is_empty());
        assert_eq!(p.basis_price_level(), level);
        assert_eq!(p.total_balance(), before.total_balance());
        assert_eq!(
            book.native_position(account, original).unwrap().1,
            original_units
        );
        assert_eq!(
            book.basis_for_lot(account, original).unwrap(),
            original_cost
        );
        assert_eq!(
            p.accounts[&account].equity.lots[0].basis.us_per_unit,
            before.accounts[&account].equity.lots[0].basis.us_per_unit
        );
    }

    #[test]
    fn unmatched_pooled_capture_preserves_original_capacity_and_rejects_wrong_dates() {
        let (mut p, mut book, account, _, holdings) = pooled_replacement_book();
        let original = p.accounts[&account].equity.lots[0].id;
        let before = p.clone();
        assert!(
            p.capture_pooled_acquisitions(
                account,
                [(AssetClass::Equity, original)],
                date(3),
                valuation(),
                &mut book
            )
            .is_err()
        );
        assert_eq!(p, before);
        let wrong_price_level =
            AccountingValuation::new(rust_decimal::Decimal::from(2), rust_decimal::Decimal::ONE)
                .unwrap();
        assert!(
            p.capture_pooled_acquisitions(
                account,
                [(AssetClass::Equity, original)],
                date(2),
                wrong_price_level,
                &mut book
            )
            .is_err()
        );
        assert_eq!(p, before);
        let basis = book.rebase_holdings(&holdings).unwrap();
        p.capture_pooled_acquisitions(
            account,
            [(AssetClass::Equity, original)],
            date(2),
            valuation(),
            &mut book,
        )
        .unwrap();
        let part = &p.replacement_journal.parts[&(account, original)];
        assert_eq!(
            (part.start, part.end, part.us_matched, part.ca_matched),
            (0., 10., false, false)
        );
        assert!(p.take_acquisition_reversals().is_empty());
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), basis);
    }

    #[test]
    fn unmatched_purchase_keeps_lineage_without_changing_holdings_or_capacity() {
        let (mut p, account) = replacement_book();
        let original = p.accounts[&account].equity.lots[0].clone();
        let value = p.accounts[&account].equity.value();
        let (reversals, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        assert!(reversals.is_empty());
        assert!(matched.segments.is_empty());
        let mut counter = 7;
        p.apply_wash_replacement(
            &account,
            AssetClass::Equity,
            matched.clone(),
            123,
            &mut counter,
        );
        assert_eq!(counter, 7);
        assert_eq!(p.accounts[&account].equity.lots, vec![original.clone()]);
        assert_eq!(p.accounts[&account].equity.value(), value);
        let journal = &p.replacement_journal;
        assert_eq!(journal.parts.len(), 1);
        assert_eq!(
            journal.parts[&(account, original.id)],
            AcquisitionPart {
                partition_quantity: 10.,
                exact_span: None,
                acquisition: original.id,
                start: 0.,
                end: 10.,
                us_matched: false,
                ca_matched: false,
            }
        );
        let capacity = &journal.acquisitions[&(account, original.id)];
        assert_eq!(
            (
                capacity.purchased_shares,
                capacity.us_used,
                capacity.ca_used
            ),
            (10., 0., 0.)
        );
        let before = journal.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut counter);
            }))
            .is_err()
        );
        assert_eq!(p.replacement_journal, before);
        assert_eq!(p.accounts[&account].equity.lots, vec![original]);
        assert_eq!(counter, 7);
    }

    #[test]
    fn unmatched_purchase_remainder_cannot_be_captured_as_another_purchase() {
        let (mut p, account) = replacement_book();
        let id = p.accounts[&account].equity.lots[0].id;
        p.replacement_journal
            .capture(
                account,
                p.accounts.get_mut(&account).unwrap(),
                [(AssetClass::Equity, id)],
                date(2),
                valuation(),
                None,
            )
            .unwrap();
        assert!(p.take_acquisition_reversals().is_empty());
        p.drain_lots(
            &account,
            &[crate::realization::LotDecrement {
                lot_id: id,
                shares: 4.,
            }],
        );
        assert_eq!(p.accounts[&account].equity.lots[0].quantity, 6.);
        assert_eq!(
            p.replacement_journal.acquisitions[&(account, id)].purchased_shares,
            10.
        );
        let before = p.replacement_journal.clone();
        let lots = p.accounts[&account].equity.lots.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                p.replacement_journal
                    .capture(
                        account,
                        p.accounts.get_mut(&account).unwrap(),
                        [(AssetClass::Equity, id)],
                        date(2),
                        valuation(),
                        None,
                    )
                    .unwrap();
            }))
            .is_err()
        );
        assert_eq!(p.replacement_journal, before);
        assert_eq!(p.accounts[&account].equity.lots, lots);
    }

    #[test]
    fn tiny_first_replacement_cannot_mint_a_prefix_beside_unchanged_custody() {
        let (mut p, account) = replacement_book();
        let shares = 1e-18;
        // Keeping this prefix alongside an unchanged ten-share remainder
        // would mint shares even though their rounded sum still reads ten.
        assert_eq!(10. - shares, 10.);
        p.record_sales(
            account,
            MemberId::new(),
            &[sale("SYNTH_STOCKS", shares, -2. * shares, 0.)],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        assert!(matched.segments.is_empty());
        assert_eq!(matched.us, 0.);
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        assert_eq!(p.accounts[&account].equity.lots[0].quantity, 10.);
        assert_eq!(p.accounts[&account].equity.lots.len(), 1);
        let pending = p.replacement_journal.sales[&account][0].us.clone();
        assert_eq!(
            pending,
            LossBalance {
                exact_shares: None,
                shares,
                loss: 2. * shares
            }
        );
        // Nothing was discarded: a smaller purchase can represent the match.
        let (_, matched) = p.replacement_journal.match_acquisition(
            account,
            LotId::new(),
            Symbol::new("SYNTH_STOCKS"),
            date(3),
            shares,
        );
        assert_eq!(matched.us, pending.loss);
        assert_eq!(matched.segments[0].end, shares);
        assert!(p.replacement_journal.sales.is_empty());
    }

    #[test]
    fn exact_custody_still_admits_a_sub_float_ulp_partition() {
        let mut loss = LossBalance {
            exact_shares: None,
            shares: 1e-18,
            loss: 2e-18,
        };
        let mut cursor = 0.;
        assert_eq!(
            loss.consume_admitted(&mut cursor, 10., true, |_, _| true),
            2e-18
        );
        assert_eq!(cursor, 1e-18);
        assert_eq!(loss, LossBalance::default());
    }

    #[test]
    fn underflowed_loss_never_consumes_replacement_shares() {
        let mut balance = LossBalance {
            exact_shares: None,
            shares: 10.,
            loss: f64::from_bits(1),
        };
        let before = balance.clone();
        let mut cursor = 0.;
        assert_eq!(balance.consume(&mut cursor, 1.), 0.);
        assert_eq!(cursor, 0.);
        assert_eq!(balance, before);
        // A partial match rounding the whole loss away is equally invalid.
        assert_eq!(balance.consume(&mut cursor, 9.), 0.);
        assert_eq!(cursor, 0.);
        assert_eq!(balance, before);
        assert_eq!(balance.consume(&mut cursor, 10.), before.loss);
        assert_eq!(cursor, 10.);
        assert_eq!(balance, LossBalance::default());
    }

    #[test]
    fn almost_full_match_preserves_the_residuals_original_unit_loss() {
        // First ordinary-sized loss leaving a tiny balance in the original
        // seed1 long-horizon regression. Subtracting its nearly-full loss
        // allocation gave the remainder a unit loss about 0.12% too small.
        let original = LossBalance {
            exact_shares: None,
            shares: 170.76684729037424,
            loss: 0.11391843344701394,
        };
        let mut balance = original.clone();
        let mut cursor = 0.;
        let denied = balance.consume(&mut cursor, 16913.327358194423);
        assert_eq!(cursor, 170.76684729037152);
        assert_eq!(balance.shares, 2.7284841053187847e-12);
        assert_eq!(denied + balance.loss, original.loss);
        let original_unit_loss = original.loss / original.shares;
        assert!(
            (balance.loss / balance.shares / original_unit_loss - 1.).abs() < 4. * f64::EPSILON
        );
        // The remainder remains a real, separately matchable balance. No
        // dust threshold removes shares, dollars or replacement capacity.
        let tail = balance.clone();
        let mut next = 0.;
        assert_eq!(balance.consume(&mut next, tail.shares), tail.loss);
        assert_eq!(next, tail.shares);
        assert_eq!(balance, LossBalance::default());
        assert_eq!(denied + tail.loss, original.loss);
    }

    #[test]
    fn both_partial_match_pieces_preserve_unit_loss_across_scales() {
        use rand::{Rng, SeedableRng};
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(473508);
        for _ in 0..2000 {
            let shares = rng.gen_range(0.5..1.) * 2f64.powi(rng.gen_range(-30..30));
            let loss = rng.gen_range(0.5..1.) * 2f64.powi(rng.gen_range(-30..30));
            let unit = loss / shares;
            let tail = f64::from_bits(shares.to_bits() - rng.gen_range(1..1000));
            // Exercise both a very small allocation and a very small remainder.
            for purchase in [tail, shares - tail] {
                let mut balance = LossBalance {
                    shares,
                    loss,
                    exact_shares: None,
                };
                let mut cursor = 0.;
                let allocated = balance.consume(&mut cursor, purchase);
                if allocated == 0. {
                    assert_eq!(
                        balance,
                        LossBalance {
                            shares,
                            loss,
                            exact_shares: None
                        }
                    );
                    assert_eq!(cursor, 0.);
                    continue;
                }
                assert_eq!(cursor + balance.shares, shares);
                assert_eq!(allocated + balance.loss, loss);
                assert!((allocated / cursor / unit - 1.).abs() <= 8. * f64::EPSILON);
                assert!((balance.loss / balance.shares / unit - 1.).abs() <= 8. * f64::EPSILON);
            }
        }
    }

    #[test]
    fn unrepresentable_us_adjustment_preserves_capacity_while_ca_matches() {
        let account = AccountId::new();
        let lot = LotId::new();
        let mut journal = ReplacementJournal::default();
        let tiny = f64::from_bits(1);
        journal.record(
            account,
            MemberId::new(),
            &[sale("A", 10., -tiny, -20.)],
            date(1),
            valuation(),
            1.,
        );
        let (reversals, deferred) =
            journal.match_acquisition(account, lot, Symbol::new("A"), date(2), 1.);
        assert_eq!(deferred.us, 0.);
        assert_eq!(deferred.ca, 2.);
        assert_eq!(deferred.segments.len(), 1);
        assert_eq!(reversals.len(), 1);
        assert_eq!(reversals[0].1, TaxFacet::RealizedGainCA);
        let capacity = &journal.acquisitions[&(account, lot)];
        assert_eq!(capacity.us_used, 0.);
        assert_eq!(capacity.ca_used, 1.);
        assert_eq!(
            journal.sales[&account][0].us,
            LossBalance {
                exact_shares: None,
                shares: 10.,
                loss: tiny
            }
        );
        // The pending US loss remains usable when a full match is representable.
        let (_, deferred) =
            journal.match_acquisition(account, LotId::new(), Symbol::new("A"), date(3), 10.);
        assert_eq!(deferred.us, tiny);
        assert_eq!(deferred.ca, 18.);
        assert!(journal.sales.is_empty());
    }

    #[test]
    fn underflowed_share_ratio_can_still_allocate_representable_dollars() {
        let mut balance = LossBalance {
            exact_shares: None,
            shares: 1e200,
            loss: 1e200,
        };
        let mut cursor = 0.;
        assert_eq!(1e-200 / balance.shares, 0.);
        assert_eq!(balance.consume(&mut cursor, 1e-200), 1e-200);
        assert_eq!(cursor, 1e-200);
        // A repeated call at that acquisition's endpoint cannot reuse capacity.
        assert_eq!(balance.consume(&mut cursor, 1e-200), 0.);
    }

    #[test]
    fn unrepresentable_tail_stays_pending_and_never_reuses_capacity() {
        let mut cursor = 1.;
        let mut loss = LossBalance {
            exact_shares: None,
            shares: f64::EPSILON * 0.75,
            loss: 3.,
        };
        let before = loss.clone();
        assert_eq!(loss.consume(&mut cursor, 2.), 0.);
        assert_eq!(cursor, 1.);
        assert_eq!(loss, before);
        // Another, smaller acquisition can represent this original residue.
        let mut next = 0.;
        assert_eq!(loss.consume(&mut next, f64::EPSILON), 3.);
        assert_eq!(next, before.shares);
        assert_eq!(loss, LossBalance::default());
        assert_eq!(loss.consume(&mut next, f64::EPSILON), 0.);

        let mut loss = LossBalance {
            exact_shares: None,
            shares: f64::EPSILON * 1.5,
            loss: 3.,
        };
        let mut cursor = 1.;
        near(loss.consume(&mut cursor, 2.), 2.);
        assert_eq!(cursor, 1. + f64::EPSILON);
        assert_eq!(loss.shares, f64::EPSILON * 0.5);
        near(loss.loss, 1.);
    }

    #[test]
    fn replacement_basis_follows_its_acquisition_not_the_latest_lot() {
        let (mut p, account) = replacement_book();
        let original = p.accounts[&account].equity.lots[0].clone();
        // Seeding a holding does not establish acquisition history/capacity.
        assert!(p.replacement_journal.acquisitions.is_empty());
        p.record_sales(
            account,
            MemberId::new(),
            &[sale("SYNTH_STOCKS", 4., -40., 0.)],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        // Another purchase can be appended between matching and application.
        let mut unrelated = original.clone();
        unrelated.id = LotId::new();
        unrelated.symbol = Symbol::new("OTHER");
        unrelated.quantity = 2.;
        let sleeve = &mut p.accounts.get_mut(&account).unwrap().equity;
        sleeve.lots.push(unrelated.clone());
        sleeve.set_value(sleeve.value() + 196.);
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        let sleeve = &p.accounts[&account].equity;
        assert_eq!(sleeve.lots.last(), Some(&unrelated));
        near(sleeve.value(), 1176.);
        near(sleeve.lots.iter().map(|lot| lot.quantity).sum(), 12.);
        near(sleeve.lots[0].basis.us_per_unit, 108.);
        near(sleeve.lots[1].basis.us_per_unit, 98.);
        let journal = &p.replacement_journal;
        assert_eq!(journal.acquisitions.len(), 1);
        near(
            journal.acquisitions[&(account, original.id)].purchased_shares,
            10.,
        );
        near(journal.acquisitions[&(account, original.id)].us_used, 4.);
        near(journal.acquisitions[&(account, original.id)].ca_used, 0.);
        assert_eq!(journal.parts.len(), 2);
        for (index, (start, end)) in [(0., 4.), (4., 10.)].into_iter().enumerate() {
            let part = &journal.parts[&(account, sleeve.lots[index].id)];
            assert_eq!(part.acquisition, original.id);
            near(part.start, start);
            near(part.end, end);
        }
        assert!(!journal.parts.contains_key(&(account, unrelated.id)));
    }

    #[test]
    fn identical_replacement_intervals_compact_without_replenishing_capacity() {
        let (mut p, account) = replacement_book();
        let original = p.accounts[&account].equity.lots[0].clone();
        let sales: Vec<_> = (0..10)
            .map(|_| sale("SYNTH_STOCKS", 1., -10., -20.))
            .collect();
        p.record_sales(account, MemberId::new(), &sales, date(1), valuation());
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        assert_eq!(matched.segments.len(), 20);
        assert_eq!(matched.us, 100.);
        assert_eq!(matched.ca, 200.);
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        let lots = &p.accounts[&account].equity.lots;
        assert_eq!(lots.len(), 1);
        let lot = &lots[0];
        assert_eq!(lot.id, original.id);
        assert_eq!(lot.quantity, original.quantity);
        assert_eq!(lot.basis.us_per_unit, original.basis.us_per_unit + 10.);
        assert_eq!(lot.basis.ca_per_unit, original.basis.ca_per_unit + 20.);
        assert_eq!(lot.purchased_at, original.purchased_at);
        let journal = &p.replacement_journal;
        assert_eq!(journal.parts.len(), 1);
        let part = &journal.parts[&(account, lot.id)];
        assert_eq!((part.start, part.end), (0., 10.));
        assert_eq!(part.acquisition, original.id);
        let capacity = &journal.acquisitions[&(account, original.id)];
        assert_eq!(
            (
                capacity.purchased_shares,
                capacity.us_used,
                capacity.ca_used
            ),
            (10., 10., 10.)
        );
        let before = journal.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                p.replacement_journal.match_acquisition(
                    account,
                    original.id,
                    original.symbol,
                    date(2),
                    10.,
                );
            }))
            .is_err()
        );
        assert_eq!(p.replacement_journal, before);
    }

    #[test]
    fn rounded_basis_cannot_merge_used_and_unused_replacement_capacity() {
        let (mut p, account) = replacement_book();
        let original = p.accounts[&account].equity.lots[0].clone();
        let mut us = sale("SYNTH_STOCKS", 4., -1e-30, 0.);
        // Same-day old purchase/sale carries no prior holding duration, so
        // the US-matched part also has the original replacement holding date.
        us.tax.acquired_at = date(1);
        us.tax.purchased_at = Some(date(1));
        us.tax.us_facet = TaxFacet::RealizedSTCGUS;
        let ca = sale("SYNTH_STOCKS", 6., 0., -2e-30);
        p.record_sales(account, MemberId::new(), &[us, ca], date(1), valuation());
        let (reversals, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        assert_eq!(matched.us, 1e-30);
        assert_eq!(matched.ca, 2e-30);
        assert_eq!(reversals.len(), 2);
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        let lots = &p.accounts[&account].equity.lots;
        // Tax amounts can be below one basis ULP without consuming zero shares.
        // Losing these boundaries would give a future pre-sale matcher the
        // wrong availability after a sale removes only part of this purchase.
        assert_eq!(lots.len(), 3);
        for (lot, (quantity, us_matched, ca_matched)) in
            lots.iter()
                .zip([(4., true, true), (2., false, true), (4., false, false)])
        {
            assert_eq!(lot.quantity, quantity);
            assert_eq!(lot.basis, original.basis);
            assert_eq!(lot.acquired_at, original.acquired_at);
            assert_eq!(lot.purchased_at, original.purchased_at);
            let part = &p.replacement_journal.parts[&(account, lot.id)];
            assert_eq!((part.us_matched, part.ca_matched), (us_matched, ca_matched));
        }
        let capacity = &p.replacement_journal.acquisitions[&(account, original.id)];
        assert_eq!((capacity.us_used, capacity.ca_used), (4., 6.));
        assert!(p.replacement_journal.sales.is_empty());
    }

    #[test]
    fn replacement_compaction_preserves_real_differences_and_separate_purchases() {
        let (p, account) = replacement_book();
        let original = p.accounts[&account].equity.lots[0].clone();
        for field in [
            "us",
            "ca",
            "holding",
            "purchase",
            "acquisition",
            "gap",
            "price",
            "property",
            "us_capacity",
            "ca_capacity",
        ] {
            let mut first = original.clone();
            first.quantity = 1.;
            let mut second = first.clone();
            second.id = LotId::new();
            let a = AcquisitionPart {
                partition_quantity: 1.,
                exact_span: None,
                acquisition: original.id,
                start: 0.,
                end: 1.,
                us_matched: false,
                ca_matched: false,
            };
            let mut b = AcquisitionPart {
                partition_quantity: (2.) - (1.),
                exact_span: None,
                acquisition: original.id,
                start: 1.,
                end: 2.,
                us_matched: false,
                ca_matched: false,
            };
            match field {
                "us" => {
                    second.basis.us_per_unit = f64::from_bits(first.basis.us_per_unit.to_bits() + 1)
                }
                "ca" => {
                    second.basis.ca_per_unit = f64::from_bits(first.basis.ca_per_unit.to_bits() + 1)
                }
                "holding" => second.acquired_at = date(3),
                "purchase" => second.purchased_at = Some(date(3)),
                "acquisition" => b.acquisition = LotId::new(),
                "gap" => {
                    b.start = 2.;
                    b.end = 3.;
                }
                "price" => second.price_weight *= 2.,
                "us_capacity" => b.us_matched = true,
                "ca_capacity" => b.ca_matched = true,
                _ => second.symbol = Symbol::new("OTHER"),
            }
            let parts = vec![(first, a), (second, b)];
            assert_eq!(
                compact_replacement_parts(parts.clone(), |_, _| true),
                parts,
                "{field}"
            );
        }
    }

    #[test]
    fn partitioned_lots_cannot_replenish_acquisition_capacity() {
        let (mut p, account) = replacement_book();
        p.record_sales(
            account,
            MemberId::new(),
            &[sale("SYNTH_STOCKS", 4., -40., 0.)],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        let before = p.replacement_journal.clone();
        // Includes the part retaining the original ID and the new part ID.
        for lot in &p.accounts[&account].equity.lots {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                p.replacement_journal.match_acquisition(
                    account,
                    lot.id,
                    lot.symbol.clone(),
                    date(2),
                    lot.quantity,
                )
            }));
            assert!(result.is_err());
            assert_eq!(p.replacement_journal, before);
        }
        p.prune_recent_loss_sales(Date::from_ymd(2026, 7, 2).unwrap());
        assert_eq!(p.replacement_journal.parts.len(), 2); // Inclusive day 30.
        p.prune_recent_loss_sales(Date::from_ymd(2026, 7, 3).unwrap());
        assert!(p.replacement_journal.parts.is_empty());
        assert!(p.replacement_journal.acquisitions.is_empty());
    }

    #[test]
    fn replacement_parts_preserve_both_bases_dates_prices_and_gain_character() {
        let (mut p, account) = replacement_book();
        let original_id = p.accounts[&account].equity.lots[0].id;
        let first = sale("SYNTH_STOCKS", 4., -40., 40.);
        let mut second = sale("SYNTH_STOCKS", 2., -40., -20.);
        second.tax.acquired_at = Date::from_ymd(2026, 1, 1).unwrap();
        second.tax.purchased_at = Some(second.tax.acquired_at);
        second.tax.us_facet = TaxFacet::RealizedSTCGUS;
        p.record_sales(
            account,
            MemberId::new(),
            &[first, second],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        p.coalesce_long_term_lots(date(2));
        let sleeve = &p.accounts[&account].equity;
        assert_eq!(sleeve.lots.len(), 4);
        assert!(sleeve.lots.iter().any(|lot| lot.id == original_id));
        let ids: std::collections::BTreeSet<_> = sleeve.lots.iter().map(|l| l.id).collect();
        assert_eq!(ids.len(), 4);
        near(sleeve.lots.iter().map(|l| l.quantity).sum(), 10.);
        near(sleeve.value() / sleeve.pricing_units(), 98.);
        near(
            sleeve
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum(),
            1060.,
        );
        near(
            sleeve
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.ca_per_unit)
                .sum(),
            1000.,
        );
        for lot in &sleeve.lots {
            assert_eq!(lot.purchased_at, Some(date(2)));
            if lot.basis.us_per_unit == 108. {
                assert_eq!(lot.acquired_at, Date::from_ymd(2020, 1, 2).unwrap());
            } else if lot.basis.us_per_unit == 118. {
                assert_eq!(lot.acquired_at, Date::from_ymd(2026, 1, 2).unwrap());
            } else {
                assert_eq!(lot.acquired_at, date(2));
            }
        }
        let later = crate::realization::realize_taxable_withdrawal_at_fx(
            sleeve,
            sleeve.value(),
            Date::from_ymd(2026, 8, 1).unwrap(),
            1.,
        );
        let gain = |facet| {
            later
                .income
                .iter()
                .filter(|line| line.facet == facet)
                .map(|line| line.amount)
                .sum()
        };
        near(gain(TaxFacet::RealizedLTCGUS), -40.);
        near(gain(TaxFacet::RealizedSTCGUS), -40.);
        near(gain(TaxFacet::RealizedGainCA), -20.);
    }

    #[test]
    fn canadian_only_adjustment_does_not_change_us_basis_or_holding_period() {
        let (mut p, account) = replacement_book();
        p.record_sales(
            account,
            MemberId::new(),
            &[sale("SYNTH_STOCKS", 3., 30., -30.)],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        let sleeve = &p.accounts[&account].equity;
        assert_eq!(sleeve.lots.len(), 2);
        near(sleeve.lots[0].quantity, 3.);
        near(sleeve.lots[0].basis.ca_per_unit, 108.);
        near(sleeve.lots[1].quantity, 7.);
        near(sleeve.lots[1].basis.ca_per_unit, 98.);
        for lot in &sleeve.lots {
            near(lot.basis.us_per_unit, 98.);
            assert_eq!(lot.acquired_at, date(2));
            assert_eq!(lot.purchased_at, Some(date(2)));
        }
    }

    #[test]
    fn recently_purchased_long_term_parts_keep_their_identities_until_window_expiry() {
        let (mut p, account) = replacement_book();
        let first = sale("SYNTH_STOCKS", 4., -40., 0.);
        let mut second = first.clone();
        second.lot_id = LotId::new();
        second.tax.acquired_at = Date::from_ymd(2021, 1, 1).unwrap();
        second.tax.purchased_at = Some(second.tax.acquired_at);
        p.record_sales(
            account,
            MemberId::new(),
            &[first, second],
            date(1),
            valuation(),
        );
        let (_, matched) = p.match_wash_repurchase(account, AssetClass::Equity, date(2));
        p.apply_wash_replacement(&account, AssetClass::Equity, matched, 123, &mut 1);
        p.coalesce_long_term_lots(date(2));
        assert_eq!(p.accounts[&account].equity.lots.len(), 3);
        p.coalesce_long_term_lots(Date::from_ymd(2026, 7, 3).unwrap());
        assert_eq!(p.accounts[&account].equity.lots.len(), 2);
        near(
            p.accounts[&account]
                .equity
                .lots
                .iter()
                .map(|l| l.quantity)
                .sum(),
            10.,
        );
    }
}

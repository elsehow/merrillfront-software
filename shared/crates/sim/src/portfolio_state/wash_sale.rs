//! Shared native replacement-loss state: per-lot losses and the shares each
//! acquisition has replaced. Every loss is matched by one matcher
//! (`unbound`), across the household's accounts, the US's as both trades are
//! past and Canada's once its period has ended (ITA s. 54); the proved books
//! defer each match as it is made. Synthetic symbols are model coordinates,
//! not proof of legal property identity. A loss within 30 days after a
//! custody opening whose history does not cover its window is kept
//! unresolved (`unknown_history`), and its run is not published.

use cashflow::{TaxFacet, accounting::AccountingValuation};
use domain::asset_class::AssetClass;
use domain::id::{AccountId, LotId, MemberId};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

use super::{PortfolioState, RuntimeAccount, RuntimeLot};
use crate::realization::SellLine;
use portfolio::replacement::Shares;
use tax::quantity::ExactUnits;
pub(super) mod archive;
pub(super) mod inheritance;
mod lineage;
pub mod spousal;
mod unbound;
pub(super) mod unknown_history;
pub(crate) use unbound::{BookMatch, BookPart};

/// Posting destination after the shared matcher establishes a US denial,
/// as the US treatment says (`tax::treatment::US.replace_loss`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UsReplacementTreatment {
    /// The US does not shelter the replacement's account: the loss is added
    /// to the replacement's basis.
    TaxableBasis,
    /// The US shelters the replacement's account: the loss is denied without
    /// a basis increase (Rev. Rul. 2008-5 for an IRA). This posting
    /// destination does not establish purchase eligibility or legal ownership.
    ShelteredDenial,
}

impl From<tax::treatment::LossReplacement> for UsReplacementTreatment {
    fn from(rule: tax::treatment::LossReplacement) -> Self {
        match rule {
            tax::treatment::LossReplacement::Defer => Self::TaxableBasis,
            tax::treatment::LossReplacement::Deny => Self::ShelteredDenial,
        }
    }
}

#[derive(Debug, Clone)]
/// Half-open coordinates within the original acquisition. Separate US/CA
/// matches may overlap; splitting at all endpoints preserves both bases.
pub struct MatchedShares {
    /// The country whose loss the shares replace: they have replaced a loss
    /// there, whatever the loss on them, even if it rounds to nothing.
    pub country: portfolio::TaxCountry,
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
            UsReplacementTreatment::ShelteredDenial => 0.,
        }
    }
}

const WINDOW: tax::replacement_window::Window = tax::replacement_window::Window::STATUTORY;

/// A jurisdiction's loss on a sale, as matching reads it: the whole loss in
/// cents of the sale's own currency and the shares sold, and what of each is
/// unmatched. The unmatched loss is also kept in current real native
/// currency; price-level changes affect those dollars, never the cents or the
/// share capacity. A match takes the carried share of the whole loss, as
/// `portfolio::replacement::Loss::loss_on` does: the loss up to the end of the
/// matched shares, rounded down to a cent, less the loss up to their start.
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
struct LossBalance {
    shares: f64,
    loss: f64,
    #[serde(default)]
    exact_shares: Option<ExactUnits>,
    /// The whole loss, in cents of the currency it was realized in, at the
    /// sale's prices. Zero in a journal saved before losses were matched to
    /// the cent; restoring one works it out from the sale.
    #[serde(default)]
    cents: u64,
    /// The shares sold, before any was matched.
    #[serde(default)]
    whole: f64,
    #[serde(default)]
    whole_exact: Option<ExactUnits>,
}
impl LossBalance {
    /// The loss on `shares` sold for `gain`, in real units at `sale_level`,
    /// now expressed at `current_level`. A loss that rounds to no cent is no
    /// loss.
    fn from_gain(shares: f64, gain: f64, sale_level: f64, current_level: f64) -> Self {
        let cents = (-gain * sale_level * 100.).round();
        if gain < 0. && cents >= 1. && cents.is_finite() {
            Self {
                shares,
                loss: -gain * sale_level / current_level,
                exact_shares: None,
                cents: cents as u64,
                whole: shares,
                whole_exact: None,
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
                self.whole = self.shares;
                self.whole_exact = Some(exact.clone());
            }
        }
        self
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
    /// The account's owners when it has more than one. The loss was divided
    /// among them, and so is a reversal of it; `member` is then only the
    /// first of them. Only the account-local matcher sees such a sale:
    /// pooled custody refuses an account with more than one owner.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    shared: Option<TaxAttribution>,
    source: SellLine,
    valuation: AccountingValuation,
    /// Present only in the household matcher: US capacity is in declared
    /// property shares, while the immutable sale retains native custody units.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    us_property_scale: Option<rust_decimal::Decimal>,
    us: LossBalance,
    ca: LossBalance,
    /// Its place in the order the journal recorded sales, across accounts:
    /// losses are matched in the order of their sales.
    #[serde(default)]
    order: u64,
}

impl LossSale {
    /// A journal saved before losses were matched to the cent keeps no whole
    /// loss in cents: work it out from the sale, as recording it would, in
    /// the household matcher's property shares where it uses them.
    fn complete(&mut self) {
        let level = self.valuation.usd_price_level().to_f64().unwrap_or(1.);
        let (us_gain, ca_gain) = (self.source.tax.us_gain, self.source.tax.ca_gain);
        let scale = self.us_property_scale;
        for (balance, gain, scale) in [
            (&mut self.us, us_gain, scale),
            (&mut self.ca, ca_gain, None),
        ] {
            if balance.shares <= 0. || balance.cents != 0 {
                continue;
            }
            let whole = LossBalance::from_gain(self.source.quantity, gain, level, level)
                .with_custody(&self.source);
            balance.cents = whole.cents.max(1);
            balance.whole = whole.whole;
            balance.whole_exact = whole.whole_exact;
            if let (Some(scale), Some(units)) = (scale, &balance.whole_exact)
                && let Some(units) = units.multiply_decimal_units(scale)
            {
                balance.whole = display_units(&units).unwrap_or(balance.whole);
                balance.whole_exact = Some(units);
            }
        }
    }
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
    /// The source sale's owners when its account has more than one; the
    /// reversal is divided among them as the loss was. See `LossSale`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shared: Option<TaxAttribution>,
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

/// The member a loss sale is filed under, and its owners if there are more
/// than one (see `LossSale::shared`).
fn filed_under(owners: &TaxAttribution) -> (MemberId, Option<TaxAttribution>) {
    match owners {
        TaxAttribution::SoleOwner(member) => (*member, None),
        shared => (shared.weights()[0].0, Some(shared.clone())),
    }
}

/// Whose loss a sale or reversal filed under `member` is: the owners a
/// reversal of it is divided among.
fn owners_of(member: MemberId, shared: &Option<TaxAttribution>) -> TaxAttribution {
    shared.clone().unwrap_or(TaxAttribution::SoleOwner(member))
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct ReplacementJournal {
    spousal_scope: Option<Vec<spousal::Marriage>>,
    next_acquisition_order: u64,
    next_sale_order: u64,
    /// Each account's owners, as the runner last bound them: whose
    /// acquisitions it holds, for matching without a pooled book.
    owners: BTreeMap<AccountId, TaxAttribution>,
    /// Each account whose synthetic sleeves stand for its own named fund or
    /// credited contract, as the plan's routes or the month's growth last
    /// bound them: for matching
    /// without a pooled book (`ReplacementJournal::security`).
    own_markets: BTreeMap<AccountId, OwnMarket>,
    original_history: Option<crate::opening_sales::history::AcquisitionHistory>,
    prior_windows: Vec<PriorPurchaseWindow>,
    pending_reversals: Vec<AcquisitionReversal>,
    opening_seeded: bool,
    sales: BTreeMap<AccountId, Vec<LossSale>>,
    acquisitions: BTreeMap<(AccountId, LotId), AcquisitionCapacity>,
    parts: BTreeMap<(AccountId, LotId), AcquisitionPart>,
    /// The matches made since the proved books last took them.
    pub(in crate::portfolio_state) book_matches: Vec<unbound::BookMatch>,
    /// The lots bought since the proved books last took them in, each with
    /// its account, as the purchase was made.
    pub(in crate::portfolio_state) bought: Vec<(AccountId, LotId)>,
    /// Losses sold within 30 days after a custody opening whose history does
    /// not say what may replace them (`opening_sales::history::missing`).
    pub(in crate::portfolio_state) unknown_history:
        Vec<crate::opening_sales::history::missing::UnknownSale>,
    /// What each declared affiliate purchase has replaced, in shares, the
    /// US's then Canada's, by its place among the history's declarations.
    pub(in crate::portfolio_state) affiliate_used: Vec<[f64; 2]>,
}

/// Which of an account's synthetic sleeves stand for its own market rather
/// than the household's model sleeves: a named fund the account's market
/// routes them to, or a credited contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum OwnMarket {
    /// The bond sleeve follows a named fund; the stock sleeve is the model's.
    Bonds,
    /// The whole account is one named fund or a credited contract.
    Account,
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
    pub(super) fn reexpress(&mut self, price_factor: f64) {
        for sale in self.sales.values_mut().flatten() {
            sale.us.loss /= price_factor;
            sale.ca.loss /= price_factor;
        }
    }
    /// [`Self::record`] for sales whose loss belongs to all of `owners`. A
    /// loss in an account of type `wrapper` is recorded only for a country
    /// that does not shelter it (`tax::treatment`): inside an account a
    /// country shelters, a sale makes no loss that country allows or
    /// disallows. A loss that rounds to no cent is no loss.
    #[allow(clippy::too_many_arguments)]
    fn record_owned(
        &mut self,
        account: AccountId,
        wrapper: domain::AccountType,
        owners: &TaxAttribution,
        sales: &[SellLine],
        at: Date,
        valuation: AccountingValuation,
        current_price_level: f64,
    ) {
        use tax::treatment::{CANADA, US};
        let (member, shared) = filed_under(owners);
        let sale_level = valuation.usd_price_level().to_f64().unwrap();
        let scale = sale_level / current_price_level;
        assert!(
            scale.is_finite() && scale > 0.,
            "invalid loss valuation scale"
        );
        let us_records = !US.shelters(wrapper);
        let ca_records = !CANADA.shelters(wrapper);
        for sale in sales {
            if sale.tax.us_gain >= 0. && sale.tax.ca_gain >= 0. {
                continue;
            }
            assert!(sale.quantity.is_finite() && sale.quantity > 0.);
            assert!(sale.tax.valid_us_character() && sale.tax.ca_gain.is_finite());
            let balance = |records: bool, gain: f64| {
                if records {
                    LossBalance::from_gain(sale.quantity, gain, sale_level, current_price_level)
                        .with_custody(sale)
                } else {
                    LossBalance::default()
                }
            };
            let (us, ca) = (
                balance(us_records, sale.tax.us_gain),
                balance(ca_records, sale.tax.ca_gain),
            );
            if us.shares <= 0. && ca.shares <= 0. {
                continue;
            }
            if let Some(history) = &self.original_history
                && let Some(unknown) = history
                    .unknown_sale(
                        self.next_sale_order,
                        member,
                        account,
                        sale,
                        at,
                        valuation.cad_to_usd().to_f64().unwrap_or(1.),
                    )
                    .expect("a custody opening's history is complete enough to read")
            {
                self.unknown_history.push(unknown);
            }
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
            let order = self.next_sale_order;
            self.next_sale_order += 1;
            self.sales.entry(account).or_default().push(LossSale {
                us_property_scale: None,
                at,
                member,
                shared: shared.clone(),
                source: sale.clone(),
                valuation,
                us,
                ca,
                order,
            });
        }
    }

    fn register_bound_acquisition(
        &mut self,
        account: AccountId,
        lot: LotId,
        symbol: Symbol,
        at: Date,
        shares: f64,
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
                    purchased_shares: shares,
                    us_used: 0.,
                    ca_used: 0.,
                    exact: None,
                });
        // Repeated processing can consume only unused capacity. A caller must
        // supply the immutable acquisition, never the lot's later remainder.
        assert_eq!(acquisition.at, at, "acquisition identity changed");
        assert_eq!(acquisition.symbol, symbol, "acquisition property changed");
        assert_eq!(
            acquisition.purchased_shares, shares,
            "acquisition quantity changed"
        );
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

    pub(crate) fn initialize_opening_executions(
        &mut self,
        records: &[(crate::opening_sales::OpeningSale, Date)],
        purchases: &[(crate::opening_sales::OpeningPurchase, Date)],
    ) -> Result<(), &'static str> {
        // Staged, so a bad later purchase cannot retain an earlier sale or
        // basis adjustment.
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
        for (sale, at) in records {
            self.record_sales_staged(
                sale.account,
                &TaxAttribution::SoleOwner(sale.owner),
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
            )?;
            self.replacement_journal.settle_unbound(
                &mut self.accounts,
                portfolio::TaxCountry::Us,
                *at,
                buy.valuation,
            )?;
            self.match_on_proved_books();
        }
        self.replacement_journal.opening_seeded = true;
        Ok(())
    }

    /// Pooled callers already own an outer transaction and propagate admission
    /// failure instead of retaining partial basis or consumed capacity.
    fn record_sales_staged(
        &mut self,
        account: AccountId,
        owners: &TaxAttribution,
        sales: &[SellLine],
        at: Date,
        valuation: AccountingValuation,
    ) -> Result<(), &'static str> {
        let price_level = self.basis_price_level();
        let wrapper = self
            .accounts
            .get(&account)
            .ok_or("loss account missing")?
            .account_type;
        self.replacement_journal.record_owned(
            account,
            wrapper,
            owners,
            sales,
            at,
            valuation,
            price_level,
        );
        let current_valuation = self.accounting_valuation();
        let settled = self.replacement_journal.settle_unbound(
            &mut self.accounts,
            portfolio::TaxCountry::Us,
            at,
            current_valuation,
        );
        self.match_on_proved_books();
        settled
    }

    /// Match, without a pooled book, every US loss that may now be replaced.
    pub(crate) fn settle_unbound_us(&mut self, at: Date) {
        let valuation = self.accounting_valuation();
        self.replacement_journal
            .settle_unbound(&mut self.accounts, portfolio::TaxCountry::Us, at, valuation)
            .expect("supported replacement matching");
        self.match_on_proved_books();
    }

    /// Whether every loss sold in `year` is decided by `now`: none still has
    /// shares unmatched in either country while its period runs, and no
    /// Canadian window of the year's sales is still open. A turn decides
    /// before it trades, so a period that has ended has been decided. A
    /// year's gains are final only then: a loss is realized back in its
    /// sale's year however late it is matched (`Law/README.md`, "A matched
    /// loss on its sale's date").
    pub fn losses_decided(&self, year: i32, now: Date) -> bool {
        let journal = &self.replacement_journal;
        !journal.sales.values().flatten().any(|sale| {
            (sale.us.shares > 0. || sale.ca.shares > 0.)
                && sale.at.year() == year
                && WINDOW.contains_delta(sale.at.days_until(&now))
        })
    }
}

impl ReplacementJournal {
    /// Record lots just minted in an account as acquisitions; matching them
    /// is `settle_unbound`'s, across the household's accounts.
    pub(super) fn capture_staged(
        &mut self,
        account_id: AccountId,
        account: &mut RuntimeAccount,
        acquired: impl IntoIterator<Item = (AssetClass, LotId)>,
        at: Date,
        _valuation: AccountingValuation,
    ) -> Result<(), &'static str> {
        let acquired: Vec<(AssetClass, LotId)> = acquired.into_iter().collect();
        if !matches!(
            account.account_type,
            domain::AccountType::Cash
                | domain::AccountType::Ucrp
                | domain::AccountType::InsuranceCashValue
        ) {
            self.register_unbound(account_id, account, acquired.iter().copied(), at)?;
        }
        // Taken onto the proved books when the purchase is settled.
        self.bought
            .extend(acquired.iter().map(|(_, lot)| (account_id, *lot)));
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
#[cfg(test)]
use partition::compact_replacement_parts;
use partition::replacement_parts_with_custody;

#[cfg(test)]
mod tests {

    use super::*;

    fn date(day: u32) -> Date {
        Date::from_ymd(2026, 6, day).unwrap()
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
}

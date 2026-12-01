//! Dated custody evidence, independent of consumed US/legacy CA capacity.
//!
//! These observations are deliberately NOT superficial-loss assessments. They
//! cover a same-account, same-symbol model slice, not affiliated persons, rights
//! to acquire, imported acquisition coverage, or statutory property identity.
//! The tax crate owns assessment; basis recipient/timing and original-year
//! reassessment must be established before these facts can change liabilities.
use super::*;
use chrono::NaiveDate;
use domain::quantity::{Quantity, Share};
use rust_decimal::Decimal;
use tax::ca::acb_book::Book;

mod archive;
mod legacy;
mod v1;

const VARIANT: &str = "ReplacementEvidence::CanadianWindowClosed";

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ModelPurchase {
    pub lot: LotId,
    pub at: Date,
    pub units: Quantity<Share>,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum ClosingCustody {
    /// Native units for this account/symbol only; includes older holdings.
    Observed(Quantity<Share>),
    /// Exact lot quantities when the account subtotal cannot fit in Decimal.
    /// This is complete observed custody, not a rounded total or missing data.
    /// As with `Observed`, property identity/affiliation are not established.
    ObservedLots(Vec<ClosingLot>),
    MissingBook,
    MissingAccount,
    OwnerChanged,
    UnobservedClosingDate,
    IncompatibleUnits,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ClosingLot {
    pub lot: LotId,
    pub units: Quantity<Share>,
}

/// An immutable observation at window close, emitted before the next turn's
/// trades, growth and ownership changes. No cash, income, or basis is posted.
/// Audited gains and zero-gain sales are included: a historical basis revision
/// may create a loss. `source_sale` retains the original receipt; resolve its
/// current raw gain through `accounted_sale` before any loss assessment.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CanadianWindowObservation {
    pub account: AccountId,
    pub member: MemberId,
    pub disposed_at: Date,
    pub closes_at: Date,
    pub source_sale: SellLine,
    pub source_valuation: AccountingValuation,
    /// Start of the runner's observed continuation, not proof that the complete
    /// acquisition window or all household property has been supplied.
    pub model_observed_from: Option<Date>,
    pub model_purchases: Vec<ModelPurchase>,
    pub closing_custody: ClosingCustody,
}

impl CanadianWindowObservation {
    /// Scope is fixed by this event's schema, never promoted from a ticker hit.
    pub const SCOPE: &str = "same_account_same_symbol_model_custody_only";

    /// Resolve the CURRENT raw gain, including later historical cost revisions,
    /// without changing the immutable source receipt. Original-year posting and
    /// replacement eligibility remain separate. Pre-checkpoint sales cannot be
    /// linked by inventing an operation ID from the lot/date.
    pub fn accounted_sale(
        &self,
        book: &Book,
    ) -> Result<tax::ca::acb_book::audit::RecordedSale, &'static str> {
        crate::realization::pooled::accounted_sale(
            book,
            self.account,
            self.member,
            self.disposed_at,
            &self.source_sale,
            self.source_valuation,
        )
    }

    pub fn decode(env: &events::EventEnvelope) -> Result<Self, events::CodecError> {
        if env.variant != VARIANT {
            return Err(events::CodecError::UnknownVariant(env.variant.clone()));
        }
        match env.schema_version {
            1 => events::codec::decode_payload::<v1::Observation>(env, VARIANT, 1).map(Into::into),
            2 | 3 => events::codec::decode_payload::<legacy::Observation>(
                env,
                VARIANT,
                env.schema_version,
            )
            .map(Into::into),
            _ => events::codec::decode_payload(env, VARIANT, 4),
        }
    }

    pub(crate) fn encode(
        &self,
        id: domain::id::EventId,
        recorded_at: domain::time::Timestamp,
        actor: events::Actor,
    ) -> events::EventEnvelope {
        // occurred_at is the first instant AFTER the complete closing day,
        // while recorded_at is the next actual turn (possibly weeks later).
        let day_after = naive(self.closes_at)
            .succ_opt()
            .expect("closing day overflow");
        if self.source_sale.tax.us_short_term_loss_as_long_term != 0. {
            return events::codec::encode_payload(
                self,
                VARIANT.into(),
                4,
                id,
                domain::time::Timestamp::from_date(date(day_after)),
                recorded_at,
                actor,
            );
        }
        events::codec::encode_payload(
            &legacy::Observation::from(self),
            VARIANT.into(),
            if matches!(self.closing_custody, ClosingCustody::ObservedLots(_)) {
                3
            } else {
                2
            },
            id,
            domain::time::Timestamp::from_date(date(day_after)),
            recorded_at,
            actor,
        )
    }
}

#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(into = "archive::Archive", try_from = "archive::Archive")]
pub(super) struct Windows {
    first_boundary: Option<Date>,
    last_boundary: Option<Date>,
    pending: Vec<CanadianWindowObservation>,
    purchases: BTreeMap<(AccountId, LotId), (Symbol, ModelPurchase)>,
}

fn naive(at: Date) -> NaiveDate {
    NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).expect("valid date")
}
fn date(at: NaiveDate) -> Date {
    use chrono::Datelike;
    Date::from_ymd(at.year(), at.month(), at.day()).expect("valid date")
}

fn retain_purchase(at: Date, boundary: Date) -> bool {
    at >= boundary || WINDOW.contains_delta(at.days_until(&boundary))
}

/// A call-local observation of the immutable pre-turn book. Never reused after
/// a trade, ownership change, or a later closing date. This shares computation,
/// not tax eligibility: each sale still validates its own owner and property.
struct ClosingSnapshot {
    binding: Option<(String, Decimal)>,
    custody: ClosingCustody,
}

fn closing_snapshots(
    book: &Book,
    account: AccountId,
) -> Result<BTreeMap<Symbol, ClosingSnapshot>, &'static str> {
    let mut groups = BTreeMap::<Symbol, Vec<ClosingLot>>::new();
    let mut bindings = BTreeMap::<Symbol, Option<(String, Decimal)>>::new();
    for (lot, symbol, units) in book
        .account_positions(account)?
        .filter(|(_, _, units)| *units > Decimal::ZERO)
    {
        let binding = book
            .property_units(account, lot)
            .ok()
            .map(|(property, scale)| (property.to_owned(), scale));
        match bindings.entry(symbol.clone()) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(binding);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                if *entry.get() != binding {
                    entry.insert(None);
                }
            }
        }
        groups.entry(symbol.clone()).or_default().push(ClosingLot {
            lot,
            units: Quantity::new(units),
        });
    }
    Ok(groups
        .into_iter()
        .map(|(symbol, lots)| {
            let binding = bindings.remove(&symbol).expect("group has its binding");
            let custody = if binding.is_none() {
                ClosingCustody::IncompatibleUnits
            } else if let Some(units) =
                tax::arithmetic::exact_nonnegative_total(lots.iter().map(|lot| lot.units.amount()))
            {
                ClosingCustody::Observed(Quantity::new(units))
            } else {
                ClosingCustody::ObservedLots(lots)
            };
            (symbol, ClosingSnapshot { binding, custody })
        })
        .collect())
}

impl Windows {
    pub(super) fn validate_book(&self, book: &Book) -> Result<(), &'static str> {
        for observation in &self.pending {
            if observation.source_sale.acb_transaction.is_some() {
                observation.accounted_sale(book)?;
            }
        }
        Ok(())
    }
    pub(super) fn pending_count(&self) -> usize {
        self.pending.len()
    }

    pub(super) fn source_sale(&self, id: u64) -> Option<&CanadianWindowObservation> {
        self.pending
            .iter()
            .find(|p| p.source_sale.acb_transaction == Some(id))
    }

    pub(super) fn has_owner_window(&self, owner: MemberId) -> bool {
        self.pending.iter().any(|p| p.member == owner)
    }

    pub(super) fn record_sale(
        &mut self,
        account: AccountId,
        member: MemberId,
        sale: &SellLine,
        at: Date,
        valuation: AccountingValuation,
    ) {
        // Keep all audited sales: a gain/zero can become a loss after an earlier
        // cost revision. Legacy/pre-checkpoint losses retain their explicit
        // evidence-only scope; f64 custody cannot become exact closing evidence.
        if sale.exact_quantity.is_none()
            || (sale.acb_transaction.is_none() && sale.tax.ca_gain >= 0.)
        {
            return;
        }
        assert!(sale.quantity.is_finite() && sale.quantity > 0.);
        assert!(sale.tax.valid_us_character() && sale.tax.ca_gain.is_finite());
        if let Some(id) = sale.acb_transaction
            && let Some(prior) = self
                .pending
                .iter()
                .find(|p| p.source_sale.acb_transaction == Some(id))
        {
            assert_eq!(
                (
                    prior.account,
                    prior.member,
                    prior.disposed_at,
                    &prior.source_sale,
                    prior.source_valuation
                ),
                (account, member, at, sale, valuation),
                "accounted sale evidence changed",
            );
            return;
        }
        assert!(
            self.last_boundary.is_none_or(|t| at >= t),
            "backdated sale observation"
        );
        let (_, closes) = WINDOW.bounds(naive(at)).expect("supported loss window");
        let purchases = self
            .purchases
            .iter()
            .filter_map(|((a, _), (symbol, p))| {
                (*a == account
                    && *symbol == sale.tax.symbol
                    && WINDOW.contains_delta(p.at.days_until(&at)))
                .then_some(p.clone())
            })
            .collect();
        self.pending.push(CanadianWindowObservation {
            account,
            member,
            disposed_at: at,
            closes_at: date(closes),
            source_sale: sale.clone(),
            source_valuation: valuation,
            model_observed_from: self.first_boundary,
            model_purchases: purchases,
            closing_custody: ClosingCustody::MissingBook,
        });
    }

    pub(super) fn record_purchase(
        &mut self,
        account: AccountId,
        lot: LotId,
        symbol: Symbol,
        at: Date,
        units: Decimal,
    ) {
        assert!(
            self.last_boundary.is_none_or(|t| at >= t),
            "backdated purchase observation"
        );
        let purchase = ModelPurchase {
            lot,
            at,
            units: Quantity::new(units),
        };
        if let Some(prior) = self.purchases.get(&(account, lot)) {
            assert_eq!(prior, &(symbol, purchase), "purchase evidence changed");
            return;
        }
        for loss in &mut self.pending {
            if loss.account == account
                && loss.source_sale.tax.symbol == symbol
                && WINDOW.contains_delta(loss.disposed_at.days_until(&at))
            {
                loss.model_purchases.push(purchase.clone());
            }
        }
        self.purchases.insert((account, lot), (symbol, purchase));
    }

    /// Called before ANY mutations on a new model date. Holdings from the
    /// preceding turn describe intervening days: no hidden intra-turn trades
    /// are inferred. Today's closing ownership is deliberately not observed.
    pub(super) fn before_turn(
        &mut self,
        today: Date,
        book: Option<&Book>,
    ) -> Result<Vec<CanadianWindowObservation>, &'static str> {
        if self.last_boundary.is_some_and(|last| last > today) {
            return Err("replacement evidence clock moved backwards");
        }
        // Stage only completed observations; an invalid binding must leave
        // every pending window and the clock untouched.
        let mut closed = Vec::new();
        let mut custody = BTreeMap::<AccountId, BTreeMap<Symbol, ClosingSnapshot>>::new();
        let sales = book
            .map(|b| {
                b.recorded_sales(
                    self.pending
                        .iter()
                        .filter(|p| p.closes_at < today)
                        .filter_map(|p| p.source_sale.acb_transaction),
                )
            })
            .transpose()?;
        for pending in self.pending.iter().filter(|p| p.closes_at < today) {
            if let Some(book) = book
                && let Some(transaction) = pending.source_sale.acb_transaction
            {
                crate::realization::pooled::validate_accounted_sale(
                    book,
                    &sales.as_ref().expect("looked up this book")[&transaction],
                    pending.account,
                    pending.member,
                    pending.disposed_at,
                    &pending.source_sale,
                    pending.source_valuation,
                )?;
            }
            let mut observation = pending.clone();
            observation.closing_custody = match book {
                _ if self
                    .first_boundary
                    .is_none_or(|start| start > pending.closes_at) =>
                {
                    ClosingCustody::UnobservedClosingDate
                }
                None => ClosingCustody::MissingBook,
                Some(book) => match book.tax_owner(pending.account) {
                    Err(_) => ClosingCustody::MissingAccount,
                    Ok(owner) if owner != pending.member => ClosingCustody::OwnerChanged,
                    Ok(_) => {
                        // All closes on this boundary observe the same immutable
                        // book. Build each account's snapshot once, not once per
                        // sale (pro-rata liquidation can emit thousands of sales).
                        let symbols = match custody.entry(pending.account) {
                            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                            std::collections::btree_map::Entry::Vacant(entry) => {
                                entry.insert(closing_snapshots(book, pending.account)?)
                            }
                        };
                        let source_binding =
                            book.property_units(pending.account, pending.source_sale.lot_id)?;
                        match symbols.get(&pending.source_sale.tax.symbol) {
                            None => ClosingCustody::Observed(Quantity::zero()),
                            Some(snapshot)
                                if snapshot.binding.as_ref().is_some_and(
                                    |(property, scale)| {
                                        (property.as_str(), *scale) == source_binding
                                    },
                                ) =>
                            {
                                snapshot.custody.clone()
                            }
                            Some(_) => ClosingCustody::IncompatibleUnits,
                        }
                    }
                },
            };
            closed.push(observation);
        }
        self.pending.retain(|p| p.closes_at >= today);
        self.purchases
            .retain(|_, (_, p)| retain_purchase(p.at, today));
        self.first_boundary.get_or_insert(today);
        for pending in &mut self.pending {
            pending.model_observed_from = self.first_boundary;
        }
        self.last_boundary = Some(today);
        Ok(closed)
    }
}

impl PortfolioState {
    pub(crate) fn close_canadian_windows_before_turn(
        &mut self,
        today: Date,
    ) -> Result<Vec<CanadianWindowObservation>, &'static str> {
        if self.pooled_book.is_none()
            && self.replacement_journal.canadian_windows.pending.is_empty()
            && self
                .replacement_journal
                .canadian_windows
                .purchases
                .is_empty()
        {
            return Ok(vec![]);
        }
        if self
            .pooled_book
            .as_ref()
            .and_then(|b| b.accounting_date())
            .is_some_and(|at| at > today)
        {
            return Err("ACB accounting date moved backwards");
        }
        let closed = self
            .replacement_journal
            .canadian_windows
            .before_turn(today, self.pooled_book.as_ref())?;
        if let Some(finalization) = &mut self.replacement_journal.canadian_finalization {
            finalization.retain_closed(&closed);
        }
        if let Some(book) = &mut self.pooled_book {
            book.begin_accounting_date(today)
                .expect("accounting date validated before closing windows");
        }
        Ok(closed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::{currency::Currency, id::EventId, time::Timestamp};
    mod archives;

    fn at(month: u32, day: u32) -> Date {
        Date::from_ymd(2026, month, day).unwrap()
    }
    fn valuation() -> AccountingValuation {
        AccountingValuation::new(Decimal::from(2), Decimal::new(7, 1)).unwrap()
    }
    fn sale(lot: LotId) -> SellLine {
        SellLine {
            lot_id: lot,
            quantity: 3.,
            exact_quantity: Some(Quantity::new(Decimal::from(3))),
            acb_transaction: None,
            unit_proceeds: 50.,
            tax: crate::realization::SoldLotTax {
                symbol: Symbol::new("A"),
                acquired_at: at(1, 1),
                purchased_at: Some(at(1, 1)),
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedSTCGUS,
                us_gain: -30.,
                ca_gain: -30.,
            },
        }
    }

    #[test]
    fn closing_snapshot_sharing_preserves_accounts_and_observes_later_custody_changes() {
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let original = state.account(&account).unwrap().equity.lots[0].id;
        let (other, other_owner) = book.tax_accounts().find(|(id, _)| *id != account).unwrap();
        let other_lot = book.account_positions(other).unwrap().next().unwrap().0;
        let mut windows = Windows::default();
        windows.before_turn(at(5, 1), Some(&book)).unwrap();
        // Multiple independent sales observe identical closing custody, but
        // retain their original dates and must not pool different accounts.
        for day in 1..=20 {
            windows.record_sale(account, owner, &sale(original), at(6, day), valuation());
            windows.record_sale(
                other,
                other_owner,
                &sale(other_lot),
                at(6, day),
                valuation(),
            );
        }
        book.remove_units(account, original, Decimal::from(3))
            .unwrap();
        let before = book.clone();
        let closed = windows.before_turn(at(8, 1), Some(&book)).unwrap();
        assert_eq!(closed.len(), 40);
        for observation in closed {
            let expected = if observation.account == account {
                7
            } else {
                10
            };
            assert_eq!(
                observation.closing_custody,
                ClosingCustody::Observed(Quantity::new(Decimal::from(expected)))
            );
        }
        assert_eq!(book, before);
        windows.record_sale(account, owner, &sale(original), at(8, 1), valuation());
        book.remove_units(account, original, Decimal::from(2))
            .unwrap();
        let next = windows.before_turn(at(10, 1), Some(&book)).unwrap();
        assert_eq!(next.len(), 1);
        assert_eq!(
            next[0].closing_custody,
            ClosingCustody::Observed(Quantity::new(Decimal::from(5)))
        );
    }

    #[test]
    fn closing_snapshot_does_not_equate_same_symbol_with_same_property() {
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let original = state.account(&account).unwrap().equity.lots[0].id;
        let alien = LotId::new();
        book.acquire(
            tax::ca::acb_book::PropertyBinding {
                account,
                lot: alien,
                property: "different-property-with-same-label".into(),
                shares_per_native_unit: Decimal::ONE,
            },
            Symbol::new("A"),
            Decimal::from(2),
            Currency::from_f64(1.),
        )
        .unwrap();
        let mut windows = Windows::default();
        windows.before_turn(at(5, 1), Some(&book)).unwrap();
        windows.record_sale(account, owner, &sale(original), at(6, 1), valuation());
        let closed = windows.before_turn(at(8, 1), Some(&book)).unwrap();
        assert_eq!(closed[0].closing_custody, ClosingCustody::IncompatibleUnits);
        // A retired incompatible holding does not contaminate future custody.
        book.remove_units(account, alien, Decimal::from(2)).unwrap();
        windows.record_sale(account, owner, &sale(original), at(8, 1), valuation());
        let next = windows.before_turn(at(10, 1), Some(&book)).unwrap();
        assert_eq!(
            next[0].closing_custody,
            ClosingCustody::Observed(Quantity::new(Decimal::from(10)))
        );
    }

    #[test]
    fn closing_custody_retains_exact_lots_when_only_the_owner_total_is_representable() {
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let original = state.account(&account).unwrap().equity.lots[0].id;
        let other = book
            .tax_accounts()
            .find(|(id, _)| *id != account)
            .unwrap()
            .0;
        for (target, units) in [
            (account, Decimal::new(6, 26)),
            (other, Decimal::new(4, 26)),
            (account, Decimal::from(800)),
        ] {
            book.acquire(
                tax::ca::acb_book::PropertyBinding {
                    account: target,
                    lot: LotId::new(),
                    property: "A-property".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
                Symbol::new("A"),
                units,
                Currency::from_f64(1.),
            )
            .unwrap();
        }
        assert_eq!(
            book.owner_pool_shares(account, original).unwrap().amount(),
            Decimal::from_str_exact("820.0000000000000000000000001").unwrap()
        );
        let expected: Vec<_> = book
            .account_positions(account)
            .unwrap()
            .map(|(lot, _, units)| ClosingLot {
                lot,
                units: Quantity::new(units),
            })
            .collect();
        assert!(
            tax::arithmetic::exact_nonnegative_total(expected.iter().map(|p| p.units.amount()))
                .is_none()
        );
        let before = book.clone();
        let mut windows = Windows::default();
        windows.before_turn(at(5, 1), Some(&book)).unwrap();
        windows.record_sale(account, owner, &sale(original), at(6, 1), valuation());
        let closed = windows
            .before_turn(at(8, 1), Some(&book))
            .unwrap()
            .remove(0);
        assert_eq!(
            closed.closing_custody,
            ClosingCustody::ObservedLots(expected)
        );
        let envelope = closed.encode(
            EventId::new(),
            Timestamp::from_date(at(8, 1)),
            events::Actor::System(events::SystemActor::InitialPlanIngest),
        );
        assert_eq!(envelope.schema_version, 3);
        assert_eq!(
            CanadianWindowObservation::decode(&envelope).unwrap(),
            closed
        );
        assert_eq!(book, before);
        assert!(
            windows
                .before_turn(at(9, 1), Some(&book))
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn closing_custody_sums_exact_lots_without_iteration_order_rounding() {
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let original = state.account(&account).unwrap().equity.lots[0].id;
        // Acquisitions are exact in this order. Custody iterates by lot ID,
        // where 800 + 6e-26 is not representable, but the final total is.
        for (id, units) in [
            (1, Decimal::new(6, 26)),
            (2, Decimal::new(4, 26)),
            (0, Decimal::from(800)),
        ] {
            book.acquire(
                tax::ca::acb_book::PropertyBinding {
                    account,
                    lot: LotId::from_path_local(0, id),
                    property: "A-property".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
                Symbol::new("A"),
                units,
                Currency::from_f64(1.),
            )
            .unwrap();
        }
        let before = book.clone();
        let mut windows = Windows::default();
        windows.before_turn(at(5, 1), Some(&book)).unwrap();
        windows.record_sale(account, owner, &sale(original), at(6, 1), valuation());
        let closed = windows.before_turn(at(8, 1), Some(&book)).unwrap();
        assert_eq!(closed.len(), 1);
        assert_eq!(
            closed[0].closing_custody,
            ClosingCustody::Observed(Quantity::new(
                Decimal::from_str_exact("810.0000000000000000000000001").unwrap()
            ))
        );
        assert_eq!(book, before);
        assert!(
            windows
                .before_turn(at(9, 1), Some(&book))
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn canadian_window_retains_native_gains_that_later_cost_replay_turns_into_losses() {
        use crate::realization::{LotDecrement, pooled::realize_selected_lots};
        use tax::ca::acb_book::audit::{BasisAddition, Point};
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let lot = state.account(&account).unwrap().equity.lots[0].id;
        let value = AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap();
        let mut journal = ReplacementJournal::default();
        journal
            .canadian_windows
            .before_turn(at(5, 1), Some(&book))
            .unwrap();
        book.begin_accounting_date(at(6, 1)).unwrap();
        let result = realize_selected_lots(
            account,
            &state.account(&account).unwrap().equity,
            &[LotDecrement {
                lot_id: lot,
                shares: 3.,
            }],
            at(6, 1),
            value,
            &mut book,
        )
        .unwrap();
        let source = &result.realization.sells[0];
        assert_eq!(source.tax.us_gain, 0.);
        assert_eq!(source.tax.ca_gain, 72.);
        journal.record(
            account,
            owner,
            &result.realization.sells,
            at(6, 1),
            value,
            1.,
        );
        journal.record(
            account,
            owner,
            &result.realization.sells,
            at(6, 1),
            value,
            1.,
        );
        assert!(journal.sales.is_empty()); // No invented US/legacy loss capacity.
        assert_eq!(journal.canadian_windows.pending.len(), 1);

        // An independently established adjustment effective before this sale.
        // This fixture does NOT infer superficial-loss eligibility or timing.
        let corrections = book
            .revise_basis(BasisAddition {
                id: "established-previous-cost".into(),
                effective: Point::Opening,
                account,
                lot,
                amount: Currency::from_f64(800.),
            })
            .unwrap();
        assert_eq!(corrections.len(), 1);
        assert_eq!(corrections[0].before, Currency::from_f64(72.));
        assert_eq!(corrections[0].after, Currency::from_f64(-48.));
        let closed = journal
            .canadian_windows
            .before_turn(at(8, 1), Some(&book))
            .unwrap();
        assert_eq!(closed.len(), 1);
        assert_eq!(closed[0].source_sale, *source); // Original observation is immutable.
        let accounted = closed[0].accounted_sale(&book).unwrap();
        assert_eq!(accounted.gain, corrections[0].after);
        assert_eq!(accounted.at, at(6, 1));
        assert_eq!(accounted.native_units.amount(), Decimal::from(3));
        assert_eq!(
            closed[0].closing_custody,
            ClosingCustody::Observed(Quantity::new(Decimal::from(7)))
        );
    }

    #[test]
    fn canadian_window_rejects_a_misbound_sale_without_draining_any_windows() {
        use crate::realization::{LotDecrement, pooled::realize_selected_lots};
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let lot = state.account(&account).unwrap().equity.lots[0].id;
        let value = AccountingValuation::new(Decimal::from(2), Decimal::new(7, 1)).unwrap();
        book.begin_accounting_date(at(6, 1)).unwrap();
        let result = realize_selected_lots(
            account,
            &state.account(&account).unwrap().equity,
            &[LotDecrement {
                lot_id: lot,
                shares: 3.,
            }],
            at(6, 1),
            value,
            &mut book,
        )
        .unwrap();
        let mut windows = Windows::default();
        windows.before_turn(at(5, 1), Some(&book)).unwrap();
        windows.record_sale(
            account,
            owner,
            &result.realization.sells[0],
            at(6, 1),
            value,
        );
        // The identity is path-local, so its immutable coordinates AND native
        // proceeds must match, not just its integer operation counter.
        for field in 0..9 {
            let mut bad = windows.clone();
            let pending = &mut bad.pending[0];
            match field {
                0 => pending.account = AccountId::new(),
                1 => pending.member = MemberId::new(),
                2 => pending.disposed_at = at(6, 2),
                3 => pending.source_sale.lot_id = LotId::new(),
                4 => pending.source_sale.exact_quantity = Some(Quantity::new(Decimal::ONE)),
                5 => pending.source_sale.tax.symbol = Symbol::new("B"),
                6 => pending.source_sale.unit_proceeds += 1.,
                7 => {
                    pending.source_valuation =
                        AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap()
                }
                _ => pending.source_sale.acb_transaction = Some(900),
            }
            let before = bad.clone();
            assert!(bad.before_turn(at(8, 1), Some(&book)).is_err());
            assert_eq!(bad, before);
        }
        let closed = windows.before_turn(at(8, 1), Some(&book)).unwrap();
        assert!(closed[0].accounted_sale(&book).is_ok());
        let mut old = closed[0].clone();
        old.source_sale.acb_transaction = None;
        assert!(old.accounted_sale(&book).is_err());
    }

    #[test]
    fn canadian_window_keeps_purchases_after_matching_and_pruning_and_observes_older_custody() {
        let (state, mut book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let original = state.account(&account).unwrap().equity.lots[0].id;
        let mut journal = ReplacementJournal::default();
        journal
            .canadian_windows
            .before_turn(at(5, 1), Some(&book))
            .unwrap();
        let prior_purchase = LotId::new();
        // Earliest acquisition in the sale's window must survive until +30,
        // even after the old replacement-capacity journal prunes it at +31.
        journal.canadian_windows.record_purchase(
            account,
            prior_purchase,
            Symbol::new("A"),
            at(5, 2),
            Decimal::ONE,
        );
        journal.record(account, owner, &[sale(original)], at(6, 1), valuation(), 2.);
        book.remove_units(account, original, Decimal::from(3))
            .unwrap();
        let purchased = LotId::new();
        let (_, basis) = journal.match_bound_acquisition(
            account,
            purchased,
            Symbol::new("A"),
            at(6, 2),
            3.,
            Some(crate::realization::pooled::ReplacementCustody::isolated(
                Decimal::from(3),
            )),
        );
        assert!(basis.us > 0. && basis.ca > 0.);
        assert!(journal.sales.is_empty()); // The new evidence survives this.
        book.acquire(
            tax::ca::acb_book::PropertyBinding {
                account,
                lot: purchased,
                property: "A-property".into(),
                shares_per_native_unit: Decimal::ONE,
            },
            Symbol::new("A"),
            Decimal::from(3),
            Currency::new(Decimal::from(150)),
        )
        .unwrap();
        // Dispose of two replacements inside the window; total acquisitions
        // remain four, while closing custody includes seven older shares.
        book.remove_units(account, purchased, Decimal::from(2))
            .unwrap();
        journal.prune(at(7, 3));
        assert!(journal.acquisitions.is_empty());
        assert!(
            journal
                .canadian_windows
                .before_turn(at(7, 1), Some(&book))
                .unwrap()
                .is_empty()
        );
        let closed = journal
            .canadian_windows
            .before_turn(at(7, 2), Some(&book))
            .unwrap();
        assert_eq!(closed.len(), 1);
        assert_eq!(closed[0].closes_at, at(7, 1));
        assert_eq!(
            closed[0]
                .model_purchases
                .iter()
                .map(|p| p.units.amount())
                .sum::<Decimal>(),
            Decimal::from(4)
        );
        assert_eq!(
            closed[0].closing_custody,
            ClosingCustody::Observed(Quantity::new(Decimal::from(8)))
        );
        assert_eq!(closed[0].source_sale, sale(original));
        assert_eq!(closed[0].source_valuation, valuation());
        assert!(
            journal
                .canadian_windows
                .before_turn(at(8, 1), Some(&book))
                .unwrap()
                .is_empty()
        );
        assert!(journal.canadian_windows.pending.is_empty());
    }

    #[test]
    fn canadian_window_is_end_of_day_once_only_and_later_disposals_cannot_rewrite_it() {
        let (mut state, mut book, account, owner, _) =
            super::super::tests::pooled_replacement_book();
        let lot = state.account(&account).unwrap().equity.lots[0].id;
        state.pooled_book = Some(book.clone());
        state.close_canadian_windows_before_turn(at(6, 1)).unwrap();
        state
            .replacement_journal
            .record(account, owner, &[sale(lot)], at(6, 1), valuation(), 2.);
        assert!(
            state
                .close_canadian_windows_before_turn(at(7, 1))
                .unwrap()
                .is_empty()
        );
        // Closing-day transactions DO affect the eventual closing observation.
        book.remove_units(account, lot, Decimal::from(2)).unwrap();
        state.pooled_book = Some(book.clone());
        let mut log = events::EventLog::in_memory();
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let mut counter = 0;
        crate::runner::close_canadian_windows_before_turn(
            &mut state,
            None,
            &mut crate::runner::EmitCtx {
                log: &mut log,
                t: Timestamp::from_date(at(8, 1)),
                actor: &actor,
                seed: 123,
                event_id_counter: &mut counter,
            },
        );
        // Later sales can empty the account; the recorded July 1 fact is eight.
        book.remove_units(account, lot, Decimal::from(8)).unwrap();
        state.pooled_book = Some(book);
        let envelope = log.iter().next().unwrap();
        assert_eq!(envelope.occurred_at.date(), at(7, 2));
        assert_eq!(envelope.recorded_at.date(), at(8, 1));
        let closed = CanadianWindowObservation::decode(envelope).unwrap();
        assert_eq!(
            closed.closing_custody,
            ClosingCustody::Observed(Quantity::new(Decimal::from(8)))
        );
        assert_eq!(closed.model_observed_from, Some(at(6, 1)));
        assert_eq!(closed.source_valuation, valuation());
        assert!(
            state
                .close_canadian_windows_before_turn(at(8, 1))
                .unwrap()
                .is_empty()
        );
        // Evidence cannot enter either the cash balance or tax-income fold.
        assert!(cashflow::codec::decode(envelope).is_err());
        assert_eq!(log.len(), 1);
        assert_eq!(counter, 1);
    }

    #[test]
    fn canadian_window_crosses_tax_year_without_changing_source_year_or_pricing() {
        let mut windows = Windows::default();
        let at_sale = at(12, 15);
        let next = Date::from_ymd(2027, 2, 1).unwrap();
        windows.before_turn(at_sale, None).unwrap();
        windows.record_sale(
            AccountId::new(),
            MemberId::new(),
            &sale(LotId::new()),
            at_sale,
            valuation(),
        );
        let observed = windows.before_turn(next, None).unwrap().remove(0);
        assert_eq!(observed.disposed_at.year(), 2026);
        assert_eq!(observed.closes_at, Date::from_ymd(2027, 1, 14).unwrap());
        assert_eq!(observed.closing_custody, ClosingCustody::MissingBook);
        assert_eq!(observed.source_valuation, valuation());
        let envelope = observed.encode(
            EventId::new(),
            Timestamp::from_date(next),
            events::Actor::System(events::SystemActor::InitialPlanIngest),
        );
        assert_eq!(
            CanadianWindowObservation::decode(&envelope).unwrap(),
            observed
        );
    }

    #[test]
    fn canadian_window_codec_preserves_old_evidence_without_inventing_a_transaction() {
        let mut windows = Windows::default();
        windows.before_turn(at(6, 1), None).unwrap();
        windows.record_sale(
            AccountId::new(),
            MemberId::new(),
            &sale(LotId::new()),
            at(6, 1),
            valuation(),
        );
        let mut current = windows.before_turn(at(8, 1), None).unwrap().remove(0);
        let old = v1::Observation {
            account: current.account,
            member: current.member,
            disposed_at: current.disposed_at,
            closes_at: current.closes_at,
            source_sale: v1::Sale {
                lot_id: current.source_sale.lot_id,
                quantity: current.source_sale.quantity,
                exact_quantity: current.source_sale.exact_quantity,
                unit_proceeds: current.source_sale.unit_proceeds,
                tax: (&current.source_sale.tax).into(),
            },
            source_valuation: current.source_valuation,
            model_observed_from: current.model_observed_from,
            model_purchases: current.model_purchases.clone(),
            closing_custody: current.closing_custody.clone(),
        };
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let t = Timestamp::from_date(at(8, 1));
        let old_env = events::codec::encode_payload(
            &old,
            VARIANT.into(),
            1,
            EventId::new(),
            t,
            t,
            actor.clone(),
        );
        assert_eq!(
            CanadianWindowObservation::decode(&old_env).unwrap(),
            current
        );
        current.source_sale.acb_transaction = Some(17);
        let mut new_env = current.encode(EventId::new(), t, actor);
        assert_eq!(new_env.schema_version, 2);
        assert_eq!(
            CanadianWindowObservation::decode(&new_env).unwrap(),
            current
        );
        let old_bytes = bincode::serialize(&(
            current.account,
            current.member,
            current.disposed_at,
            current.closes_at,
            (
                current.source_sale.lot_id,
                current.source_sale.quantity,
                current.source_sale.exact_quantity,
                current.source_sale.acb_transaction,
                current.source_sale.unit_proceeds,
                (
                    &current.source_sale.tax.symbol,
                    current.source_sale.tax.acquired_at,
                    current.source_sale.tax.purchased_at,
                    current.source_sale.tax.us_facet,
                    current.source_sale.tax.us_gain,
                    current.source_sale.tax.ca_gain,
                ),
            ),
            current.source_valuation,
            current.model_observed_from,
            &current.model_purchases,
            &current.closing_custody,
        ))
        .unwrap();
        assert_eq!(new_env.payload, old_bytes);
        current.source_sale.tax.us_short_term_loss_as_long_term = 20.;
        let mixed = current.encode(
            EventId::new(),
            t,
            events::Actor::System(events::SystemActor::InitialPlanIngest),
        );
        assert_eq!(mixed.schema_version, 4);
        assert_eq!(CanadianWindowObservation::decode(&mixed).unwrap(), current);
        new_env.schema_version = 999;
        assert!(matches!(
            CanadianWindowObservation::decode(&new_env),
            Err(events::CodecError::UnsupportedSchemaVersion { .. })
        ));
    }

    #[test]
    fn canadian_window_does_not_invent_unobserved_history_or_accept_a_backwards_clock() {
        let mut windows = Windows::default();
        windows.record_sale(
            AccountId::new(),
            MemberId::new(),
            &sale(LotId::new()),
            at(6, 1),
            valuation(),
        );
        let closed = windows.before_turn(at(8, 1), None).unwrap();
        assert_eq!(
            closed[0].closing_custody,
            ClosingCustody::UnobservedClosingDate
        );
        assert_eq!(closed[0].model_observed_from, None);
        let before = windows.clone();
        assert!(windows.before_turn(at(7, 1), None).is_err());
        assert_eq!(windows, before);
    }

    #[test]
    fn canadian_window_runner_and_kernel_close_before_the_new_turn_changes_custody() {
        #[derive(Clone)]
        struct EmptyOnAugust {
            account: AccountId,
        }
        impl crate::Strategy for EmptyOnAugust {
            type PathState = ();
            fn id(&self) -> events::StrategyId {
                events::StrategyId("window-clock-test".into())
            }
            fn init_path<V: crate::StrategyView>(&self, _: &V, _: u64) {}
            fn emits(&self) -> &[crate::action::ActionKind] {
                &[]
            }
            fn act<V: crate::StrategyView>(
                &self,
                view: &V,
                _: &(),
                t: Timestamp,
                _: u64,
            ) -> Vec<crate::Action> {
                assert_eq!(
                    view.portfolio()
                        .state()
                        .pooled_book
                        .as_ref()
                        .unwrap()
                        .accounting_date(),
                    Some(t.date())
                );
                let pending = view
                    .portfolio()
                    .state()
                    .replacement_journal
                    .canadian_windows
                    .pending
                    .len();
                assert_eq!(pending, usize::from(t.date() <= at(7, 1)));
                vec![]
            }
            fn fold_portfolio<V: crate::StrategyView>(
                &self,
                mut state: PortfolioState,
                _: &(),
                _: &[crate::Action],
                _: &V,
                t: Timestamp,
            ) -> PortfolioState {
                if t.date() == at(8, 1) {
                    let book = state.pooled_book.as_mut().unwrap();
                    let account = state.accounts.get_mut(&self.account).unwrap();
                    for lot in &mut account.equity.lots {
                        let units = book.native_position(self.account, lot.id).unwrap().1;
                        book.remove_units(self.account, lot.id, units).unwrap();
                        lot.quantity = 0.;
                    }
                    account.equity.set_value(0.);
                    state.recompute_aggregate_cache();
                }
                state
            }
        }
        let (mut state, book, account, owner, _) = super::super::tests::pooled_replacement_book();
        let lot = state.account(&account).unwrap().equity.lots[0].id;
        let mut prior = events::EventLog::in_memory();
        for (id, owner) in book.tax_accounts() {
            prior
                .append(portfolio::build_account_event(
                    &portfolio::AccountEvent::Opened {
                        id,
                        legal_owners: [owner].into(),
                        tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
                        account_type: domain::AccountType::Taxable,
                        brokerage: None,
                        opened_at: at(1, 1),
                        currency: domain::currency::CurrencyFacet::Usd,
                    },
                    EventId::new(),
                    Timestamp::from_date(at(1, 1)),
                    events::Actor::System(events::SystemActor::InitialPlanIngest),
                ))
                .unwrap();
        }
        state.pooled_book = Some(book);
        state
            .replacement_journal
            .record(account, owner, &[sale(lot)], at(6, 1), valuation(), 2.);
        let turns: Vec<_> = [at(6, 1), at(7, 1), at(8, 1)]
            .into_iter()
            .map(Timestamp::from_date)
            .collect();
        let strategy = EmptyOnAugust { account };
        let full = crate::MCRunner::with_strategy_and_portfolio(
            crate::MockSampler::new(vec![]),
            strategy.clone(),
            turns.clone(),
            state.clone(),
        )
        .run_path(&prior, 17);
        let driver = crate::FrozenDriver {
            seed: 17,
            emissions: vec![vec![]; 3],
            turn_timestamps: turns.clone(),
        };
        let kernel = crate::KernelRunner::new(strategy, turns, state)
            .with_forensic_sells()
            .with_overlay_seams()
            .run_path_with_rewriter(&prior, &driver, &mut crate::IdentityRewriter);
        for result in [&full, &kernel] {
            assert_eq!(
                result
                    .portfolio_state
                    .account(&account)
                    .unwrap()
                    .equity
                    .value(),
                0.
            );
            let evidence: Vec<_> = result
                .log
                .iter()
                .filter_map(|e| CanadianWindowObservation::decode(e).ok())
                .collect();
            assert_eq!(evidence.len(), 1);
            assert_eq!(
                evidence[0].closing_custody,
                ClosingCustody::Observed(Quantity::new(Decimal::from(10)))
            );
        }
    }
}

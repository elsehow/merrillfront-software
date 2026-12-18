//! What is missing of a custody opening's purchase history. A loss sold in
//! the 30 days after the opening may be replaced by a purchase in the 30 days
//! before it (IRC §1091(a); ITA s. 54, "superficial loss"), so the history
//! must say what each of the household's accounts bought of the property
//! then: from an admitted report, or a household declaration that it bought
//! none. Where neither says, the run cannot know whether the loss stands and
//! refuses to publish it. Purchases outside the household, an affiliate's,
//! count only as the household declares them.
use super::AcquisitionHistory;
use chrono::{Datelike, NaiveDate};
use domain::{
    currency::{CAD, Currency},
    id::{AccountId, LotId, MemberId},
    quantity::{Quantity, Share},
    time::Date,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tax::custody::Custody;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "reason", rename_all = "snake_case")]
pub(crate) enum Gap {
    MissingReport,
    StartsAfterRequested,
    EndsBeforeCheckpoint,
    UnmappedInstrument { trade_id: String },
    ConflictingInstrument { trade_id: String },
    UnclassifiedAcquisition { trade_id: String },
    UnresolvedPosition { position_row: usize },
    UnboundOpeningLot { lot: LotId },
    UnreconciledAdjustments { count: usize },
    UnreconciledCorporateActions { count: usize },
    UnreconciledTransfers { count: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ReportCoverage {
    pub(crate) statement_sha256: String,
    pub(crate) positions_sha256: String,
    pub(crate) from: Date,
    pub(crate) through: Date,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct AccountPrefix {
    pub(crate) report: Option<ReportCoverage>,
    pub(crate) gaps: Vec<Gap>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) declarations: Vec<super::declarations::DeclarationReference>,
}

/// What a sale's window asked of the history before the opening, account by
/// account.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct HistoryGaps {
    pub(crate) requested_from: Date,
    pub(crate) through: Date,
    pub(crate) checkpoint: Date,
    pub(crate) accounts: BTreeMap<AccountId, AccountPrefix>,
}

impl HistoryGaps {
    pub(crate) fn complete(&self) -> bool {
        self.accounts.values().all(|p| p.gaps.is_empty())
    }
}

impl AcquisitionHistory {
    /// What each of `custody`'s accounts' history says of its purchases of
    /// `property` from `from` to the opening `checkpoint`, both included.
    pub(crate) fn before_opening(
        &self,
        custody: &Custody,
        property: &str,
        from: Date,
        checkpoint: Date,
    ) -> Result<BTreeMap<AccountId, AccountPrefix>, &'static str> {
        let accounts: Vec<AccountId> = custody
            .tax_accounts()
            .chain(custody.observed_accounts())
            .map(|(id, _)| id)
            .collect();
        let mut prefixes = BTreeMap::new();
        for account in accounts {
            let mut prefix = AccountPrefix {
                report: None,
                gaps: vec![],
                declarations: self.declaration_references(account, property, from, checkpoint)?,
            };
            let covered =
                |first, last| super::declarations::covers(&prefix.declarations, from, first, last);
            let Some(history) = self.0.get(&account) else {
                if !covered(0, from.days_until(&checkpoint)) {
                    prefix.gaps.push(Gap::MissingReport);
                }
                prefixes.insert(account, prefix);
                continue;
            };
            let opening = history.opening();
            if opening.opening_date != checkpoint {
                return Err("reported acquisition checkpoint differs from the opening");
            }
            let coverage = history.coverage();
            prefix.report = Some(ReportCoverage {
                statement_sha256: opening.statement_sha256.clone(),
                positions_sha256: opening.positions_sha256.clone(),
                from: coverage.from_date,
                through: coverage.through_date,
            });
            if coverage.from_date > from
                && !covered(
                    0,
                    from.days_until(&coverage.from_date)
                        .min(from.days_until(&checkpoint) + 1)
                        - 1,
                )
            {
                prefix.gaps.push(Gap::StartsAfterRequested);
            }
            if coverage.through_date < checkpoint
                && !covered(
                    (from.days_until(&coverage.through_date) + 1).max(0),
                    from.days_until(&checkpoint),
                )
            {
                prefix.gaps.push(Gap::EndsBeforeCheckpoint);
            }
            let inventory = history.inventory();
            for purchase in inventory
                .purchases
                .iter()
                .filter(|p| p.purchased_at >= from && p.purchased_at <= checkpoint)
            {
                match super::declarations::bound_property(history, custody, &purchase.security) {
                    Ok(Some(_)) => {}
                    Ok(None) => prefix.gaps.push(Gap::UnmappedInstrument {
                        trade_id: purchase.trade_id.clone(),
                    }),
                    Err(_) => prefix.gaps.push(Gap::ConflictingInstrument {
                        trade_id: purchase.trade_id.clone(),
                    }),
                }
            }
            for purchase in inventory
                .unclassified_acquisitions
                .iter()
                .filter(|p| p.at >= from && p.at <= checkpoint)
            {
                prefix.gaps.push(Gap::UnclassifiedAcquisition {
                    trade_id: purchase.trade_id.clone(),
                });
            }
            for position in inventory
                .unresolved_positions
                .iter()
                .filter(|p| p.purchased_at >= from && p.purchased_at <= checkpoint)
            {
                prefix.gaps.push(Gap::UnresolvedPosition {
                    position_row: position.position_row,
                });
            }
            for lot in &opening.unbound_lots {
                if !custody
                    .property_units(account, *lot)
                    .is_ok_and(|(p, _)| p != property)
                {
                    prefix.gaps.push(Gap::UnboundOpeningLot { lot: *lot });
                }
            }
            let records = history.record_windows();
            let count = |rows: &[portfolio::acquisition_history::record_windows::Record]| {
                rows.iter()
                    .filter(|r| {
                        r.may_overlap(from, checkpoint)
                            && r.may_affect_property(property, |isin| {
                                let mut properties = std::collections::BTreeSet::new();
                                for position in &opening.positions {
                                    let original =
                                        &history.reported_positions()[position.position_row];
                                    if original.security.isin.as_deref() == Some(isin) {
                                        let (bound, _) = custody
                                            .property_units(account, position.lot_id)
                                            .ok()?;
                                        properties.insert(bound.to_owned());
                                    }
                                }
                                Some(properties)
                            })
                    })
                    .count()
            };
            let adjustments = count(&records.adjustments);
            let corporate_actions = count(&records.corporate_actions);
            let transfers = count(&records.transfers);
            if adjustments > 0 {
                prefix
                    .gaps
                    .push(Gap::UnreconciledAdjustments { count: adjustments });
            }
            if corporate_actions > 0 {
                prefix.gaps.push(Gap::UnreconciledCorporateActions {
                    count: corporate_actions,
                });
            }
            if transfers > 0 {
                prefix
                    .gaps
                    .push(Gap::UnreconciledTransfers { count: transfers });
            }
            prefixes.insert(account, prefix);
        }
        Ok(prefixes)
    }
}

/// The custody opening a history is the history of, so a loss sold in the 30
/// days after it can be checked against what the history says.
#[derive(Debug)]
pub(crate) struct Scope {
    pub(crate) custody: Custody,
    pub(crate) checkpoint: Date,
}

/// A loss sold within 30 days after a custody opening that a purchase the
/// history does not report or declare away may replace: whether it stands is
/// unknown, so the run is not published. Amounts are Canadian dollars,
/// diagnostic only: the raw gain, not a denied loss or a tax saving.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct UnknownSale {
    pub(crate) order: u64,
    pub(crate) at: Date,
    pub(crate) member: MemberId,
    pub(crate) account: AccountId,
    pub(crate) lot: LotId,
    pub(crate) native_units: Quantity<Share>,
    pub(crate) proceeds: Currency<CAD>,
    pub(crate) gain: Currency<CAD>,
    pub(crate) property: String,
    pub(crate) gaps: HistoryGaps,
}

fn naive(at: Date) -> NaiveDate {
    NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).expect("valid native date")
}
fn native(at: NaiveDate) -> Date {
    Date::from_ymd(at.year(), at.month(), at.day()).expect("valid calendar date")
}

impl AcquisitionHistory {
    /// Whether a loss sold on `at` of `symbol` stands on a history that says
    /// what every account of the opening bought of its property in the 30
    /// days before it, as far as those days precede the opening. None when
    /// the history is not a custody opening's, the sale is no loss, its
    /// window begins after the opening, or the history is complete.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn unknown_sale(
        &self,
        order: u64,
        member: MemberId,
        account: AccountId,
        sale: &crate::realization::SellLine,
        at: Date,
        cad_to_usd: f64,
    ) -> Result<Option<UnknownSale>, &'static str> {
        let Some(scope) = &self.2 else {
            return Ok(None);
        };
        if sale.tax.us_gain >= 0. && sale.tax.ca_gain >= 0. {
            return Ok(None);
        }
        let (from, through) = tax::replacement_window::Window::STATUTORY.bounds(naive(at))?;
        let (from, through) = (native(from), native(through));
        if from > scope.checkpoint {
            return Ok(None);
        }
        let property = scope
            .custody
            .properties()
            .remove(&sale.tax.symbol)
            .unwrap_or_else(|| sale.tax.symbol.as_str().to_owned());
        let accounts = self.before_opening(&scope.custody, &property, from, scope.checkpoint)?;
        let gaps = HistoryGaps {
            requested_from: from,
            through,
            checkpoint: scope.checkpoint,
            accounts,
        };
        if gaps.complete() {
            return Ok(None);
        }
        use rust_decimal::{Decimal, prelude::FromPrimitive};
        let cents = |value: f64| {
            Currency::new(
                Decimal::from_f64(value)
                    .unwrap_or(Decimal::ZERO)
                    .round_dp(2),
            )
        };
        Ok(Some(UnknownSale {
            order,
            at,
            member,
            account,
            lot: sale.lot_id,
            native_units: sale.native_quantity(),
            proceeds: cents(sale.quantity * sale.unit_proceeds / cad_to_usd),
            gain: cents(sale.tax.ca_gain),
            property,
            gaps,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::realization::{SellLine, SoldLotTax};
    use cashflow::TaxFacet;
    use domain::{AccountType, symbol::Symbol, tax_attribution::TaxAttribution};
    use events::{Actor, EventLog, SystemActor};
    use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
    use rust_decimal::Decimal;
    use std::collections::BTreeSet;
    use tax::custody::PropertyBinding;

    fn day(m: u32, d: u32) -> Date {
        Date::from_ymd(2026, m, d).unwrap()
    }

    /// One taxable account holding ten shares of ABC, opened on 1 October.
    fn opening() -> (EventLog, Custody, AccountId) {
        let (account, owner, lot) = (AccountId::new(), MemberId::new(), LotId::new());
        let at = domain::time::Timestamp::from_date(day(10, 1));
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let mut log = EventLog::in_memory();
        log.append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: day(1, 1),
                currency: domain::currency::CurrencyFacet::Usd,
            },
            domain::id::EventId::new(),
            at,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_trade_event(
            &TradeEvent::OpeningLot {
                account,
                symbol: Symbol::new("ABC"),
                lot_id: lot,
                quantity: Quantity::new(Decimal::TEN),
                us_basis: Currency::new(Decimal::from(1000)),
                ca_cost: Currency::new(Decimal::from(1300)),
                market_unit_price: Currency::new(Decimal::from(90)),
            },
            domain::id::EventId::new(),
            at,
            actor,
        ))
        .unwrap();
        let holdings = portfolio::project_holdings(&log).unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        let custody = Custody::open(
            &accounts,
            &holdings,
            &[PropertyBinding {
                account,
                lot,
                property: "abc".into(),
                shares_per_native_unit: Decimal::ONE,
            }],
        )
        .unwrap();
        (log, custody, account)
    }

    fn loss(on: Date) -> SellLine {
        SellLine {
            lot_id: LotId::new(),
            quantity: 5.,
            exact_quantity: None,
            acb_transaction: None,
            unit_proceeds: 90.,
            tax: SoldLotTax {
                symbol: Symbol::new("ABC"),
                acquired_at: on,
                purchased_at: None,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain: -50.,
                ca_gain: -200.,
                us_short_term_loss_as_long_term: 0.,
            },
        }
    }

    #[test]
    fn a_loss_whose_window_reaches_before_the_opening_needs_its_history() {
        let (_, custody, account) = opening();
        let history = AcquisitionHistory::default().of_opening(custody, day(10, 1));
        let unknown = history
            .unknown_sale(
                0,
                MemberId::new(),
                account,
                &loss(day(10, 20)),
                day(10, 20),
                1.,
            )
            .unwrap()
            .expect("no report says what the account bought in September");
        assert_eq!(unknown.property, "abc");
        assert_eq!(unknown.gaps.requested_from, day(9, 20));
        assert_eq!(
            unknown.gaps.accounts[&account].gaps,
            vec![Gap::MissingReport]
        );
        // A loss sold 31 days after the opening looks back only past it, and
        // a gain is no loss to replace.
        assert!(
            history
                .unknown_sale(
                    1,
                    MemberId::new(),
                    account,
                    &loss(day(11, 1)),
                    day(11, 1),
                    1.
                )
                .unwrap()
                .is_none()
        );
        let mut gain = loss(day(10, 2));
        gain.tax.us_gain = 1.;
        gain.tax.ca_gain = 1.;
        assert!(
            history
                .unknown_sale(2, MemberId::new(), account, &gain, day(10, 2), 1.)
                .unwrap()
                .is_none()
        );
        // Without a custody opening, nothing is asked of the history.
        assert!(
            AcquisitionHistory::default()
                .unknown_sale(
                    3,
                    MemberId::new(),
                    account,
                    &loss(day(10, 2)),
                    day(10, 2),
                    1.
                )
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn a_household_declaration_covers_the_window_it_states() {
        let (log, custody, account) = opening();
        let declared = |from: Date| {
            let mut history = AcquisitionHistory::default();
            history
                .admit_no_acquisitions(
                    super::super::declarations::NoAcquisitionDeclaration::new(
                        account,
                        ["abc".to_owned()].into(),
                        from,
                        day(10, 1),
                        day(10, 1),
                        "a".repeat(64),
                    )
                    .unwrap(),
                    &log,
                    &custody,
                    day(10, 1),
                )
                .unwrap();
            history.of_opening(custody.clone(), day(10, 1))
        };
        let sale = loss(day(10, 15));
        assert!(
            declared(day(9, 15))
                .unknown_sale(0, MemberId::new(), account, &sale, day(10, 15), 1.)
                .unwrap()
                .is_none()
        );
        // A declaration from 16 September leaves the 15th unknown.
        assert!(
            declared(day(9, 16))
                .unknown_sale(0, MemberId::new(), account, &sale, day(10, 15), 1.)
                .unwrap()
                .is_some()
        );
    }
}

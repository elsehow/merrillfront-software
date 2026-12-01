//! Join admitted broker facts BEFORE the checkpoint with model executions AFTER
//! it, including distinct transactions on the checkpoint day. This reports data
//! coverage; it does not establish affiliation, rights or tax eligibility.
use super::AcquisitionHistory;
use domain::{
    id::{AccountId, LotId, MemberId},
    quantity::{Quantity, Share},
    time::Date,
};
use portfolio::acquisition_history::{Security, opening::BoundHistory};
use rust_decimal::Decimal;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb_book::{Book, audit::property_window::PropertyWindow};
use tax::quantity::{ExactQuantity, ExactUnits};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "reason", rename_all = "snake_case")]
pub enum Gap {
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReportCoverage {
    pub statement_sha256: String,
    pub positions_sha256: String,
    pub from: Date,
    pub through: Date,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AccountPrefix {
    pub report: Option<ReportCoverage>,
    pub gaps: Vec<Gap>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub declarations: Vec<super::declarations::DeclarationReference>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReportedAcquisition {
    pub account: AccountId,
    pub member: MemberId,
    pub trade_id: String,
    pub at: Date,
    pub native_units: Quantity<Share>,
    pub property_shares: Quantity<Share>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AcquisitionWindow {
    pub modeled: PropertyWindow,
    pub prefixes: BTreeMap<AccountId, AccountPrefix>,
    pub reported: Vec<ReportedAcquisition>,
}
impl AcquisitionWindow {
    /// None means incomplete in these selected accounts. Some is still NOT
    /// whole-household evidence or a statement about rights/affiliation.
    pub fn acquired_property_shares(&self) -> Result<Option<ExactQuantity<Share>>, &'static str> {
        if self.prefixes.values().any(|p| !p.gaps.is_empty()) {
            return Ok(None);
        }
        self.observed_acquisitions_lower_bound().map(Some)
    }

    /// Known acquisitions remain a lower bound when an earlier report prefix
    /// is missing. This quantity cannot stand in for complete-window evidence.
    pub fn observed_acquisitions_lower_bound(&self) -> Result<ExactQuantity<Share>, &'static str> {
        let mut total = self.modeled.observed_acquired_shares()?.amount();
        for purchase in &self.reported {
            let value = purchase.property_shares.amount();
            if value < Decimal::ZERO {
                return Err("reported acquisition has negative shares");
            }
            total = total.add(&ExactUnits::from_decimal(value));
        }
        Ok(ExactQuantity::new(total))
    }
}

// Resolve broker instrument identity through already-bound original positions,
// including ones completely retired by opening trades. Never use ticker-only
// matching or infer that an unrecognized instrument is unrelated property.
pub(super) fn bound_instrument(
    history: &BoundHistory,
    book: &Book,
    security: &Security,
) -> Result<Option<(LotId, String)>, &'static str> {
    let Some(conid) = security.conid.as_deref().filter(|s| !s.trim().is_empty()) else {
        return Ok(None);
    };
    let mut matched: Option<(LotId, String, Decimal)> = None;
    for position in &history.opening().positions {
        let original = &history.reported_positions()[position.position_row];
        if original.security.conid.as_deref() != Some(conid) {
            continue;
        }
        original
            .security
            .same_reported_instrument(security)
            .map_err(|_| "reported instrument fields conflict")?;
        let (property, scale) = book.property_units(history.opening().account, position.lot_id)?;
        if matched
            .as_ref()
            .is_some_and(|(_, p, s)| p != property || *s != scale)
        {
            return Err("one reported instrument has conflicting property bindings");
        }
        matched = Some((position.lot_id, property.into(), scale));
    }
    Ok(matched.map(|(lot, property, _)| (lot, property)))
}

// Scope an unreconciled action only through the original adopted position
// bindings. Property names are user-declared equivalence groups: an `isin:`
// prefix alone does not prove the group excludes a different security.
fn record_may_affect(
    record: &portfolio::acquisition_history::record_windows::Record,
    history: &BoundHistory,
    book: &Book,
    property: &str,
) -> bool {
    record.may_affect_property(property, |isin| {
        let mut properties = BTreeSet::new();
        for position in &history.opening().positions {
            let original = &history.reported_positions()[position.position_row];
            if original.security.isin.as_deref() == Some(isin) {
                let (bound, _) = book
                    .property_units(history.opening().account, position.lot_id)
                    .ok()?;
                properties.insert(bound.to_owned());
            }
        }
        // Empty or unknown bindings retain the unresolved record.
        Some(properties)
    })
}

impl AcquisitionHistory {
    /// One source-bound acquisition query. Reports are retained adopted facts;
    /// candidate/model purchases are new executions and never imported again.
    /// The report must cover the pre-checkpoint part of the starting day as well
    /// as any earlier requested dates. A report/checkpoint gap remains explicit.
    pub fn observe_property_acquisitions(
        &self,
        book: &Book,
        source_transaction: u64,
        accounts: &BTreeSet<AccountId>,
        from: Date,
        through: Date,
    ) -> Result<AcquisitionWindow, &'static str> {
        let modeled = book.observe_property_window(source_transaction, accounts, from, through)?;
        let mut result = AcquisitionWindow {
            modeled,
            prefixes: BTreeMap::new(),
            reported: vec![],
        };
        if result.modeled.covers_requested_history() {
            return Ok(result);
        }
        let checkpoint = result.modeled.checkpoint_date;
        for account in accounts {
            let mut prefix = AccountPrefix {
                report: None,
                gaps: vec![],
                declarations: self.declaration_references(
                    *account,
                    &result.modeled.property,
                    from,
                    checkpoint,
                )?,
            };
            let covered =
                |first, last| super::declarations::covers(&prefix.declarations, from, first, last);
            let Some(history) = self.0.get(account) else {
                if !covered(0, from.days_until(&checkpoint)) {
                    prefix.gaps.push(Gap::MissingReport);
                }
                result.prefixes.insert(*account, prefix);
                continue;
            };
            let opening = history.opening();
            if opening.opening_date != checkpoint {
                return Err("reported acquisition checkpoint differs from executed history");
            }
            for position in &opening.positions {
                let original = &history.reported_positions()[position.position_row];
                let (symbol, units) = book.checkpoint_native_position(*account, position.lot_id)?;
                if Some(symbol.as_str()) != original.security.symbol.as_deref()
                    || units != original.remaining_quantity
                {
                    return Err(
                        "reported acquisition source differs from accounted checkpoint custody",
                    );
                }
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
                match bound_instrument(history, book, &purchase.security) {
                    Ok(Some((lot, property))) if property == result.modeled.property => {
                        result.reported.push(ReportedAcquisition {
                            account: *account,
                            member: book.checkpoint_custody_owner(*account)?,
                            trade_id: purchase.trade_id.clone(),
                            at: purchase.purchased_at,
                            native_units: Quantity::new(purchase.original_quantity),
                            property_shares: book.historical_property_shares(
                                *account,
                                lot,
                                purchase.original_quantity,
                            )?,
                        })
                    }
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
                if !book
                    .property_units(*account, *lot)
                    .is_ok_and(|(p, _)| p != result.modeled.property)
                {
                    prefix.gaps.push(Gap::UnboundOpeningLot { lot: *lot });
                }
            }
            let records = history.record_windows();
            let count = |rows: &[portfolio::acquisition_history::record_windows::Record]| {
                rows.iter()
                    .filter(|r| {
                        r.may_overlap(from, checkpoint)
                            && record_may_affect(r, history, book, &result.modeled.property)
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
            result.prefixes.insert(*account, prefix);
        }
        result.acquired_property_shares()?;
        Ok(result)
    }
}

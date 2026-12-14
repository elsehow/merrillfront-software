//! Bind reported positions to one adopted native opening book. This does not
//! interpret missing executions as available replacement capacity.
use super::Report;
use crate::{AccountProjection, OpeningLotSourcesProjection, TradeEvent};
use domain::{
    id::{AccountId, LotId},
    time::Date,
};
use events::EventLog;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize, PartialEq)]
pub struct BoundPosition {
    pub lot_id: LotId,
    pub position_row: usize,
    pub purchase_trade_id: Option<String>,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct BoundOpening {
    pub account: AccountId,
    pub positions_sha256: String,
    pub statement_sha256: String,
    pub opening_date: Date,
    pub observed_through: Date,
    pub positions: Vec<BoundPosition>,
    /// Includes synthetic cash and any other unsourced lots. No assumption
    /// about their acquisition history follows from binding reported positions.
    pub unbound_lots: Vec<LotId>,
}

/// Immutable original evidence. Only the report-to-adopted-log admission can
/// construct this value; proposed trades must carry it unchanged. In particular,
/// the inventory's unknown replacement capacity is not a zero or a share count.
#[derive(Debug, Serialize, PartialEq)]
pub struct BoundHistory {
    opening: BoundOpening,
    inventory: super::Inventory,
    coverage: super::Coverage,
    reported_positions: Vec<super::Position>,
    record_windows: super::record_windows::RecordWindows,
}

impl BoundHistory {
    pub fn opening(&self) -> &BoundOpening {
        &self.opening
    }
    pub fn inventory(&self) -> &super::Inventory {
        &self.inventory
    }
    pub fn coverage(&self) -> &super::Coverage {
        &self.coverage
    }
    pub fn reported_positions(&self) -> &[super::Position] {
        &self.reported_positions
    }
    pub fn record_windows(&self) -> &super::record_windows::RecordWindows {
        &self.record_windows
    }
}

impl Report {
    pub fn bind_history(&self, log: &EventLog, opening_date: Date) -> Result<BoundHistory, String> {
        let inventory = self.reconcile()?;
        let record_windows = self.record_windows(&inventory);
        Ok(BoundHistory {
            opening: self.bind_opening(log, opening_date)?,
            inventory,
            record_windows,
            coverage: self.coverage.clone(),
            reported_positions: self.open_positions.clone(),
        })
    }
    /// Match the immutable CSV row identities, exact quantities and separate
    /// acquisition/holding dates. Candidate executions are not adopted facts.
    /// The caller still owns source authentication and household account scope.
    pub fn bind_opening(&self, log: &EventLog, opening_date: Date) -> Result<BoundOpening, String> {
        let inventory = self.reconcile()?;
        if opening_date < self.coverage.through_date
            || log
                .iter()
                .any(|e| e.variant.starts_with("OpeningExecution::"))
        {
            return Err("history requires an adopted opening at or after its report date".into());
        }
        let sources =
            events::project(log, &OpeningLotSourcesProjection, None).map_err(|e| e.to_string())?;
        let accounts: BTreeSet<_> = sources
            .iter()
            .filter(|(_, source)| source.positions_sha256 == self.source.positions_sha256)
            .map(|((account, _), _)| *account)
            .collect();
        if accounts.len() != 1 {
            return Err("reported positions must identify exactly one native account".into());
        }
        let account = *accounts.first().unwrap();
        let structure =
            events::project(log, &AccountProjection, None).map_err(|e| e.to_string())?;
        if !structure.contains_key(&account) {
            return Err("reported account has no native opening structure".into());
        }
        let holdings = crate::project_holdings(log).map_err(|e| e.to_string())?;
        let native = holdings
            .per_account
            .get(&account)
            .ok_or("reported account has no native holdings")?;
        let execution_by_row: BTreeMap<_, _> = inventory
            .purchases
            .iter()
            .flat_map(|purchase| {
                purchase
                    .position_rows
                    .iter()
                    .map(|row| (*row, purchase.trade_id.clone()))
            })
            .collect();
        let mut seen = BTreeSet::new();
        let mut positions = Vec::new();
        let mut unbound_lots = Vec::new();
        for lot in &native.lots {
            let Some(source) = sources.get(&(account, lot.id)) else {
                unbound_lots.push(lot.id);
                continue;
            };
            let position = self
                .open_positions
                .get(source.position_row)
                .ok_or("native source row is absent from reported positions")?;
            if source.positions_sha256 != self.source.positions_sha256
                || !seen.insert(source.position_row)
                || position.security.symbol.as_deref() != Some(lot.symbol.as_str())
                || position.remaining_quantity != lot.quantity.amount()
                || position.purchased_at
                    != lot
                        .purchased_at
                        .ok_or("native actual acquisition date missing")?
                || position.holding_period_start != lot.acquired_at
                || position.originating_transaction_id != source.originating_transaction_id
                || position.originating_order_id != source.originating_order_id
            {
                return Err(
                    "native opening lot differs from its reported acquisition evidence".into(),
                );
            }
            positions.push(BoundPosition {
                lot_id: lot.id,
                position_row: source.position_row,
                purchase_trade_id: execution_by_row.get(&source.position_row).cloned(),
            });
        }
        if seen.len() != self.open_positions.len()
            || sources.keys().filter(|(id, _)| *id == account).count() != positions.len()
        {
            return Err(
                "native opening does not retain every reported position exactly once".into(),
            );
        }
        for env in log
            .iter()
            .filter(|e| e.variant == "TradeEvent::OpeningLotSource")
        {
            if let TradeEvent::OpeningLotSource { account: id, .. } =
                crate::codec::trade::decode(env).map_err(|e| e.to_string())?
                && id == account
                && env.occurred_at.date() != opening_date
            {
                return Err("native lot-source opening epoch differs".into());
            }
        }
        positions.sort_by_key(|p| p.position_row);
        Ok(BoundOpening {
            account,
            positions_sha256: self.source.positions_sha256.clone(),
            statement_sha256: self.source.statement_sha256.clone(),
            opening_date,
            observed_through: self.coverage.through_date,
            positions,
            unbound_lots,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccountEvent, build_account_event, build_trade_event, events::ReportedLotSource};
    use domain::{
        AccountType,
        currency::{Currency, CurrencyFacet},
        id::{EventId, MemberId},
        quantity::Quantity,
        symbol::Symbol,
        tax_attribution::TaxAttribution,
        time::Timestamp,
    };
    use events::{Actor, SystemActor};
    use rust_decimal::Decimal;

    fn report() -> Report {
        serde_json::from_value(super::super::tests::fixture()).unwrap()
    }
    fn at() -> Date {
        Date::from_ymd(2026, 10, 5).unwrap()
    }
    fn book(report: &Report) -> EventLog {
        let mut log = EventLog::in_memory();
        let account = AccountId::new();
        let member = MemberId::new();
        let at = Timestamp::from_date(at());
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        for event in [
            AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: at.date(),
                currency: CurrencyFacet::Usd,
            },
            AccountEvent::Contributed {
                id: account,
                amount: Currency::new(Decimal::from(1000)),
                source: None,
            },
        ] {
            log.append(build_account_event(
                &event,
                EventId::new(),
                at,
                actor.clone(),
            ))
            .unwrap();
        }
        for position in &report.open_positions {
            let lot_id = LotId::new();
            let buy = TradeEvent::Buy {
                account,
                lot_id,
                symbol: Symbol::new(position.security.symbol.clone().unwrap()),
                quantity: Quantity::new(position.remaining_quantity),
                unit_cost: Currency::new(Decimal::ONE),
                ca_cost: crate::units::reference_cad_cost(Currency::new(
                    position.remaining_quantity,
                )),
            };
            log.append(build_trade_event(
                &buy,
                EventId::new(),
                Timestamp::from_date(position.holding_period_start),
                actor.clone(),
            ))
            .unwrap();
            for event in [
                TradeEvent::OpeningLotAcquisition {
                    account,
                    lot_id,
                    purchased_at: Some(position.purchased_at),
                },
                TradeEvent::OpeningLotSource {
                    account,
                    lot_id,
                    source: ReportedLotSource {
                        positions_sha256: report.source.positions_sha256.clone(),
                        position_row: position.position_row,
                        originating_transaction_id: position.originating_transaction_id.clone(),
                        originating_order_id: position.originating_order_id.clone(),
                    },
                },
            ] {
                log.append(build_trade_event(&event, EventId::new(), at, actor.clone()))
                    .unwrap();
            }
        }
        log
    }
    #[test]
    fn exact_source_rows_bind_split_survivors_to_one_original_execution() {
        let report = report();
        let log = book(&report);
        let bound = report.bind_opening(&log, at()).unwrap();
        assert_eq!(bound.positions.len(), 2);
        assert_ne!(bound.positions[0].lot_id, bound.positions[1].lot_id);
        assert!(
            bound
                .positions
                .iter()
                .all(|p| p.purchase_trade_id.as_deref() == Some("execution"))
        );
        assert_eq!(bound.observed_through, Date::from_ymd(2026, 10, 2).unwrap());
        assert_eq!(bound.opening_date, at());
        assert!(bound.unbound_lots.is_empty());
    }
    #[test]
    fn altered_source_quantities_dates_or_account_scope_cannot_bind() {
        let original = report();
        let log = book(&original);
        for field in ["quantity", "holding", "purchase", "source", "origin"] {
            let mut changed = report();
            match field {
                "quantity" => changed.open_positions[0].remaining_quantity += Decimal::ONE,
                "holding" => changed.open_positions[0].holding_period_start = at(),
                "purchase" => {
                    changed.open_positions[0].purchased_at = Date::from_ymd(2026, 1, 3).unwrap()
                }
                "source" => changed.source.positions_sha256 = "c".repeat(64),
                _ => changed.open_positions[0].originating_order_id = Some("changed".into()),
            }
            assert!(changed.bind_opening(&log, at()).is_err(), "{field}");
        }
        let mut two = book(&original);
        for env in log.iter() {
            two.append(env.clone()).unwrap();
        }
        assert!(original.bind_opening(&two, at()).is_err());
        assert!(
            original
                .bind_opening(&log, Date::from_ymd(2026, 10, 1).unwrap())
                .is_err()
        );
    }
    #[test]
    fn candidate_annotations_and_reused_source_rows_are_not_adopted_history() {
        let original = report();
        let mut log = book(&original);
        let mut candidate = log.iter().next().unwrap().clone();
        candidate.id = EventId::new();
        candidate.variant = "OpeningExecution::Purchase".into();
        log.append(candidate).unwrap();
        assert!(original.bind_opening(&log, at()).is_err());
        let mut changed = report();
        changed.open_positions[1].position_row = 0;
        assert!(changed.bind_opening(&book(&changed), at()).is_err());
    }
}

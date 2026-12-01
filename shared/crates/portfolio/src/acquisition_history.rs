//! Native reconciliation of broker execution and surviving-position evidence.
//! This joins facts, not tax eligibility: remaining shares never establish
//! unused replacement capacity, and one reported account is not a household.
use domain::time::Date;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub mod closed_lots;
pub mod opening;
pub mod record_windows;
pub mod wash_evidence;

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq)]
pub struct Security {
    pub symbol: Option<String>,
    pub conid: Option<String>,
    pub isin: Option<String>,
    pub cusip: Option<String>,
    #[serde(rename = "assetCategory")]
    pub asset_category: Option<String>,
    pub currency: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct Source {
    pub format: String,
    pub statement_sha256: String,
    pub positions_sha256: String,
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Clone)]
pub struct Coverage {
    pub account_id: String,
    pub base_currency: String,
    pub from_date: Date,
    pub through_date: Date,
    pub scope: String,
}

#[derive(Debug, Deserialize)]
pub struct Execution {
    pub source_row: usize,
    pub trade_id: String,
    pub transaction_id: Option<String>,
    pub order_id: Option<String>,
    pub security: Security,
    pub trade_date: Date,
    /// Flex report-local clock, when supplied. Never interpreted as UTC.
    #[serde(default)]
    pub date_time: Option<String>,
    #[serde(with = "domain::decimal_serde")]
    pub signed_quantity: Decimal,
    pub open_close: Option<String>,
    pub buy_sell: Option<String>,
}

#[derive(Debug, Deserialize, PartialEq, Clone, Serialize)]
pub struct Position {
    pub position_row: usize,
    pub security: Security,
    #[serde(with = "domain::decimal_serde")]
    pub remaining_quantity: Decimal,
    pub purchased_at: Date,
    pub holding_period_start: Date,
    pub originating_transaction_id: Option<String>,
    pub originating_order_id: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct Report {
    pub schema_version: u32,
    pub source: Source,
    pub coverage: Coverage,
    pub executions: Vec<Execution>,
    pub open_positions: Vec<Position>,
    pub trade_adjustments: Vec<serde_json::Value>,
    pub corporate_actions: Vec<serde_json::Value>,
    pub transfers: Vec<serde_json::Value>,
    pub cash_transactions: Vec<serde_json::Value>,
    pub reconciliation: serde_json::Value,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Purchase {
    pub source_row: usize,
    pub trade_id: String,
    pub transaction_id: Option<String>,
    pub security: Security,
    pub purchased_at: Date,
    /// HH:MM:SS in the report's clock. None also covers date-only evidence.
    pub reported_local_time: Option<String>,
    #[serde(with = "domain::decimal_serde")]
    pub original_quantity: Decimal,
    #[serde(with = "domain::decimal_serde")]
    pub linked_remaining_quantity: Decimal,
    pub position_rows: Vec<usize>,
}

/// Positive execution not classified as a supported opening stock purchase.
/// Retain it so a downstream history query cannot interpret its omission as
/// zero acquisitions. Its legal/position effect is deliberately unresolved.
#[derive(Debug, Serialize, PartialEq)]
pub struct UnclassifiedAcquisition {
    pub source_row: usize,
    pub trade_id: String,
    pub security: Security,
    pub at: Date,
    #[serde(with = "domain::decimal_serde")]
    pub quantity: Decimal,
}

/// Groups are chronologically ordered within this report. IDs WITHIN a group
/// have no established execution order; row order and lexical ID order are not
/// a substitute for broker chronology. A date with any missing clock evidence
/// stays one group rather than placing the unknown executions at midnight.
#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct PurchaseOrderGroup {
    pub purchased_at: Date,
    pub reported_local_time: Option<String>,
    pub unordered_trade_ids: Vec<String>,
}

/// A timestamp in the report's own clock, with missing time left explicit.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ReportedDateTime {
    pub date: Date,
    pub local_time: Option<String>,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum UnresolvedReason {
    MissingTransactionIdentity,
    ExecutionOutsideReportOrMissing,
    AmbiguousTransactionIdentity,
    NotSupportedOpeningPurchase,
    MissingSecurityIdentity,
    ConflictingSecurityIdentity,
    ConflictingOrderIdentity,
    ConflictingPurchaseDate,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Unresolved {
    pub position_row: usize,
    pub purchased_at: Date,
    pub predates_report: bool,
    pub reason: UnresolvedReason,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Inventory {
    pub purchases: Vec<Purchase>,
    pub unclassified_acquisitions: Vec<UnclassifiedAcquisition>,
    pub purchase_chronology: Vec<PurchaseOrderGroup>,
    pub reported_wash_adjustments: wash_evidence::Evidence,
    pub reported_closed_lots: closed_lots::Evidence,
    pub unresolved_positions: Vec<Unresolved>,
    /// Deliberately unknown, including when every position has an exact join.
    pub replacement_capacity: Option<Decimal>,
    pub household_history_complete: bool,
    pub adjustment_records: usize,
    pub corporate_action_records: usize,
    pub transfer_records: usize,
    pub cash_records: usize,
}

fn present(value: &Option<String>) -> Option<&str> {
    value.as_deref().filter(|s| !s.trim().is_empty())
}

impl Security {
    /// Same reported broker instrument, not legal identical-property status.
    /// A symbol alone is insufficient; conflicting supplied fields fail.
    pub fn same_reported_instrument(&self, other: &Self) -> Result<(), UnresolvedReason> {
        use UnresolvedReason::*;
        let (Some(a), Some(b)) = (present(&self.conid), present(&other.conid)) else {
            return Err(MissingSecurityIdentity);
        };
        if a != b
            || self.asset_category != other.asset_category
            || self.currency != other.currency
            || [&self.isin, &self.cusip, &self.symbol]
                .into_iter()
                .zip([&other.isin, &other.cusip, &other.symbol])
                .any(|(x, y)| matches!((present(x),present(y)), (Some(x),Some(y)) if x != y))
        {
            return Err(ConflictingSecurityIdentity);
        }
        Ok(())
    }
}

fn opening_purchase(execution: &Execution) -> bool {
    execution.signed_quantity > Decimal::ZERO
        && execution.buy_sell.as_deref() == Some("BUY")
        && execution.open_close.as_deref() == Some("O")
        && execution.security.asset_category.as_deref() == Some("STK")
        && execution.security.currency.as_deref() == Some("USD")
}

fn reported_time(execution: &Execution) -> Result<Option<String>, &'static str> {
    let Some(raw) = execution.date_time.as_deref() else {
        return Ok(None);
    };
    let parsed = parse_reported_datetime(raw)?;
    if parsed.date != execution.trade_date {
        return Err("execution timestamp differs from trade date");
    }
    Ok(parsed.local_time)
}

fn parse_reported_datetime(raw: &str) -> Result<ReportedDateTime, &'static str> {
    // The importer accepts the canonical YYYYMMDD[;HHMMSS] Flex format. Do
    // not silently truncate malformed timestamps, invent midnight or attach
    // a timezone the source did not supply.
    let b = raw.as_bytes();
    if !matches!(b.len(), 8 | 15)
        || !b[..8].iter().all(u8::is_ascii_digit)
        || (b.len() == 15 && (b[8] != b';' || !b[9..].iter().all(u8::is_ascii_digit)))
    {
        return Err("unsupported execution timestamp evidence");
    }
    let date = Date::from_ymd(
        raw[..4].parse().unwrap(),
        raw[4..6].parse().unwrap(),
        raw[6..8].parse().unwrap(),
    )
    .map_err(|_| "invalid execution timestamp date")?;
    if b.len() == 8 {
        return Ok(ReportedDateTime {
            date,
            local_time: None,
        });
    }
    let hour: u8 = raw[9..11].parse().unwrap();
    let minute: u8 = raw[11..13].parse().unwrap();
    let second: u8 = raw[13..15].parse().unwrap();
    if hour > 23 || minute > 59 || second > 59 {
        return Err("invalid execution clock evidence");
    }
    Ok(ReportedDateTime {
        date,
        local_time: Some(format!("{hour:02}:{minute:02}:{second:02}")),
    })
}

fn purchase_chronology(purchases: &[Purchase]) -> Vec<PurchaseOrderGroup> {
    let mut dates: BTreeMap<Date, Vec<&Purchase>> = BTreeMap::new();
    for purchase in purchases {
        dates
            .entry(purchase.purchased_at)
            .or_default()
            .push(purchase);
    }
    let mut chronology = Vec::new();
    for (purchased_at, purchases) in dates {
        let clocks_known = purchases.iter().all(|p| p.reported_local_time.is_some());
        let mut groups: BTreeMap<Option<String>, Vec<String>> = BTreeMap::new();
        for purchase in purchases {
            let clock = if clocks_known {
                purchase.reported_local_time.clone()
            } else {
                None
            };
            groups
                .entry(clock)
                .or_default()
                .push(purchase.trade_id.clone());
        }
        for (reported_local_time, mut unordered_trade_ids) in groups {
            unordered_trade_ids.sort(); // Stable representation, explicitly NOT execution order.
            chronology.push(PurchaseOrderGroup {
                purchased_at,
                reported_local_time,
                unordered_trade_ids,
            });
        }
    }
    chronology
}

impl Report {
    /// The caller must separately bind these derivative bytes to the verified
    /// importer and source bundle. Hash labels alone are not authentication.
    pub fn reconcile(&self) -> Result<Inventory, &'static str> {
        let hash = |s: &str| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit());
        if self.schema_version != 1
            || self.source.format != "ibkr-flex-xml"
            || !hash(&self.source.statement_sha256)
            || !hash(&self.source.positions_sha256)
            || self.coverage.account_id.trim().is_empty()
            || self.coverage.scope != "reported_account_only"
            || self.coverage.base_currency != "USD"
            || self.coverage.from_date > self.coverage.through_date
            || self.reconciliation
                != serde_json::json!({"status":"not_reconciled", "replacement_capacity":null})
        {
            return Err("unsupported acquisition evidence contract");
        }
        let mut trade_ids = BTreeSet::new();
        let mut source_rows = BTreeSet::new();
        let mut transactions: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        let mut purchases = Vec::new();
        let mut unclassified_acquisitions = Vec::new();
        let mut purchase_indices = BTreeMap::new();
        for (index, execution) in self.executions.iter().enumerate() {
            let reported_local_time = reported_time(execution)?;
            if execution.trade_id.trim().is_empty()
                || !trade_ids.insert(&execution.trade_id)
                || !source_rows.insert(execution.source_row)
                || execution.trade_date < self.coverage.from_date
                || execution.trade_date > self.coverage.through_date
                || execution.signed_quantity == Decimal::ZERO
            {
                return Err("duplicate, empty or misdated execution evidence");
            }
            if let Some(id) = present(&execution.transaction_id) {
                transactions.entry(id).or_default().push(index);
            }
            if opening_purchase(execution) {
                purchase_indices.insert(index, purchases.len());
                purchases.push(Purchase {
                    source_row: execution.source_row,
                    trade_id: execution.trade_id.clone(),
                    transaction_id: execution.transaction_id.clone(),
                    security: execution.security.clone(),
                    purchased_at: execution.trade_date,
                    reported_local_time,
                    original_quantity: execution.signed_quantity,
                    linked_remaining_quantity: Decimal::ZERO,
                    position_rows: Vec::new(),
                });
            } else if execution.signed_quantity > Decimal::ZERO {
                unclassified_acquisitions.push(UnclassifiedAcquisition {
                    source_row: execution.source_row,
                    trade_id: execution.trade_id.clone(),
                    security: execution.security.clone(),
                    at: execution.trade_date,
                    quantity: execution.signed_quantity,
                });
            }
        }
        let mut unresolved_positions = Vec::new();
        for (index, position) in self.open_positions.iter().enumerate() {
            if position.position_row != index
                || position.remaining_quantity <= Decimal::ZERO
                || position.purchased_at > self.coverage.through_date
                || position.holding_period_start > self.coverage.through_date
            {
                return Err("invalid surviving-position evidence");
            }
            let linked = self.link(position, &transactions);
            match linked {
                Ok(execution_index) => {
                    let purchase = &mut purchases[purchase_indices[&execution_index]];
                    purchase.linked_remaining_quantity = purchase
                        .linked_remaining_quantity
                        .checked_add(position.remaining_quantity)
                        .ok_or("surviving purchase quantity overflow")?;
                    if purchase.linked_remaining_quantity > purchase.original_quantity {
                        return Err(
                            "linked positions exceed original purchase; adjustments need reconciliation",
                        );
                    }
                    purchase.position_rows.push(index);
                }
                Err(reason) => unresolved_positions.push(Unresolved {
                    position_row: index,
                    purchased_at: position.purchased_at,
                    predates_report: position.purchased_at < self.coverage.from_date,
                    reason,
                }),
            }
        }
        Ok(Inventory {
            purchase_chronology: purchase_chronology(&purchases),
            reported_wash_adjustments: wash_evidence::reconcile(self),
            reported_closed_lots: closed_lots::reconcile(self, &purchases),
            purchases,
            unclassified_acquisitions,
            unresolved_positions,
            replacement_capacity: None,
            household_history_complete: false,
            adjustment_records: self.trade_adjustments.len(),
            corporate_action_records: self.corporate_actions.len(),
            transfer_records: self.transfers.len(),
            cash_records: self.cash_transactions.len(),
        })
    }

    fn link(
        &self,
        position: &Position,
        transactions: &BTreeMap<&str, Vec<usize>>,
    ) -> Result<usize, UnresolvedReason> {
        use UnresolvedReason::*;
        let id = present(&position.originating_transaction_id).ok_or(MissingTransactionIdentity)?;
        let indices = transactions
            .get(id)
            .ok_or(ExecutionOutsideReportOrMissing)?;
        if indices.len() != 1 {
            return Err(AmbiguousTransactionIdentity);
        }
        let index = indices[0];
        let execution = &self.executions[index];
        if !opening_purchase(execution) {
            return Err(NotSupportedOpeningPurchase);
        }
        position
            .security
            .same_reported_instrument(&execution.security)?;
        if matches!((present(&position.originating_order_id),present(&execution.order_id)),
            (Some(x),Some(y)) if x != y)
        {
            return Err(ConflictingOrderIdentity);
        }
        if position.purchased_at != execution.trade_date {
            return Err(ConflictingPurchaseDate);
        }
        Ok(index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    pub(super) fn fixture() -> Value {
        let security = json!({"symbol":"VT","conid":"123","isin":"ISIN",
            "cusip":"CUSIP","assetCategory":"STK","currency":"USD"});
        json!({"schema_version":1,"source":{"format":"ibkr-flex-xml",
            "statement_sha256":"a".repeat(64),"positions_sha256":"b".repeat(64)},
            "coverage":{"account_id":"synthetic","base_currency":"USD",
                "from_date":"2026-01-01","through_date":"2026-10-02","scope":"reported_account_only"},
            "executions":[{"source_row":0,"trade_id":"execution","transaction_id":"transaction",
                "order_id":"order","security":security,"trade_date":"2026-01-02",
                "signed_quantity":"12.125","open_close":"O","buy_sell":"BUY"}],
            "open_positions":[{"position_row":0,"security":security,"remaining_quantity":"3.1",
                "purchased_at":"2026-01-02","holding_period_start":"2020-01-02",
                "originating_transaction_id":"transaction","originating_order_id":"order"},
                {"position_row":1,"security":security,"remaining_quantity":"6.9",
                "purchased_at":"2026-01-02","holding_period_start":"2021-01-02",
                "originating_transaction_id":"transaction","originating_order_id":"order"}],
            "trade_adjustments":[{}],"corporate_actions":[{}],"transfers":[{}],"cash_transactions":[{}],
            "reconciliation":{"status":"not_reconciled","replacement_capacity":null}})
    }
    fn inventory(value: Value) -> Result<Inventory, &'static str> {
        serde_json::from_value::<Report>(value).unwrap().reconcile()
    }
    #[test]
    fn partial_lots_join_once_without_claiming_capacity_or_coverage() {
        let result = inventory(fixture()).unwrap();
        assert!(result.unresolved_positions.is_empty());
        assert_eq!(result.purchases.len(), 1);
        let p = &result.purchases[0];
        assert_eq!(p.original_quantity, Decimal::new(12125, 3));
        assert_eq!(p.linked_remaining_quantity, Decimal::from(10));
        assert_eq!(p.position_rows, vec![0, 1]);
        assert_eq!(result.replacement_capacity, None);
        assert!(!result.household_history_complete);
        assert_eq!(result.adjustment_records, 1);
        assert_eq!(result.cash_records, 1); // A distribution isn't another buy.
        let mut closed = fixture();
        closed["open_positions"] = json!([]);
        let result = inventory(closed).unwrap();
        assert_eq!(
            result.purchases[0].original_quantity,
            Decimal::new(12125, 3)
        );
        assert_eq!(result.purchases[0].linked_remaining_quantity, Decimal::ZERO);
        assert_eq!(result.replacement_capacity, None);
    }

    fn two_purchases() -> Value {
        let mut report = fixture();
        report["executions"][0]["trade_id"] = json!("a-late");
        report["executions"][0]["date_time"] = json!("20260102;150001");
        let mut early = report["executions"][0].clone();
        early["source_row"] = json!(1);
        early["trade_id"] = json!("z-early");
        early["transaction_id"] = json!("early-transaction");
        early["date_time"] = json!("20260102;090003");
        report["executions"].as_array_mut().unwrap().push(early);
        report
    }

    #[test]
    fn purchase_chronology_uses_report_clock_not_row_or_identifier_order() {
        let mut report = two_purchases();
        let result = inventory(report.clone()).unwrap();
        assert_eq!(
            result.purchases[0].reported_local_time.as_deref(),
            Some("15:00:01")
        );
        assert_eq!(
            result.purchase_chronology,
            vec![
                PurchaseOrderGroup {
                    purchased_at: Date::from_ymd(2026, 1, 2).unwrap(),
                    reported_local_time: Some("09:00:03".into()),
                    unordered_trade_ids: vec!["z-early".into()]
                },
                PurchaseOrderGroup {
                    purchased_at: Date::from_ymd(2026, 1, 2).unwrap(),
                    reported_local_time: Some("15:00:01".into()),
                    unordered_trade_ids: vec!["a-late".into()]
                },
            ]
        );
        report["executions"].as_array_mut().unwrap().reverse();
        assert_eq!(
            inventory(report).unwrap().purchase_chronology,
            result.purchase_chronology
        );
        assert!(result.replacement_capacity.is_none());
        assert!(!result.household_history_complete);
    }

    #[test]
    fn missing_or_tied_times_never_create_an_intraday_order() {
        for unknown in [Value::Null, json!("20260102")] {
            let mut report = two_purchases();
            report["executions"][1]["date_time"] = unknown;
            let result = inventory(report).unwrap();
            assert_eq!(result.purchase_chronology.len(), 1);
            let group = &result.purchase_chronology[0];
            assert_eq!(group.reported_local_time, None);
            assert_eq!(group.unordered_trade_ids, ["a-late", "z-early"]);
            // Preserve the individual known clock, despite unresolved ordering.
            assert_eq!(
                result.purchases[0].reported_local_time.as_deref(),
                Some("15:00:01")
            );
        }
        let mut report = two_purchases();
        report["executions"][1]["date_time"] = json!("20260102;150001");
        let result = inventory(report).unwrap();
        assert_eq!(result.purchase_chronology.len(), 1);
        assert_eq!(result.purchase_chronology[0].unordered_trade_ids.len(), 2);
        assert_eq!(
            result.purchase_chronology[0].reported_local_time.as_deref(),
            Some("15:00:01")
        );

        // Unknown clocks on different days do not make their date order unknown.
        let mut report = two_purchases();
        report["executions"][0]["date_time"] = Value::Null;
        report["executions"][1]["date_time"] = Value::Null;
        report["executions"][1]["trade_date"] = json!("2026-01-01");
        let result = inventory(report).unwrap();
        assert_eq!(result.purchase_chronology.len(), 2);
        assert_eq!(
            result.purchase_chronology[0].unordered_trade_ids,
            ["z-early"]
        );
        assert!(
            result
                .purchase_chronology
                .iter()
                .all(|g| g.reported_local_time.is_none())
        );
    }

    #[test]
    fn execution_clock_validation_rejects_invalid_and_conflicting_evidence() {
        for raw in [
            "",
            "20260102;240000",
            "20260102;126000",
            "20260102;125960",
            "20260102;1230",
            "20260103;120000",
            "20260230;120000",
            "20260103",
            "20260102;120000Z",
            "20260102;１２３",
            "20260102;12:00:00",
        ] {
            let mut report = fixture();
            report["executions"][0]["date_time"] = json!(raw);
            assert!(inventory(report).is_err(), "{raw}");
        }
        let mut report = fixture();
        report["executions"][0]["date_time"] = json!("20260102;000000");
        assert_eq!(
            inventory(report).unwrap().purchases[0]
                .reported_local_time
                .as_deref(),
            Some("00:00:00")
        );
    }
    #[test]
    fn order_symbol_and_remaining_quantity_do_not_substitute_for_execution_identity() {
        use UnresolvedReason::*;
        for (pointer, value, expected) in [
            (
                "/open_positions/0/originating_transaction_id",
                Value::Null,
                MissingTransactionIdentity,
            ),
            (
                "/open_positions/0/originating_transaction_id",
                json!("absent"),
                ExecutionOutsideReportOrMissing,
            ),
            (
                "/open_positions/0/security/conid",
                Value::Null,
                MissingSecurityIdentity,
            ),
            (
                "/open_positions/0/security/conid",
                json!("another"),
                ConflictingSecurityIdentity,
            ),
            (
                "/open_positions/0/security/isin",
                json!("another"),
                ConflictingSecurityIdentity,
            ),
            (
                "/open_positions/0/originating_order_id",
                json!("another"),
                ConflictingOrderIdentity,
            ),
            (
                "/open_positions/0/purchased_at",
                json!("2026-01-03"),
                ConflictingPurchaseDate,
            ),
            (
                "/executions/0/open_close",
                json!("C"),
                NotSupportedOpeningPurchase,
            ),
        ] {
            let mut report = fixture();
            *report.pointer_mut(pointer).unwrap() = value;
            let result = inventory(report).unwrap();
            assert_eq!(result.unresolved_positions[0].reason, expected, "{pointer}");
        }
        let mut ambiguous = fixture();
        let mut second = ambiguous["executions"][0].clone();
        second["source_row"] = json!(1);
        second["trade_id"] = json!("second-execution");
        ambiguous["executions"].as_array_mut().unwrap().push(second);
        let result = inventory(ambiguous).unwrap();
        assert!(
            result
                .unresolved_positions
                .iter()
                .all(|p| p.reason == AmbiguousTransactionIdentity)
        );
        let mut old = fixture();
        old["open_positions"][0]["originating_transaction_id"] = Value::Null;
        old["open_positions"][0]["purchased_at"] = json!("2020-01-02");
        let result = inventory(old).unwrap();
        assert!(result.unresolved_positions[0].predates_report);
        assert_eq!(
            result.unresolved_positions[0].purchased_at,
            Date::from_ymd(2020, 1, 2).unwrap()
        );
    }
    #[test]
    fn duplicates_overallocation_and_false_scope_are_rejected() {
        for (pointer, value) in [
            ("/schema_version", json!(2)),
            ("/source/positions_sha256", json!("wrong")),
            ("/coverage/scope", json!("household")),
            ("/coverage/through_date", json!("2025-01-01")),
            ("/executions/0/trade_date", json!("2025-12-31")),
            ("/executions/0/signed_quantity", json!("0")),
            ("/open_positions/1/position_row", json!(0)),
            ("/open_positions/1/remaining_quantity", json!("9.1")),
            ("/open_positions/1/remaining_quantity", json!("-1")),
            ("/reconciliation/replacement_capacity", json!(10)),
        ] {
            let mut report = fixture();
            *report.pointer_mut(pointer).unwrap() = value;
            assert!(inventory(report).is_err(), "{pointer}");
        }
        let mut duplicate = fixture();
        let second = duplicate["executions"][0].clone();
        duplicate["executions"].as_array_mut().unwrap().push(second);
        assert!(inventory(duplicate).is_err());
        let mut imprecise = fixture();
        imprecise["executions"][0]["signed_quantity"] = json!("0.00000000000000000000000000001");
        assert!(serde_json::from_value::<Report>(imprecise).is_err());
    }
}

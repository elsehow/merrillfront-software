//! Reported disposal parts and original-purchase identity, not tax recomputation.
//!
//! A CLOSED_LOT's transactionID identifies its acquisition. Its enclosing Trade
//! identifies the disposal. Neither a matching timestamp nor a matching share
//! count substitutes for either identity. Quantity balances describe evidence;
//! they do not establish unused wash-sale capacity or household completeness.
use super::wash_evidence::{Timing, Unresolved, compatible_time, same_security, timing};
use super::{
    Purchase, Report, ReportedDateTime, Security, opening_purchase, parse_reported_datetime,
};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Serialize, PartialEq)]
pub struct Observation {
    pub source_row: usize,
    pub sale_trade_id: String,
    pub original_transaction_id: Option<String>,
    pub purchase_trade_id: Option<String>,
    pub purchase_link_unresolved: Option<&'static str>,
    pub security: Security,
    pub original_purchase: ReportedDateTime,
    pub reported_holding_start: ReportedDateTime,
    pub disposal: ReportedDateTime,
    #[serde(with = "domain::decimal_serde")]
    pub shares: Decimal,
    #[serde(with = "domain::decimal_serde")]
    pub reported_cost_usd: Decimal,
    #[serde(with = "domain::decimal_serde")]
    pub reported_realized_pnl_usd: Decimal,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum BalanceStatus {
    Balanced,
    UnaccountedQuantity,
    ExcessLinkedQuantity,
    QuantityOverflow,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct QuantityBalance {
    pub trade_id: String,
    #[serde(with = "domain::decimal_serde")]
    pub execution_quantity: Decimal,
    #[serde(with = "domain::decimal_serde")]
    pub linked_remaining_quantity: Decimal,
    /// None means arithmetic overflow, never an assumed zero.
    pub linked_closed_quantity: Option<String>,
    /// Signed difference: execution - linked closed - linked remaining.
    pub unexplained_quantity: Option<String>,
    pub closed_source_rows: Vec<usize>,
    pub status: BalanceStatus,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Evidence {
    pub observations: Vec<Observation>,
    pub unresolved: Vec<Unresolved>,
    pub purchase_balances: Vec<QuantityBalance>,
    pub sale_balances: Vec<QuantityBalance>,
    pub tax_eligibility_evaluated: bool,
    pub replacement_capacity_established: bool,
}

#[derive(Deserialize)]
struct Row {
    source_row: usize,
    parent_trade_id: Option<String>,
    reported_fields: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct ExactDecimal(#[serde(with = "domain::decimal_serde")] Decimal);

pub(super) fn reconcile(report: &Report, purchases: &[Purchase]) -> Evidence {
    let mut evidence = Evidence {
        observations: Vec::new(),
        unresolved: Vec::new(),
        purchase_balances: Vec::new(),
        sale_balances: Vec::new(),
        tax_eligibility_evaluated: false,
        replacement_capacity_established: false,
    };
    let mut counts = BTreeMap::new();
    for row in &report.trade_adjustments {
        if let Some(index) = row.get("source_row").and_then(|v| v.as_u64()) {
            *counts.entry(index).or_insert(0usize) += 1;
        }
    }
    for value in &report.trade_adjustments {
        if value.get("record_type").and_then(|v| v.as_str()) != Some("Lot") {
            continue;
        }
        let result = serde_json::from_value::<Row>(value.clone())
            .map_err(|_| "missing_or_invalid_closed_lot_fields")
            .and_then(|row| {
                if counts.get(&(row.source_row as u64)) != Some(&1)
                    || report
                        .executions
                        .iter()
                        .any(|e| e.source_row == row.source_row)
                {
                    return Err("ambiguous_closed_lot_source_row");
                }
                observe(report, row)
            });
        match result {
            Ok(row) => evidence.observations.push(row),
            Err(reason) => evidence.unresolved.push(Unresolved {
                source_row: value
                    .get("source_row")
                    .and_then(|v| v.as_u64())
                    .and_then(|v| usize::try_from(v).ok()),
                reason,
            }),
        }
    }
    evidence.observations.sort_by_key(|r| r.source_row);
    evidence.purchase_balances = purchases
        .iter()
        .map(|p| {
            balance(
                &p.trade_id,
                p.original_quantity,
                p.linked_remaining_quantity,
                evidence
                    .observations
                    .iter()
                    .filter(|r| r.purchase_trade_id.as_deref() == Some(&p.trade_id)),
            )
        })
        .collect();
    evidence.sale_balances = report
        .executions
        .iter()
        .filter(|e| {
            e.buy_sell.as_deref() == Some("SELL")
                && e.open_close.as_deref() == Some("C")
                && e.signed_quantity < Decimal::ZERO
                && e.security.asset_category.as_deref() == Some("STK")
                && e.security.currency.as_deref() == Some("USD")
        })
        .map(|e| {
            balance(
                &e.trade_id,
                e.signed_quantity.abs(),
                Decimal::ZERO,
                evidence
                    .observations
                    .iter()
                    .filter(|r| r.sale_trade_id == e.trade_id),
            )
        })
        .collect();
    evidence
        .purchase_balances
        .sort_by(|a, b| a.trade_id.cmp(&b.trade_id));
    evidence
        .sale_balances
        .sort_by(|a, b| a.trade_id.cmp(&b.trade_id));
    evidence
}

fn balance<'a>(
    id: &str,
    quantity: Decimal,
    remaining: Decimal,
    rows: impl Iterator<Item = &'a Observation>,
) -> QuantityBalance {
    let mut total = Some(Decimal::ZERO);
    let mut closed_source_rows = Vec::new();
    for row in rows {
        total = total.and_then(|v| v.checked_add(row.shares));
        closed_source_rows.push(row.source_row);
    }
    let difference = total
        .and_then(|v| quantity.checked_sub(v))
        .and_then(|v| v.checked_sub(remaining));
    let status = match difference {
        None => BalanceStatus::QuantityOverflow,
        Some(d) if d < Decimal::ZERO => BalanceStatus::ExcessLinkedQuantity,
        Some(d) if d > Decimal::ZERO => BalanceStatus::UnaccountedQuantity,
        Some(_) => BalanceStatus::Balanced,
    };
    QuantityBalance {
        trade_id: id.to_owned(),
        execution_quantity: quantity,
        linked_remaining_quantity: remaining,
        linked_closed_quantity: total.map(|v| v.to_string()),
        unexplained_quantity: difference.map(|v| v.to_string()),
        closed_source_rows,
        status,
    }
}

// Date validation is shared by quantity reconciliation and temporal relevance.
// A supported timestamp does not imply a supported financial transaction.
fn reported_dates(
    fields: &BTreeMap<String, String>,
    parent: &super::Execution,
) -> Result<(ReportedDateTime, ReportedDateTime, ReportedDateTime), &'static str> {
    let required = |key: &str| {
        fields
            .get(key)
            .map(String::as_str)
            .filter(|value| !value.trim().is_empty())
            .ok_or("missing_closed_lot_fact")
    };
    let at =
        |key| parse_reported_datetime(required(key)?).map_err(|_| "invalid_closed_lot_timestamp");
    let original_purchase = at("openDateTime")?;
    let reported_holding_start = at("holdingPeriodDateTime")?;
    let disposal = at("dateTime")?;
    if !compatible_time(parent, &disposal)
        || at("tradeDate")?.date != disposal.date
        || timing(&original_purchase, &disposal) == Timing::AfterSale
        || timing(&reported_holding_start, &disposal) == Timing::AfterSale
    {
        return Err("conflicting_closed_lot_dates");
    }
    Ok((original_purchase, reported_holding_start, disposal))
}

/// Only called for the same report's unique row already checked for enclosing
/// execution, account and security identity, whose remaining error is its
/// unsupported execution direction. Keep that financial error in Inventory.
pub(super) fn closing_purchase_span(
    report: &Report,
    value: &serde_json::Value,
) -> Option<(domain::time::Date, domain::time::Date)> {
    let row: Row = serde_json::from_value(value.clone()).ok()?;
    let parent = report
        .executions
        .iter()
        .find(|e| Some(e.trade_id.as_str()) == row.parent_trade_id.as_deref())?;
    if parent.buy_sell.as_deref() != Some("BUY")
        || parent.open_close.as_deref() != Some("C")
        || parent.signed_quantity <= Decimal::ZERO
        || parent.security.asset_category.as_deref() != Some("STK")
        || parent.security.currency.as_deref() != Some("USD")
    {
        return None;
    }
    // A separate wash/adjustment event needs its own complete chronology.
    if ["whenRealized", "whenReopened", "origTradeDate"]
        .iter()
        .any(|key| {
            row.reported_fields
                .get(*key)
                .is_some_and(|v| !v.trim().is_empty())
        })
    {
        return None;
    }
    let (opened, _, closed) = reported_dates(&row.reported_fields, parent).ok()?;
    Some((opened.date, closed.date))
}

fn observe(report: &Report, row: Row) -> Result<Observation, &'static str> {
    let field = |key: &str| {
        row.reported_fields
            .get(key)
            .map(String::as_str)
            .filter(|s| !s.trim().is_empty())
    };
    let required = |key| field(key).ok_or("missing_closed_lot_fact");
    let amount = |key| {
        serde_json::from_value::<ExactDecimal>(serde_json::json!(required(key)?))
            .map(|v| v.0)
            .map_err(|_| "invalid_closed_lot_decimal")
    };
    let parent = row
        .parent_trade_id
        .as_deref()
        .and_then(|id| report.executions.iter().find(|e| e.trade_id == id))
        .ok_or("missing_closed_lot_parent")?;
    if report
        .executions
        .iter()
        .filter(|e| e.source_row < row.source_row)
        .max_by_key(|e| e.source_row)
        .map(|e| e.trade_id.as_str())
        != Some(parent.trade_id.as_str())
    {
        return Err("conflicting_closed_lot_parent");
    }
    if required("accountId")? != report.coverage.account_id {
        return Err("conflicting_closed_lot_account");
    }
    let security: Security = serde_json::from_value(serde_json::json!(row.reported_fields))
        .map_err(|_| "invalid_closed_lot_security")?;
    if !same_security(&security, &parent.security) {
        return Err("conflicting_or_missing_closed_lot_security");
    }
    if parent.buy_sell.as_deref() != Some("SELL")
        || parent.open_close.as_deref() != Some("C")
        || parent.signed_quantity >= Decimal::ZERO
        || security.asset_category.as_deref() != Some("STK")
        || security.currency.as_deref() != Some("USD")
    {
        return Err("unsupported_closed_lot_execution");
    }
    let (original_purchase, reported_holding_start, disposal) =
        reported_dates(&row.reported_fields, parent)?;
    let shares = amount("quantity")?;
    let reported_cost_usd = amount("cost")?;
    let reported_realized_pnl_usd = amount("fifoPnlRealized")?;
    if shares <= Decimal::ZERO
        || shares > parent.signed_quantity.abs()
        || reported_cost_usd < Decimal::ZERO
    {
        return Err("unsupported_closed_lot_quantity_or_cost");
    }
    let original_transaction_id = field("transactionID").map(str::to_owned);
    let link = (|| {
        let id = original_transaction_id
            .as_deref()
            .ok_or("missing_original_transaction_identity")?;
        let matches: Vec<_> = report
            .executions
            .iter()
            .filter(|e| e.transaction_id.as_deref() == Some(id))
            .collect();
        if matches.is_empty() {
            return Err("original_execution_outside_report_or_missing");
        }
        if matches.len() != 1 {
            return Err("ambiguous_original_transaction_identity");
        }
        let purchase = matches[0];
        if !opening_purchase(purchase) {
            return Err("original_execution_not_supported_purchase");
        }
        if !same_security(&security, &purchase.security) {
            return Err("conflicting_original_security");
        }
        if !compatible_time(purchase, &original_purchase) {
            return Err("conflicting_original_purchase_date");
        }
        if shares > purchase.signed_quantity {
            return Err("closed_shares_exceed_original_purchase");
        }
        Ok(purchase.trade_id.clone())
    })();
    let (purchase_trade_id, purchase_link_unresolved) = match link {
        Ok(id) => (Some(id), None),
        Err(reason) => (None, Some(reason)),
    };
    Ok(Observation {
        source_row: row.source_row,
        sale_trade_id: parent.trade_id.clone(),
        original_transaction_id,
        purchase_trade_id,
        purchase_link_unresolved,
        security,
        original_purchase,
        reported_holding_start,
        disposal,
        shares,
        reported_cost_usd,
        reported_realized_pnl_usd,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn fixture() -> Value {
        let mut value = super::super::tests::fixture();
        let mut sale = value["executions"][0].clone();
        sale["trade_id"] = json!("sale");
        sale["transaction_id"] = json!("sale-tx");
        sale["source_row"] = json!(4);
        sale["trade_date"] = json!("2026-02-01");
        sale["date_time"] = json!("20260201;100000");
        sale["buy_sell"] = json!("SELL");
        sale["open_close"] = json!("C");
        sale["signed_quantity"] = json!("-2.125");
        value["executions"].as_array_mut().unwrap().push(sale);
        value["trade_adjustments"] = json!([{"source_row":5,"record_type":"Lot","parent_trade_id":"sale",
            "reported_fields":{"accountId":"synthetic","symbol":"VT","conid":"123","assetCategory":"STK","currency":"USD",
            "transactionID":"transaction","openDateTime":"20260102","holdingPeriodDateTime":"20200102",
            "dateTime":"20260201;100000","tradeDate":"20260201","quantity":"2.125","cost":"200.123456789012345678",
            "fifoPnlRealized":"-20.123456789012345678"}}]);
        value
    }
    fn evidence(value: Value) -> Evidence {
        serde_json::from_value::<Report>(value)
            .unwrap()
            .reconcile()
            .unwrap()
            .reported_closed_lots
    }

    #[test]
    fn dated_disposal_parts_only_block_overlapping_acquisition_windows() {
        let from = domain::time::Date::from_ymd(2026, 10, 2).unwrap();
        let through = domain::time::Date::from_ymd(2026, 10, 12).unwrap();
        let report: Report = serde_json::from_value(fixture()).unwrap();
        let inventory = report.reconcile().unwrap();
        let records = report.record_windows(&inventory);
        assert_eq!(records.adjustments[0].source_row, Some(5));
        assert!(!records.adjustments[0].may_overlap(from, through));
        assert_eq!(inventory.adjustment_records, 1);
        assert!(inventory.replacement_capacity.is_none());

        // An old-looking row cannot bypass the existing identity reconciliation.
        let mut malformed = fixture();
        malformed["trade_adjustments"][0]["parent_trade_id"] = json!("missing");
        let report: Report = serde_json::from_value(malformed).unwrap();
        assert!(
            report
                .record_windows(&report.reconcile().unwrap())
                .adjustments[0]
                .may_overlap(from, through)
        );
    }

    fn closing_purchase_fixture() -> Value {
        let mut v = fixture();
        v["executions"][1]["buy_sell"] = json!("BUY");
        v["executions"][1]["signed_quantity"] = json!("2.125");
        v["trade_adjustments"][0]["reported_fields"]["quantity"] = json!("-2.125");
        v
    }

    #[test]
    fn closing_purchase_dates_do_not_claim_supported_short_tax_accounting() {
        let report: Report = serde_json::from_value(closing_purchase_fixture()).unwrap();
        let inventory = report.reconcile().unwrap();
        assert!(inventory.reported_closed_lots.observations.is_empty());
        assert_eq!(
            inventory.reported_closed_lots.unresolved[0].reason,
            "unsupported_closed_lot_execution"
        );
        assert!(!inventory.reported_closed_lots.tax_eligibility_evaluated);
        assert!(
            !inventory
                .reported_closed_lots
                .replacement_capacity_established
        );
        assert!(inventory.replacement_capacity.is_none());
        let windows = report.record_windows(&inventory);
        let january = domain::time::Date::from_ymd(2026, 1, 2).unwrap();
        let february = domain::time::Date::from_ymd(2026, 2, 1).unwrap();
        let october = domain::time::Date::from_ymd(2026, 10, 2).unwrap();
        assert_eq!(windows.adjustments[0].event_span, Some((january, february)));
        assert!(windows.adjustments[0].may_overlap(january, january));
        assert!(windows.adjustments[0].may_overlap(february, february));
        assert!(!windows.adjustments[0].may_overlap(october, october));
    }

    #[test]
    fn unsupported_execution_dates_still_require_identity_and_consistent_complete_times() {
        for (path, value) in [
            ("/trade_adjustments/0/parent_trade_id", "missing"),
            ("/trade_adjustments/0/reported_fields/accountId", "other"),
            ("/trade_adjustments/0/reported_fields/conid", "other"),
            ("/trade_adjustments/0/reported_fields/openDateTime", ""),
            (
                "/trade_adjustments/0/reported_fields/openDateTime",
                "20260301",
            ),
            ("/trade_adjustments/0/reported_fields/dateTime", "20260202"),
            ("/trade_adjustments/0/reported_fields/tradeDate", "20260202"),
            (
                "/trade_adjustments/0/reported_fields/holdingPeriodDateTime",
                "bad",
            ),
        ] {
            let mut v = closing_purchase_fixture();
            *v.pointer_mut(path).unwrap() = json!(value);
            let report: Report = serde_json::from_value(v).unwrap();
            assert!(
                report
                    .record_windows(&report.reconcile().unwrap())
                    .adjustments[0]
                    .event_span
                    .is_none(),
                "{path}: {value}"
            );
        }
        let mut v = closing_purchase_fixture();
        v["trade_adjustments"][0]["reported_fields"]["whenReopened"] = json!("20261001");
        let report: Report = serde_json::from_value(v).unwrap();
        assert!(
            report
                .record_windows(&report.reconcile().unwrap())
                .adjustments[0]
                .event_span
                .is_none()
        );
        let mut v = closing_purchase_fixture();
        let duplicate = v["trade_adjustments"][0].clone();
        v["trade_adjustments"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
        let report: Report = serde_json::from_value(v).unwrap();
        assert!(
            report
                .record_windows(&report.reconcile().unwrap())
                .adjustments
                .iter()
                .all(|record| record.event_span.is_none())
        );
    }

    #[test]
    fn exact_purchase_and_sale_links_balance_disposed_and_surviving_shares() {
        let mut value = fixture();
        let result = evidence(value.clone());
        assert!(result.unresolved.is_empty());
        let row = &result.observations[0];
        assert_eq!(row.sale_trade_id, "sale");
        assert_eq!(row.purchase_trade_id.as_deref(), Some("execution"));
        assert_eq!(row.reported_cost_usd.to_string(), "200.123456789012345678");
        assert_eq!(
            row.reported_realized_pnl_usd.to_string(),
            "-20.123456789012345678"
        );
        assert_eq!(result.purchase_balances[0].status, BalanceStatus::Balanced);
        assert_eq!(result.sale_balances[0].status, BalanceStatus::Balanced);
        assert!(!result.tax_eligibility_evaluated && !result.replacement_capacity_established);
        value["executions"].as_array_mut().unwrap().reverse();
        assert_eq!(
            serde_json::to_value(evidence(value)).unwrap(),
            serde_json::to_value(result).unwrap()
        );
    }

    #[test]
    fn missing_or_ambiguous_purchase_identity_does_not_discard_disposal_evidence() {
        for (id, expected) in [
            ("", "missing_original_transaction_identity"),
            ("absent", "original_execution_outside_report_or_missing"),
            ("sale-tx", "original_execution_not_supported_purchase"),
        ] {
            let mut v = fixture();
            v["trade_adjustments"][0]["reported_fields"]["transactionID"] = json!(id);
            let result = evidence(v);
            assert!(result.unresolved.is_empty());
            assert_eq!(
                result.observations[0].purchase_link_unresolved,
                Some(expected)
            );
            assert_eq!(result.sale_balances[0].status, BalanceStatus::Balanced);
            assert_eq!(
                result.purchase_balances[0].status,
                BalanceStatus::UnaccountedQuantity
            );
        }
        let mut v = fixture();
        let mut other = v["executions"][0].clone();
        other["source_row"] = json!(2);
        other["trade_id"] = json!("other");
        v["executions"].as_array_mut().unwrap().push(other);
        let result = evidence(v);
        assert_eq!(
            result.observations[0].purchase_link_unresolved,
            Some("ambiguous_original_transaction_identity")
        );
        assert!(result.observations[0].purchase_trade_id.is_none());
    }

    #[test]
    fn conflicting_source_facts_and_duplicate_rows_stay_unresolved() {
        for (key, bad) in [
            ("accountId", "other"),
            ("conid", "other"),
            ("currency", "CAD"),
            ("dateTime", "20260301"),
            ("tradeDate", "20260301"),
            ("openDateTime", "20270101"),
            ("quantity", "-2"),
            ("quantity", "3"),
            ("cost", "-1"),
            ("cost", "0.123456789012345678901234567890"),
            ("holdingPeriodDateTime", "bad"),
        ] {
            let mut v = fixture();
            v["trade_adjustments"][0]["reported_fields"][key] = json!(bad);
            let result = evidence(v);
            assert!(result.observations.is_empty(), "{key}: {bad}");
            assert_eq!(result.unresolved.len(), 1);
        }
        let mut v = fixture();
        let row = v["trade_adjustments"][0].clone();
        v["trade_adjustments"].as_array_mut().unwrap().push(row);
        let result = evidence(v);
        assert_eq!(result.unresolved.len(), 2);
        assert!(result.observations.is_empty());
        let mut v = fixture();
        v["trade_adjustments"][0]["parent_trade_id"] = json!("execution");
        assert_eq!(
            evidence(v).unresolved[0].reason,
            "conflicting_closed_lot_parent"
        );
    }

    #[test]
    fn separate_holding_parts_share_one_purchase_without_double_counting() {
        let mut v = fixture();
        v["trade_adjustments"][0]["reported_fields"]["quantity"] = json!("1");
        let mut part = v["trade_adjustments"][0].clone();
        part["source_row"] = json!(6);
        part["reported_fields"]["quantity"] = json!("1.125");
        part["reported_fields"]["holdingPeriodDateTime"] = json!("20210102");
        v["trade_adjustments"].as_array_mut().unwrap().push(part);
        let result = evidence(v.clone());
        assert_eq!(result.observations.len(), 2);
        assert_eq!(result.purchase_balances[0].closed_source_rows, [5, 6]);
        assert_eq!(result.purchase_balances[0].status, BalanceStatus::Balanced);
        assert_eq!(result.sale_balances[0].status, BalanceStatus::Balanced);
        // An exact transaction ID cannot override conflicting acquisition facts.
        v["trade_adjustments"][1]["reported_fields"]["openDateTime"] = json!("20260103");
        let result = evidence(v);
        assert_eq!(
            result.observations[1].purchase_link_unresolved,
            Some("conflicting_original_purchase_date")
        );
        assert_eq!(
            result.purchase_balances[0].status,
            BalanceStatus::UnaccountedQuantity
        );
        assert_eq!(result.sale_balances[0].status, BalanceStatus::Balanced);
    }

    #[test]
    fn aggregate_overcounts_are_not_mistaken_for_replacement_capacity() {
        let mut v = fixture();
        let mut row = v["trade_adjustments"][0].clone();
        row["source_row"] = json!(6);
        v["trade_adjustments"].as_array_mut().unwrap().push(row);
        let result = evidence(v);
        assert_eq!(
            result.purchase_balances[0].status,
            BalanceStatus::ExcessLinkedQuantity
        );
        assert_eq!(
            result.sale_balances[0].status,
            BalanceStatus::ExcessLinkedQuantity
        );
        assert_eq!(
            result.purchase_balances[0].unexplained_quantity.as_deref(),
            Some("-2.125")
        );
        let mut huge = result.observations.into_iter().next().unwrap();
        // Independent exact overflow check, without float conversion or panics.
        huge.shares = Decimal::MAX;
        assert_eq!(
            balance("x", Decimal::ONE, Decimal::ZERO, [&huge, &huge].into_iter()).status,
            BalanceStatus::QuantityOverflow
        );
    }
}

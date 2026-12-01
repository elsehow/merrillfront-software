//! Broker-reported wash adjustments, not a second wash-sale calculator.
//!
//! An exact enclosing execution is a source link. Same-property/time searches
//! only identify POSSIBLE counterparts; even a singleton is not an identity
//! join or proof of unused replacement capacity. Missing evidence stays visible.
use super::{Execution, Report, ReportedDateTime, Security, parse_reported_datetime, present};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Timing {
    BeforeSale,
    AfterSale,
    SameReportedInstant,
    SameDayOrderUnknown,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ParentRole {
    LossSale,
    ReplacementPurchase,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Observation {
    pub source_row: usize,
    pub parent_trade_id: String,
    pub parent_role: ParentRole,
    pub security: Security,
    pub original_purchase: ReportedDateTime,
    /// Reported field only, not a reconstructed gap-adjusted holding duration.
    pub reported_holding_start: ReportedDateTime,
    pub loss_sale: ReportedDateTime,
    pub replacement_purchase: ReportedDateTime,
    pub replacement_timing: Timing,
    #[serde(with = "domain::decimal_serde")]
    pub shares: Decimal,
    #[serde(with = "domain::decimal_serde")]
    pub reported_adjustment_usd: Decimal,
    /// Unordered evidence candidates, NOT inferred counterpart identities.
    pub possible_loss_sale_trade_ids: Vec<String>,
    pub possible_replacement_trade_ids: Vec<String>,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Unresolved {
    pub source_row: Option<usize>,
    pub reason: &'static str,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Evidence {
    pub observations: Vec<Observation>,
    pub unresolved: Vec<Unresolved>,
    pub tax_eligibility_evaluated: bool,
    pub replacement_capacity_established: bool,
}

#[derive(Deserialize)]
struct Row {
    source_row: usize,
    parent_trade_id: Option<String>,
    reported_fields: BTreeMap<String, String>,
}

pub(super) fn reconcile(report: &Report) -> Evidence {
    let mut result = Evidence {
        observations: Vec::new(),
        unresolved: Vec::new(),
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
        if value.get("record_type").and_then(|v| v.as_str()) != Some("WashSale") {
            continue;
        }
        let parsed = serde_json::from_value::<Row>(value.clone());
        let observation = parsed
            .map_err(|_| "missing_or_invalid_adjustment_fields")
            .and_then(|row| {
                if counts.get(&(row.source_row as u64)) != Some(&1)
                    || report
                        .executions
                        .iter()
                        .any(|e| e.source_row == row.source_row)
                {
                    return Err("ambiguous_adjustment_source_row");
                }
                observe(report, row)
            });
        match observation {
            Ok(observation) => result.observations.push(observation),
            Err(reason) => result.unresolved.push(Unresolved {
                source_row: value
                    .get("source_row")
                    .and_then(|v| v.as_u64())
                    .and_then(|v| usize::try_from(v).ok()),
                reason,
            }),
        }
    }
    result.observations.sort_by_key(|o| o.source_row);
    result
}

fn observe(report: &Report, row: Row) -> Result<Observation, &'static str> {
    let required = |key: &str| {
        row.reported_fields
            .get(key)
            .map(String::as_str)
            .filter(|s| !s.trim().is_empty())
            .ok_or("missing_adjustment_fact")
    };
    let at =
        |key| parse_reported_datetime(required(key)?).map_err(|_| "invalid_adjustment_timestamp");
    let decimal = |key| -> Result<Decimal, &'static str> {
        serde_json::from_value::<ExactDecimal>(serde_json::json!(required(key)?))
            .map(|v| v.0)
            .map_err(|_| "invalid_adjustment_decimal")
    };
    let parent_id = present(&row.parent_trade_id).ok_or("missing_parent_execution")?;
    let parent = report
        .executions
        .iter()
        .find(|e| e.trade_id == parent_id)
        .ok_or("missing_parent_execution")?;
    // The XML adapter's enclosing trade must also be the preceding execution
    // in the original report. Reordering arrays cannot change this source fact.
    if report
        .executions
        .iter()
        .filter(|e| e.source_row < row.source_row)
        .max_by_key(|e| e.source_row)
        .map(|e| e.trade_id.as_str())
        != Some(parent_id)
    {
        return Err("conflicting_parent_execution");
    }
    if required("accountId")? != report.coverage.account_id {
        return Err("conflicting_adjustment_account");
    }
    let security: Security = serde_json::from_value(serde_json::json!(row.reported_fields))
        .map_err(|_| "invalid_adjustment_security")?;
    if !same_security(&security, &parent.security) {
        return Err("conflicting_or_missing_adjustment_security");
    }
    if security.asset_category.as_deref() != Some("STK")
        || security.currency.as_deref() != Some("USD")
    {
        return Err("unsupported_adjustment_property_or_currency");
    }
    let original_purchase = at("openDateTime")?;
    let reported_holding_start = at("holdingPeriodDateTime")?;
    let loss_sale = at("whenRealized")?;
    let replacement_purchase = at("whenReopened")?;
    let parent_role = if parent.buy_sell.as_deref() == Some("SELL")
        && parent.open_close.as_deref() == Some("C")
        && parent.signed_quantity < Decimal::ZERO
    {
        ParentRole::LossSale
    } else if super::opening_purchase(parent) {
        ParentRole::ReplacementPurchase
    } else {
        return Err("unsupported_parent_execution");
    };
    let parent_at = if parent_role == ParentRole::LossSale {
        &loss_sale
    } else {
        &replacement_purchase
    };
    if !compatible_time(parent, parent_at)
        || timing(&original_purchase, &loss_sale) == Timing::AfterSale
        || timing(&reported_holding_start, &loss_sale) == Timing::AfterSale
        || loss_sale.date > report.coverage.through_date
        || replacement_purchase.date > report.coverage.through_date
    {
        return Err("conflicting_adjustment_dates");
    }
    let shares = decimal("quantity")?;
    let reported_adjustment_usd = decimal("fifoPnlRealized")?;
    if shares <= Decimal::ZERO
        || shares > parent.signed_quantity.abs()
        || reported_adjustment_usd <= Decimal::ZERO
    {
        return Err("unsupported_adjustment_quantity_or_reversal");
    }
    let counterpart = |buy: bool, at: &ReportedDateTime| -> Vec<String> {
        report
            .executions
            .iter()
            .filter(|e| {
                same_security(&security, &e.security)
                    && compatible_time(e, at)
                    && if buy {
                        super::opening_purchase(e)
                    } else {
                        e.buy_sell.as_deref() == Some("SELL")
                            && e.open_close.as_deref() == Some("C")
                            && e.signed_quantity < Decimal::ZERO
                    }
            })
            .map(|e| e.trade_id.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    };
    Ok(Observation {
        source_row: row.source_row,
        parent_trade_id: parent_id.to_owned(),
        parent_role,
        security: security.clone(),
        original_purchase,
        reported_holding_start,
        possible_loss_sale_trade_ids: counterpart(false, &loss_sale),
        possible_replacement_trade_ids: counterpart(true, &replacement_purchase),
        replacement_timing: timing(&replacement_purchase, &loss_sale),
        loss_sale,
        replacement_purchase,
        shares,
        reported_adjustment_usd,
    })
}

#[derive(Deserialize)]
struct ExactDecimal(#[serde(with = "domain::decimal_serde")] Decimal);

pub(super) fn same_security(a: &Security, b: &Security) -> bool {
    matches!((present(&a.conid), present(&b.conid)), (Some(x), Some(y)) if x == y)
        && a.asset_category == b.asset_category
        && a.currency == b.currency
        && [&a.symbol, &a.isin, &a.cusip]
            .into_iter()
            .zip([&b.symbol, &b.isin, &b.cusip])
            .all(|(x, y)| !matches!((present(x),present(y)), (Some(x),Some(y)) if x != y))
}

pub(super) fn compatible_time(execution: &Execution, at: &ReportedDateTime) -> bool {
    execution.trade_date == at.date
        && match (super::reported_time(execution), &at.local_time) {
            (Ok(Some(a)), Some(b)) => &a == b,
            (Ok(_), _) => true, // Missing clock leaves candidates, not an inferred identity.
            (Err(_), _) => false,
        }
}

pub(super) fn timing(replacement: &ReportedDateTime, sale: &ReportedDateTime) -> Timing {
    use std::cmp::Ordering;
    let order = match replacement.date.cmp(&sale.date) {
        Ordering::Equal => match (&replacement.local_time, &sale.local_time) {
            (Some(a), Some(b)) => a.cmp(b),
            _ => return Timing::SameDayOrderUnknown,
        },
        other => other,
    };
    match order {
        Ordering::Less => Timing::BeforeSale,
        Ordering::Greater => Timing::AfterSale,
        Ordering::Equal => Timing::SameReportedInstant,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn fixture(post_sale: bool) -> Value {
        let mut value = super::super::tests::fixture();
        value["executions"][0]["date_time"] = json!("20260102;090000");
        let mut sale = value["executions"][0].clone();
        sale["source_row"] = json!(4);
        sale["trade_id"] = json!("sale");
        sale["transaction_id"] = json!("sale-tx");
        sale["trade_date"] = json!("2026-01-12");
        sale["date_time"] = json!("20260112;100000");
        sale["signed_quantity"] = json!("-4");
        sale["buy_sell"] = json!("SELL");
        sale["open_close"] = json!("C");
        value["executions"].as_array_mut().unwrap().push(sale);
        if post_sale {
            let mut buy = value["executions"][0].clone();
            buy["source_row"] = json!(7);
            buy["trade_id"] = json!("replacement");
            buy["transaction_id"] = json!("replacement-tx");
            buy["trade_date"] = json!("2026-01-20");
            buy["date_time"] = json!("20260120;130000");
            value["executions"].as_array_mut().unwrap().push(buy);
        }
        value["trade_adjustments"] = json!([{
            "source_row": if post_sale { 8 } else { 5 }, "record_type":"WashSale",
            "parent_trade_id": if post_sale { "replacement" } else { "sale" },
            "reported_fields": {"accountId":"synthetic", "symbol":"VT", "conid":"123",
                "isin":"ISIN", "cusip":"CUSIP", "assetCategory":"STK", "currency":"USD",
                "openDateTime":"20251201;110000", "holdingPeriodDateTime":"20200101;120000",
                "whenRealized":"20260112;100000", "whenReopened": if post_sale {"20260120;130000"} else {"20260102;090000"},
                "quantity":"4", "fifoPnlRealized":"1.234567890123456789"
            }
        }]);
        value
    }

    fn evidence(value: Value) -> Evidence {
        serde_json::from_value::<Report>(value)
            .unwrap()
            .reconcile()
            .unwrap()
            .reported_wash_adjustments
    }

    #[test]
    fn adjustment_window_retains_both_original_and_replacement_dates() {
        let report: Report = serde_json::from_value(fixture(true)).unwrap();
        let inventory = report.reconcile().unwrap();
        let records = report.record_windows(&inventory);
        let day = |y, m, d| domain::time::Date::from_ymd(y, m, d).unwrap();
        let record = &records.adjustments[0];
        assert!(record.may_overlap(day(2025, 12, 1), day(2025, 12, 1)));
        assert!(record.may_overlap(day(2026, 1, 20), day(2026, 1, 20)));
        assert!(!record.may_overlap(day(2026, 10, 2), day(2026, 10, 12)));
        assert!(
            !inventory
                .reported_wash_adjustments
                .replacement_capacity_established
        );

        let mut malformed = fixture(true);
        malformed["trade_adjustments"][0]["reported_fields"]["whenReopened"] = json!("unknown");
        let report: Report = serde_json::from_value(malformed).unwrap();
        assert!(
            report
                .record_windows(&report.reconcile().unwrap())
                .adjustments[0]
                .may_overlap(day(2026, 10, 2), day(2026, 10, 12))
        );
    }

    #[test]
    fn prior_and_later_replacements_preserve_broker_facts_without_inventing_capacity() {
        for post_sale in [false, true] {
            let result = evidence(fixture(post_sale));
            assert!(result.unresolved.is_empty());
            assert_eq!(result.observations.len(), 1);
            let row = &result.observations[0];
            assert_eq!(
                row.parent_role,
                if post_sale {
                    ParentRole::ReplacementPurchase
                } else {
                    ParentRole::LossSale
                }
            );
            assert_eq!(
                row.replacement_timing,
                if post_sale {
                    Timing::AfterSale
                } else {
                    Timing::BeforeSale
                }
            );
            assert_eq!(row.possible_loss_sale_trade_ids, ["sale"]);
            assert_eq!(
                row.possible_replacement_trade_ids,
                [if post_sale {
                    "replacement"
                } else {
                    "execution"
                }]
            );
            assert_eq!(row.shares, Decimal::from(4));
            assert_eq!(
                row.reported_adjustment_usd.to_string(),
                "1.234567890123456789"
            );
            assert_eq!(
                row.original_purchase.date,
                domain::time::Date::from_ymd(2025, 12, 1).unwrap()
            );
            assert_eq!(
                row.reported_holding_start.date,
                domain::time::Date::from_ymd(2020, 1, 1).unwrap()
            );
            assert!(!result.tax_eligibility_evaluated);
            assert!(!result.replacement_capacity_established);
        }
    }

    #[test]
    fn matching_clock_candidates_are_not_an_identity_join() {
        let mut value = fixture(false);
        let mut second = value["executions"][0].clone();
        second["source_row"] = json!(2);
        second["trade_id"] = json!("another-buy");
        second["transaction_id"] = json!("another-tx");
        value["executions"].as_array_mut().unwrap().push(second);
        let result = evidence(value.clone());
        assert_eq!(
            result.observations[0].possible_replacement_trade_ids,
            ["another-buy", "execution"]
        );
        value["executions"].as_array_mut().unwrap().reverse();
        let again = evidence(value);
        assert_eq!(
            serde_json::to_value(result).unwrap(),
            serde_json::to_value(again).unwrap()
        );
    }

    #[test]
    fn incomplete_or_conflicting_adjustments_remain_explicitly_unresolved() {
        for (pointer, replacement, reason) in [
            ("/parent_trade_id", Value::Null, "missing_parent_execution"),
            (
                "/parent_trade_id",
                json!("execution"),
                "conflicting_parent_execution",
            ),
            (
                "/reported_fields/accountId",
                json!("other"),
                "conflicting_adjustment_account",
            ),
            (
                "/reported_fields/conid",
                json!(""),
                "conflicting_or_missing_adjustment_security",
            ),
            (
                "/reported_fields/cusip",
                json!("OTHER"),
                "conflicting_or_missing_adjustment_security",
            ),
            (
                "/reported_fields/whenRealized",
                json!("20260112;100001"),
                "conflicting_adjustment_dates",
            ),
            (
                "/reported_fields/whenReopened",
                json!("20269999"),
                "invalid_adjustment_timestamp",
            ),
            (
                "/reported_fields/whenReopened",
                json!(""),
                "missing_adjustment_fact",
            ),
            (
                "/reported_fields/openDateTime",
                json!("20260112;110000"),
                "conflicting_adjustment_dates",
            ),
            (
                "/reported_fields/holdingPeriodDateTime",
                json!("20260113"),
                "conflicting_adjustment_dates",
            ),
            (
                "/reported_fields/quantity",
                json!("4.000000000000000001"),
                "unsupported_adjustment_quantity_or_reversal",
            ),
            (
                "/reported_fields/fifoPnlRealized",
                json!("-1"),
                "unsupported_adjustment_quantity_or_reversal",
            ),
            (
                "/reported_fields/fifoPnlRealized",
                json!("0.00000000000000000000000000001"),
                "invalid_adjustment_decimal",
            ),
            (
                "/reported_fields/fifoPnlRealized",
                json!("NaN"),
                "invalid_adjustment_decimal",
            ),
            ("/source_row", json!(4), "ambiguous_adjustment_source_row"),
        ] {
            let mut value = fixture(false);
            *value["trade_adjustments"][0].pointer_mut(pointer).unwrap() = replacement;
            let result = evidence(value);
            assert!(result.observations.is_empty(), "{pointer}");
            assert_eq!(result.unresolved.len(), 1);
            assert_eq!(result.unresolved[0].reason, reason, "{pointer}");
        }
        let mut value = fixture(false);
        let duplicate = value["trade_adjustments"][0].clone();
        value["trade_adjustments"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
        let result = evidence(value);
        assert!(result.observations.is_empty());
        assert_eq!(result.unresolved.len(), 2);
    }

    #[test]
    fn date_only_and_equal_clock_evidence_do_not_order_same_day_events() {
        let date = |v| parse_reported_datetime(v).unwrap();
        assert_eq!(
            timing(&date("20260112"), &date("20260112;100000")),
            Timing::SameDayOrderUnknown
        );
        assert_eq!(
            timing(&date("20260112;100000"), &date("20260112;100000")),
            Timing::SameReportedInstant
        );
        assert_eq!(
            timing(&date("20260112;095959"), &date("20260112;100000")),
            Timing::BeforeSale
        );
        let mut value = fixture(false);
        value["trade_adjustments"][0]["reported_fields"]["whenReopened"] = json!("20250101");
        let result = evidence(value);
        assert!(result.unresolved.is_empty()); // A counterpart outside report coverage stays missing.
        assert!(
            result.observations[0]
                .possible_replacement_trade_ids
                .is_empty()
        );
        assert!(!result.replacement_capacity_established);
    }
}

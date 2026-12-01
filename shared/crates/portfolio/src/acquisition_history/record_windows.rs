//! Date and instrument relevance of unreconciled report records. This never establishes
//! quantities, property equivalence, replacement capacity or tax eligibility.
use super::{Inventory, Report, parse_reported_datetime};
use domain::time::Date;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeSet;

#[derive(Debug, Serialize, PartialEq)]
pub struct Record {
    pub source_row: Option<u64>,
    /// Conservative span of every relevant reported event, not the posting date.
    /// Unknown/unsupported evidence remains relevant to every queried window.
    pub event_span: Option<(Date, Date)>,
    /// A complete instrument scope only for explicitly recognized records.
    /// This does not reconcile the action, its quantities or either basis.
    pub affected_isins: Option<BTreeSet<String>>,
}

#[derive(Debug, Serialize, PartialEq)]
pub struct RecordWindows {
    pub adjustments: Vec<Record>,
    pub corporate_actions: Vec<Record>,
    pub transfers: Vec<Record>,
}

impl Record {
    pub fn may_overlap(&self, from: Date, through: Date) -> bool {
        self.event_span
            .is_none_or(|(first, last)| first <= through && last >= from)
    }

    /// The caller resolves instrument identifiers through its adopted property
    /// bindings. Never interpret an opaque property name as an identifier.
    pub fn may_affect_property(
        &self,
        property: &str,
        resolve: impl Fn(&str) -> Option<BTreeSet<String>>,
    ) -> bool {
        let Some(isins) = &self.affected_isins else {
            return true;
        };
        if isins.is_empty() {
            return true;
        }
        isins.iter().any(|isin| {
            resolve(isin)
                .is_none_or(|properties| properties.is_empty() || properties.contains(property))
        })
    }
}

fn span(dates: &[Date]) -> Option<(Date, Date)> {
    Some((*dates.iter().min()?, *dates.iter().max()?))
}

impl Report {
    pub(super) fn record_windows(&self, inventory: &Inventory) -> RecordWindows {
        let adjustments = self
            .trade_adjustments
            .iter()
            .map(|value| {
                let source_row = value.get("source_row").and_then(Value::as_u64);
                let event_span = match value.get("record_type").and_then(Value::as_str) {
                    Some("Lot") => inventory
                        .reported_closed_lots
                        .observations
                        .iter()
                        .find(|o| Some(o.source_row as u64) == source_row)
                        .and_then(|o| span(&[o.original_purchase.date, o.disposal.date]))
                        .or_else(|| {
                            inventory
                                .reported_closed_lots
                                .unresolved
                                .iter()
                                .any(|u| {
                                    u.source_row.map(|v| v as u64) == source_row
                                        && u.reason == "unsupported_closed_lot_execution"
                                })
                                .then(|| super::closed_lots::closing_purchase_span(self, value))
                                .flatten()
                        }),
                    Some("WashSale") => inventory
                        .reported_wash_adjustments
                        .observations
                        .iter()
                        .find(|o| Some(o.source_row as u64) == source_row)
                        .and_then(|o| {
                            span(&[
                                o.original_purchase.date,
                                o.loss_sale.date,
                                o.replacement_purchase.date,
                            ])
                        }),
                    _ => None,
                };
                Record {
                    source_row,
                    event_span,
                    affected_isins: None,
                }
            })
            .collect();
        RecordWindows {
            adjustments,
            corporate_actions: self
                .corporate_actions
                .iter()
                .map(|v| dated_record(v, "CorporateAction", &["dateTime"]))
                .collect(),
            transfers: self
                .transfers
                .iter()
                .map(|v| dated_record(v, "Transfer", &["dateTime", "date", "openDateTime"]))
                .collect(),
        }
    }
}

fn dated_record(value: &Value, kind: &str, date_keys: &[&str]) -> Record {
    let source_row = value.get("source_row").and_then(Value::as_u64);
    let event_span = (|| {
        if value.get("record_type")?.as_str()? != kind || source_row.is_none() {
            return None;
        }
        let fields = value.get("reported_fields")?.as_object()?;
        // Event date is required. Optional acquisition/date aliases may widen
        // the span; malformed nonempty values cannot be silently discarded.
        let event = fields.get("dateTime")?.as_str()?;
        let mut dates = vec![parse_reported_datetime(event).ok()?.date];
        for key in date_keys {
            if let Some(raw) = fields.get(*key) {
                let raw = raw.as_str()?;
                if !raw.trim().is_empty() {
                    dates.push(parse_reported_datetime(raw).ok()?.date);
                }
            }
        }
        span(&dates)
    })();
    Record {
        source_row,
        event_span,
        affected_isins: if kind == "CorporateAction" && source_row.is_some() {
            spinoff_instruments(value)
        } else {
            None
        },
    }
}

/// Recognize only a complete, self-consistent two-security Flex spin-off
/// description. Unsupported formats never become evidence of irrelevance.
/// Both parent and child remain unresolved; no acquisition or basis is inferred.
fn valid_isin(s: &str) -> bool {
    s.len() == 12
        && s.bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
        && s.as_bytes()[..2].iter().all(u8::is_ascii_uppercase)
}

fn spinoff_instruments(value: &Value) -> Option<BTreeSet<String>> {
    use rust_decimal::Decimal;
    let fields = value.get("reported_fields")?.as_object()?;
    let field = |key| fields.get(key)?.as_str();
    if value.get("record_type")?.as_str()? != "CorporateAction"
        || field("type")? != "SO"
        || field("assetCategory")? != "STK"
        || field("levelOfDetail")? != "DETAIL"
        || field("securityIDType")? != "ISIN"
        || field("securityID")? != field("isin")?
        || field("description")? != field("actionDescription")?
        || field("quantity")?.parse::<Decimal>().ok()? <= Decimal::ZERO
    {
        return None;
    }
    let description = field("description")?;
    let (parent, terms) = description.split_once(" SPINOFF ")?;
    let (parent_symbol, parent_isin) = parent.split_once('(')?;
    let parent_isin = parent_isin.strip_suffix(')')?;
    let (ratio, child) = terms.trim().split_once(" (")?;
    let (numerator, denominator) = ratio.split_once(" FOR ")?;
    if numerator.trim().parse::<Decimal>().ok()? <= Decimal::ZERO
        || denominator.trim().parse::<Decimal>().ok()? <= Decimal::ZERO
    {
        return None;
    }
    let child = child.strip_suffix(')')?;
    let (child_symbol, named_child) = child.split_once(", ")?;
    let (company, child_isin) = named_child.rsplit_once(", ")?;
    if parent_symbol.is_empty()
        || company.trim().is_empty()
        || child_symbol != field("symbol")?
        || parent_symbol == child_symbol
        || child_isin != field("isin")?
        || parent_isin == child_isin
        || !valid_isin(parent_isin)
        || !valid_isin(child_isin)
    {
        return None;
    }
    for (key, allowed) in [
        ("underlyingSymbol", vec![parent_symbol, child_symbol]),
        ("underlyingSecurityID", vec![parent_isin, child_isin]),
        // No independent conid-to-ISIN map is available in this record.
        ("underlyingConid", vec![]),
    ] {
        if let Some(raw) = fields.get(key) {
            let text = raw.as_str()?;
            if !text.is_empty() && !allowed.contains(&text) {
                return None;
            }
        }
    }
    Some([parent_isin.to_owned(), child_isin.to_owned()].into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    fn date(s: &str) -> Date {
        serde_json::from_value(json!(s)).unwrap()
    }

    fn spinoff() -> Value {
        json!({"source_row":7,"record_type":"CorporateAction","reported_fields":{
            "type":"SO","assetCategory":"STK","levelOfDetail":"DETAIL",
            "dateTime":"20261001;120000","quantity":"17","symbol":"BETA",
            "isin":"US0000000002","securityIDType":"ISIN","securityID":"US0000000002",
            "description":"ALPHA(US0000000001) SPINOFF  1 FOR 2 (BETA, BETA, INC, US0000000002)",
            "actionDescription":"ALPHA(US0000000001) SPINOFF  1 FOR 2 (BETA, BETA, INC, US0000000002)",
            "underlyingSymbol":"BETA","underlyingConid":"","underlyingSecurityID":""
        }})
    }

    #[test]
    fn recognized_spinoff_keeps_both_securities_unresolved_but_not_unrelated_stock() {
        let record = dated_record(&spinoff(), "CorporateAction", &["dateTime"]);
        assert!(record.may_overlap(date("2026-09-12"), date("2026-10-12")));
        assert_eq!(
            record.affected_isins,
            Some(["US0000000001".into(), "US0000000002".into()].into())
        );
        assert_eq!(record.source_row, Some(7));
        let resolve = |isin: &str| {
            Some(
                [match isin {
                    "US0000000001" => "parent-group",
                    _ => "child-group",
                }
                .to_owned()]
                .into(),
            )
        };
        assert!(record.may_affect_property("parent-group", resolve));
        assert!(record.may_affect_property("child-group", resolve));
        assert!(!record.may_affect_property("unrelated", resolve));
        assert!(record.may_affect_property("unrelated", |_| None));
        assert!(record.may_affect_property("unrelated", |isin| {
            if isin == "US0000000001" {
                None
            } else {
                resolve(isin)
            }
        }));
        // Both ISINs can belong to one declared equivalence group, whose name
        // need not resemble either instrument's identifier.
        assert!(record.may_affect_property("isin:US0000000003", |_| Some(
            ["isin:US0000000003".into()].into()
        )));
    }

    #[test]
    fn ambiguous_or_conflicting_spin_off_keeps_global_history_gap() {
        for (key, value) in [
            ("type", json!("MERGER")),
            ("assetCategory", json!("OPT")),
            ("levelOfDetail", json!("SUMMARY")),
            ("quantity", json!("0")),
            ("quantity", json!("-1")),
            ("quantity", json!("bad")),
            ("isin", json!("US0000000003")),
            ("securityID", json!("US0000000003")),
            ("symbol", json!("OTHER")),
            ("description", json!("Unsupported spin off")),
            ("underlyingSymbol", json!("THIRD")),
            ("underlyingSecurityID", json!("US0000000003")),
            ("underlyingConid", json!("123")),
            ("underlyingSymbol", json!(null)),
        ] {
            let mut raw = spinoff();
            raw["reported_fields"][key] = value;
            let record = dated_record(&raw, "CorporateAction", &["dateTime"]);
            assert!(record.affected_isins.is_none(), "{key}");
        }
        for key in ["source_row", "record_type"] {
            let mut raw = spinoff();
            raw.as_object_mut().unwrap().remove(key);
            assert!(
                dated_record(&raw, "CorporateAction", &["dateTime"])
                    .affected_isins
                    .is_none()
            );
        }
    }

    #[test]
    fn only_known_disjoint_events_are_excluded() {
        let from = date("2026-10-02");
        let through = date("2026-10-12");
        let row = |at: &str| json!({"source_row": 5, "record_type": "CorporateAction", "reported_fields": {"dateTime":at}});
        for at in ["20260107", "20261001;120000"] {
            assert!(
                !dated_record(&row(at), "CorporateAction", &["dateTime"])
                    .may_overlap(from, through)
            );
        }
        for at in ["20261002", "20261012", "bad", ""] {
            assert!(
                dated_record(&row(at), "CorporateAction", &["dateTime"]).may_overlap(from, through)
            );
        }
        assert!(
            dated_record(&row("20260107"), "Unsupported", &["dateTime"]).may_overlap(from, through)
        );
    }

    #[test]
    fn transfer_acquisition_and_event_dates_both_matter() {
        let row = json!({"source_row": 7, "record_type":"Transfer", "reported_fields":{"dateTime":"20261012", "openDateTime":"20260902"}});
        let record = dated_record(&row, "Transfer", &["dateTime", "date", "openDateTime"]);
        assert!(record.may_overlap(date("2026-09-01"), date("2026-09-05")));
        assert!(record.may_overlap(date("2026-10-10"), date("2026-10-12")));
        let mut malformed = row.clone();
        malformed["reported_fields"]["openDateTime"] = json!("unknown");
        assert!(
            dated_record(&malformed, "Transfer", &["dateTime", "openDateTime"])
                .may_overlap(date("2027-01-01"), date("2027-02-01"))
        );
    }
}

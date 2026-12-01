use super::*;
use crate::opening_trades::batch::PreparedBatch;
use serde_json::{Value, json};
use sim::opening_sales::OpeningSale;
use sim::opening_sales::history::property_window::{AcquisitionWindow, Gap};
use std::collections::BTreeSet;

#[path = "property_prefix_tests/canadian.rs"]
mod canadian;
#[path = "property_prefix_tests/declarations.rs"]
mod declarations;

fn at(m: u32, d: u32) -> Date {
    Date::from_ymd(2026, m, d).unwrap()
}

fn fixture(
    change: impl FnOnce(&mut Value),
    check: impl FnOnce(AcquisitionWindow, AcquisitionWindow, AcquisitionWindow),
) {
    fixture_with_evidence(change, |_| {}, check);
}

fn fixture_with_evidence(
    change: impl FnOnce(&mut Value),
    change_evidence: impl FnOnce(&mut Value),
    check: impl FnOnce(AcquisitionWindow, AcquisitionWindow, AcquisitionWindow),
) {
    crate::opening_trades::tests::with_native_source_fixture(|original, mut req, source, path| {
        // Original identities must survive even when the proposed basket
        // completely retires the source lot before this query runs.
        req.candidates[0].sales[0].fraction = 1.;
        let base = path.parent().unwrap();
        let mut evidence = super::tests::evidence(&original, &source, base);
        let mut report = super::tests::acquisition_report(&original, "broker");
        // Complete synthetic original report through the adopted checkpoint.
        report["coverage"]["through_date"] = json!("2026-10-05");
        let security = report["open_positions"][0]["security"].clone();
        for (row, id, date, quantity) in [
            (20, "earlier", "2026-09-05", "2"),
            (21, "checkpoint-day", "2026-10-05", "3"),
        ] {
            report["executions"].as_array_mut().unwrap().push(json!({
                "source_row":row,"trade_id":id,"transaction_id":id,"security":security,
                "trade_date":date,"signed_quantity":quantity,"open_close":"O","buy_sell":"BUY"
            }));
        }
        change(&mut report);
        evidence["acquisition_history"] = json!({"broker":report});
        change_evidence(&mut evidence);
        let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
        let (loaded, source, _) =
            load_bytes(&serde_json::to_vec(&evidence).unwrap(), base, loaded, &req).unwrap();
        let account = req.validate(&loaded).unwrap();
        let prepared =
            PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
        let arm = prepared.arm(&req.candidates[0].id).unwrap();
        let opening = arm.custody.as_ref().unwrap().executed();
        let sale = arm
            .log
            .iter()
            .find_map(|e| OpeningSale::decode(e).ok())
            .unwrap();
        let transaction = sale.line.acb_transaction.unwrap();
        let mut book = opening.book.clone();
        book.begin_accounting_date(at(11, 5)).unwrap();
        let before = book.clone();
        let history = &opening.acquisition_history;
        let single = BTreeSet::from([account]);
        let observed = history
            .observe_property_acquisitions(&book, transaction, &single, at(9, 5), at(11, 4))
            .unwrap();
        let same_day = history
            .observe_property_acquisitions(&book, transaction, &single, at(10, 5), at(11, 4))
            .unwrap();
        let all = book.tax_accounts().map(|(id, _)| id).collect();
        let missing = history
            .observe_property_acquisitions(&book, transaction, &all, at(9, 5), at(11, 4))
            .unwrap();
        canadian::check(history, &book, transaction, &observed);
        assert_eq!(book, before);
        // Reusing the same IDs in another starting book must not admit the
        // original report. Its original quantities, not current ones, bind it.
        let mut wrong = source.opening.book.clone();
        wrong
            .dispose(
                account,
                sale.line.lot_id,
                Decimal::ONE,
                Currency::from_f64(1.),
            )
            .unwrap();
        wrong.begin_accounting_date(at(10, 5)).unwrap();
        wrong
            .dispose(
                account,
                sale.line.lot_id,
                Decimal::ONE,
                Currency::from_f64(1.),
            )
            .unwrap();
        let tax::ca::acb_book::audit::Point::After(wrong_id) = wrong.accounting_point().unwrap()
        else {
            panic!("sale")
        };
        wrong.begin_accounting_date(at(11, 5)).unwrap();
        if evidence["acquisition_history"].get("broker").is_some() {
            assert_eq!(
                history.observe_property_acquisitions(
                    &wrong,
                    wrong_id,
                    &single,
                    at(9, 5),
                    at(11, 4)
                ),
                Err("reported acquisition source differs from accounted checkpoint custody")
            );
        }
        check(observed, same_day, missing);
    });
}

#[test]
fn report_and_modeled_checkpoint_day_acquisitions_are_distinct_and_counted_once() {
    fixture(
        |_| {},
        |observed, same_day, missing| {
            assert_eq!(observed.reported.len(), 3); // Original 100 plus sold-out 2 and 3.
            assert_eq!(
                observed
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(1549, 1)
            );
            assert_eq!(
                observed
                    .modeled
                    .observed_acquired_shares()
                    .unwrap()
                    .amount(),
                Decimal::new(499, 1)
            );
            assert!(!same_day.modeled.covers_requested_history());
            assert_eq!(same_day.reported.len(), 1);
            assert_eq!(same_day.reported[0].trade_id, "checkpoint-day");
            assert_eq!(
                same_day
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(529, 1)
            );
            assert!(
                missing
                    .prefixes
                    .values()
                    .any(|p| p.gaps.contains(&Gap::MissingReport))
            );
            assert_eq!(missing.acquired_property_shares().unwrap(), None);
        },
    );
}

#[test]
fn report_date_gap_and_unclassified_acquisitions_do_not_become_zero_history() {
    fixture(
        |report| {
            report["executions"][1]["trade_date"] = json!("2026-10-01");
            report["coverage"]["from_date"] = json!("2026-10-01");
        },
        |observed, _, _| {
            assert!(
                observed
                    .prefixes
                    .values()
                    .any(|p| p.gaps.contains(&Gap::StartsAfterRequested))
            );
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
        },
    );
    fixture(
        |report| {
            // Keep the later record inside the shortened report by changing its
            // date; the checkpoint day itself remains unobserved original history.
            report["executions"][2]["trade_date"] = json!("2026-10-02");
            report["coverage"]["through_date"] = json!("2026-10-02");
        },
        |observed, _, _| {
            assert!(
                observed
                    .prefixes
                    .values()
                    .any(|p| p.gaps.contains(&Gap::EndsBeforeCheckpoint))
            );
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
        },
    );
    fixture(
        |report| {
            report["executions"][2]["open_close"] = json!("C");
        },
        |observed, _, _| {
            assert!(observed.prefixes.values().any(|p| p.gaps.iter().any(
                |g| matches!(g,Gap::UnclassifiedAcquisition{trade_id} if trade_id=="checkpoint-day")
            )));
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
        },
    );
}

#[test]
fn earlier_report_actions_do_not_contaminate_later_acquisition_windows() {
    fixture(
        |report| {
            report["corporate_actions"] = json!([
                {"source_row":30,"record_type":"CorporateAction",
                 "reported_fields":{"dateTime":"20260301;120000"}},
                {"source_row":31,"record_type":"CorporateAction",
                 "reported_fields":{"dateTime":"20260905;120000"}}
            ]);
            report["transfers"] = json!([
                {"source_row":32,"record_type":"Transfer",
                 "reported_fields":{"dateTime":"20260301","openDateTime":"20260102"}}
            ]);
        },
        |observed, same_day, missing| {
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
            let gaps: Vec<_> = observed.prefixes.values().flat_map(|p| &p.gaps).collect();
            assert_eq!(gaps, [&Gap::UnreconciledCorporateActions { count: 1 }]);
            assert!(same_day.prefixes.values().all(|p| p.gaps.is_empty()));
            assert_eq!(
                same_day
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(529, 1)
            );
            assert_eq!(missing.acquired_property_shares().unwrap(), None);
        },
    );
}

#[test]
fn recognized_spin_off_without_adopted_instrument_bindings_remains_unresolved() {
    fixture(
        |report| {
            let description =
                "PARENT(US0000000001) SPINOFF 1 FOR 1 (CHILD, CHILD INC, US0000000002)";
            report["corporate_actions"] = json!([{
                "source_row":30,"record_type":"CorporateAction","reported_fields":{
                    "type":"SO","assetCategory":"STK","levelOfDetail":"DETAIL",
                    "dateTime":"20260930;120000","quantity":"17","symbol":"CHILD",
                    "isin":"US0000000002","securityIDType":"ISIN","securityID":"US0000000002",
                    "description":description,"actionDescription":description
                }
            }]);
        },
        |observed, _, _| {
            let gaps: Vec<_> = observed.prefixes.values().flat_map(|p| &p.gaps).collect();
            assert_eq!(gaps, [&Gap::UnreconciledCorporateActions { count: 1 }]);
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
        },
    );
}

#[test]
fn unrecognized_or_conflicting_instruments_and_unreconciled_actions_remain_unresolved() {
    for change in 0..4 {
        fixture(
            |report| match change {
                0 => report["executions"][2]["security"]["conid"] = json!("unmapped-contract"),
                1 => report["executions"][2]["security"]["symbol"] = json!("conflict"),
                2 => report["transfers"] = json!([{}]),
                _ => report["corporate_actions"] = json!([{}]),
            },
            |observed, _, _| {
                assert_eq!(observed.acquired_property_shares().unwrap(), None);
                assert!(
                    observed
                        .prefixes
                        .values()
                        .any(|p| p.gaps.iter().any(|g| match change {
                            0 => matches!(g, Gap::UnmappedInstrument { .. }),
                            1 => matches!(g, Gap::ConflictingInstrument { .. }),
                            2 => matches!(g, Gap::UnreconciledTransfers { count: 1 }),
                            _ => matches!(g, Gap::UnreconciledCorporateActions { count: 1 }),
                        }))
                );
            },
        );
    }
}

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use mf_broker_import::activity_statement::{normalize, previous_lots, verify_bundle, write_bundle};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

// Duplicate Order/Trade views, an explicit wash reversal, adjusted holding
// dates, a summary-only capital gain, and separate Forex P&L.
const STATEMENT: &str = r#"Statement,Data,Period,"January 1, 2026 - September 4, 2026"
Account Information,Data,Base Currency,USD
Open Positions,Header,DataDiscriminator,Asset Category,Currency,Symbol,Open,Quantity,Mult,Cost Price,Cost Basis,Close Price,Value,Unrealized P/L,Code
Open Positions,Data,Summary,Stocks,USD,ETF,-,10,1,90,900,120,1200,300,
Open Positions,Data,Lot,Stocks,USD,ETF,2026-02-01,10,,90,900,120,1200,300,ST
Realized & Unrealized Performance Summary,Header,Asset Category,Symbol,Cost Adj.,Realized S/T Profit,Realized S/T Loss,Realized L/T Profit,Realized L/T Loss,Realized Total
Realized & Unrealized Performance Summary,Data,Stocks,ETF,0,0,-80,50,0,-30
Realized & Unrealized Performance Summary,Data,Stocks,EVENT,0,0,0,10,0,10
Realized & Unrealized Performance Summary,Data,Total,,0,0,-80,60,0,-20
Realized & Unrealized Performance Summary,Data,Forex,CAD,0,7,0,0,0,7
Trades,Header,DataDiscriminator,Asset Category,Currency,Symbol,Date/Time,Exchange,Quantity,T. Price
Trades,Data,Order,Stocks,USD,ETF,"2026-03-01, 12:00:00",,-2,100,100,200,0,-230,-30,0,C
Trades,Data,Trade,Stocks,USD,ETF,"2026-03-01, 12:00:00",,-2,100,100,200,0,-230,-30,0,C
Trades,Data,ClosedLot,Stocks,USD,ETF,2026-01-01,,1,,,,,200,-100,,ST
Trades,Data,ClosedLot*,Stocks,USD,ETF,2025-12-01,,1,,,,,50,50,,LT
Trades,Data,WashSale,Stocks,USD,ETF,2026-03-02,,1,,,,,,20,,ST
Dividends,Data,USD,2026-03-02,ETF(ISIN) Cash Dividend USD 0.5 per Share (Ordinary Dividend),5,
Cash Report,Data,Ending Cash,USD,100
Cash Report,Data,Ending Settled Cash,USD,100
Cash Report,Data,Dividends,USD,5
Cash Report,Data,Ending Cash,CAD,10
Cash Report,Data,Ending Settled Cash,CAD,10
Cash Report,Data,Ending Cash,Base Currency Summary,107
Cash Report,Data,Ending Settled Cash,Base Currency Summary,107
"#;

const PRIOR: &str = "Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,FifoPnlUnrealized,OpenDateTime,AssetClass,HoldingPeriodDateTime\nETF,10,100,1000,900,100,20260201,STK,20260101\n";

#[test]
fn separates_broker_character_wash_summary_only_gains_and_forex() {
    let report = normalize(STATEMENT.as_bytes(), PRIOR.as_bytes()).unwrap();
    assert_eq!(report.audit["sale_count"], 1);
    assert_eq!(report.audit["closed_lot_count"], 2);
    assert_eq!(report.audit["trade_pnl"], "-30");
    assert_eq!(report.audit["wash_adjustments"], "20");
    assert_eq!(report.audit["reported_short_term"], "-80");
    assert_eq!(report.audit["reported_long_term"], "60");
    assert_eq!(report.audit["forex_pnl"], "7");
    assert_eq!(
        report.audit["summary_only"],
        json!([
            {"symbol": "EVENT", "short_term": "0", "long_term": "10"}
        ])
    );

    let positions = std::str::from_utf8(&report.positions).unwrap();
    assert!(positions.contains("20260201,STK,20260101"));
    assert!(positions.ends_with("20260904,CAD,USD,0.7\n"));
    let lots = previous_lots(positions.as_bytes()).unwrap();
    assert_eq!(lots.len(), 1);
    assert_eq!(lots[0]["HoldingPeriodDateTime"], "20260101");

    let realized = std::str::from_utf8(&report.realized).unwrap();
    assert!(realized.contains("ETF,statement-row-13,20260301"));
    assert!(realized.contains(",ClosedLot*,LT,15"));
    assert!(realized.contains(",Dividends,USD,USD,20260904,1,unknown"));
    assert!(!realized.contains(",Order,"));
}

#[test]
fn reproducible_source_rows_and_legacy_cash_bridge_precision() {
    let source = STATEMENT
        .replace("Trades,Data,Trade", "\nTrades,Data,Trade")
        .replace("Ending Cash,CAD,10", "Ending Cash,CAD,9");
    let source = "\u{feff}".to_owned() + &source.replace('\n', "\r\n");
    let report = normalize(source.as_bytes(), PRIOR.as_bytes()).unwrap();
    assert_eq!(report.audit["cad_usd"], "0.7777777777777777777777777778");
    assert!(
        std::str::from_utf8(&report.realized)
            .unwrap()
            .contains("statement-row-14")
    );
    let source = STATEMENT.replace(
        "Ending Cash,Base Currency Summary,107",
        "Ending Cash,Base Currency Summary,107.00",
    );
    assert_eq!(
        normalize(source.as_bytes(), PRIOR.as_bytes())
            .unwrap()
            .audit["cad_usd"],
        "0.70"
    );
}

#[test]
fn rejects_missing_wash_changed_summary_and_unsupported_positions() {
    let missing_wash = STATEMENT
        .lines()
        .filter(|row| !row.contains(",WashSale,"))
        .collect::<Vec<_>>()
        .join("\n");
    let wrong_character = STATEMENT
        .replace("-80,50,0,-30", "-79,49,0,-30")
        .replace("-80,60,0,-20", "-79,59,0,-20");
    for (source, error) in [
        (missing_wash, "wash adjustments disagree"),
        (wrong_character, "Summary/detail tax character mismatch"),
        (
            STATEMENT.replace("Base Currency,USD", "Base Currency,CAD"),
            "USD base",
        ),
        (
            STATEMENT.replace("2026-02-01,10", "2026-02-01,11"),
            "lot identity",
        ),
        (
            STATEMENT.replace("300,ST", "300,LT"),
            "Broker character conflicts",
        ),
        (
            STATEMENT.replace(
                "Cash Report,Data,Dividends,USD,5",
                "Cash Report,Data,Dividends,USD,6",
            ),
            "Dividend payments disagree",
        ),
        (
            STATEMENT.replace(
                "Trades,Data,WashSale,Stocks,USD,ETF",
                "Trades,Data,WashSale,Stocks,USD",
            ),
            "Orphan lot/adjustment",
        ),
    ] {
        let detail = normalize(source.as_bytes(), PRIOR.as_bytes())
            .unwrap_err()
            .to_string();
        assert!(detail.contains(error), "{detail}");
    }
}

#[test]
fn verifies_source_hashes_then_replays_derived_csvs_and_audit() {
    let temp = tempfile::tempdir().unwrap();
    let statement = temp.path().join("statement.csv");
    let previous = temp.path().join("prior.positions.csv");
    let output = temp.path().join("exports");
    fs::write(&statement, STATEMENT).unwrap();
    fs::write(&previous, PRIOR).unwrap();

    let write = Command::new(env!("CARGO_BIN_EXE_mf-broker-import"))
        .args(["activity-statement", "write"])
        .arg(&statement)
        .arg(&previous)
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        write.status.success(),
        "{}",
        String::from_utf8_lossy(&write.stderr)
    );
    let response: Value = serde_json::from_slice(&write.stdout).unwrap();
    let manifest = PathBuf::from(response["manifest"].as_str().unwrap());

    let mut audit = verify_bundle(&manifest).unwrap();
    assert_eq!(audit["files"]["statement"]["path"], "../statement.csv");

    audit["reported_long_term"] = json!("999");
    fs::write(&manifest, serde_json::to_vec(&audit).unwrap()).unwrap();
    assert!(
        verify_bundle(&manifest)
            .unwrap_err()
            .to_string()
            .contains("audit differs")
    );

    write_bundle(&statement, &previous, &output).unwrap();
    let mut audit: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    let realized = output.join("2026-09-04.realized_ytd.csv");
    let mut bytes = fs::read(&realized).unwrap();
    bytes.push(b'\n');
    fs::write(&realized, &bytes).unwrap();
    audit["files"]["realized"]["sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
    fs::write(&manifest, serde_json::to_vec(&audit).unwrap()).unwrap();
    assert!(
        verify_bundle(&manifest)
            .unwrap_err()
            .to_string()
            .contains("Derived CSV differs")
    );

    write_bundle(&statement, &previous, &output).unwrap();
    fs::write(&statement, format!("{STATEMENT}\n")).unwrap();
    assert!(
        verify_bundle(&manifest)
            .unwrap_err()
            .to_string()
            .contains("hash mismatch")
    );
}

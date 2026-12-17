use std::process::Command;

use mf_broker_import::{composition_source, ishares_evidence, vanguard_evidence};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

const HEADER: [&str; 12] = [
    "Ticker",
    "Name",
    "Asset Class",
    "Location",
    "Exchange",
    "Currency",
    "Market Value",
    "Notional Value",
    "Quantity",
    "Price",
    "FX Rate",
    "Weight (%)",
];
const STOCK: [&str; 12] = [
    "CEDAR",
    "Invented Cedar",
    "Equity",
    "United States",
    "Invented Exchange",
    "USD",
    "100.00",
    "100",
    "10",
    "10",
    "1",
    "100",
];
const FUTURE: [&str; 12] = [
    "FUT",
    "Invented Index Future",
    "Futures",
    "United States",
    "Exchange",
    "USD",
    "0",
    "250",
    "1",
    "5",
    "1",
    "0",
];

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn export(name: &str, date: &str, rows: &[Vec<&str>], ids: bool) -> Vec<u8> {
    let mut writer = csv::WriterBuilder::new()
        .flexible(true)
        .terminator(csv::Terminator::CRLF)
        .from_writer(Vec::new());
    writer.write_record([name]).unwrap();
    writer.write_record(["Fund Holdings as of", date]).unwrap();
    let mut header = HEADER.to_vec();
    if ids {
        header.extend(["CUSIP", "ISIN", "SEDOL"]);
    }
    writer.write_record(header).unwrap();
    for row in rows {
        writer.write_record(row).unwrap();
    }
    writer.into_inner().unwrap()
}

fn ishares(rows: &[Vec<&str>], ids: bool) -> Vec<u8> {
    export("iShares Invented Fund", "Oct 26, 2026", rows, ids)
}

fn with_cusip(row: &[&'static str], cusip: &'static str) -> Vec<&'static str> {
    let mut row = row.to_vec();
    row.extend([cusip, "", ""]);
    row
}

fn bridge(a: &[u8], b: &[u8]) -> Value {
    ishares_evidence::bridge(a, b).unwrap()
}

#[test]
fn ishares_corroboration_requires_exact_unambiguous_same_day_observations() {
    let raw = ishares(&[STOCK.to_vec()], false);
    let known = with_cusip(&STOCK, "123456101");
    let enriched = ishares(std::slice::from_ref(&known), true);
    let result = bridge(&raw, &enriched);
    assert_eq!(
        result["rows"][0]["identifiers"],
        json!({"CUSIP":"123456101"})
    );
    assert_eq!(
        result["statuses"],
        json!({"corroborated_provider_identifiers":1})
    );
    assert_eq!(result["verified_issuer_relationships"], false);
    assert_eq!(result["recommendation_eligible"], false);
    assert_eq!(bridge(&raw, &enriched), result);
    for field in 0..11 {
        let mut changed = known.clone();
        changed[field] = if field < 6 { "OTHER" } else { "11" };
        let result = bridge(&raw, &ishares(&[changed], true));
        assert_eq!(
            result["rows"][0]["status"], "no_exact_observation",
            "{field}"
        );
        assert_eq!(result["rows"][0]["identifiers"], json!({}));
    }
    assert_eq!(
        bridge(&raw, &ishares(&[known.clone(), known.clone()], true))["rows"][0]["status"],
        "ambiguous_observation"
    );
    assert_eq!(
        bridge(
            &ishares(&[STOCK.to_vec(), STOCK.to_vec()], false),
            &enriched
        )["rows"][0]["status"],
        "ambiguous_observation"
    );
    let conflicting = ishares(&[with_cusip(&STOCK, "654321101")], true);
    let result = bridge(&enriched, &conflicting);
    assert_eq!(result["rows"][0]["status"], "identifier_conflict");
    assert_eq!(result["rows"][0]["identifiers"], json!({}));
    assert_eq!(
        bridge(&raw, &raw)["rows"][0]["status"],
        "identifiers_absent"
    );
    for (name, date) in [
        ("iShares Invented Fund", "Oct 27, 2026"),
        ("iShares Other Fund", "Oct 26, 2026"),
    ] {
        assert!(
            ishares_evidence::bridge(
                &raw,
                &export(name, date, std::slice::from_ref(&known), true)
            )
            .is_err()
        );
    }
}

#[test]
fn ishares_inventory_preserves_nonstock_evidence_and_receipt_identity() {
    let inventory = |raw: &[u8]| ishares_evidence::inventory(raw, "2026-11-10");
    let raw = ishares(&[STOCK.to_vec(), FUTURE.to_vec()], false);
    let result = inventory(&raw).unwrap();
    assert_eq!(result["age_days"], 15);
    assert_eq!(result["categories"], json!({"Equity":1,"Futures":1}));
    assert_eq!(result["rows"][1]["notional_value_usd"], "250");
    for bad in ["NaN", "Infinity", "--", "100000000000000001"] {
        let mut stock = STOCK;
        stock[6] = bad;
        assert!(
            ishares_evidence::read(&ishares(&[stock.to_vec()], false)).is_err(),
            "{bad}"
        );
    }
    assert!(ishares_evidence::inventory(&raw, "2026-10-01").is_err());
    let mut stock = STOCK;
    stock[1] = "Invented Cèdre 🌲 \u{7f}";
    let raw = ishares(&[stock.to_vec(), FUTURE.to_vec()], false);
    let result = inventory(&raw).unwrap();
    assert_eq!(result["source_sha256"], hash(&raw));
    assert_eq!(
        result["source_id"],
        "e10a357dfc3c17fa6168831af1039827c0eb9f52cfbb0a01348aeff37496f184"
    );
    assert_eq!(
        result["content_sha256"],
        "cb753057746582cf15b5234e5a09dee2b8dbe39d04babadf7a892108dc194d6e"
    );
    stock[5] = "CAD";
    assert!(
        format!(
            "{:#}",
            inventory(&ishares(&[stock.to_vec()], false)).unwrap_err()
        )
        .contains("USD reporting currency required")
    );
}

fn workbook(date: &str, header: &[&str], row: &[&str], number: Option<&str>, bom: &str) -> String {
    let mut xml = format!(
        "{bom}<ss:Workbook xmlns:ss=\"urn:schemas-microsoft-com:office:spreadsheet\"><ss:Worksheet ss:Name=\"Holdings\"><ss:Table>"
    );
    for cells in [
        &[date][..],
        &["iShares Invented Fund"],
        &["Fund Holdings as of", date],
        header,
        row,
    ] {
        xml.push_str("<ss:Row>");
        for &value in cells {
            let kind = if Some(value) == number {
                "Number"
            } else {
                "String"
            };
            let data = quick_xml::escape::escape(value);
            xml.push_str(&format!(
                "<ss:Cell><ss:Data ss:Type=\"{kind}\">{data}</ss:Data></ss:Cell>"
            ));
        }
        xml.push_str("</ss:Row>");
    }
    xml.push_str("</ss:Table></ss:Worksheet></ss:Workbook>");
    xml
}

#[test]
fn ishares_formats_keep_exact_decimals_ids_and_original_hashes() {
    let mut original = STOCK;
    original[6..11].copy_from_slice(&[
        "+1,000.00",
        "1.000e3",
        ".1",
        "-0.000",
        "0.12345678901234567890123456789012345",
    ]);
    let mut enriched = with_cusip(&STOCK, "123456101");
    enriched[6..11].copy_from_slice(&[
        "1000",
        "1000.000",
        "1e-1",
        "-0E+4",
        "0.123456789012345678901234567890123450",
    ]);
    let raw = ishares(&[original.to_vec()], false);
    assert_eq!(
        bridge(&raw, &ishares(std::slice::from_ref(&enriched), true))["rows"][0]["identifiers"],
        json!({"CUSIP":"123456101"})
    );
    assert_eq!(
        ishares_evidence::read(&raw).unwrap()["rows"][0]["fields"]["FX Rate"],
        original[10]
    );
    enriched[10] = "0.12345678901234567890123456789012346";
    assert_eq!(
        bridge(&raw, &ishares(&[enriched], true))["rows"][0]["status"],
        "no_exact_observation"
    );
    let raw = ishares(&[STOCK.to_vec()], false);
    let enriched = ishares(&[with_cusip(&STOCK, "123456101")], true);
    let regional = String::from_utf8(enriched.clone())
        .unwrap()
        .replace("Ticker,Name", "Issuer Ticker,Name")
        .replace("Quantity,Price", "Nominal,Price")
        .replace("Oct 26, 2026", "26-Oct-2026");
    let result = bridge(&raw, regional.as_bytes());
    assert_eq!(
        result["rows"][0]["status"],
        "corroborated_provider_identifiers"
    );
    assert_eq!(result["enriched_sha256"], hash(regional.as_bytes()));
    let xml = workbook("Oct 26, 2026", &HEADER, &STOCK, None, "");
    assert_eq!(
        bridge(xml.as_bytes(), &enriched)["rows"][0]["identifiers"],
        json!({"CUSIP":"123456101"})
    );
    assert!(ishares_evidence::read(format!("<!DOCTYPE x>{xml}").as_bytes()).is_err());
    let mut header = HEADER.to_vec();
    header[0] = "Issuer Ticker";
    header[8] = "Nominal";
    header.push("CUSIP");
    let exact = "0.12345678901234567890123456789012345";
    let mut stock = STOCK;
    stock[10] = exact;
    let mut xml_row = stock.to_vec();
    xml_row.push("123456101");
    let xml = workbook(
        "09-Nov-2026",
        &header,
        &xml_row,
        Some(exact),
        "\u{feff}\u{feff}<?xml version=\"1.0\"?>",
    );
    let result = ishares_evidence::read(xml.as_bytes()).unwrap();
    assert_eq!(result["as_of"], "2026-11-09");
    assert_eq!(result["rows"][0]["fields"]["Quantity"], "10");
    assert_eq!(result["rows"][0]["fields"]["Market Value"], "100");
    assert_eq!(result["rows"][0]["fields"]["FX Rate"], exact);
    assert_eq!(
        result["rows"][0]["identifiers"],
        json!({"CUSIP":"123456101"})
    );
    assert_eq!(result["source_sha256"], hash(xml.as_bytes()));
    assert_eq!(
        bridge(
            &export(
                "iShares Invented Fund",
                "Nov 09, 2026",
                &[stock.to_vec()],
                false
            ),
            xml.as_bytes()
        )["rows"][0]["status"],
        "corroborated_provider_identifiers"
    );
    assert!(
        format!(
            "{:#}",
            ishares_evidence::read(
                xml.replace(
                    "ss:Type=\"String\">123456101",
                    "ss:Type=\"Number\">123456101"
                )
                .as_bytes()
            )
            .unwrap_err()
        )
        .contains("provider identifiers must be text")
    );
    assert!(
        ishares_evidence::read(format!("\u{feff}\u{feff}<!DOCTYPE x>{xml}").as_bytes()).is_err()
    );
}

const PRIMARY: &str = r#"{"latestEffectiveDate": "2026-09-30", "2026-09-30": {"equity": [{"holdingName": "Invented", "cusip": "123456789", "sedol": "1234567", "marketValue": 1234.49, "quantity": 10}]}}"#;
const SUPPLEMENT: &str = r#"{"holdingDetails": {"asOfDate": "09/30/2026", "equityHoldings": [{"cusip": "123456789", "sedol": "1234567", "isin": "XX1234567890", "securityType": "EQ.STOCK", "marketValueBaseCurrency": "$1,234", "shareQuantity": "10"}]}}"#;

fn compare(a: &str, b: &str) -> anyhow::Result<Value> {
    vanguard_evidence::compare(
        a.as_bytes(),
        b.as_bytes(),
        &hash(a.as_bytes()),
        &hash(b.as_bytes()),
    )
}

#[test]
fn vanguard_replays_original_receipt_and_distinguishes_blank_zero_and_precision() {
    let result = compare(PRIMARY, SUPPLEMENT).unwrap();
    assert_eq!(result["counts"], json!({"corroborated":1}));
    assert_eq!(result["rows"][0]["reported_value"]["display_quantum"], "1");
    assert_eq!(
        result["content_sha256"],
        "207b113deca492fb2502d0e7fa8d5f9ab8450088e863ce3e76a09a4f050ba157"
    );
    let files = tempfile::tempdir().unwrap();
    let primary = files.path().join("primary.json");
    let supplement = files.path().join("supplement.json");
    std::fs::write(&primary, PRIMARY).unwrap();
    std::fs::write(&supplement, SUPPLEMENT).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_mf-broker-import"))
        .args(["reference", "vanguard-bridge"])
        .arg(primary)
        .arg(supplement)
        .args([hash(PRIMARY.as_bytes()), hash(SUPPLEMENT.as_bytes())])
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        result
    );
    let blank = PRIMARY.replace("1234.49", "null");
    let result = compare(&blank, &SUPPLEMENT.replace("$1,234", "$0")).unwrap();
    assert_eq!(result["rows"][0]["primary_value_missing"], true);
    assert_eq!(result["rows"][0]["reported_value"]["value"], "0");
    assert!(
        compare(&blank, &SUPPLEMENT.replace("$1,234", "")).unwrap()["rows"][0]["reported_value"]
            .is_null()
    );
    let primary = PRIMARY.replace("\"quantity\": 10", "\"quantity\": 10.4");
    assert_eq!(
        compare(&primary, SUPPLEMENT).unwrap()["counts"],
        json!({"corroborated":1})
    );
    assert_eq!(
        compare(&primary, &SUPPLEMENT.replace("\"10\"", "\"10.0\"")).unwrap()["counts"],
        json!({"quantity_conflict":1})
    );
    let primary = PRIMARY
        .replace("1234.49", "\"1234.5\"")
        .replace("\"quantity\": 10", "\"quantity\": \"9.5e-8\"");
    let supplement = SUPPLEMENT.replace("\"10\"", "\"1.0E-7\"");
    let result = compare(&primary, &supplement).unwrap();
    assert_eq!(result["counts"], json!({"corroborated":1}));
    assert_eq!(result["rows"][0]["quantity_display_quantum"], "1E-8");
    assert_eq!(
        compare(
            &primary.replace("9.5e-8", "0.00000009499999999999999999999999999"),
            &supplement
        )
        .unwrap()["counts"],
        json!({"quantity_conflict":1})
    );
}

#[test]
fn vanguard_refuses_conflicts_duplicates_wrong_dates_and_changed_hashes() {
    for (old, new, status) in [
        ("1234567", "7654321", "missing_or_ambiguous_identifiers"),
        ("$1,234", "$1,235", "market_value_conflict"),
        ("\"10\"", "\"11\"", "quantity_conflict"),
    ] {
        let supplement = if old == "1234567" {
            SUPPLEMENT.replace("\"sedol\": \"1234567\"", "\"sedol\": \"7654321\"")
        } else {
            SUPPLEMENT.replace(old, new)
        };
        assert_eq!(
            compare(PRIMARY, &supplement).unwrap()["rows"][0]["status"],
            status
        );
    }
    let mut source: Value = serde_json::from_str(PRIMARY).unwrap();
    let mut supplement: Value = serde_json::from_str(SUPPLEMENT).unwrap();
    let stock = source["2026-09-30"]["equity"][0].clone();
    source["2026-09-30"]["equity"] = json!([stock, stock]);
    assert_eq!(
        compare(&source.to_string(), SUPPLEMENT).unwrap()["counts"],
        json!({"duplicate_primary_identity":2})
    );
    let stock = supplement["holdingDetails"]["equityHoldings"][0].clone();
    supplement["holdingDetails"]["equityHoldings"] = json!([stock, stock]);
    assert_eq!(
        compare(PRIMARY, &supplement.to_string()).unwrap()["counts"],
        json!({"missing_or_ambiguous_identifiers":1})
    );
    assert!(
        compare(PRIMARY, &SUPPLEMENT.replace("09/30/2026", "10/01/2026"))
            .unwrap_err()
            .to_string()
            .contains("dates differ")
    );
    assert!(
        vanguard_evidence::compare(b"{}", b"{}", &"0".repeat(64), &"0".repeat(64))
            .unwrap_err()
            .to_string()
            .contains("hash mismatch")
    );
    for bad in [
        r#""$NaN""#,
        r#""$-1""#,
        r#""$1,23""#,
        r#""0""#,
        "0",
        r#""$1e3""#,
        r#""$1000000000000001""#,
    ] {
        assert!(
            format!(
                "{:#}",
                compare(PRIMARY, &SUPPLEMENT.replace("\"$1,234\"", bad)).unwrap_err()
            )
            .contains("dollar value"),
            "{bad}"
        );
    }
    let mut extra = stock.clone();
    extra["cusip"] = json!("987654321");
    extra["isin"] = json!("XX0987654321");
    supplement["holdingDetails"]["equityHoldings"] = json!([stock, extra]);
    assert_eq!(
        compare(PRIMARY, &supplement.to_string()).unwrap()["unused_supplement_indices"],
        json!([1])
    );
    let primary = PRIMARY.replace(
        "\"quantity\": 10",
        "\"quantity\": 10, \"isin\": \"XX0987654321\"",
    );
    let result = compare(&primary, &supplement.to_string()).unwrap();
    assert_eq!(result["unused_supplement_indices"], json!([0, 1]));
    assert_eq!(
        result["rows"][0]["identifiers"],
        json!({"cusip":"123456789","sedol":"1234567","isin":"XX0987654321"})
    );
    assert_eq!(
        result["rows"][0]["status"],
        "missing_or_ambiguous_identifiers"
    );
    assert!(
        format!(
            "{:#}",
            compare(
                &primary.replace("XX0987654321", " XX0987654321"),
                &supplement.to_string()
            )
            .unwrap_err()
        )
        .contains("unmodified text")
    );
}

#[test]
fn composition_preserves_display_precision_and_refuses_conflicting_values() {
    let mut raw = json!({"holdingDetails":{"asOfDate":"09/30/2026","equityHoldings":[
        {"securityLongDescription":"Invented stock","marketValuePercentage":"90%","marketValueBaseCurrency":"$1,234"},
        {"securityLongDescription":"Invented small stock","marketValuePercentage":"0.00%","marketValueBaseCurrency":"$0"},
        {"securityLongDescription":"Invented missing stock","marketValuePercentage":""}],
        "derivativeHoldings":[{"marketValuePercentage":"0.00%"}],
        "shortTermReservesHoldings":[{"marketValuePercentage":"10%"}]}});
    let parse = |raw: &Value| composition_source::parse("vanguard", raw.to_string().as_bytes());
    let result = parse(&raw).unwrap();
    let rows = &result["reported_stock_values"]["rows"];
    assert_eq!(rows[0]["market_value_decimal"], "1234");
    assert_eq!(rows[1]["market_value_decimal"], "0");
    assert!(rows[2]["market_value_decimal"].is_null());
    assert_eq!(
        rows[0]["reported_value_display"],
        json!({"source_field":"marketValueBaseCurrency","source_text":"$1,234","quantum":"1"})
    );
    assert_eq!(result["coverage"]["unweighted_equity_rows"], 1);
    assert_eq!(
        result["coverage"]["reported_categories"]["derivatives"],
        json!({"rows":1,"reported_weight":"0","unweighted_rows":0})
    );
    assert_eq!(
        result["coverage"]["reported_categories"]["short_term_reserves"]["reported_weight"],
        "0.1"
    );
    let field = "/holdingDetails/equityHoldings/0/marketValueBaseCurrency";
    *raw.pointer_mut(field).unwrap() = json!("$1,234.50");
    assert_eq!(
        parse(&raw).unwrap()["reported_stock_values"]["rows"][0]["reported_value_display"]["quantum"],
        "0.01"
    );
    for bad in [
        json!("$1,23"),
        json!("$NaN"),
        json!("-$1"),
        json!(1234),
        json!("$1000000000000001"),
        json!("1234"),
    ] {
        *raw.pointer_mut(field).unwrap() = bad;
        assert!(parse(&raw).is_err());
    }
    *raw.pointer_mut(field).unwrap() = json!("$1,234");
    raw["holdingDetails"]["equityHoldings"][0]["marketValue"] = json!(999);
    assert!(format!("{:#}", parse(&raw).unwrap_err()).contains("Conflicting"));
}

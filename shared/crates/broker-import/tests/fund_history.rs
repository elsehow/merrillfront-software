use chrono::{TimeZone, Utc};
use mf_broker_import::fund_history;
use serde_json::{Value, json};

fn run(operation: &str, packet: &Value) -> anyhow::Result<Value> {
    fund_history::read(operation, packet.to_string().as_bytes())
}

fn invalid(operation: &str, original: &Value, changes: &[(&str, Value)]) {
    for (field, value) in changes {
        let mut input = original.clone();
        *input
            .pointer_mut(field)
            .unwrap_or_else(|| panic!("missing fixture field {field}")) = value.clone();
        assert!(
            run(operation, &input).is_err(),
            "accepted {operation} {field} = {value}"
        );
    }
}

fn msci_fixture() -> Value {
    json!({
        "request": {"index_codes":"664204", "index_variant":"GRTR", "currency_symbol":"USD",
            "data_frequency":"END_OF_MONTH", "start_date":"19970101", "end_date":"20010228"},
        "payload": {"msci_index_code":"664204", "index_variant_type":"GRTR", "ISO_currency_symbol":"USD",
            "error_code": null, "indexes":{"INDEX_LEVELS":[
                {"calc_date":20001229, "level_eod":100.0}, {"calc_date":20010131, "level_eod":110.0},
                {"calc_date":20010228, "level_eod":99.0},
            ]}},
    })
}

#[test]
fn monthly_index_preserves_observed_levels_and_rejects_bad_identity_or_dates() {
    let source = msci_fixture();
    let result = run("msci", &source).unwrap();
    assert_eq!(
        result["levels"],
        json!([
            {"month":"2000-12","value":100.0},{"month":"2001-01","value":110.0},{"month":"2001-02","value":99.0},
        ])
    );
    assert_eq!(result["audit"]["first_observation"], "2000-12-29");
    assert_eq!(result["audit"]["missing_requested_prefix"], true);
    assert_eq!(result["audit"]["returns_computed"], false);
    assert_eq!(result["audit"]["variant"], "GRTR");
    let mut net = source.clone();
    net["request"]["index_variant"] = json!("NETR");
    net["payload"]["index_variant_type"] = json!("NETR");
    assert_eq!(run("msci", &net).unwrap()["audit"]["variant"], "NETR");
    net["request"]["index_variant"] = json!("STRD");
    net["payload"]["index_variant_type"] = json!("STRD");
    assert!(run("msci", &net).is_err());
    let first = "/payload/indexes/INDEX_LEVELS/0/calc_date";
    let level = "/payload/indexes/INDEX_LEVELS/1/level_eod";
    invalid(
        "msci",
        &source,
        &[
            ("/payload/index_variant_type", json!("NETR")),
            ("/payload/msci_index_code", json!("892400")),
            ("/payload/ISO_currency_symbol", json!("CAD")),
            ("/request/data_frequency", json!("DAILY")),
            ("/payload/error_code", json!("100")),
            ("/request/end_date", json!("20010227")),
            (first, json!(19961231)),
            ("/payload/indexes/INDEX_LEVELS/1/calc_date", json!(20001229)),
            (level, json!(true)),
            (level, json!(null)),
            (level, json!(0)),
        ],
    );
    let mut reversed = source.clone();
    reversed["payload"]["indexes"]["INDEX_LEVELS"]
        .as_array_mut()
        .unwrap()
        .reverse();
    assert!(run("msci", &reversed).is_err());
    assert!(
        fund_history::read(
            "msci",
            source.to_string().replace("110.0", "NaN").as_bytes()
        )
        .is_err()
    );
}

fn daily_fixture() -> Value {
    let stamps = [29, 30].map(|day| {
        Utc.with_ymd_and_hms(2026, 9, day, 20, 0, 0)
            .unwrap()
            .timestamp()
    });
    let unpriced = stamps[0] - 86400;
    json!({"start":"2026-09-01","end":"2026-10-01","symbol":"VBISX",
        "local_dates": {(unpriced.to_string()):"2026-09-28",(stamps[0].to_string()):"2026-09-29",(stamps[1].to_string()):"2026-09-30"},
        "chart":{"chart":{"error":null,"result":[{
            "meta":{"currency":"USD","exchangeTimezoneName":"America/New_York","symbol":"VBISX","dataGranularity":"1d"},
            "timestamp":stamps,"indicators":{"quote":[{"close":[10.0,9.99]}],"adjclose":[{"adjclose":[999.0,999.0]}]},
            "events":{"dividends":{},"capitalGains":{},"splits":{},"mystery":{}},
        }]}},
        "distributions":[{"typeCode":"INC","amount":0.03366094,"reinvestDate":"2026-09-30","reinvestPrice":9.99}]
    })
}

const META: &str = "/chart/chart/result/0/meta/dataGranularity";
const CURRENCY: &str = "/chart/chart/result/0/meta/currency";
const DIVIDENDS: &str = "/chart/chart/result/0/events/dividends";
const SPLITS: &str = "/chart/chart/result/0/events/splits";
const CLOSE: &str = "/chart/chart/result/0/indicators/quote/0/close/1";

fn assert_false(audit: &Value, fields: &[&str]) {
    for field in fields {
        assert_eq!(audit[*field], false, "{field}");
    }
}

#[test]
fn provider_separates_payout_channels_and_rejects_ambiguous_evidence() {
    let mut source = daily_fixture();
    let stamp = source["chart"]["chart"]["result"][0]["timestamp"][1]
        .as_i64()
        .unwrap();
    *source.pointer_mut(DIVIDENDS).unwrap() = json!({"a":{"date":stamp,"amount":0.03}});
    source["chart"]["chart"]["result"][0]["events"]["capitalGains"] =
        json!({"b":{"date":stamp,"amount":0.02}});
    let result = run("provider-daily", &source).unwrap();
    assert_eq!(
        result["prices"][1],
        json!({"date":"2026-09-30","close":9.99,"distribution":0.03,"capital_gain_distribution":0.02})
    );
    assert_eq!(
        result["audit"]["event_counts"],
        json!({"dividends":1,"capitalGains":1})
    );
    assert_false(
        &result["audit"],
        &[
            "issuer_verified",
            "returns_computed",
            "source_completeness_validated",
            "tax_character_validated",
            "recommendation_authority",
            "adjusted_close_used",
        ],
    );
    invalid(
        "provider-daily",
        &source,
        &[
            (META, json!("1mo")),
            ("/chart/chart/result/0/meta/symbol", json!("OTHER")),
            (SPLITS, json!({"a":{"date":stamp}})),
            (CURRENCY, json!("CAD")),
            (CLOSE, json!(null)),
            (
                DIVIDENDS,
                json!({"a":{"date":stamp,"amount":0.03},"b":{"date":stamp,"amount":0.01}}),
            ),
            (DIVIDENDS, json!({"a":{"date":stamp-86400*2,"amount":0.03}})),
            (DIVIDENDS, json!({"a":{"date":stamp,"amount":-0.01}})),
            (
                "/chart/chart/result/0/events/mystery",
                json!({"a":{"date":stamp}}),
            ),
        ],
    );
}

#[test]
fn issuer_payouts_are_retained_even_if_missing_from_the_provider() {
    let mut source = daily_fixture();
    let result = run("issuer-daily", &source).unwrap();
    assert_eq!(
        result["prices"][1],
        json!({"date":"2026-09-30","close":9.99,"distribution":0.03366094,"capital_gain_distribution":0.0})
    );
    assert_eq!(
        result["audit"]["missing_price_provider_payouts"],
        json!([{"date":"2026-09-30","issuer_category":"INC","amount":0.03366094}])
    );
    assert_false(
        &result["audit"],
        &[
            "adjusted_close_used",
            "returns_computed",
            "calibration_validated",
        ],
    );
    let stamp = &source["chart"]["chart"]["result"][0]["timestamp"][1];
    *source.pointer_mut(DIVIDENDS).unwrap() = json!({"a":{"date":stamp,"amount":0.034}});
    let result = run("issuer-daily", &source).unwrap();
    assert_eq!(result["prices"][1]["distribution"], 0.03366094);
    assert_eq!(result["audit"]["missing_price_provider_payouts"], json!([]));
}

fn add_capital_categories(source: &mut Value) {
    let original = source["distributions"][0].clone();
    let rows = source["distributions"].as_array_mut().unwrap();
    for (kind, amount) in [("CGST", 0.01), ("CGLT", 0.02)] {
        let mut row = original.clone();
        row["typeCode"] = json!(kind);
        row["amount"] = json!(amount);
        rows.push(row);
    }
}

#[test]
fn issuer_keeps_exact_nav_and_cash_channel_rules() {
    let mut source = daily_fixture();
    *source.pointer_mut(CLOSE).unwrap() = json!(f64::from(9.99_f32));
    add_capital_categories(&mut source);
    let result = run("issuer-daily", &source).unwrap();
    assert_eq!(result["prices"][1]["distribution"], 0.04366094);
    assert_eq!(result["prices"][1]["capital_gain_distribution"], 0.02);
    assert_false(&result["audit"], &["tax_character_validated"]);
    let mut short = daily_fixture();
    short["distributions"][0]["typeCode"] = json!("CGST");
    short["distributions"][0]["amount"] = json!(0.07);
    let result = run("issuer-daily", &short).unwrap();
    assert_eq!(result["prices"][1]["distribution"], 0.07);
    assert_eq!(result["prices"][1]["capital_gain_distribution"], 0.0);
    assert_eq!(
        result["audit"]["issuer_category_columns"],
        json!({
            "INC":"distribution","CGST":"distribution","CGLT":"capital_gain_distribution"
        })
    );
    assert_false(
        &result["audit"],
        &["tax_character_validated", "recommendation_authority"],
    );
}

#[test]
fn issuer_rejects_conflicting_or_incomplete_coordinates() {
    let source = daily_fixture();
    let payout = &source["distributions"][0];
    let stamps = &source["chart"]["chart"]["result"][0]["timestamp"];
    invalid(
        "issuer-daily",
        &source,
        &[
            (META, json!("1mo")),
            ("/distributions/0/reinvestPrice", json!(9.98)),
            ("/distributions/0/typeCode", json!("UNKNOWN")),
            ("/distributions", json!([payout, payout])),
            ("/distributions/0/reinvestDate", json!("2026-09-28")),
            ("/distributions/0/amount", json!(-0.01)),
            ("/distributions/0/amount", json!(true)),
            (SPLITS, json!({"split":{}})),
            (CURRENCY, json!("CAD")),
            (
                "/chart/chart/result/0/timestamp",
                json!([stamps[1], stamps[0]]),
            ),
            ("/distributions", json!([])),
            ("/chart/chart/result/0/timestamp", json!([stamps[0]])),
        ],
    );
    assert!(
        fund_history::read(
            "issuer-daily",
            source.to_string().replace("0.03366094", "NaN").as_bytes()
        )
        .is_err()
    );
}

#[test]
fn etf_market_close_and_payout_dates_stay_distinct() {
    let mut source = daily_fixture();
    source["symbol"] = json!("VGSH");
    source["chart"]["chart"]["result"][0]["meta"]["symbol"] = json!("VGSH");
    source["chart"]["chart"]["result"][0]["meta"]["instrumentType"] = json!("ETF");
    source["distributions"][0] = json!({"typeCode":"INC","amount":0.03366094,"reinvestPrice":9.95,
        "exDividendDate":"2026-09-30","payableDate":"2026-10-05","reinvestDate":"2026-10-01"});
    add_capital_categories(&mut source);
    let result = run("etf-daily", &source).unwrap();
    assert_eq!(
        result["prices"][1],
        json!({"date":"2026-09-30","close":9.99,"distribution":0.04366094,"capital_gain_distribution":0.02})
    );
    assert_eq!(result["audit"]["price_basis"], "etf_market_close");
    assert_eq!(
        result["audit"]["distribution_date"],
        "issuer_ex_dividend_date"
    );
    assert_eq!(
        result["audit"]["source_payout_dates"][0],
        json!({"ex_date":"2026-09-30","payable_date":"2026-10-05",
        "reinvestment_date":"2026-10-01","category":"INC","reinvestment_nav":9.95,"market_close":9.99})
    );
    assert_false(
        &result["audit"],
        &["adjusted_close_used", "tax_character_validated"],
    );
    invalid(
        "etf-daily",
        &source,
        &[
            ("/chart/chart/result/0/meta/symbol", json!("WRONG")),
            (
                "/chart/chart/result/0/meta/instrumentType",
                json!("MUTUALFUND"),
            ),
            ("/distributions/0/payableDate", json!(null)),
            ("/distributions/0/payableDate", json!("2026-09-29")),
            ("/distributions/0/reinvestDate", json!("2026-09-29")),
            ("/distributions/0/exDividendDate", json!("2026-09-28")),
        ],
    );
}

#[test]
fn published_monthly_returns_keep_the_calendar_and_monthly_percent_units() {
    let source = json!({"start":"2023-12","end":"2024-02","performance":{"isDataAvailable":true,"monthly":{
        "2024-02-29":{"annualizedReturns":{"1MTH":-2.0,"1YR":99.0}},
        "2024-01-31":{"annualizedReturns":{"1MTH":1.0}},"2023-12-31":{"annualizedReturns":{"1MTH":0.0}},
    }}});
    let result = run("monthly", &source).unwrap();
    assert_eq!(
        result["months"],
        json!([
            {"month":"2023-12","nominal_total_return":0.0},{"month":"2024-01","nominal_total_return":0.01},
            {"month":"2024-02","nominal_total_return":-0.02}
        ])
    );
    assert_false(
        &result["audit"],
        &["distributions_inferred", "recommendation_authority"],
    );
    let mut single = source.clone();
    single["start"] = json!("2024-02");
    assert_eq!(
        run("monthly", &single).unwrap()["months"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let field = "/performance/monthly/2024-02-29/annualizedReturns/1MTH";
    invalid(
        "monthly",
        &source,
        &[
            ("/performance/isDataAvailable", json!(false)),
            ("/start", json!("2024-04")),
            (field, json!(true)),
            (field, json!(null)),
            (field, json!(-100.0)),
        ],
    );
    let mut changed = source.clone();
    let rows = changed["performance"]["monthly"].as_object_mut().unwrap();
    rows.remove("2024-01-31");
    assert!(run("monthly", &changed).is_err());
    let mut changed = source.clone();
    let rows = changed["performance"]["monthly"].as_object_mut().unwrap();
    let february = rows.remove("2024-02-29").unwrap();
    rows.insert("2024-02-28".into(), february);
    assert!(run("monthly", &changed).is_err());
    for bad in ["NaN", "Infinity"] {
        assert!(
            fund_history::read(
                "monthly",
                source.to_string().replace("-2.0", bad).as_bytes()
            )
            .is_err()
        );
    }
}

fn worksheet() -> String {
    let rows: &[&[(&str, &str)]] = &[
        &[("String", "Expected fund")],
        &[],
        &[("String", "Fund Inception"), ("String", "11/04/2008")],
        &[],
        &[
            ("String", "Month End Date"),
            ("String", "Monthly Total (NAV) Return"),
        ],
        &[("String", "Nov 30, 2008"), ("String", "--")],
        &[("String", "Dec 31, 2008"), ("Number", "4.76")],
        &[("String", "Jan 31, 2009"), ("Number", "-8.47")],
    ];
    let mut xml = "<ss:Worksheet ss:Name=\"Performance\"><ss:Table>".to_owned();
    for row in rows {
        xml.push_str("<ss:Row>");
        for (kind, data) in *row {
            xml.push_str(&format!(
                "<ss:Cell><ss:Data ss:Type=\"{kind}\">{data}</ss:Data></ss:Cell>"
            ));
        }
        xml.push_str("</ss:Row>");
    }
    xml.push_str("</ss:Table></ss:Worksheet>");
    xml
}

#[test]
fn ishares_only_admits_the_original_nav_worksheet() {
    let sheet = worksheet();
    let workbook = format!(
        "<ss:Workbook xmlns:ss=\"urn:schemas-microsoft-com:office:spreadsheet\"><ss:Worksheet ss:Name=\"Disclaimers\">a=1&b=2</ss:Worksheet>{sheet}</ss:Workbook>"
    );
    let read =
        |xml: &str, start, end| fund_history::ishares(xml.as_bytes(), "Expected fund", start, end);
    let result = read(&workbook, "2008-12", "2009-01").unwrap();
    assert_eq!(
        result["months"],
        json!([
            {"month":"2008-12","nominal_total_return":4.76/100.0},{"month":"2009-01","nominal_total_return":-8.47/100.0}
        ])
    );
    assert_eq!(result["audit"]["source_worksheet"], "Performance");
    assert_eq!(
        result["audit"]["missing_published_dates"],
        json!(["2008-11-30"])
    );
    assert_false(
        &result["audit"],
        &["full_workbook_xml_validated", "calibration_validated"],
    );
    for (old, new) in [
        ("Expected fund", "Wrong fund"),
        ("Monthly Total (NAV) Return", "Monthly Price Return"),
        ("Dec 31, 2008", "Dec 30, 2008"),
        ("Jan 31, 2009", "Dec 31, 2008"),
        ("4.76", "NaN"),
        ("4.76", "-100"),
        ("ss:Type=\"Number\">4.76", "ss:Type=\"String\">4.76"),
        (
            "<ss:Cell><ss:Data ss:Type=\"Number\">4.76",
            "<ss:Cell ss:Formula=\"=1\"><ss:Data ss:Type=\"Number\">4.76",
        ),
        (
            "<ss:Cell><ss:Data ss:Type=\"Number\">4.76",
            "<ss:Cell ss:Index=\"3\"><ss:Data ss:Type=\"Number\">4.76",
        ),
        ("Expected fund", "Expected & fund"),
    ] {
        assert!(
            read(&workbook.replace(old, new), "2008-12", "2009-01").is_err(),
            "{new}"
        );
    }
    for (start, end) in [("2008-11", "2009-01"), ("2008-12", "2009-02")] {
        assert!(
            read(&workbook, start, end)
                .unwrap_err()
                .to_string()
                .contains("Missing issuer monthly")
        );
    }
    assert!(
        read(&format!("{sheet}{sheet}"), "2008-12", "2009-01")
            .unwrap_err()
            .to_string()
            .contains("layout")
    );
}

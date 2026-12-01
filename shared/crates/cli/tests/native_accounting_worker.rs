//! Small real worker comparison. Synthetic inputs and development futures only.
use domain::time::Date;
use rust_decimal::Decimal;
use serde_json::json;
use std::{path::Path, process::Command};

#[path = "support/worker_python.rs"]
mod worker_python;
use worker_python::snapshot_worker_python;

#[test]
fn sourced_accounting_survives_worker_batches_and_native_audit() {
    worker_fixture(false);
}

#[test]
fn sourced_acquisitions_survive_zero_world_worker_admission() {
    worker_fixture(true);
}

fn worker_fixture(preflight_only: bool) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let plan = root.join("plan.yaml");
    let report = root.join("lots.csv");
    std::fs::write(&report, "CurrencyPrimary,EndingCash,BaseCurrency,ReportDate\nUSD,2000,USD,20261002\nBASE_SUMMARY,2000,USD,20261002\nSymbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass,OriginatingTransactionID,OriginatingOrderID\nABC,100,10000,8000,20200102;120000,20200102;120000,STK,transaction-1,order-1\n").unwrap();
    std::fs::write(
        &plan,
        r#"
evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1917, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 1200, end_year: 2028}]
  flexible: [{name: travel, amount_per_yr: 600, end_year: 2028}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic bounded worker fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: synthetic fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#,
    )
    .unwrap();
    let loaded = plan_loader::load_for_scoring(&plan, Some(root), None, 0, None).unwrap();
    let horizon = sim::horizon::horizon_from_log(&loaded.compiled.log).len_months as usize;
    assert!(
        (1..=15).contains(&horizon),
        "worker fixture must stay short"
    );
    let named = plan_loader::retirement::bind_continuation(
        &loaded.expanded,
        &loaded.compiled.log,
        &loaded.compiled.members,
    )
    .unwrap();
    let account = named
        .iter()
        .find(|a| a.contract.name == "broker")
        .unwrap()
        .id;
    let at = Date::from_ymd(2026, 10, 5).unwrap();
    let bound = plan_loader::broker_cash::bind_usd(
        &loaded.compiled.log,
        account,
        &report,
        Date::from_ymd(2026, 10, 2).unwrap(),
        at,
        Decimal::from_f64_retain(1. / 1.5).unwrap(),
    )
    .unwrap();
    let holdings = events::project(&bound.log, &portfolio::HoldingsProjection, None).unwrap();
    let sources =
        events::project(&bound.log, &portfolio::OpeningLotSourcesProjection, None).unwrap();
    let lots: Vec<_> = holdings.per_account[&account]
        .lots
        .iter()
        .enumerate()
        .map(|(row, lot)| {
            json!({
        "row":row,"symbol":lot.symbol,"quantity":lot.quantity.amount().to_string(),
        "us_per_unit":lot.basis.us_per_unit,"cad_per_unit":lot.basis.ca_per_unit,
        "reported_source":sources.get(&(account, lot.id)),
        "property":{"identity":"synthetic-ABC-common","shares_per_native_unit":"1"}})
        })
        .collect();
    let security =
        json!({"symbol":"ABC","conid":"synthetic-ABC","assetCategory":"STK","currency":"USD"});
    let history = json!({"schema_version":1,"source":{"format":"ibkr-flex-xml",
        "statement_sha256":"b".repeat(64),"positions_sha256":bound.source.positions_sha256},
        "coverage":{"account_id":"synthetic-broker","base_currency":"USD","from_date":"2020-01-01",
            "through_date":"2026-10-02","scope":"reported_account_only"},
        "executions":[{"source_row":0,"trade_id":"purchase-1","transaction_id":"transaction-1","order_id":"order-1",
            "security":security,"trade_date":"2020-01-02","signed_quantity":"100","open_close":"O","buy_sell":"BUY"}],
        "open_positions":[{"position_row":0,"security":security,"remaining_quantity":"100",
            "purchased_at":"2020-01-02","holding_period_start":"2020-01-02",
            "originating_transaction_id":"transaction-1","originating_order_id":"order-1"}],
        "trade_adjustments":[],"corporate_actions":[],"transfers":[],"cash_transactions":[],
        "reconciliation":{"status":"not_reconciled","replacement_capacity":null}});
    let evidence = json!({"schema_version":1,"as_of":at,
        "household_inputs_sha256":plan_loader::scoring_inputs_sha256(&loaded.expanded, root).unwrap(),
        "provenance":"synthetic costs and property identities; no household records",
        "securities":{"broker":{"lots":lots,
            "purchases":{"equity":{"ABC":{"fraction":1.,"opening_price_usd":100.}},
                         "bond":{"VGSH":{"fraction":1.,"opening_price_usd":50.}}},
            "purchase_properties":{
                "ABC":{"identity":"synthetic-ABC-common","shares_per_native_unit":"1"},
                "VGSH":{"identity":"synthetic-VGSH","shares_per_native_unit":"1"}}}},
        "broker_cash":{"broker":{"reported_at":"2026-10-02",
            "positions_sha256":bound.source.positions_sha256,"cad_to_usd":(1./1.5).to_string()}},
        "currency_treatment":"individual_capital_usd", "usd_currency_cost_cad":{"alice":"2000"},
        "minimum_cash_usd":"2000","cash_reserve":null,"acquisition_history":{"broker":history}});
    std::fs::write(
        root.join("accounting.json"),
        serde_json::to_vec(&evidence).unwrap(),
    )
    .unwrap();
    let market = sim::market_forecast::GlobalForecast::household();
    let moments = market.opening_moments().unwrap();
    let currency =
        sim::currency_accounting::CurrencyPolicy::from_shared_calendar(1. / 1.5, &market.columns())
            .unwrap();
    let params = json!({"schema_version":2,"spending":"tpaw","expected_wealth_usd":12000.,
        "accounted_reference":true,"market_forecast":market,
        "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,
            "bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
        "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
        "own":{"income":vec![0.;horizon],"essential":vec![100.;horizon],"flexible":vec![50.;horizon]},
        "shared":[], "accounting":{"schema_version":1,
            "lot_selection":"us_highest_basis_within_security", "currency":currency,
            "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}});
    let lot = &holdings.per_account[&account].lots[0];
    let request = json!({"schema_version":2,"account":"broker","as_of":"2026-10-05",
        "source_revision":"a".repeat(64),"cash_usd":2000.,"cad_per_usd":1.5,
        "lots":[{"symbol":"ABC","quantity":100.,"value_usd":10000.,"basis_usd":8000.,
            "basis_cad":(lot.basis.ca_per_unit * Decimal::from(100)).to_f64_lossy(),
            "acquired":"2020-01-02"}],
        "candidates":[{"id":"baseline","sales":[],"buys":[],"fees_usd":0.},
            {"id":"trade","sales":[{"lot":0,"fraction":0.5}],
                "buys":[{"symbol":"ABC","quantity":49.9,"value_usd":4990.}],"fees_usd":10.}]});
    std::fs::write(
        root.join("fixture.json"),
        serde_json::to_vec(&json!({
        "plan":plan,"params":params,"request":request,"preflight_only":preflight_only}))
        .unwrap(),
    )
    .unwrap();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let python = repo.join(".venv/bin/python");
    let python_source = root.join("python-code");
    snapshot_worker_python(repo, &python_source);
    let output = Command::new(python)
        .current_dir(root)
        .env("PYTHONPATH", python_source)
        .env("RAYON_NUM_THREADS", "4")
        .args([
            "-c",
            include_str!("support/native_accounting_worker.py"),
            env!("CARGO_BIN_EXE_finplan"),
        ])
        .output()
        .unwrap();
    if !output.status.success() {
        let retained = dir.keep();
        panic!(
            "worker {} (synthetic artifacts retained at {})\n{}\n{}",
            output.status,
            retained.display(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

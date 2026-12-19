//! Invented lot ingestion: gains/losses, exact quantities, independent purchase
//! and holding dates, account-value reconciliation, and non-security filtering.

use plan_loader::load_plan;
use portfolio::Holdings;
use rust_decimal::prelude::ToPrimitive;
use std::path::PathBuf;

fn fixture_dir() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/plan-loader → crates
    p.pop(); // crates → repo root
    p.push("data/fixtures/lots");
    p
}

fn fixture_yaml() -> PathBuf {
    fixture_dir().join("lots_file_fixture.yaml")
}

/// Load the fixture plan and project its holdings.
fn load_fixture() -> Holdings {
    let compiled = load_plan(fixture_yaml()).expect("load lots_file_fixture.yaml");
    portfolio::project_holdings(&compiled.log).expect("HoldingsProjection")
}

#[test]
fn csv_lots_preserve_invented_costs_values_and_dates() {
    use domain::time::Date;
    let state = load_fixture();
    let account = state
        .per_account
        .values()
        .find(|a| a.lots.len() == 4)
        .unwrap();
    for (symbol, quantity, basis, purchased, holding) in [
        ("AAPL", 4.0, 20.0, (2020, 1, 1), (2020, 1, 1)),
        ("MSFT", 10.0, 23.0, (2020, 1, 1), (2020, 1, 1)),
        ("VTI", 3.0, 40.0, (2019, 1, 1), (2020, 3, 1)),
        ("GOOG", 5.0, 10.0, (2021, 1, 1), (2021, 1, 1)),
    ] {
        let lot = account
            .lots
            .iter()
            .find(|l| l.symbol.as_str() == symbol)
            .unwrap();
        assert_eq!(
            lot.quantity.amount().to_f64().unwrap(),
            quantity,
            "{symbol}"
        );
        assert_eq!(lot.us_per_share(), basis, "{symbol}");
        assert_eq!(
            lot.purchased_at,
            Some(Date::from_ymd(purchased.0, purchased.1, purchased.2).unwrap()),
            "{symbol}"
        );
        assert_eq!(
            lot.acquired_at,
            Date::from_ymd(holding.0, holding.1, holding.2).unwrap(),
            "{symbol}"
        );
    }
}

#[test]
fn fallback_path_one_synthetic_lot() {
    let state = load_fixture();
    // Roth IRA has no lots_file → synthetic lot.
    let roth = state
        .per_account
        .values()
        .find(|a| a.lots.len() == 1)
        .expect("expected an account with exactly one synthetic lot");

    let lot = roth.lots.first().expect("synthetic lot present");
    assert!(
        (lot.us_per_share() - 100.0).abs() < 1e-9,
        "synthetic lot basis_per_unit should be the $100 synthetic share price, got {}",
        lot.us_per_share()
    );
    // acquired_at should be > 1 year before 2026-01-01.
    use domain::time::Date;
    let eval_date = Date::from_ymd(2026, 1, 1).unwrap();
    assert!(
        lot.acquired_at < eval_date,
        "synthetic acquired_at {:?} should be before eval date {:?}",
        lot.acquired_at,
        eval_date
    );
    // 2 years before → 2024-01-01, definitely > 1 year before 2026-01-01.
    assert!(
        lot.acquired_at.year() <= 2024,
        "synthetic acquired_at year {} should be <= 2024",
        lot.acquired_at.year()
    );
}

#[test]
fn fallback_path_balance_preserved() {
    let state = load_fixture();
    // Invented Roth balance is $8,000.
    let roth = state
        .per_account
        .values()
        .find(|a| a.lots.len() == 1)
        .expect("expected an account with exactly one synthetic lot");
    assert!(
        (roth.value().to_f64_lossy() - 8_000.0).abs() < 1.0,
        "Roth IRA balance should be 8000, got {}",
        roth.value().to_f64_lossy()
    );
}

// ─────────────────────────────────────────────────────────────
// Test 3: Balance invariant — CSV sum ≈ declared balance
// ─────────────────────────────────────────────────────────────

#[test]
fn balance_invariant_taxable_account_matches_declared() {
    let state = load_fixture();
    // Invented position values: 100 + 200 + 150 + 50 = 500.
    let taxable = state
        .per_account
        .values()
        .find(|a| a.lots.len() == 4)
        .expect("expected taxable account with 4 lots");
    assert!(
        (taxable.value().to_f64_lossy() - 500.0).abs() < 1.0,
        "Invented taxable balance should be 500, got {}",
        taxable.value().to_f64_lossy()
    );
}

#[test]
fn balance_mismatch_over_one_dollar_is_error() {
    use plan_loader::compile::{CompileError, compile_with_base};
    use plan_loader::schema::Plan;

    // Build an inline plan with a lots_file that sums to a value
    // different from the declared balance by more than $1.00.
    // We use a temp CSV with a single STK row whose PositionValue
    // differs from the declared balance by $5.
    let tmp = tempfile::tempdir().unwrap();
    let csv_path = tmp.path().join("mismatch.csv");
    std::fs::write(
        &csv_path,
        "Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,FifoPnlUnrealized,OpenDateTime,AssetClass,HoldingPeriodDateTime\n\
         \"VTI\",\"10\",\"100.00\",\"1000.00\",\"800.00\",\"200.00\",\"20230101\",\"STK\",\"20230101\"\n",
    )
    .unwrap();

    let yaml = r#"evaluation_date: 2026-01-01
members:
  - name: example_owner
    birth_year: 1970
    sex: male
expenses:
  essential: []
  flexible: []
accounts:
  - name: Brokerage
    owner: example_owner
    type: taxable
    balance: 2000.00
    lots_file: mismatch.csv
"#;

    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let err =
        compile_with_base(plan, Some(tmp.path())).expect_err("expected LotsBalanceMismatch error");
    assert!(
        matches!(err, CompileError::LotsBalanceMismatch { .. }),
        "expected LotsBalanceMismatch, got {err:?}"
    );
}

// ─────────────────────────────────────────────────────────────
// Test 4: Non-STK skip — only STK rows produce lots
// ─────────────────────────────────────────────────────────────

#[test]
fn non_stk_rows_are_skipped() {
    // The fixture CSV has 4 STK rows, 1 CASH row, and 1 FX row.
    // Only the 4 STK rows should appear as lots.
    let state = load_fixture();
    let taxable = state
        .per_account
        .values()
        .find(|a| a.lots.len() == 4)
        .expect("expected account with lots");

    // Exactly 4 lots (AAPL, MSFT, VTI, GOOG) — not 6.
    assert_eq!(
        taxable.lots.len(),
        4,
        "expected 4 lots (STK only), got {}",
        taxable.lots.len()
    );

    // None of the lot symbols should be "USD" or "EUR".
    for lot in taxable.lots.iter() {
        assert!(
            lot.symbol.as_str() != "USD",
            "CASH row should not produce a lot"
        );
        assert!(
            !lot.symbol.as_str().contains("EUR"),
            "FX row should not produce a lot"
        );
    }
}

// ─────────────────────────────────────────────────────────────
// Test: Balance within $1 tolerance is accepted
// ─────────────────────────────────────────────────────────────

#[test]
fn balance_within_one_dollar_tolerance_is_accepted() {
    use plan_loader::compile::compile_with_base;
    use plan_loader::schema::Plan;

    let tmp = tempfile::tempdir().unwrap();
    let csv_path = tmp.path().join("close.csv");
    // PositionValue = 1000.00; declared balance = 1000.50 (diff = $0.50 < $1.00)
    std::fs::write(
        &csv_path,
        "Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,FifoPnlUnrealized,OpenDateTime,AssetClass,HoldingPeriodDateTime\n\
         \"VTI\",\"10\",\"100.00\",\"1000.00\",\"800.00\",\"200.00\",\"20230101\",\"STK\",\"20230101\"\n",
    )
    .unwrap();

    let yaml = r#"evaluation_date: 2026-01-01
members:
  - name: example_owner
    birth_year: 1970
    sex: male
expenses:
  essential: []
  flexible: []
accounts:
  - name: Brokerage
    owner: example_owner
    type: taxable
    balance: 1000.50
    lots_file: close.csv
"#;

    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    // Should not error — diff is $0.50 < $1.00.
    compile_with_base(plan, Some(tmp.path()))
        .expect("balance within $1 tolerance should be accepted");
}

// ─────────────────────────────────────────────────────────────
// equity_fraction field on AccountSpec (ADR 0043)
// ─────────────────────────────────────────────────────────────

#[test]
fn synthetic_accounts_split_by_equity_fraction() {
    use plan_loader::compile::compile_with_base;
    use plan_loader::schema::Plan;

    // Three synthetic (no lots_file) accounts:
    //   - 457b, no equity_fraction → type default 0.0 → single SYNTH_BONDS @ full balance
    //   - taxable, equity_fraction: 1.0 → single SYNTH_STOCKS @ full balance
    //   - taxable, equity_fraction: 0.6 → SYNTH_STOCKS 0.6*bal + SYNTH_BONDS 0.4*bal
    let yaml = r#"evaluation_date: 2026-01-01
members:
  - name: example_owner
    birth_year: 1970
    sex: male
expenses:
  essential: []
  flexible: []
accounts:
  - name: Deferred
    owner: example_owner
    type: 457b
    balance: 100000.00
  - name: AllStocks
    owner: example_owner
    type: taxable
    balance: 200000.00
    equity_fraction: 1.0
  - name: Mixed
    owner: example_owner
    type: taxable
    balance: 50000.00
    equity_fraction: 0.6
"#;

    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let compiled = compile_with_base(plan, None).expect("compile synthetic split plan");
    let holdings = portfolio::project_holdings(&compiled.log).expect("HoldingsProjection");
    let state = holdings;

    // Helper: collect (symbol, quantity) pairs for an account matching a balance.
    let lots_for = |target_balance: f64| -> Vec<(String, f64)> {
        let acct = state
            .per_account
            .values()
            .find(|a| (a.value().to_f64_lossy() - target_balance).abs() < 1.0)
            .unwrap_or_else(|| panic!("no account with balance ~{target_balance}"));
        let mut v: Vec<(String, f64)> = acct
            .lots
            .iter()
            .map(|l| {
                (
                    l.symbol.as_str().to_string(),
                    l.quantity.amount().to_f64().unwrap(),
                )
            })
            .collect();
        v.sort_by(|a, b| a.0.cmp(&b.0));
        v
    };

    // 457b, default 0.0 → single SYNTH_BONDS at full balance.
    let deferred = lots_for(100_000.0);
    assert_eq!(
        deferred.len(),
        1,
        "457b should have exactly one lot, got {deferred:?}"
    );
    assert_eq!(deferred[0].0, "SYNTH_BONDS");
    assert!(
        (deferred[0].1 * 100. - 100_000.0).abs() < 1.0,
        "got {:?}",
        deferred
    );

    // taxable eqf=1.0 → single SYNTH_STOCKS at full balance.
    let all_stocks = lots_for(200_000.0);
    assert_eq!(
        all_stocks.len(),
        1,
        "eqf=1.0 should have one lot, got {all_stocks:?}"
    );
    assert_eq!(all_stocks[0].0, "SYNTH_STOCKS");
    assert!(
        (all_stocks[0].1 * 100. - 200_000.0).abs() < 1.0,
        "got {:?}",
        all_stocks
    );

    // taxable eqf=0.6 → SYNTH_STOCKS 30000 + SYNTH_BONDS 20000.
    let mixed = lots_for(50_000.0);
    assert_eq!(
        mixed.len(),
        2,
        "eqf=0.6 should have two lots, got {mixed:?}"
    );
    // sorted: SYNTH_BONDS, SYNTH_STOCKS
    assert_eq!(mixed[0].0, "SYNTH_BONDS");
    assert!(
        (mixed[0].1 * 100. - 20_000.0).abs() < 1.0,
        "bonds got {:?}",
        mixed
    );
    assert_eq!(mixed[1].0, "SYNTH_STOCKS");
    assert!(
        (mixed[1].1 * 100. - 30_000.0).abs() < 1.0,
        "stocks got {:?}",
        mixed
    );
}

#[test]
fn synthetic_equity_fraction_out_of_range_is_error() {
    use plan_loader::compile::compile_with_base;
    use plan_loader::schema::Plan;

    let yaml = r#"evaluation_date: 2026-01-01
members:
  - name: example_owner
    birth_year: 1970
    sex: male
expenses:
  essential: []
  flexible: []
accounts:
  - name: Bad
    owner: example_owner
    type: taxable
    balance: 1000.00
    equity_fraction: 1.5
"#;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    compile_with_base(plan, None).expect_err("equity_fraction 1.5 should be rejected");
}

#[test]
fn account_spec_parses_equity_fraction() {
    let yaml = r#"
name: Example deferred
owner: example_owner
type: 457b
balance: 12000
equity_fraction: 0.0
"#;
    let spec: plan_loader::schema::AccountSpec = serde_yaml::from_str(yaml).unwrap();
    assert_eq!(spec.equity_fraction, Some(0.0));
}

#[test]
fn actual_purchase_date_is_separate_and_missing_stays_unknown() {
    let tmp = tempfile::tempdir().unwrap();
    let plan_path = tmp.path().join("plan.yaml");
    std::fs::write(
        &plan_path,
        r#"
evaluation_date: 2026-10-05
members: [{name: alice, birth_year: 1980, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
expenses: {essential: [], flexible: []}
"#,
    )
    .unwrap();
    for (open, expected) in [
        (
            "20261001",
            Some(domain::time::Date::from_ymd(2026, 10, 1).unwrap()),
        ),
        ("", None),
    ] {
        std::fs::write(tmp.path().join("lots.csv"), format!(
            "Symbol,Quantity,PositionValue,CostBasisMoney,AssetClass,HoldingPeriodDateTime,OpenDateTime\nABC,10,1000,1200,STK,20200102,{open}\n"
        )).unwrap();
        let compiled = load_plan(&plan_path).unwrap();
        let holdings = portfolio::project_holdings(&compiled.log).unwrap();
        let lot = holdings
            .per_account
            .values()
            .flat_map(|a| &a.lots)
            .next()
            .unwrap();
        assert_eq!(
            lot.acquired_at,
            domain::time::Date::from_ymd(2020, 1, 2).unwrap()
        );
        assert_eq!(lot.purchased_at, expected);
    }
    // An invalid actual date is not silently ignored because the tax date exists.
    for invalid in ["20260230", "bad-date", "2026年0101"] {
        std::fs::write(tmp.path().join("lots.csv"), format!(
            "Symbol,Quantity,PositionValue,CostBasisMoney,AssetClass,HoldingPeriodDateTime,OpenDateTime\nABC,10,1000,1200,STK,20200102,{invalid}\n"
        )).unwrap();
        assert!(load_plan(&plan_path).is_err());
    }
}

#[test]
fn reported_quantities_are_exact_and_skipped_rows_do_not_renumber_sources() {
    let dir = tempfile::tempdir().unwrap();
    let plan = dir.path().join("plan.yaml");
    std::fs::write(&plan, "evaluation_date: 2026-10-05\nmembers: [{name: a, birth_year: 1980, sex: female}]\naccounts: [{name: broker, owner: a, type: taxable, lots_file: lots.csv}]\nexpenses: {essential: [], flexible: []}\n").unwrap();
    for quantity in ["49.999", "1.234567890123456789", "1.25E-8"] {
        std::fs::write(dir.path().join("lots.csv"), format!(
            "Symbol,Quantity,PositionValue,CostBasisMoney,AssetClass,HoldingPeriodDateTime,OpenDateTime\nZERO,0,0,0,STK,20200101,20200101\nABC,{quantity},1000,1200,STK,20200102,20261001\n"
        )).unwrap();
        let loaded = load_plan(&plan).unwrap();
        let holdings = portfolio::project_holdings(&loaded.log).unwrap();
        let sources =
            events::project(&loaded.log, &portfolio::OpeningLotSourcesProjection, None).unwrap();
        let lot = holdings
            .per_account
            .values()
            .flat_map(|a| &a.lots)
            .next()
            .unwrap();
        // Exact to the hundred-millionth of a share the ledger counts in,
        // rounded there where the loader reads it.
        assert_eq!(
            lot.quantity.amount(),
            portfolio::units::round_shares(domain::decimal_serde::parse_exact(quantity).unwrap())
        );
        assert_eq!(sources.values().next().unwrap().position_row, 1);
    }
    std::fs::write(dir.path().join("lots.csv"),
        "Symbol,Quantity,PositionValue,CostBasisMoney,AssetClass,HoldingPeriodDateTime,OpenDateTime\nABC,1e-29,1000,1200,STK,20200102,20261001\n").unwrap();
    assert!(
        load_plan(&plan)
            .unwrap_err()
            .to_string()
            .contains("exact supported decimal")
    );
}

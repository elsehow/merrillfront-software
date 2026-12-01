use plan_loader::{load_plan, plan_fingerprint};
use sha2::{Digest, Sha256};

const CSV: &str = "Symbol,Quantity,PositionValue,CostBasisMoney,AssetClass,HoldingPeriodDateTime,OpenDateTime\nVT,800,80000,0,STK,20170103,20170103\nBND,200,20000,19000,STK,20250530,20250530\n";

fn fixture() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("lots.csv"), CSV).unwrap();
    std::fs::write(dir.path().join("plan.yaml"), r#"
evaluation_date: 2026-09-04
members: [{name: alice, birth_year: 1985, sex: female}]
accounts:
  - {name: taxable, owner: alice, type: taxable, lots_file: lots.csv, opening_basis_file: basis.yaml}
income: []
expenses: {essential: [], flexible: []}
"#).unwrap();
    let hash = format!("{:x}", Sha256::digest(CSV.as_bytes()));
    std::fs::write(
        dir.path().join("basis.yaml"),
        format!(
            r#"
as_of: 2026-09-04
provenance: synthetic native cost estimates
lots_sha256: {hash}
lots:
  - row: 0
    symbol: VT
    cad_per_usd: {{value: 1.2, low: 1.0, high: 1.4, provenance: synthetic May 2025 price and FX}}
  - row: 1
    symbol: BND
    cad_per_usd: {{value: 1.5, low: 1.4, high: 1.6, provenance: synthetic purchase cost}}
"#
        ),
    )
    .unwrap();
    dir
}

#[test]
fn imported_market_exposure_is_independent_of_zero_us_cost_and_native_ca_estimates() {
    let dir = fixture();
    let path = dir.path().join("plan.yaml");
    let compiled = load_plan(&path).unwrap();
    let holdings = events::project(&compiled.log, &portfolio::HoldingsProjection, None).unwrap();
    let accounts = events::project(&compiled.log, &portfolio::AccountProjection, None).unwrap();
    let portfolio = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    let (&id, held) = holdings.per_account.iter().next().unwrap();
    let account = portfolio.account(&id).unwrap();
    assert_eq!(account.equity.value(), 80000.0);
    assert_eq!(account.bond.value(), 20000.0);
    assert_eq!(portfolio.total_balance(), 100000.0);
    assert_eq!(held.lots[0].quantity.amount().to_string(), "800");
    assert_eq!(account.equity.lots[0].basis.us_per_unit, 0.0);
    assert_eq!(account.equity.lots[0].basis.ca_per_unit, 120.0);
    assert_eq!(account.bond.lots[0].basis.us_per_unit, 95.0);
    assert_eq!(account.bond.lots[0].basis.ca_per_unit, 150.0);
    assert_eq!(account.equity.lots[0].acquired_at.year(), 2017);

    let old_hash = plan_fingerprint(&path).unwrap();
    let basis = dir.path().join("basis.yaml");
    std::fs::write(
        &basis,
        std::fs::read_to_string(&basis)
            .unwrap()
            .replace("value: 1.2", "value: 1.1"),
    )
    .unwrap();
    assert_ne!(old_hash, plan_fingerprint(&path).unwrap());
    let revised = load_plan(&path).unwrap();
    let h = events::project(&revised.log, &portfolio::HoldingsProjection, None).unwrap();
    let a = events::project(&revised.log, &portfolio::AccountProjection, None).unwrap();
    let p = sim::PortfolioState::from_holdings_with_accounts(&h, &a);
    let runtime = p.account(h.per_account.keys().next().unwrap()).unwrap();
    assert_eq!(runtime.equity.value(), 80000.0);
    assert_eq!(runtime.equity.lots[0].basis.ca_per_unit, 110.0);
}

#[test]
fn rejects_stale_dates_sources_incomplete_rows_wrong_symbols_and_invalid_ranges() {
    for (from, to) in [
        ("2026-09-04", "2026-09-03"),
        ("row: 1", "row: 0"),
        ("symbol: VT", "symbol: VTI"),
        ("value: 1.2", "value: 2.0"),
        ("low: 1.0", "low: -1.0"),
        ("value: 1.2", "value: .nan"),
    ] {
        let dir = fixture();
        let basis = dir.path().join("basis.yaml");
        std::fs::write(
            &basis,
            std::fs::read_to_string(&basis).unwrap().replace(from, to),
        )
        .unwrap();
        assert!(
            load_plan(dir.path().join("plan.yaml")).is_err(),
            "{from} -> {to}"
        );
    }
    let dir = fixture();
    std::fs::write(dir.path().join("lots.csv"), CSV.replace("19000", "18000")).unwrap();
    assert!(load_plan(dir.path().join("plan.yaml")).is_err());
}

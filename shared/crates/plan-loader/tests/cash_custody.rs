//! Cash declarations must survive ingestion without invented security lots.
use domain::{AccountType, currency::CurrencyFacet};

#[test]
fn declared_cash_preserves_balance_and_owner_without_investment_exposure() {
    for balance in [0., 1234.56] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(
            &path,
            format!(
                r#"
evaluation_date: 2026-10-05
members: [{{name: alice, birth_year: 1985, sex: female}}]
accounts:
  - {{name: cash, owner: alice, type: cash, balance: {balance}, equity_fraction: 1.0}}
income: []
expenses: {{essential: [], flexible: []}}
"#
            ),
        )
        .unwrap();
        let loaded = plan_loader::load_plan(&path).unwrap();
        let holdings = events::project(&loaded.log, &portfolio::HoldingsProjection, None).unwrap();
        let accounts = events::project(&loaded.log, &portfolio::AccountProjection, None).unwrap();
        let (&id, held) = holdings.per_account.iter().next().unwrap();
        assert_eq!(held.balance.to_f64_lossy(), balance);
        assert!(held.lots.is_empty());
        assert_eq!(accounts[&id].account_type, AccountType::Cash);
        assert_eq!(accounts[&id].currency, CurrencyFacet::Usd);
        assert_eq!(
            accounts[&id].tax_attribution,
            domain::tax_attribution::TaxAttribution::SoleOwner(loaded.members["alice"])
        );
        let mut runtime = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        assert_eq!(runtime.account(&id).unwrap().equity.value(), 0.);
        assert_eq!(runtime.account(&id).unwrap().bond.value(), balance);
        runtime
            .install_cash_growth(&std::collections::BTreeMap::from([(
                id,
                sim::portfolio_state::cash::CashGrowth::ConstantNominal,
            )]))
            .unwrap();
        runtime.grow_with_nominal_contracts(0.9, -0.5, 0.1, &Default::default());
        assert!((runtime.total_balance() * 1.1 - balance).abs() < 1e-8);
        assert!(runtime.account(&id).unwrap().bond.lots.is_empty());
    }
}

#[test]
fn invalid_cash_cannot_become_an_implicit_loan_or_disappear() {
    for balance in ["-1", ".nan", ".inf"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(
            &path,
            format!(
                r#"
evaluation_date: 2026-10-05
members: [{{name: alice, birth_year: 1985, sex: female}}]
accounts: [{{name: cash, owner: alice, type: cash, balance: {balance}}}]
income: []
expenses: {{essential: [], flexible: []}}
"#
            ),
        )
        .unwrap();
        assert!(
            plan_loader::load_plan(&path)
                .unwrap_err()
                .to_string()
                .contains("balance must be finite and nonnegative")
        );
    }
}

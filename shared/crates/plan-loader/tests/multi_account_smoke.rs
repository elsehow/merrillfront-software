//! Multi-account smoke test for the v2.0.0 portfolio refactor.
//!
//! Exercises the `accounts:` YAML branch of `plan-loader::compile`:
//!
//! 1. The fixture parses cleanly.
//! 2. Exactly 2 `AccountEvent::Opened` envelopes land in the compiled
//!    `EventLog`, each account's holdings arrive as `TradeEvent::OpeningLot`,
//!    and nothing is recorded as a contribution.
//! 3. Projecting the log via `portfolio::HoldingsProjection` yields a
//!    `Holdings` with 2 entries, and the resulting `PortfolioState` has
//!    2 accounts whose balances total $1,000,000.
//! 4. `proportional_by_balance(state, $100k)` splits the withdrawal
//!    60/40 across the two accounts (matching the 600k/400k balance
//!    ratio), with the sum exactly equal to the requested total.
//!
//! Confirms the routing wiring is real: a real YAML fixture round-trips
//! through `load_plan → EventLog → Holdings → PortfolioState` and the
//! `proportional_by_balance` helper attributes correctly across the
//! resulting accounts.

use domain::currency::{Currency, USD};
use plan_loader::compile::compile;
use plan_loader::schema::Plan;
use plan_loader::{CompileError, load_plan};
use portfolio::AccountEvent;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use sim::{PortfolioState, proportional_by_balance};
use std::path::PathBuf;

fn fixture_path() -> PathBuf {
    // crates/plan-loader/Cargo.toml -> repo root -> data/fixtures/...
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/plan-loader -> crates
    p.pop(); // crates -> repo root
    p.push("data/fixtures/multi_account_smoke.yaml");
    p
}

#[test]
fn multi_account_fixture_synthesizes_two_opened_with_opening_lots_and_no_contributions() {
    let path = fixture_path();
    assert!(path.exists(), "fixture missing at {}", path.display());
    let compiled = load_plan(&path).expect("load multi_account_smoke.yaml");

    // Filter out only the AccountEvent envelopes via the portfolio codec.
    // `decode` returns `Err` for non-AccountEvent envelopes (variant prefix
    // mismatch); count only the `Ok` cases.
    let mut opened = std::collections::BTreeSet::new();
    let mut contributed = 0usize;
    let mut holding = std::collections::BTreeSet::new();
    for env in compiled.log.iter() {
        if let Ok(ev) = portfolio::codec::account::decode(env) {
            match ev {
                AccountEvent::Opened { id, .. } => {
                    opened.insert(id);
                }
                AccountEvent::Contributed { .. } => contributed += 1,
                _ => {}
            }
        }
        if let Ok(portfolio::TradeEvent::OpeningLot { account, .. }) =
            portfolio::codec::trade::decode(env)
        {
            holding.insert(account);
        }
    }
    assert_eq!(
        opened.len(),
        2,
        "expected 2 AccountEvent::Opened, got {}",
        opened.len()
    );
    assert_eq!(holding, opened, "every account holds opening lots");
    assert_eq!(
        contributed, 0,
        "an opening is not a contribution, got {contributed}"
    );
}

#[test]
fn multi_account_fixture_projects_to_two_accounts_summing_to_1m() {
    let path = fixture_path();
    let compiled = load_plan(&path).expect("load multi_account_smoke.yaml");

    let holdings =
        portfolio::project_holdings(&compiled.log).expect("HoldingsProjection on compiled log");
    assert_eq!(
        holdings.per_account.len(),
        2,
        "Holdings should have 2 per-account entries"
    );

    let state = PortfolioState::from_holdings(&holdings);
    assert_eq!(state.account_ids().count(), 2);
    assert!(
        (state.total_balance() - 1_000_000.0).abs() < 1e-6,
        "total_balance = {}",
        state.total_balance()
    );
}

#[test]
fn multi_account_fixture_routes_proportionally_60_40() {
    let path = fixture_path();
    let compiled = load_plan(&path).expect("load multi_account_smoke.yaml");

    let holdings =
        portfolio::project_holdings(&compiled.log).expect("HoldingsProjection on compiled log");
    let state = PortfolioState::from_holdings(&holdings);

    // Withdraw $100k. Expected split: $60k from the $600k balance, $40k
    // from the $400k balance. `proportional_by_balance` enforces the
    // sum-invariant by absorbing residual rounding into the largest-
    // balance account, so the exact split tolerates a sub-cent residual.
    let total = Currency::<USD>::new(Decimal::from_f64(100_000.0).unwrap());
    let split = proportional_by_balance(&state, total);

    assert_eq!(split.len(), 2, "expected 2 attribution entries");

    // Sum-invariant: exact equality.
    let sum: Decimal = split.values().map(|c| c.amount()).sum();
    assert_eq!(sum, total.amount(), "attribution sum must equal total");

    // Sort entries by balance to identify the 60% vs 40% buckets without
    // depending on AccountId ordering. The state's per-account balances
    // are the source of truth for the expected split.
    let mut entries: Vec<(f64, Decimal)> = split
        .iter()
        .map(|(id, c)| (state.account(id).unwrap().balance(), c.amount()))
        .collect();
    entries.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());

    let large_bal = entries[0].0;
    let large_amount = entries[0].1.to_string().parse::<f64>().unwrap();
    let small_bal = entries[1].0;
    let small_amount = entries[1].1.to_string().parse::<f64>().unwrap();

    assert!(
        (large_bal - 600_000.0).abs() < 1e-6,
        "large bal {large_bal}"
    );
    assert!(
        (small_bal - 400_000.0).abs() < 1e-6,
        "small bal {small_bal}"
    );

    // Proportional shares within ADR 0006 / residual-absorption tolerance.
    // Residual absorption is bounded by the per-account share quantization
    // (Decimal scale, well under $1); use $1 as a generous tolerance.
    assert!(
        (large_amount - 60_000.0).abs() < 1.0,
        "large account got {large_amount}; expected ~$60,000"
    );
    assert!(
        (small_amount - 40_000.0).abs() < 1.0,
        "small account got {small_amount}; expected ~$40,000"
    );
}

/// A Plan that declares BOTH `accounts:` (non-empty) AND `initial_wealth: > 0`
/// is ambiguous — the two fields describe the same thing two ways. The loader
/// must surface `AccountsAndInitialWealthConflict` rather than silently
/// merging or preferring one. Locking the invariant via an in-test YAML
/// literal (no fixture file) keeps the negative case self-contained.
#[test]
fn accounts_and_initial_wealth_together_is_error() {
    let yaml = r#"
evaluation_date: 2026-05-22
initial_wealth: 1000000
members:
  - { name: member_a, birth_year: 1990, sex: male }
accounts:
  - name: Brokerage
    owner: member_a
    type: taxable
    balance: 600000
expenses:
  essential: []
  flexible: []
"#;
    let plan: Plan = serde_yaml::from_str(yaml).expect("parse conflict yaml literal");
    let err = compile(plan).expect_err("compile must reject accounts + initial_wealth");
    assert!(
        matches!(err, CompileError::AccountsAndInitialWealthConflict),
        "expected AccountsAndInitialWealthConflict, got {err:?}"
    );
}

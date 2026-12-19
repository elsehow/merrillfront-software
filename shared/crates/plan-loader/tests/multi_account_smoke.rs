//! Multi-account smoke test for the v2.0.0 portfolio refactor.
//!
//! Exercises the `accounts:` YAML branch of `plan-loader::compile`:
//!
//! 1. The fixture parses cleanly.
//! 2. Exactly 2 `AccountEvent::Opened` envelopes land in the compiled
//!    `EventLog`, each account's holdings arrive as `TradeEvent::OpeningLot`,
//!    and nothing is recorded as a contribution.
//! 3. Projecting the log via `portfolio::HoldingsProjection` yields a
//!    `Holdings` with 2 entries whose values total $1,000,000.

use plan_loader::compile::compile;
use plan_loader::schema::Plan;
use plan_loader::{CompileError, load_plan};
use portfolio::AccountEvent;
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

    let total: f64 = holdings
        .per_account
        .values()
        .map(|account| account.value().to_f64_lossy())
        .sum();
    assert!(
        (total - 1_000_000.0).abs() < 1e-6,
        "total balance = {total}"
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

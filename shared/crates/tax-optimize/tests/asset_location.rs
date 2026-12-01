//! `AssetLocator` placement tests.
//!
//! Covers: target-allocation validation, equity-prefers-Roth, bond-
//! prefers-deferred, mixed 60/40 placement on a household with all
//! three of (Roth, Traditional, Taxable), and Plan529 exclusion.

use domain::currency::{Currency, USD};
use domain::id::{AccountId, MemberId};
use domain::{AccountType, AssetClass};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;
use tax_optimize::asset_location::{
    AccountInput, AllocationWeight, AssetLocationError, AssetLocator, TargetAllocation,
};

fn weight(s: &str) -> AllocationWeight {
    AllocationWeight::new(Decimal::from_str(s).unwrap()).unwrap()
}

fn target_60_40() -> TargetAllocation {
    TargetAllocation {
        equity: weight("0.60"),
        bond: weight("0.40"),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    }
}

fn dollars(n: i64) -> Currency<USD> {
    Currency::new(Decimal::new(n, 0))
}

fn sum_for(
    plan: &[tax_optimize::asset_location::PlacementEntry],
    account: AccountId,
    class: AssetClass,
) -> Currency<USD> {
    plan.iter()
        .filter(|p| p.account_id == account && p.asset_class == class)
        .fold(Currency::<USD>::zero(), |acc, p| acc + p.amount)
}

#[test]
fn target_allocation_must_sum_to_one() {
    let bad = TargetAllocation {
        equity: weight("0.5"),
        bond: weight("0.3"),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    };
    assert_eq!(
        bad.validated().unwrap_err(),
        AssetLocationError::NotNormalized(Decimal::from_str("0.8").unwrap())
    );
    assert!(target_60_40().validated().is_ok());
}

#[test]
fn equity_prefers_roth_then_taxable_then_deferred() {
    let roth = AccountId::new();
    let traditional = AccountId::new();
    let taxable = AccountId::new();
    let accounts = vec![
        AccountInput {
            id: roth,
            balance: dollars(50_000),
            account_type: AccountType::RothIra,
        },
        AccountInput {
            id: traditional,
            balance: dollars(50_000),
            account_type: AccountType::TraditionalIra,
        },
        AccountInput {
            id: taxable,
            balance: dollars(100_000),
            account_type: AccountType::Taxable,
        },
    ];
    // 100% equity isolates equity ordering across all three tiers.
    let target = TargetAllocation {
        equity: weight("1"),
        bond: AllocationWeight::zero(),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    };
    let plan = AssetLocator::locate(&target, &accounts);

    // Total $200K. Equity fills Roth ($50K) → Taxable ($100K) → Traditional ($50K).
    assert_eq!(sum_for(&plan, roth, AssetClass::Equity), dollars(50_000));
    assert_eq!(
        sum_for(&plan, taxable, AssetClass::Equity),
        dollars(100_000)
    );
    assert_eq!(
        sum_for(&plan, traditional, AssetClass::Equity),
        dollars(50_000)
    );
}

#[test]
fn bond_prefers_deferred_then_tfsa_then_roth_then_taxable() {
    let traditional = AccountId::new();
    let tfsa = AccountId::new();
    let roth = AccountId::new();
    let taxable = AccountId::new();
    let accounts = vec![
        AccountInput {
            id: traditional,
            balance: dollars(40_000),
            account_type: AccountType::TraditionalIra,
        },
        AccountInput {
            id: tfsa,
            balance: dollars(20_000),
            account_type: AccountType::Tfsa,
        },
        AccountInput {
            id: roth,
            balance: dollars(10_000),
            account_type: AccountType::RothIra,
        },
        AccountInput {
            id: taxable,
            balance: dollars(30_000),
            account_type: AccountType::Taxable,
        },
    ];
    let target = TargetAllocation {
        equity: AllocationWeight::zero(),
        bond: weight("1"),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    };
    let plan = AssetLocator::locate(&target, &accounts);

    // Total $100K. Bond fills Traditional ($40K) → TFSA ($20K) → Roth ($10K) → Taxable ($30K).
    assert_eq!(
        sum_for(&plan, traditional, AssetClass::Bond),
        dollars(40_000)
    );
    assert_eq!(sum_for(&plan, tfsa, AssetClass::Bond), dollars(20_000));
    assert_eq!(sum_for(&plan, roth, AssetClass::Bond), dollars(10_000));
    assert_eq!(sum_for(&plan, taxable, AssetClass::Bond), dollars(30_000));
}

#[test]
fn mixed_60_40_places_equity_in_roth_and_bonds_in_deferred() {
    let roth = AccountId::new();
    let traditional = AccountId::new();
    let taxable = AccountId::new();
    let accounts = vec![
        AccountInput {
            id: roth,
            balance: dollars(60_000),
            account_type: AccountType::RothIra,
        },
        AccountInput {
            id: traditional,
            balance: dollars(40_000),
            account_type: AccountType::TraditionalIra,
        },
        AccountInput {
            id: taxable,
            balance: dollars(100_000),
            account_type: AccountType::Taxable,
        },
    ];
    let plan = AssetLocator::locate(&target_60_40(), &accounts);

    // Total $200K → $120K equity, $80K bond.
    // Equity tier order: Roth (cap $60K) → Taxable (cap $100K) → Traditional ($40K).
    //   $120K equity ⇒ Roth $60K + Taxable $60K. Traditional gets $0 equity.
    // Bond tier order: Traditional ($40K remaining) → TFSA (none) → Roth ($0 left) →
    //   Taxable ($40K remaining).
    //   $80K bond ⇒ Traditional $40K + Taxable $40K.
    assert_eq!(sum_for(&plan, roth, AssetClass::Equity), dollars(60_000));
    assert_eq!(sum_for(&plan, taxable, AssetClass::Equity), dollars(60_000));
    assert_eq!(
        sum_for(&plan, traditional, AssetClass::Equity),
        Currency::zero()
    );

    assert_eq!(
        sum_for(&plan, traditional, AssetClass::Bond),
        dollars(40_000)
    );
    assert_eq!(sum_for(&plan, taxable, AssetClass::Bond), dollars(40_000));
    assert_eq!(sum_for(&plan, roth, AssetClass::Bond), Currency::zero());

    // Total preservation: per-account sums match input balances.
    for acct in &accounts {
        let used = plan
            .iter()
            .filter(|p| p.account_id == acct.id)
            .fold(Currency::<USD>::zero(), |acc, p| acc + p.amount);
        assert_eq!(
            used, acct.balance,
            "account {:?} fully placed",
            acct.account_type
        );
    }
}

#[test]
fn plan529_is_excluded_from_placement() {
    let beneficiary = MemberId::new();
    let p529 = AccountId::new();
    let taxable = AccountId::new();
    let accounts = vec![
        AccountInput {
            id: p529,
            balance: dollars(50_000),
            account_type: AccountType::Plan529 { beneficiary },
        },
        AccountInput {
            id: taxable,
            balance: dollars(50_000),
            account_type: AccountType::Taxable,
        },
    ];
    // Total dollar basis is $100K (both balances), so 100% equity →
    // $100K equity target. But Plan529 is excluded; only $50K of
    // capacity (Taxable) is available. Plan must place $50K into
    // Taxable and leave Plan529 untouched.
    let target = TargetAllocation {
        equity: weight("1"),
        bond: AllocationWeight::zero(),
        reit: AllocationWeight::zero(),
        cash: AllocationWeight::zero(),
    };
    let plan = AssetLocator::locate(&target, &accounts);
    assert_eq!(sum_for(&plan, taxable, AssetClass::Equity), dollars(50_000));
    assert_eq!(sum_for(&plan, p529, AssetClass::Equity), Currency::zero());
    // No 529 row at all.
    assert!(plan.iter().all(|p| p.account_id != p529));
}

#[test]
fn empty_accounts_yields_empty_plan() {
    let plan = AssetLocator::locate(&target_60_40(), &[]);
    assert!(plan.is_empty());
}

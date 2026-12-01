use domain::{
    currency::{CAD, Currency, USD},
    id::{AccountId, MemberId},
};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use tax::ca::currency::usd_cash::{Book, Custody};

fn usd(amount: i64) -> Currency<USD> {
    Currency::new(Decimal::from(amount))
}
fn cad(amount: i64) -> Currency<CAD> {
    Currency::new(Decimal::from(amount))
}

#[test]
fn tiny_cash_receipts_survive_larger_balances_spending_and_archive() {
    let owner = MemberId::new();
    let [a, b] = [AccountId::new(), AccountId::new()];
    let mut book = Book::from_opening(
        [
            (
                a,
                Custody {
                    owner,
                    units: usd(1000),
                },
            ),
            (
                b,
                Custody {
                    owner,
                    units: usd(0),
                },
            ),
        ]
        .into(),
        &[(owner, cad(1000))].into(),
    )
    .unwrap();
    let tiny = Decimal::new(1, 28);
    book.acquire(a, Currency::new(tiny), Currency::new(tiny))
        .unwrap();
    assert_eq!(
        book.custody(a).unwrap().units.amount().to_string(),
        "1000.0000000000000000000000000001"
    );
    book = restored(&book);
    let mut full = book.clone();
    let all = full.custody(a).unwrap().units;
    full.transfer_exact(a, b, all.clone()).unwrap();
    full = restored(&full);
    assert!(full.custody(a).unwrap().units.amount().is_zero());
    assert_eq!(full.custody(b).unwrap().units, all);
    let sale = full.dispose_exact(b, all.clone(), cad(1000)).unwrap();
    assert_eq!(sale.units, all);
    assert_eq!(sale.gain, cad(0));
    assert!(full.custody(b).unwrap().units.amount().is_zero());
    assert_eq!(book.dispose(a, usd(1000), cad(1000)).unwrap().gain, cad(0));
    assert_eq!(book.custody(a).unwrap().units, Currency::<USD>::new(tiny));
    assert_eq!(book.owner_cost(owner).unwrap(), Currency::<CAD>::new(tiny));
    book.transfer(a, b, Currency::new(tiny)).unwrap();
    book = restored(&book);
    assert_eq!(
        book.dispose(b, Currency::new(tiny), Currency::new(tiny))
            .unwrap()
            .gain,
        cad(0)
    );
    assert_eq!(book.owner_cost(owner).unwrap(), cad(0));
}
fn fixture() -> (Book, [AccountId; 3], [MemberId; 2]) {
    let owners = [MemberId::new(), MemberId::new()];
    let accounts = [AccountId::new(), AccountId::new(), AccountId::new()];
    let book = Book::from_opening(
        BTreeMap::from([
            (
                accounts[0],
                Custody {
                    owner: owners[0],
                    units: usd(1000),
                },
            ),
            (
                accounts[1],
                Custody {
                    owner: owners[0],
                    units: usd(1000),
                },
            ),
            (
                accounts[2],
                Custody {
                    owner: owners[1],
                    units: usd(1000),
                },
            ),
        ]),
        &BTreeMap::from([(owners[0], cad(3000)), (owners[1], cad(2000))]),
    )
    .unwrap();
    (book, accounts, owners)
}

fn restored(book: &Book) -> Book {
    let bytes = serde_json::to_vec(&book.archive()).unwrap();
    let archive: tax::ca::currency::usd_cash::archive::Archive =
        serde_json::from_slice(&bytes).unwrap();
    let copy = archive.restore().unwrap();
    assert_eq!(&copy, book);
    assert_eq!(serde_json::to_vec(&copy.archive()).unwrap(), bytes);
    copy
}

#[test]
fn older_decimal_custody_archives_still_restore() {
    let (book, _, _) = fixture();
    let mut value = serde_json::to_value(book.archive()).unwrap();
    assert_eq!(value["schema_version"], 3);
    for version in [1, 2] {
        value["schema_version"] = serde_json::json!(version);
        let archive: tax::ca::currency::usd_cash::archive::Archive =
            serde_json::from_value(value.clone()).unwrap();
        assert_eq!(archive.restore().unwrap(), book);
    }
}

#[test]
fn archive_preserves_cost_through_spending_transfer_and_owner_carryover() {
    let (mut book, [a, b, other], [owner, survivor]) = fixture();
    book.acquire(a, usd(3), cad(1)).unwrap(); // recurring pooled unit cost
    book.dispose(b, usd(117), cad(160)).unwrap();
    let mut copy = restored(&book);
    for ledger in [&mut book, &mut copy] {
        ledger.transfer(a, b, usd(300)).unwrap();
        ledger.carry_owner_cost(owner, survivor).unwrap();
    }
    assert_eq!(copy, book);
    copy = restored(&copy); // old owner's empty pool remains
    for account in [a, b, other] {
        let held = book.custody(account).unwrap().units;
        assert_eq!(
            book.dispose_exact(account, held.clone(), cad(1234))
                .unwrap(),
            copy.dispose_exact(account, held, cad(1234)).unwrap()
        );
    }
    copy = restored(&copy); // fully disposed pool retains exact representation
    for ledger in [&mut book, &mut copy] {
        ledger.acquire(a, usd(7), cad(10)).unwrap();
    }
    assert_eq!(
        book.dispose(a, usd(3), cad(5)).unwrap(),
        copy.dispose(a, usd(3), cad(5)).unwrap()
    );
    assert_eq!(copy, book);
}

#[test]
fn archive_retains_explicit_zero_opening_without_inventing_a_pool() {
    let account = AccountId::new();
    let owner = MemberId::new();
    let book = Book::from_opening(
        BTreeMap::from([(
            account,
            Custody {
                owner,
                units: usd(0),
            },
        )]),
        &BTreeMap::from([(owner, cad(0))]),
    )
    .unwrap();
    let mut copy = restored(&book);
    copy.acquire(account, usd(1), cad(2)).unwrap();
    assert_eq!(copy.dispose(account, usd(1), cad(3)).unwrap().gain, cad(1));
    restored(&Book::from_opening(BTreeMap::new(), &BTreeMap::new()).unwrap());
}

#[test]
fn archive_rejects_inconsistent_cash_custody_and_cost_pools() {
    use serde_json::json;
    use tax::ca::currency::usd_cash::archive::Archive;
    let (book, _, _) = fixture();
    let value = serde_json::to_value(book.archive()).unwrap();
    let reject = |value| {
        assert!(
            serde_json::from_value::<Archive>(value)
                .map_or(true, |archive| archive.restore().is_err())
        );
    };
    for (path, replacement) in [
        ("/schema_version", json!(4)),
        ("/custody/0/1/units", json!("-1")),
        ("/custody/0/1/units", json!("999")),
        ("/pools/0/1", json!("not USD cash")),
        ("/pools/0/2", json!("999")),
        ("/pools/0/3", json!("-1")),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        reject(changed);
    }
    for path in ["/custody", "/pools"] {
        let mut changed = value.clone();
        let rows = changed.pointer_mut(path).unwrap().as_array_mut().unwrap();
        rows.push(rows[0].clone());
        reject(changed);
        let mut changed = value.clone();
        changed
            .pointer_mut(path)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .clear();
        reject(changed);
    }
    restored(&book);
}

#[test]
fn spending_uses_owner_pool_and_transfers_preserve_it() {
    let (mut book, [a, b, other], [owner, other_owner]) = fixture();
    // Transfer custody without disposing USD or resetting its historic cost.
    book.transfer(a, b, usd(800)).unwrap();
    assert_eq!(book.custody(a).unwrap().units, usd(200));
    assert_eq!(book.custody(b).unwrap().units, usd(1800));
    assert_eq!(book.owner_cost(owner).unwrap(), cad(3000));
    let receipt = book.dispose(b, usd(600), cad(750)).unwrap();
    assert_eq!(receipt.cost, cad(900));
    assert_eq!(receipt.gain, cad(-150));
    assert_eq!(book.owner_cost(owner).unwrap(), cad(2100));
    assert_eq!(book.custody(other).unwrap().units, usd(1000));
    assert_eq!(book.owner_cost(other_owner).unwrap(), cad(2000));
    // New sale proceeds pool at their acquisition value, not prior FX cost.
    book.acquire(a, usd(600), cad(1900)).unwrap();
    assert_eq!(book.owner_cost(owner).unwrap(), cad(4000));
    let receipt = book.dispose(b, usd(1200), cad(2700)).unwrap();
    assert_eq!(receipt.cost, cad(2400));
    assert_eq!(receipt.gain, cad(300));
    assert_eq!(book.owner_cost(owner).unwrap(), cad(1600));
    book.dispose(a, usd(800), cad(1600)).unwrap();
    assert_eq!(book.owner_cost(owner).unwrap(), cad(0));
    // Fully emptied pools have no stale cost when acquired again.
    book.acquire(b, usd(50), cad(100)).unwrap();
    assert_eq!(book.dispose(b, usd(50), cad(120)).unwrap().gain, cad(20));
}

#[test]
fn invalid_funding_does_not_change_cash_or_cost_and_forks_are_isolated() {
    let (mut book, [a, b, other], [owner, _]) = fixture();
    let original = book.clone();
    assert!(book.dispose(a, usd(1001), cad(1500)).is_err());
    assert!(book.dispose(a, usd(0), cad(0)).is_err());
    assert!(book.dispose(a, usd(1), cad(-1)).is_err());
    assert!(book.acquire(a, usd(1), cad(-1)).is_err());
    assert!(book.acquire(AccountId::new(), usd(1), cad(1)).is_err());
    assert!(book.transfer(a, other, usd(100)).is_err());
    assert!(book.transfer(a, a, usd(100)).is_err());
    assert!(book.transfer(a, b, usd(1001)).is_err());
    assert_eq!(book, original);
    let mut branch = book.clone();
    branch.dispose(a, usd(1000), cad(1700)).unwrap();
    assert_eq!(book, original);
    assert_eq!(branch.owner_cost(owner).unwrap(), cad(1500));
}

#[test]
fn opening_cost_is_required_and_balance_is_not_a_cost_estimate() {
    let a = AccountId::new();
    let owner = MemberId::new();
    let balances = BTreeMap::from([(
        a,
        Custody {
            owner,
            units: usd(100),
        },
    )]);
    assert!(Book::from_opening(balances.clone(), &BTreeMap::new()).is_err());
    assert!(Book::from_opening(balances.clone(), &BTreeMap::from([(owner, cad(-1))])).is_err());
    assert!(
        Book::from_opening(
            balances.clone(),
            &BTreeMap::from([(MemberId::new(), cad(100))])
        )
        .is_err()
    );
    let mut book = Book::from_opening(balances, &BTreeMap::from([(owner, cad(200))])).unwrap();
    assert_eq!(book.dispose(a, usd(100), cad(130)).unwrap().gain, cad(-70));
    let empty = BTreeMap::from([(
        a,
        Custody {
            owner,
            units: usd(0),
        },
    )]);
    assert!(Book::from_opening(empty.clone(), &BTreeMap::from([(owner, cad(1))])).is_err());
    let mut book = Book::from_opening(empty, &BTreeMap::from([(owner, cad(0))])).unwrap();
    book.acquire(a, usd(100), cad(140)).unwrap();
    assert_eq!(book.owner_cost(owner).unwrap(), cad(140));
}

#[test]
fn cost_overflow_is_atomic_but_exact_small_disposals_are_supported() {
    let a = AccountId::new();
    let owner = MemberId::new();
    let huge = Currency::new(Decimal::MAX);
    let mut book = Book::from_opening(
        BTreeMap::from([(a, Custody { owner, units: huge })]),
        &BTreeMap::from([(owner, Currency::new(Decimal::MAX))]),
    )
    .unwrap();
    let before = book.clone();
    assert!(book.acquire(a, usd(1), cad(1)).is_err());
    assert_eq!(book, before);
    let tiny = Decimal::new(1, 28);
    let disposed = book.dispose(a, Currency::new(tiny), cad(0)).unwrap();
    assert_eq!(disposed.cost, Currency::<CAD>::new(tiny));
    let remaining = book.custody(a).unwrap().units.amount();
    assert!(remaining.to_decimal().is_none());
    assert_eq!(
        remaining.add(&tax::quantity::ExactUnits::from_decimal(tiny)),
        tax::quantity::ExactUnits::from_decimal(Decimal::MAX)
    );
    restored(&book);
}

#[test]
fn admitted_owner_carryover_preserves_deposits_and_pools_historical_cost() {
    let (mut book, [a, b, c], [from, to]) = fixture();
    let mut accounts = book.carry_owner_cost(from, to).unwrap();
    accounts.sort();
    let mut expected = vec![a, b];
    expected.sort();
    assert_eq!(accounts, expected);
    for id in [a, b, c] {
        assert_eq!(
            book.custody(id).unwrap(),
            Custody {
                owner: to,
                units: tax::quantity::ExactCurrency::new(tax::quantity::ExactUnits::from_decimal(
                    Decimal::from(1000)
                ))
            }
        );
    }
    assert!(book.owner_cost(from).is_err());
    assert!(
        (book.owner_cost(to).unwrap().amount() - Decimal::from(5000)).abs() < Decimal::new(1, 20)
    );
    // The later disposition uses the merged historic cost, not date-of-death FX.
    let sale = book.dispose(a, usd(300), cad(600)).unwrap();
    assert!((sale.cost.amount() - Decimal::from(500)).abs() < Decimal::new(1, 20));
    assert!((sale.gain.amount() - Decimal::from(100)).abs() < Decimal::new(1, 20));
    assert_eq!(sale.owner, to);
    let before = book.clone();
    assert!(book.carry_owner_cost(from, to).is_err());
    assert!(book.carry_owner_cost(to, to).is_err());
    assert_eq!(book, before);
}

#[test]
fn owner_carryover_handles_empty_custody_and_rejects_overflow_atomically() {
    let (mut book, [a, b, _], [from, to]) = fixture();
    book.dispose(a, usd(1000), cad(1500)).unwrap();
    book.dispose(b, usd(1000), cad(1500)).unwrap();
    book.carry_owner_cost(from, to).unwrap();
    assert_eq!(
        book.custody(a).unwrap(),
        Custody {
            owner: to,
            units: tax::quantity::ExactCurrency::new(tax::quantity::ExactUnits::default())
        }
    );
    assert_eq!(book.owner_cost(to).unwrap(), cad(2000));

    let mut huge = Book::from_opening(
        BTreeMap::from([
            (
                a,
                Custody {
                    owner: from,
                    units: Currency::new(Decimal::MAX),
                },
            ),
            (
                b,
                Custody {
                    owner: to,
                    units: usd(1),
                },
            ),
        ]),
        &BTreeMap::from([(from, Currency::new(Decimal::MAX)), (to, cad(1))]),
    )
    .unwrap();
    let before = huge.clone();
    assert!(huge.carry_owner_cost(from, to).is_err());
    assert_eq!(huge, before);
}

#[test]
fn terminal_mark_uses_nominal_currency_cost_without_a_cash_disposition() {
    let (book, [a, b, _], [owner, other]) = fixture();
    let initial = book.clone();
    for (fx, gain) in [(Decimal::new(5, 1), 1000), (Decimal::ONE, -1000)] {
        let marks = book.terminal_dispositions(owner, fx).unwrap();
        assert_eq!(marks.len(), 2);
        assert!(
            marks
                .iter()
                .all(|m| [a, b].contains(&m.account) && m.owner == owner)
        );
        assert_eq!(
            marks.iter().map(|m| m.gain.amount()).sum::<Decimal>(),
            Decimal::from(gain)
        );
        assert_eq!(
            marks.iter().map(|m| m.cost.amount()).sum::<Decimal>(),
            Decimal::from(3000)
        );
        assert_eq!(book, initial);
    }
    assert_eq!(
        book.terminal_dispositions(other, Decimal::ONE)
            .unwrap()
            .len(),
        1
    );
    assert!(book.terminal_dispositions(owner, Decimal::ZERO).is_err());
    assert!(
        book.terminal_dispositions(owner, Decimal::NEGATIVE_ONE)
            .is_err()
    );
    assert_eq!(book, initial);
}

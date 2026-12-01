use domain::{
    AccountType,
    currency::{Currency, CurrencyFacet},
    id::{AccountId, LotId, MemberId},
    quantity::Quantity,
    symbol::Symbol,
    tax_attribution::TaxAttribution,
    time::Date,
};
use portfolio::{Account, AccountHoldings, Holdings, Lot, LotBasis};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb_book::audit::{BasisAddition, Point};
use tax::ca::acb_book::{Book, PropertyBinding};

#[path = "ca_acb_book/archive.rs"]
mod archives;
#[path = "ca_acb_book/finalization_archive.rs"]
mod finalization_archives;
#[path = "ca_acb_book/named.rs"]
mod named_history;
#[path = "ca_acb_book/observed.rs"]
mod observed_custody;
#[path = "ca_acb_book/property_window.rs"]
mod property_windows;

fn dated_book(f: &Fixture) -> Book {
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    book.begin_accounting_date(Date::from_ymd(2026, 12, 15).unwrap())
        .unwrap();
    book
}

#[test]
fn full_sale_archive_and_owner_transfer_preserve_non_decimal_pool_remainders() {
    use tax::quantity::ExactUnits;
    let f = fixture();
    let mut book = dated_book(&f);
    let binding = &f.bindings[0];
    let source = Decimal::from_str_exact("68.93700795598534999999999998").unwrap();
    let total = Decimal::from_str_exact("953.9295607012836343591920183").unwrap();
    let initial = book
        .owner_pool_shares(binding.account, binding.lot)
        .unwrap()
        .amount();
    let middle = ExactUnits::from_decimal(total)
        .checked_sub(&initial)
        .unwrap()
        .checked_sub(&ExactUnits::from_decimal(source))
        .unwrap()
        .checked_sub(&ExactUnits::from_decimal(Decimal::from(500)))
        .unwrap()
        .to_decimal()
        .unwrap();
    let sold = LotId::new();
    for (lot, quantity) in [
        (sold, source),
        (LotId::new(), middle),
        (LotId::new(), Decimal::from(500)),
    ] {
        book.acquire(
            PropertyBinding {
                lot,
                ..binding.clone()
            },
            Symbol::new("A"),
            quantity,
            Currency::from_f64(100.),
        )
        .unwrap();
    }
    assert_eq!(
        book.owner_pool_shares(binding.account, binding.lot)
            .unwrap()
            .amount(),
        total
    );
    let expected_basis = book.basis_for_lot(binding.account, sold).unwrap();
    let result = book
        .dispose(binding.account, sold, source, Currency::from_f64(90.))
        .unwrap();
    assert_eq!(
        result.gain.amount(),
        Decimal::from(90) - expected_basis.amount() * source
    );
    let remaining = book
        .owner_pool_shares(binding.account, binding.lot)
        .unwrap()
        .amount();
    assert_eq!(remaining.to_decimal(), None);
    assert_eq!(remaining.to_string(), "884.99255274529828435919201832");
    assert_eq!(
        book.native_position(binding.account, sold).unwrap().1,
        Decimal::ZERO
    );
    assert_eq!(book.archive().restore().unwrap(), book);
    let owner = book.tax_owner(binding.account).unwrap();
    let recipient = MemberId::new();
    book.carry_owner_cost(owner, recipient).unwrap();
    assert_eq!(
        book.owner_pool_shares(binding.account, binding.lot)
            .unwrap()
            .amount(),
        remaining
    );
    assert_eq!(book.archive().restore().unwrap(), book);
    let live: Vec<_> = book
        .tax_accounts()
        .filter(|(_, member)| *member == recipient)
        .flat_map(|(account, _)| {
            book.account_positions(account)
                .unwrap()
                .filter(|(_, _, q)| *q > Decimal::ZERO)
                .map(move |(lot, _, q)| (account, lot, q))
        })
        .collect();
    for (account, lot, quantity) in live {
        book.dispose(account, lot, quantity, Currency::from_f64(1.))
            .unwrap();
    }
    assert!(
        book.owner_pool_shares(binding.account, binding.lot)
            .unwrap()
            .amount()
            .is_zero()
    );
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn custody_aggregation_is_exact_across_repartition_archive_and_owner_carryover() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let binding = &f.bindings[0];
    let big = LotId::from_path_local(0, 0);
    let a = LotId::from_path_local(0, 1);
    let b = LotId::from_path_local(0, 2);
    let pieces = [
        (big, Decimal::from(800)),
        (a, Decimal::new(6, 26)),
        (b, Decimal::new(4, 26)),
    ];
    for (lot, units) in [pieces[1], pieces[2], pieces[0]] {
        book.acquire(
            PropertyBinding {
                lot,
                ..binding.clone()
            },
            Symbol::new("A"),
            units,
            Currency::from_f64(1.),
        )
        .unwrap();
    }
    assert_eq!(book.archive().restore().unwrap(), book);
    let merged = LotId::new();
    let total = Decimal::from_str_exact("800.0000000000000000000000001").unwrap();
    book.repartition(binding.account, &[big, a, b], &[(merged, total)])
        .unwrap();
    book.repartition(
        binding.account,
        &[merged],
        &[
            (LotId::new(), pieces[0].1),
            (LotId::new(), pieces[1].1),
            (LotId::new(), pieces[2].1),
        ],
    )
    .unwrap();
    let before = book
        .owner_pool_shares(binding.account, binding.lot)
        .unwrap();
    let owner = book.tax_owner(binding.account).unwrap();
    book.carry_owner_cost(owner, MemberId::new()).unwrap();
    assert_eq!(
        book.owner_pool_shares(binding.account, binding.lot)
            .unwrap(),
        before
    );
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn repartition_accepts_exact_aggregate_beyond_one_decimal_but_never_a_rounded_lot() {
    let f = fixture();
    let mut book = dated_book(&f);
    let binding = &f.bindings[0];
    let quantity = Decimal::from_str_exact("40.000000000000000000000000001").unwrap();
    let sources = [LotId::new(), LotId::new()];
    for lot in sources {
        book.acquire(
            PropertyBinding {
                lot,
                ..binding.clone()
            },
            Symbol::new("A"),
            quantity,
            Currency::from_f64(1.),
        )
        .unwrap();
    }
    let before = book.clone();
    assert!(
        book.repartition(
            binding.account,
            &sources,
            &[(LotId::new(), Decimal::from(80))]
        )
        .is_err()
    );
    assert_eq!(book, before);
    let destinations = [(LotId::new(), quantity), (LotId::new(), quantity)];
    book.repartition(binding.account, &sources, &destinations)
        .unwrap();
    assert_eq!(
        book.owner_pool_shares(binding.account, destinations[0].0)
            .unwrap(),
        before
            .owner_pool_shares(binding.account, sources[0])
            .unwrap()
    );
    assert_eq!(book.archive().restore().unwrap(), book);
    for (lot, units) in destinations {
        book.dispose(binding.account, lot, units, Currency::from_f64(1.))
            .unwrap();
    }
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn repartition_rejects_inexact_property_conversion_before_mutating_custody() {
    let f = fixture();
    let mut book = dated_book(&f);
    let source = LotId::new();
    let binding = PropertyBinding {
        lot: source,
        shares_per_native_unit: Decimal::new(5, 1),
        ..f.bindings[0].clone()
    };
    book.acquire(
        binding.clone(),
        Symbol::new("A"),
        Decimal::new(1, 27),
        Currency::zero(),
    )
    .unwrap();
    let before = book.clone();
    assert_eq!(
        book.repartition(
            binding.account,
            &[source],
            &[
                (source, Decimal::new(1, 28)),
                (LotId::new(), Decimal::new(9, 28))
            ]
        ),
        Err("ACB repartition destination property conversion loses precision")
    );
    assert_eq!(book, before);
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn acquisition_preserves_every_source_digit_across_a_pool_width_boundary() {
    let f = fixture();
    let mut book = dated_book(&f);
    let old = &f.bindings[0];
    let target = Decimal::from_str_exact("700.12345678901234567890123456").unwrap();
    let prior = book
        .owner_pool_shares(old.account, old.lot)
        .unwrap()
        .amount();
    let binding = PropertyBinding {
        lot: LotId::new(),
        ..old.clone()
    };
    book.acquire(
        binding.clone(),
        Symbol::new("A"),
        target - prior.to_decimal().unwrap(),
        Currency::from_f64(10.),
    )
    .unwrap();
    let fresh = PropertyBinding {
        lot: LotId::new(),
        ..binding
    };
    let proposed = Decimal::from_str_exact("123.3255359904447").unwrap();
    let before = book.clone();
    assert_eq!(
        book.acquisition_shares(&fresh, proposed).unwrap(),
        Some(Quantity::new(proposed))
    );
    let fitted = proposed;
    assert_eq!(book, before);
    book.acquire(
        fresh.clone(),
        Symbol::new("A"),
        fitted,
        Currency::from_f64(30.),
    )
    .unwrap();
    let combined = book
        .owner_pool_shares(old.account, old.lot)
        .unwrap()
        .amount();
    assert_eq!(
        combined
            .checked_sub(&tax::quantity::ExactUnits::from_decimal(target))
            .unwrap(),
        fitted
    );
    assert_eq!(
        combined
            .checked_sub(&tax::quantity::ExactUnits::from_decimal(fitted))
            .unwrap(),
        target
    );
    book.dispose(fresh.account, fresh.lot, fitted, Currency::from_f64(30.))
        .unwrap();
    assert_eq!(
        book.owner_pool_shares(old.account, old.lot)
            .unwrap()
            .amount(),
        target
    );
}

#[test]
fn acquisition_precision_query_preserves_source_units_and_requires_exact_property_conversion() {
    let f = fixture();
    let mut book = dated_book(&f);
    let binding = PropertyBinding {
        lot: LotId::new(),
        shares_per_native_unit: Decimal::from_str_exact("0.1234567890123456789012345678").unwrap(),
        ..f.bindings[0].clone()
    };
    let before = book.clone();
    // Decimal::checked_mul can silently round this conversion. Admission
    // must instead expose the lost precision before a tax pool is mutated.
    let native = Decimal::from_str_exact("0.1111111111111111111111111111").unwrap();
    assert!(native.checked_mul(binding.shares_per_native_unit).is_some());
    assert_eq!(book.acquisition_shares(&binding, native).unwrap(), None);
    assert!(
        book.acquire(
            binding.clone(),
            Symbol::new("A"),
            native,
            Currency::from_f64(10.)
        )
        .is_err()
    );
    assert_eq!(book, before);
    let exact = PropertyBinding {
        shares_per_native_unit: Decimal::new(125, 3),
        ..binding
    };
    assert_eq!(
        book.acquisition_shares(&exact, Decimal::from(8)).unwrap(),
        Some(Quantity::new(Decimal::ONE))
    );
    assert_eq!(book, before);
    book.acquire(
        exact.clone(),
        Symbol::new("A"),
        Decimal::from(8),
        Currency::from_f64(10.),
    )
    .unwrap();
    assert_eq!(
        book.native_position(exact.account, exact.lot).unwrap().1,
        Decimal::from(8)
    );
    assert!(book.acquisition_shares(&exact, Decimal::from(8)).is_err());
}

fn addition(f: &Fixture, id: &str, effective: Point, amount: f64) -> BasisAddition {
    BasisAddition {
        id: id.into(),
        effective,
        account: f.ids[0].0,
        lot: f.ids[0].1,
        amount: Currency::from_f64(amount),
    }
}

fn assert_same_cost_and_custody(a: &Book, b: &Book) {
    assert_eq!(
        a.tax_accounts().collect::<Vec<_>>(),
        b.tax_accounts().collect::<Vec<_>>()
    );
    for (account, _) in a.tax_accounts() {
        assert_eq!(
            a.account_positions(account).unwrap().collect::<Vec<_>>(),
            b.account_positions(account).unwrap().collect::<Vec<_>>()
        );
        for (lot, _, units) in a.account_positions(account).unwrap() {
            assert_eq!(
                a.native_position(account, lot),
                b.native_position(account, lot)
            );
            if units > Decimal::ZERO {
                assert_eq!(a.basis_for_lot(account, lot), b.basis_for_lot(account, lot));
            }
        }
    }
}

#[test]
fn late_basis_replay_matches_cost_applied_before_intervening_purchase_and_sales() {
    let f = fixture();
    let original = f.holdings.clone();
    let (account, lot) = f.ids[0];
    let mut late = dated_book(&f);
    late.dispose(account, lot, Decimal::from(10), Currency::from_f64(100.))
        .unwrap();
    let effective = late.accounting_point().unwrap();
    let mut forward = late.clone();
    forward
        .increase_basis(account, lot, Currency::from_f64(190.))
        .unwrap();
    let fresh = LotId::new();
    let later = Date::from_ymd(2027, 1, 2).unwrap();
    for book in [&mut late, &mut forward] {
        book.begin_accounting_date(later).unwrap();
        book.acquire(
            PropertyBinding {
                lot: fresh,
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            Decimal::from(10),
            Currency::from_f64(300.),
        )
        .unwrap();
    }
    let mut actual = vec![];
    let mut expected = vec![];
    let mut ids = vec![];
    // Same account, lot AND date; the stable operation ID distinguishes them.
    for _ in 0..2 {
        actual.push(
            late.dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
                .unwrap()
                .gain,
        );
        ids.push(late.accounting_point().unwrap());
        expected.push(
            forward
                .dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
                .unwrap()
                .gain,
        );
    }
    assert_ne!(ids[0], ids[1]);
    let changes = late
        .revise_basis(addition(&f, "established-1", effective, 190.))
        .unwrap();
    assert_eq!(changes.len(), 2);
    for (i, change) in changes.iter().enumerate() {
        assert_eq!(Point::After(change.transaction), ids[i]);
        assert_eq!(change.at, later);
        assert_eq!(change.member, late.tax_owner(account).unwrap());
        assert_eq!((change.account, change.lot), (account, lot));
        assert_eq!(change.before, actual[i]);
        assert_eq!(change.after, expected[i]);
        assert!(change.after < change.before);
    }
    assert_same_cost_and_custody(&late, &forward);
    assert_eq!(f.holdings, original); // No US lot facts, cash, or sheltered assets mutated.
}

#[test]
fn successive_revisions_compare_against_the_current_gains_and_retry_is_a_noop() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    book.dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    let first = addition(&f, "first", Point::Opening, 200.);
    let initial = book.revise_basis(first.clone()).unwrap();
    let once = book.clone();
    assert!(book.revise_basis(first.clone()).unwrap().is_empty());
    assert_eq!(book, once);
    assert!(
        book.revise_basis(BasisAddition {
            amount: Currency::from_f64(201.),
            ..first
        })
        .is_err()
    );
    assert_eq!(book, once);
    let next = book
        .revise_basis(addition(&f, "second", Point::Opening, 200.))
        .unwrap();
    assert_eq!(initial.len(), 1);
    assert_eq!(next.len(), 1);
    assert_eq!(next[0].transaction, initial[0].transaction);
    assert_eq!(next[0].before, initial[0].after);
    let mut forward = dated_book(&f);
    forward
        .increase_basis(account, lot, Currency::from_f64(400.))
        .unwrap();
    let expected = forward
        .dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    assert_eq!(next[0].after, expected.gain);
    assert_same_cost_and_custody(&book, &forward);
}

#[test]
fn historical_basis_validation_is_atomic_and_uses_custody_at_the_effective_point() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    book.dispose(account, lot, Decimal::from(100), Currency::from_f64(2000.))
        .unwrap();
    let dead_point = book.accounting_point().unwrap();
    let before = book.clone();
    for invalid in [
        addition(&f, "dead", dead_point, 100.),
        addition(&f, "unknown", Point::After(900), 100.),
        addition(&f, "", Point::Opening, 100.),
        addition(&f, "zero", Point::Opening, 0.),
        addition(&f, "negative", Point::Opening, -1.),
    ] {
        assert!(book.revise_basis(invalid).is_err());
        assert_eq!(book, before);
    }
    assert!(
        book.begin_accounting_date(Date::from_ymd(2026, 12, 14).unwrap())
            .is_err()
    );
    assert_eq!(book, before);
    // Currently dead custody was live at the supplied opening point.
    assert_eq!(
        book.revise_basis(addition(&f, "opening", Point::Opening, 100.))
            .unwrap()
            .len(),
        1
    );
    assert_eq!(book.native_position(account, lot).unwrap().1, Decimal::ZERO);
    let mut unobserved = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let before = unobserved.clone();
    assert!(
        unobserved
            .revise_basis(addition(&f, "unknown-history", Point::Opening, 100.))
            .is_err()
    );
    assert_eq!(unobserved, before);
}

#[test]
fn basis_replay_preserves_removals_partitioning_and_owner_carryover_without_fake_income() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut late = dated_book(&f);
    let mut forward = late.clone();
    forward
        .increase_basis(account, lot, Currency::from_f64(200.))
        .unwrap();
    let part = LotId::new();
    let from = late.tax_owner(account).unwrap();
    let recipient = late.tax_owner(f.ids[2].0).unwrap();
    for book in [&mut late, &mut forward] {
        book.repartition(
            account,
            &[lot],
            &[(lot, Decimal::from(50)), (part, Decimal::from(50))],
        )
        .unwrap();
        book.remove_units(account, part, Decimal::from(10)).unwrap();
        book.carry_owner_cost(from, recipient).unwrap();
    }
    let actual = late
        .dispose(account, part, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    let expected = forward
        .dispose(account, part, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    let changes = late
        .revise_basis(addition(&f, "before-transfer", Point::Opening, 200.))
        .unwrap();
    assert_eq!(changes.len(), 1); // Removal itself is not a taxable sale.
    assert_eq!(changes[0].member, recipient);
    assert_eq!(changes[0].lot, part);
    assert_eq!(changes[0].before, actual.gain);
    assert_eq!(changes[0].after, expected.gain);
    assert_same_cost_and_custody(&late, &forward);
}

#[test]
fn failed_live_operations_do_not_advance_the_accounting_identity() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    let before = book.clone();
    assert!(
        book.dispose(account, lot, Decimal::from(101), Currency::from_f64(200.))
            .is_err()
    );
    assert_eq!(book, before);
    assert_eq!(book.accounting_point(), Some(Point::Opening));
}

#[test]
fn recorded_sale_keeps_the_disposing_owner_after_carryover_and_reflects_cost_revision() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    let owner = book.tax_owner(account).unwrap();
    let recipient = book.tax_owner(f.ids[2].0).unwrap();
    book.dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    let Point::After(id) = book.accounting_point().unwrap() else {
        panic!("sale ID")
    };
    let original = book.recorded_sale(id).unwrap();
    assert_eq!(book.recorded_sales([id, id]).unwrap()[&id], original);
    book.carry_owner_cost(owner, recipient).unwrap();
    assert_eq!(book.recorded_sale(id).unwrap(), original);
    assert_eq!(book.tax_owner(account).unwrap(), recipient);
    let changes = book
        .revise_basis(addition(&f, "original-owner-cost", Point::Opening, 200.))
        .unwrap();
    let corrected = book.recorded_sale(id).unwrap();
    assert_eq!(book.recorded_sales([id]).unwrap()[&id], corrected);
    assert_eq!(
        book.archive()
            .restore()
            .unwrap()
            .recorded_sales([id])
            .unwrap()[&id],
        corrected
    );
    assert_eq!(corrected.member, owner);
    assert_eq!(corrected.gain, changes[0].after);
    assert_eq!(
        corrected,
        tax::ca::acb_book::audit::RecordedSale {
            gain: corrected.gain,
            ..original
        }
    );
    let Point::After(non_sale) = book.accounting_point().unwrap() else {
        panic!("carryover ID")
    };
    assert!(book.recorded_sale(non_sale).is_err());
    assert!(book.recorded_sales([id, non_sale]).is_err());
    assert!(book.recorded_sale(900).is_err());
    assert!(book.recorded_sales([id, 900]).is_err());
    let unobserved = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    assert!(unobserved.recorded_sale(id).is_err());
    assert!(unobserved.recorded_sales([id]).is_err());
    assert!(unobserved.recorded_sales([]).unwrap().is_empty());
}

#[test]
fn bulk_sale_lookup_preserves_interleaved_transactions_and_branch_identity() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    let mut ids = Vec::new();
    for _ in 0..80 {
        book.dispose(account, lot, Decimal::ONE, Currency::from_f64(20.))
            .unwrap();
        let Point::After(id) = book.accounting_point().unwrap() else {
            panic!("sale ID")
        };
        ids.push(id);
        book.increase_basis(account, lot, Currency::from_f64(1.))
            .unwrap();
    }
    let before = book.clone();
    let expected: BTreeMap<_, _> = ids
        .iter()
        .map(|id| (*id, book.recorded_sale(*id).unwrap()))
        .collect();
    assert_eq!(
        book.recorded_sales(ids.iter().copied().rev()).unwrap(),
        expected
    );
    assert_eq!(book, before);
    book.revise_basis(addition(&f, "bulk-revision", Point::Opening, 200.))
        .unwrap();
    assert_ne!(book.recorded_sales(ids.iter().copied()).unwrap(), expected);
    assert_eq!(before.recorded_sales(ids).unwrap(), expected);
}

#[test]
fn persistent_accounting_history_keeps_branches_independent_and_drops_iteratively() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    for _ in 0..20_000 {
        book.increase_basis(account, lot, Currency::from_f64(1.))
            .unwrap();
    }
    let shared = book.clone();
    let before = shared.basis_for_lot(account, lot).unwrap();
    book.increase_basis(account, lot, Currency::from_f64(200.))
        .unwrap();
    assert_eq!(shared.basis_for_lot(account, lot).unwrap(), before);
    assert_ne!(book.accounting_point(), shared.accounting_point());
    drop(shared);
    drop(book);
}

mod finalization {
    use super::*;
    use tax::ca::superficial_loss::{
        ClosingOwnership, Purchases,
        finalize::{BasisTreatment, Destination, Evidence, Ledger, Outcome as Finalized},
    };

    pub(super) fn scenario() -> (Fixture, Book, Book, LotId, [u64; 2]) {
        let f = fixture();
        let (account, lot) = f.ids[0];
        let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
        book.begin_accounting_date(Date::from_ymd(2026, 12, 10).unwrap())
            .unwrap();
        let fresh = LotId::new();
        book.acquire(
            PropertyBinding {
                lot: fresh,
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            Decimal::from(20),
            Currency::from_f64(300.),
        )
        .unwrap();
        let control = book.clone();
        book.begin_accounting_date(Date::from_ymd(2026, 12, 15).unwrap())
            .unwrap();
        let first = book
            .dispose(account, lot, Decimal::from(20), Currency::from_f64(200.))
            .unwrap();
        assert_eq!(first.gain, Currency::from_f64(-100.));
        let Point::After(first) = book.accounting_point().unwrap() else {
            panic!("sale")
        };
        book.begin_accounting_date(Date::from_ymd(2026, 12, 20).unwrap())
            .unwrap();
        let second = book
            .dispose(account, lot, Decimal::from(10), Currency::from_f64(152.))
            .unwrap();
        assert_eq!(second.gain, Currency::from_f64(2.));
        let Point::After(second) = book.accounting_point().unwrap() else {
            panic!("sale")
        };
        book.begin_accounting_date(Date::from_ymd(2027, 1, 20).unwrap())
            .unwrap();
        (f, book, control, fresh, [first, second])
    }

    pub(super) fn evidence(book: &Book, transaction: u64) -> Evidence {
        let at = book.recorded_sale(transaction).unwrap().at;
        let disposed = chrono::NaiveDate::from_ymd_opt(at.year(), at.month(), at.day()).unwrap();
        let (from, through) = tax::replacement_window::Window::STATUTORY
            .bounds(disposed)
            .unwrap();
        Evidence {
            transaction,
            observed_through: chrono::NaiveDate::from_ymd_opt(2027, 1, 20).unwrap(),
            purchases: Some(Purchases {
                from,
                through,
                units: Quantity::new(Decimal::from(20)).into(),
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: Quantity::new(Decimal::from(190)).into(),
            }),
        }
    }

    pub(super) fn destination(
        account: AccountId,
        lot: LotId,
        transaction: u64,
        amount: f64,
    ) -> BasisTreatment {
        BasisTreatment {
            destinations: vec![Destination {
                account,
                lot,
                effective: Point::After(transaction),
                amount: Currency::from_f64(amount),
            }],
            ..BasisTreatment::none()
        }
    }

    fn amounts(result: &Finalized) -> Vec<(Date, Decimal)> {
        let Finalized::Finalized { income, .. } = result else {
            panic!("finalization")
        };
        income
            .iter()
            .map(|event| {
                let cashflow::CashflowEvent::IncomeObserved {
                    at, amount, facets, ..
                } = &event.event
                else {
                    panic!("tax observation")
                };
                assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
                assert_eq!(
                    facets.path_dependence,
                    cashflow::PathDependenceFacet::Nominal
                );
                assert_eq!(facets.tax, cashflow::TaxFacet::RealizedGainCA);
                assert_eq!(facets.currency, cashflow::CurrencyFacet::Cad);
                (*at, amount.amount())
            })
            .collect()
    }

    #[test]
    fn chronological_finalization_replays_a_new_loss_and_posts_only_original_year_deltas() {
        let (f, mut book, mut control, fresh, [first, second]) = scenario();
        let (account, lot) = f.ids[0];
        let mut ledger = Ledger::default();
        let ev1 = evidence(&book, first);
        finalization_archives::roundtrip(&mut book, &mut ledger);
        // Two established destinations share one owner/property pool but use
        // different native unit scales. Their gain corrections must combine.
        let mut treatment = destination(account, fresh, first, 50.);
        treatment.destinations.push(Destination {
            account: f.ids[1].0,
            lot: f.ids[1].1,
            effective: Point::After(first),
            amount: Currency::from_f64(50.),
        });
        let first_done = ledger
            .finalize(&mut book, ev1.clone(), |assessment| {
                assert_eq!(
                    assessment.unwrap().denied_nominal_cad,
                    Currency::from_f64(100.)
                );
                Ok(treatment.clone())
            })
            .unwrap();
        assert_eq!(
            amounts(&first_done),
            vec![
                (Date::from_ymd(2026, 12, 15).unwrap(), Decimal::from(100)),
                (Date::from_ymd(2026, 12, 20).unwrap(), Decimal::from(-5))
            ]
        );
        assert_eq!(
            book.recorded_sale(second).unwrap().gain,
            Currency::from_f64(-3.)
        );
        finalization_archives::roundtrip(&mut book, &mut ledger);
        let ev2 = evidence(&book, second);
        let second_done = ledger
            .finalize(&mut book, ev2, |assessment| {
                assert_eq!(
                    assessment.unwrap().denied_nominal_cad,
                    Currency::from_f64(3.)
                );
                Ok(destination(account, fresh, second, 3.))
            })
            .unwrap();
        assert_eq!(
            amounts(&second_done),
            vec![(Date::from_ymd(2026, 12, 20).unwrap(), Decimal::from(3))]
        );
        // Independent forward control applies each established amount when
        // effective, before the next sale, through the same ordinary Book.
        control
            .begin_accounting_date(Date::from_ymd(2026, 12, 15).unwrap())
            .unwrap();
        control
            .dispose(account, lot, Decimal::from(20), Currency::from_f64(200.))
            .unwrap();
        control
            .increase_basis(account, fresh, Currency::from_f64(100.))
            .unwrap();
        control
            .begin_accounting_date(Date::from_ymd(2026, 12, 20).unwrap())
            .unwrap();
        control
            .dispose(account, lot, Decimal::from(10), Currency::from_f64(152.))
            .unwrap();
        control
            .increase_basis(account, fresh, Currency::from_f64(3.))
            .unwrap();
        assert_same_cost_and_custody(&book, &control);
        finalization_archives::roundtrip(&mut book, &mut ledger);
        let before = (book.clone(), ledger.clone());
        assert_eq!(
            ledger.finalize(&mut book, ev1, |_| Ok(treatment)).unwrap(),
            Finalized::AlreadyFinalized
        );
        assert_eq!((book, ledger), before);
    }

    #[test]
    fn incomplete_windows_missing_evidence_and_unresolved_treatment_cannot_advance() {
        let (f, mut book, _, fresh, [first, second]) = scenario();
        let mut ledger = Ledger::default();
        let before = (book.clone(), ledger.clone());
        let later = evidence(&book, second);
        assert!(
            ledger
                .finalize(&mut book, later, |_| Ok(BasisTreatment::none()))
                .is_err()
        );
        let mut missing = evidence(&book, first);
        missing.purchases = None;
        assert!(matches!(
            ledger
                .finalize(&mut book, missing, |_| panic!("no resolved amount"))
                .unwrap(),
            Finalized::Unresolved(tax::ca::superficial_loss::Outcome::MissingEvidence { .. })
        ));
        let mut pending = evidence(&book, first);
        pending.observed_through = chrono::NaiveDate::from_ymd_opt(2026, 12, 15).unwrap();
        pending.purchases = None;
        pending.closing_ownership = None;
        assert!(matches!(
            ledger
                .finalize(&mut book, pending, |_| panic!("not closed"))
                .unwrap(),
            Finalized::Unresolved(tax::ca::superficial_loss::Outcome::Pending { .. })
        ));
        let ev = evidence(&book, first);
        assert!(
            ledger
                .finalize(&mut book, ev.clone(), |_| Err("basis timing unresolved"))
                .is_err()
        );
        for bad in [
            BasisTreatment::none(),
            destination(f.ids[0].0, fresh, first, 99.),
            BasisTreatment {
                destinations: vec![Destination {
                    effective: Point::Opening,
                    ..destination(f.ids[0].0, fresh, first, 100.)
                        .destinations
                        .remove(0)
                }],
                ..BasisTreatment::none()
            },
        ] {
            assert!(ledger.finalize(&mut book, ev.clone(), |_| Ok(bad)).is_err());
            assert_eq!((book.clone(), ledger.clone()), before);
        }
    }

    #[test]
    fn a_late_failed_destination_rolls_back_earlier_basis_and_gain_changes() {
        let (f, mut book, _, fresh, [first, _]) = scenario();
        let account = f.ids[0].0;
        let dead = LotId::new();
        book.acquire(
            PropertyBinding {
                lot: dead,
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            Decimal::ONE,
            Currency::from_f64(15.),
        )
        .unwrap();
        book.remove_units(account, dead, Decimal::ONE).unwrap();
        let effective = book.accounting_point().unwrap();
        let mut treatment = destination(account, fresh, first, 50.);
        treatment.destinations.push(Destination {
            account,
            lot: dead,
            effective,
            amount: Currency::from_f64(50.),
        });
        let mut ledger = Ledger::default();
        let before = (book.clone(), ledger.clone());
        let ev = evidence(&book, first);
        assert_eq!(
            ledger
                .finalize(&mut book, ev, |_| Ok(treatment))
                .unwrap_err(),
            "basis adjustment requires live custody"
        );
        assert_eq!((book, ledger), before);
    }

    #[test]
    fn permanent_denial_must_be_explicit_and_changed_finalization_cannot_repost() {
        let (_, mut book, _, _, [first, second]) = scenario();
        let original_book = serde_json::to_vec(&book.archive()).unwrap();
        let mut ledger = Ledger::default();
        let ev = evidence(&book, first);
        let mut treatment = BasisTreatment {
            uncapitalized: Currency::from_f64(100.),
            ..BasisTreatment::none()
        };
        assert!(
            ledger
                .finalize(&mut book, ev.clone(), |_| Ok(treatment.clone()))
                .is_err()
        );
        treatment.uncapitalized_reason =
            Some("independently established noncapitalizable treatment".into());
        let done = ledger
            .finalize(&mut book, ev.clone(), |_| Ok(treatment.clone()))
            .unwrap();
        assert_eq!(amounts(&done).len(), 1);
        assert_eq!(serde_json::to_vec(&book.archive()).unwrap(), original_book);
        finalization_archives::roundtrip(&mut book, &mut ledger);
        assert_eq!(
            book.recorded_sale(second).unwrap().gain,
            Currency::from_f64(2.)
        );
        let next = evidence(&book, second);
        assert!(
            amounts(
                &ledger
                    .finalize(&mut book, next, |a| {
                        assert!(a.is_none());
                        Ok(BasisTreatment::none())
                    })
                    .unwrap()
            )
            .is_empty()
        );
        let before = (book.clone(), ledger.clone());
        assert_eq!(serde_json::to_vec(&book.archive()).unwrap(), original_book);
        treatment.uncapitalized_reason = Some("changed evidence".into());
        assert!(ledger.finalize(&mut book, ev, |_| Ok(treatment)).is_err());
        assert_eq!((book, ledger), before);
    }
}

struct Fixture {
    accounts: BTreeMap<AccountId, Account>,
    holdings: Holdings,
    bindings: Vec<PropertyBinding>,
    ids: Vec<(AccountId, LotId)>,
}
fn fixture() -> Fixture {
    let alice = MemberId::new();
    let bob = MemberId::new();
    let date = Date::from_ymd(2026, 1, 1).unwrap();
    let mut f = Fixture {
        accounts: BTreeMap::new(),
        holdings: Holdings::default(),
        bindings: vec![],
        ids: vec![],
    };
    for (owner, kind, quantity, ca_cost, scale) in [
        (alice, AccountType::Taxable, 100, 10, Decimal::ONE),
        (
            alice,
            AccountType::CaNonRegistered,
            200,
            10,
            Decimal::new(5, 1),
        ),
        (bob, AccountType::Taxable, 100, 40, Decimal::ONE),
        (alice, AccountType::RothIra, 100, 1000, Decimal::ONE),
    ] {
        let id = AccountId::new();
        let lot_id = LotId::new();
        f.accounts.insert(
            id,
            Account {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: kind,
                brokerage: None,
                opened_at: date,
                closed_at: None,
                currency: CurrencyFacet::Usd,
            },
        );
        f.holdings.per_account.insert(
            id,
            AccountHoldings {
                balance: Currency::from_f64(2500.),
                lots: vec![Lot {
                    id: lot_id,
                    symbol: Symbol::new("A"),
                    quantity: Quantity::new(Decimal::from(quantity)),
                    basis: LotBasis {
                        us_per_unit: Currency::from_f64(7.),
                        ca_per_unit: Currency::new(Decimal::from(ca_cost)),
                    },
                    market_unit_price: Currency::from_f64(25.),
                    acquired_at: date,
                    purchased_at: Some(date),
                }],
            },
        );
        f.ids.push((id, lot_id));
        if kind != AccountType::RothIra {
            f.bindings.push(PropertyBinding {
                account: id,
                lot: lot_id,
                property: "declared-property-A".into(),
                shares_per_native_unit: scale,
            });
        }
    }
    f
}

#[test]
fn splitting_and_merging_custody_preserve_the_pool_and_disposal_gain() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let before = book.rebase_holdings(&f.holdings).unwrap();
    let mut unsplit = book.clone();
    let expected = unsplit
        .dispose(account, lot, Decimal::from(100), Currency::from_f64(2500.))
        .unwrap();
    let part = LotId::new();
    book.repartition(
        account,
        &[lot],
        &[(lot, Decimal::new(3333, 2)), (part, Decimal::new(6667, 2))],
    )
    .unwrap();
    assert_eq!(
        book.basis_for_lot(account, part).unwrap().amount(),
        Decimal::from(15)
    );
    let mut split = book.clone();
    let first = split
        .dispose(
            account,
            lot,
            Decimal::new(3333, 2),
            Currency::from_f64(833.25),
        )
        .unwrap();
    let second = split
        .dispose(
            account,
            part,
            Decimal::new(6667, 2),
            Currency::from_f64(1666.75),
        )
        .unwrap();
    assert_eq!(first.gain + second.gain, expected.gain);
    book.repartition(account, &[lot, part], &[(lot, Decimal::from(100))])
        .unwrap();
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    assert_eq!(
        book.native_position(account, part).unwrap().1,
        Decimal::ZERO
    );
    // A retired identity is still occupied; it cannot be a new purchase/part.
    assert!(
        book.repartition(account, &[lot], &[(part, Decimal::from(100))])
            .is_err()
    );
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
}

#[test]
fn invalid_repartition_never_changes_custody() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let other = f.ids[1].1;
    let before = book.rebase_holdings(&f.holdings).unwrap();
    for (sources, destinations) in [
        (vec![lot], vec![(lot, Decimal::from(99))]),
        (vec![lot, lot], vec![(lot, Decimal::from(200))]),
        (
            vec![lot],
            vec![(lot, Decimal::from(50)), (lot, Decimal::from(50))],
        ),
        (
            vec![lot],
            vec![(lot, Decimal::ZERO), (LotId::new(), Decimal::from(100))],
        ),
        (vec![lot, other], vec![(lot, Decimal::from(300))]),
        (
            vec![lot],
            vec![
                (lot, Decimal::from(100)),
                (LotId::new(), Decimal::new(1, 28)),
            ],
        ),
    ] {
        assert!(book.repartition(account, &sources, &destinations).is_err());
        assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    }
}

#[test]
fn native_book_normalizes_units_and_keeps_us_basis_owners_and_sheltered_assets_separate() {
    let f = fixture();
    let before = f.holdings.clone();
    let book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let pooled = book.rebase_holdings(&f.holdings).unwrap();
    let mut expected = before.clone();
    expected.per_account.get_mut(&f.ids[0].0).unwrap().lots[0]
        .basis
        .ca_per_unit = Currency::from_f64(15.);
    expected.per_account.get_mut(&f.ids[1].0).unwrap().lots[0]
        .basis
        .ca_per_unit = Currency::from_f64(7.5);
    assert_eq!(pooled, expected); // All US costs, quotes, dates, shares and balances unchanged.
    assert_eq!(f.holdings, before);
}

#[test]
fn disposal_uses_taxpayer_pool_but_cannot_sell_another_accounts_shares() {
    let mut f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let before = book.rebase_holdings(&f.holdings).unwrap();
    assert!(
        book.dispose(account, lot, Decimal::new(1, 28), Currency::from_f64(1.))
            .is_err()
    );
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    assert!(
        book.dispose(account, lot, Decimal::from(101), Currency::from_f64(2525.))
            .is_err()
    );
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    let sold = book
        .dispose(account, lot, Decimal::from(50), Currency::from_f64(1250.))
        .unwrap();
    assert_eq!(sold.gain, Currency::from_f64(500.));
    assert!(book.rebase_holdings(&f.holdings).is_err()); // The executor must reflect the disposal.
    f.holdings.per_account.get_mut(&account).unwrap().lots[0].quantity =
        Quantity::new(Decimal::from(50));
    let remaining = book.rebase_holdings(&f.holdings).unwrap();
    assert_eq!(
        remaining.per_account[&f.ids[1].0].lots[0].basis.ca_per_unit,
        Currency::from_f64(7.5)
    );
    let (account2, lot2) = f.ids[1];
    let sold = book
        .dispose(
            account2,
            lot2,
            Decimal::from(100),
            Currency::from_f64(1250.),
        )
        .unwrap();
    assert_eq!(sold.gain, Currency::from_f64(500.)); // Same 50 canonical shares.
}

#[test]
fn missing_identity_units_or_tax_owner_cannot_be_inferred_from_ticker_or_household() {
    let f = fixture();
    let mut missing = f.bindings.clone();
    missing.pop();
    assert!(Book::from_holdings(&f.accounts, &f.holdings, &missing).is_err());
    let mut duplicate = f.bindings.clone();
    duplicate.push(duplicate[0].clone());
    assert!(Book::from_holdings(&f.accounts, &f.holdings, &duplicate).is_err());
    for scale in [Decimal::ZERO, -Decimal::ONE] {
        let mut bad = f.bindings.clone();
        bad[0].shares_per_native_unit = scale;
        assert!(Book::from_holdings(&f.accounts, &f.holdings, &bad).is_err());
    }
    let mut accounts = f.accounts.clone();
    accounts.get_mut(&f.ids[0].0).unwrap().tax_attribution =
        TaxAttribution::JointAndSeveral(accounts[&f.ids[0].0].legal_owners.clone());
    assert!(Book::from_holdings(&accounts, &f.holdings, &f.bindings).is_err());
    let mut excluded = f.bindings.clone();
    excluded.push(PropertyBinding {
        account: f.ids[3].0,
        lot: f.ids[3].1,
        property: "declared-property-A".into(),
        shares_per_native_unit: Decimal::ONE,
    });
    assert!(Book::from_holdings(&f.accounts, &f.holdings, &excluded).is_err());
}

#[test]
fn source_cost_is_not_lost_through_a_nonterminating_unit_price_conversion() {
    let mut f = fixture();
    f.bindings[0].shares_per_native_unit = Decimal::from(3);
    // Each native unit costs C$10. Its canonical unit cost repeats (10/3),
    // but the sourced total contribution remains exactly C$1000.
    let book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    assert_eq!(
        book.basis_for_lot(f.ids[0].0, f.ids[0].1).unwrap(),
        Currency::from_f64(22.5)
    );
    assert_eq!(
        book.basis_for_lot(f.ids[1].0, f.ids[1].1).unwrap(),
        Currency::from_f64(3.75)
    );
}

#[test]
fn established_basis_addition_changes_the_owner_pool_without_acquiring_shares() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    book.increase_basis(account, lot, Currency::from_f64(200.))
        .unwrap();
    let rebased = book.rebase_holdings(&f.holdings).unwrap();
    for (index, expected) in [(0, 16.), (1, 8.), (2, 40.), (3, 1000.)] {
        let (a, l) = f.ids[index];
        let actual = &rebased.per_account[&a].lots[0];
        let source = &f.holdings.per_account[&a].lots[0];
        assert_eq!(actual.id, l);
        assert_eq!(actual.quantity, source.quantity);
        assert_eq!(actual.basis.us_per_unit, source.basis.us_per_unit);
        assert_eq!(actual.basis.ca_per_unit, Currency::from_f64(expected));
    }
    let sale = book
        .dispose(account, lot, Decimal::from(100), Currency::from_f64(2500.))
        .unwrap();
    assert_eq!(sale.gain, Currency::from_f64(900.));
    assert!(
        book.increase_basis(account, lot, Currency::from_f64(1.))
            .is_err()
    );
}

#[test]
fn invalid_basis_additions_leave_the_pool_unchanged() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let before = book.rebase_holdings(&f.holdings).unwrap();
    for amount in [Decimal::NEGATIVE_ONE, Decimal::MAX] {
        assert!(
            book.increase_basis(account, lot, Currency::new(amount))
                .is_err()
        );
        assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    }
    assert!(
        book.increase_basis(f.ids[3].0, f.ids[3].1, Currency::from_f64(1.))
            .is_err()
    );
    book.increase_basis(account, lot, Currency::zero()).unwrap();
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
}

#[test]
fn subquantum_basis_addition_remains_audited_without_inventing_a_larger_cost() {
    let f = fixture();
    let mut book = dated_book(&f);
    let (account, lot) = f.ids[0];
    let before = book.rebase_holdings(&f.holdings).unwrap();
    let units = book.owner_pool_shares(account, lot).unwrap();
    let prior_point = book.accounting_point();
    book.increase_basis(account, lot, Currency::new(Decimal::new(3, 28)))
        .unwrap();
    assert_ne!(book.accounting_point(), prior_point);
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), before);
    assert_eq!(book.owner_pool_shares(account, lot).unwrap(), units);
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn recurring_decimal_cost_adjustment_preserves_custody_and_increases_basis() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let units = book.owner_pool_shares(account, lot).unwrap();
    let prior = book.basis_for_lot(account, lot).unwrap();
    let addition = Decimal::ONE / Decimal::from(3);
    let prior_total = units.amount().multiply_money(prior.amount()).unwrap();
    assert_ne!((prior_total + addition) - prior_total, addition);
    book.increase_basis(account, lot, Currency::new(addition))
        .unwrap();
    assert_eq!(book.owner_pool_shares(account, lot).unwrap(), units);
    assert!(book.basis_for_lot(account, lot).unwrap() > prior);
    let current = book.rebase_holdings(&f.holdings).unwrap();
    for (id, source) in &f.holdings.per_account {
        for (before, after) in source.lots.iter().zip(&current.per_account[id].lots) {
            assert_eq!(before.quantity, after.quantity);
            assert_eq!(before.basis.us_per_unit, after.basis.us_per_unit);
        }
    }
}

#[test]
fn recipient_basis_addition_commutes_with_incoming_older_pool_without_sales() {
    let f = fixture();
    let (recipient_account, recipient_lot) = f.ids[2];
    let mut early = dated_book(&f);
    let mut late = early.clone();
    let from = early.tax_owner(f.ids[0].0).unwrap();
    let to = early.tax_owner(recipient_account).unwrap();
    let amount = Currency::from_f64(300.);

    early
        .increase_basis(recipient_account, recipient_lot, amount)
        .unwrap();
    early.carry_owner_cost(from, to).unwrap();
    late.carry_owner_cost(from, to).unwrap();
    late.increase_basis(recipient_account, recipient_lot, amount)
        .unwrap();
    assert_same_cost_and_custody(&early, &late);
    assert_eq!(early.archive().restore().unwrap(), early);
    assert_eq!(late.archive().restore().unwrap(), late);

    // Both original and incoming custody consume the same merged cost after
    // the carry. No alternative inheritance or loss calculation is introduced.
    for (account, lot) in [f.ids[2], f.ids[0]] {
        let before = early
            .dispose(account, lot, Decimal::from(20), Currency::from_f64(500.))
            .unwrap();
        let after = late
            .dispose(account, lot, Decimal::from(20), Currency::from_f64(500.))
            .unwrap();
        assert_eq!(early.tax_owner(account).unwrap(), to);
        assert_eq!(before.gain, after.gain);
        assert_same_cost_and_custody(&early, &late);
    }
}

#[test]
fn owner_cost_carryover_joins_recipient_pools_and_preserves_custody() {
    let mut f = fixture();
    let (recipient_account, recipient_lot) = f.ids[2];
    f.holdings
        .per_account
        .get_mut(&recipient_account)
        .unwrap()
        .lots[0]
        .basis
        .ca_per_unit = Currency::from_f64(30.);
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let from = book.tax_owner(account).unwrap();
    let to = book.tax_owner(recipient_account).unwrap();
    let changed = book.carry_owner_cost(from, to).unwrap();
    assert_eq!(
        changed.into_iter().collect::<BTreeSet<_>>(),
        [f.ids[0].0, f.ids[1].0].into()
    );
    let held = book.rebase_holdings(&f.holdings).unwrap();
    for (index, ca_basis) in [(0, 20.), (1, 10.), (2, 20.), (3, 1000.)] {
        let (a, _) = f.ids[index];
        let actual = &held.per_account[&a].lots[0];
        let original = &f.holdings.per_account[&a].lots[0];
        assert_eq!(actual.id, original.id);
        assert_eq!(actual.quantity, original.quantity);
        assert_eq!(actual.basis.us_per_unit, original.basis.us_per_unit);
        assert_eq!(actual.acquired_at, original.acquired_at);
        assert_eq!(actual.basis.ca_per_unit, Currency::from_f64(ca_basis));
        if index < 3 {
            assert_eq!(book.tax_owner(a).unwrap(), to);
        }
    }
    let mut later_buy = book.clone();
    later_buy
        .acquire(
            PropertyBinding {
                account,
                lot: LotId::new(),
                property: "declared-property-A".into(),
                shares_per_native_unit: Decimal::ONE,
            },
            Symbol::new("A"),
            Decimal::from(100),
            Currency::from_f64(4000.),
        )
        .unwrap();
    assert_eq!(
        later_buy
            .basis_for_lot(recipient_account, recipient_lot)
            .unwrap(),
        Currency::from_f64(25.)
    );
    let sale = book
        .dispose(account, lot, Decimal::from(100), Currency::from_f64(2500.))
        .unwrap();
    assert_eq!(sale.gain, Currency::from_f64(500.));
    assert!(book.carry_owner_cost(from, to).is_err());
}

#[test]
fn owner_carryover_to_new_owner_and_empty_custody_keep_account_binding() {
    let f = fixture();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, lot) = f.ids[0];
    let from = book.tax_owner(account).unwrap();
    let new_owner = MemberId::new();
    let prior = book.rebase_holdings(&f.holdings).unwrap();
    book.carry_owner_cost(from, new_owner).unwrap();
    assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), prior);
    book.dispose(account, lot, Decimal::from(100), Currency::from_f64(2500.))
        .unwrap();
    let (other, other_lot) = f.ids[1];
    book.dispose(
        other,
        other_lot,
        Decimal::from(200),
        Currency::from_f64(2500.),
    )
    .unwrap();
    let next_owner = MemberId::new();
    book.carry_owner_cost(new_owner, next_owner).unwrap();
    assert_eq!(book.tax_owner(account).unwrap(), next_owner);
    assert_eq!(book.native_position(account, lot).unwrap().1, Decimal::ZERO);
    let new_lot = LotId::new();
    book.acquire(
        PropertyBinding {
            account,
            lot: new_lot,
            property: "declared-property-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("A"),
        Decimal::from(10),
        Currency::from_f64(200.),
    )
    .unwrap();
    assert_eq!(
        book.basis_for_lot(account, new_lot).unwrap(),
        Currency::from_f64(20.)
    );
    assert_eq!(
        book.basis_for_lot(f.ids[2].0, f.ids[2].1).unwrap(),
        Currency::from_f64(40.)
    );
}

#[test]
fn invalid_owner_carryover_preserves_owners_and_costs() {
    let mut f = fixture();
    let target = &mut f.holdings.per_account.get_mut(&f.ids[2].0).unwrap().lots[0];
    target.quantity = Quantity::new(Decimal::MAX - Decimal::from(50));
    target.basis.ca_per_unit = Currency::zero();
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let from = book.tax_owner(f.ids[0].0).unwrap();
    let to = book.tax_owner(f.ids[2].0).unwrap();
    let prior = book.rebase_holdings(&f.holdings).unwrap();
    for (source, recipient) in [(from, from), (MemberId::new(), to)] {
        assert!(book.carry_owner_cost(source, recipient).is_err());
        assert_eq!(book.rebase_holdings(&f.holdings).unwrap(), prior);
        assert_eq!(book.tax_owner(f.ids[0].0).unwrap(), from);
        assert_eq!(book.tax_owner(f.ids[2].0).unwrap(), to);
    }
    book.carry_owner_cost(from, to).unwrap();
    assert!(
        book.owner_pool_shares(f.ids[0].0, f.ids[0].1)
            .unwrap()
            .amount()
            > Decimal::MAX
    );
    assert_eq!(
        book.native_position(f.ids[2].0, f.ids[2].1).unwrap().1,
        Decimal::MAX - Decimal::from(50)
    );
    assert_eq!(book.archive().restore().unwrap(), book);
}

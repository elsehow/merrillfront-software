use cashflow::{TaxFacet, accounting::AccountingValuation};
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
use rust_decimal::{Decimal, prelude::ToPrimitive};
use sim::{
    PortfolioState,
    portfolio_state::{ReplacementSegment, RuntimeAccount, RuntimeLot, Sleeve},
    realization::{
        GiftLine, LotDecrement,
        pooled::{
            Purchase, Rebalance, Replacement, Withdrawal, apply_replacement, coalesce_long_term,
            credit_purchase, realize_selected_lots, rebalance, remove_gifts,
            withdraw_for_consumption, withdraw_for_tax,
        },
    },
    withdrawal_sourcing::SleevePriority,
};
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb_book::{Book, PropertyBinding};

fn fixture() -> (Book, Sleeve, AccountId, LotId, Holdings) {
    fixture_currency(CurrencyFacet::Usd)
}

fn fixture_currency(currency: CurrencyFacet) -> (Book, Sleeve, AccountId, LotId, Holdings) {
    let owner = MemberId::new();
    let at = Date::from_ymd(2020, 1, 1).unwrap();
    let mut accounts = BTreeMap::new();
    let mut holdings = Holdings::default();
    let mut bindings = vec![];
    let mut first = None;
    for (q, cost, scale, price) in [
        (100, 10, Decimal::ONE, 25.),
        (200, 10, Decimal::new(5, 1), 12.5),
    ] {
        let account = AccountId::new();
        let lot = LotId::new();
        first.get_or_insert((account, lot));
        accounts.insert(
            account,
            Account {
                id: account,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: at,
                closed_at: None,
                currency,
            },
        );
        holdings.per_account.insert(
            account,
            AccountHoldings {
                balance: Currency::from_f64(2500.),
                lots: vec![Lot {
                    id: lot,
                    symbol: Symbol::new("A"),
                    quantity: Quantity::new(Decimal::from(q)),
                    basis: LotBasis {
                        us_per_unit: Currency::from_f64(7.),
                        ca_per_unit: Currency::new(Decimal::from(cost)),
                    },
                    market_unit_price: Currency::from_f64(price),
                    acquired_at: at,
                    purchased_at: Some(at),
                }],
            },
        );
        bindings.push(PropertyBinding {
            account,
            lot,
            property: "declared-A".into(),
            shares_per_native_unit: scale,
        });
    }
    let book = Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
    let state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    let (account, lot) = first.unwrap();
    (
        book,
        state.account(&account).unwrap().equity.clone(),
        account,
        lot,
        holdings,
    )
}
fn at() -> Date {
    Date::from_ymd(2026, 6, 1).unwrap()
}

#[test]
fn native_sale_receipt_links_to_the_exact_replayed_cost_operation() {
    use tax::ca::acb_book::audit::{BasisAddition, Point};
    let (mut book, mut sleeve, account, lot, _) = fixture();
    book.begin_accounting_date(at()).unwrap();
    let mut receipts = vec![];
    for _ in 0..2 {
        let result = realize_selected_lots(
            account,
            &sleeve,
            &[LotDecrement {
                lot_id: lot,
                shares: 10.,
            }],
            at(),
            valuation(),
            &mut book,
        )
        .unwrap();
        let receipt = result.realization.sells[0].clone();
        assert_eq!(
            book.accounting_point(),
            receipt.acb_transaction.map(Point::After)
        );
        sleeve.lots[0].quantity = result.retained_quantities[&lot];
        sleeve.set_value(sleeve.value() - 250.);
        receipts.push(receipt);
    }
    assert_ne!(receipts[0].acb_transaction, receipts[1].acb_transaction);
    let changes = book
        .revise_basis(BasisAddition {
            id: "known-addition".into(),
            effective: Point::Opening,
            account,
            lot,
            amount: Currency::from_f64(200.),
        })
        .unwrap();
    assert_eq!(changes.len(), receipts.len());
    for (change, receipt) in changes.iter().zip(&receipts) {
        assert_eq!(Some(change.transaction), receipt.acb_transaction);
        near(
            change.before.amount().to_f64().unwrap(),
            receipt.tax.ca_gain,
        );
    }
}
fn valuation() -> AccountingValuation {
    AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap()
}
fn near(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-10, "{a} != {b}");
}

#[test]
fn equity_withdrawal_cannot_erase_a_small_untouched_bond_sleeve() {
    let (mut book, _, account, _, holdings) = fixture();
    let state = PortfolioState::from_holdings(&holdings);
    let mut runtime = state.account(&account).unwrap().clone();
    let tiny = LotId::new();
    let units = Decimal::new(1, 25);
    book.acquire(
        PropertyBinding {
            account,
            lot: tiny,
            property: "tiny-bond".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("VGSH"),
        units,
        Currency::new(units * Decimal::from(20)),
    )
    .unwrap();
    runtime.bond = Sleeve::new(
        2e-24,
        vec![RuntimeLot {
            fund_history: None,
            id: tiny,
            symbol: Symbol::new("VGSH"),
            quantity: units.to_f64().unwrap(),
            price_weight: 20.,
            basis: LotBasis::uniform(20.),
            acquired_at: at(),
            purchased_at: Some(at()),
            asset_class: domain::AssetClass::Bond,
        }],
    );
    let bond = runtime.bond.clone();
    for amount in [100., 2500.] {
        let mut runtime = runtime.clone();
        let mut book = book.clone();
        let result = withdraw_for_consumption(
            account,
            &mut runtime,
            Withdrawal {
                amount,
                priority: SleevePriority::EquityFirst,
                at: at(),
                valuation: valuation(),
                charitable_inkind: 0.,
            },
            &mut book,
        )
        .unwrap();
        if amount < 2500. {
            assert!(result.bond.sells.is_empty());
            assert_eq!(runtime.bond, bond);
            assert_eq!(book.native_position(account, tiny).unwrap().1, units);
        } else {
            // A complete withdrawal explicitly sells the small holding too;
            // only a rounded scalar zero is forbidden from erasing custody.
            assert_eq!(result.bond.sells.len(), 1);
            assert_eq!(result.bond.sells[0].native_quantity().amount(), units);
            assert_eq!(runtime.bond.value(), 0.);
            assert_eq!(
                book.native_position(account, tiny).unwrap().1,
                Decimal::ZERO
            );
        }
        near(runtime.equity.value(), 2500. - amount);
    }
}

#[test]
fn unrepresentable_modeled_rebalance_cannot_fund_a_phantom_purchase() {
    let (mut book, _, account, _, holdings) = fixture();
    let state = PortfolioState::from_holdings(&holdings);
    let mut runtime = state.account(&account).unwrap().clone();
    let original_account = runtime.clone();
    let original_book = book.clone();
    let result = rebalance(
        account,
        &mut runtime,
        Rebalance {
            plan: sim::rebalance::RebalancePlan {
                equity_sell: 1e-30,
                bond_buy: 1e-30,
                ..Default::default()
            },
            at: at(),
            valuation: valuation(),
            bindings: BTreeMap::new(),
        },
        &mut book,
    )
    .unwrap();
    assert!(result.sale.sells.is_empty() && result.sale.income.is_empty());
    assert!(result.purchases.is_empty());
    assert_eq!(runtime, original_account);
    assert_eq!(book, original_book);
}

fn compaction_fixture(
    property: &str,
    scale: Decimal,
) -> (Book, RuntimeAccount, AccountId, LotId, LotId) {
    let (mut book, _, account, old, holdings) = fixture();
    let state = PortfolioState::from_holdings(&holdings);
    let mut runtime = state.account(&account).unwrap().clone();
    let added = LotId::new();
    book.acquire(
        PropertyBinding {
            account,
            lot: added,
            property: property.into(),
            shares_per_native_unit: scale,
        },
        Symbol::new("A"),
        Decimal::from(25),
        Currency::from_f64(250.),
    )
    .unwrap();
    let mut lot = runtime.equity.lots[0].clone();
    lot.id = added;
    lot.quantity = 25.;
    runtime.equity.lots.push(lot);
    runtime.equity.set_value(runtime.equity.value() + 625.);
    (book, runtime, account, old, added)
}

#[test]
fn short_term_compaction_keeps_exact_custody_and_future_us_ca_gains() {
    let (book, mut runtime, account, _, _) = compaction_fixture("declared-A", Decimal::ONE);
    let purchase = Date::from_ymd(2026, 5, 1).unwrap();
    for lot in &mut runtime.equity.lots {
        lot.acquired_at = purchase;
        lot.purchased_at = Some(purchase);
    }
    for date in [
        at(),
        Date::from_ymd(2027, 5, 1).unwrap(),
        Date::from_ymd(2027, 5, 2).unwrap(),
    ] {
        for fraction in [0.25, 1.] {
            let mut merged = runtime.clone();
            let mut unmerged = runtime.clone();
            let mut merged_book = book.clone();
            let mut unmerged_book = book.clone();
            assert_eq!(
                coalesce_long_term(account, &mut merged, at(), &mut merged_book).unwrap(),
                1
            );
            assert_eq!(merged.equity.lots[0].quantity, 125.);
            assert_eq!(merged.equity.lots[0].acquired_at, purchase);
            let amount = Currency::from_f64(runtime.balance() * fraction);
            let a = withdraw_for_tax(
                account,
                &mut merged,
                amount,
                date,
                valuation(),
                &mut merged_book,
            )
            .unwrap();
            let b = withdraw_for_tax(
                account,
                &mut unmerged,
                amount,
                date,
                valuation(),
                &mut unmerged_book,
            )
            .unwrap();
            assert_eq!(a.equity.income, b.equity.income);
            assert_eq!(merged.balance(), unmerged.balance());
            let remaining = |b: &Book| {
                b.account_positions(account)
                    .unwrap()
                    .map(|(_, _, units)| units)
                    .sum::<Decimal>()
            };
            assert_eq!(remaining(&merged_book), remaining(&unmerged_book));
        }
    }
}

#[test]
fn compaction_keeps_exact_lots_when_their_sum_does_not_fit_one_lot() {
    let (mut book, mut runtime, account, old, added) =
        compaction_fixture("declared-A", Decimal::ONE);
    let tail = LotId::new();
    let fine = Decimal::from_str_exact("40.000000000000000000000000001").unwrap();
    let remainder = Decimal::from_str_exact("44.999999999999999999999999998").unwrap();
    let parts = [(old, fine), (added, fine), (tail, remainder)];
    book.repartition(account, &[old, added], &parts).unwrap();
    let prototype = runtime.equity.lots[0].clone();
    runtime.equity.lots = parts
        .iter()
        .map(|(id, quantity)| RuntimeLot {
            fund_history: None,
            id: *id,
            quantity: quantity.to_f64().unwrap(),
            ..prototype.clone()
        })
        .collect();
    // The floating representation permits 40 + 40, but Decimal would erase
    // two source share digits. Housekeeping must retain the exact three lots.
    let before = runtime.clone();
    let before_book = book.clone();
    assert_eq!(
        coalesce_long_term(account, &mut runtime, at(), &mut book).unwrap(),
        0
    );
    assert_eq!(runtime, before);
    assert_eq!(book, before_book);
    assert_eq!(book.archive().restore().unwrap(), book);
    let amount = Currency::from_f64(runtime.balance());
    let realized =
        withdraw_for_tax(account, &mut runtime, amount, at(), valuation(), &mut book).unwrap();
    assert_eq!(realized.equity.sells.len(), 3);
    for (id, _) in parts {
        assert_eq!(book.native_position(account, id).unwrap().1, Decimal::ZERO);
    }
}

#[test]
fn native_compaction_preserves_exact_pooled_custody_and_future_tax() {
    let (mut book, mut runtime, account, old, added) =
        compaction_fixture("declared-A", Decimal::ONE);
    let mut unmerged_book = book.clone();
    let mut unmerged_runtime = runtime.clone();
    let before_value = runtime.balance();
    let before_basis = book.basis_for_lot(account, old).unwrap();
    assert_eq!(
        coalesce_long_term(account, &mut runtime, at(), &mut book).unwrap(),
        1
    );
    assert_eq!(runtime.equity.lots.len(), 1);
    assert_eq!(runtime.equity.lots[0].quantity, 125.);
    assert_eq!(runtime.balance(), before_value);
    assert_eq!(book.basis_for_lot(account, old).unwrap(), before_basis);
    assert_eq!(
        book.native_position(account, added).unwrap().1,
        Decimal::ZERO
    );
    let merged = withdraw_for_tax(
        account,
        &mut runtime,
        Currency::from_f64(before_value),
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    let unmerged = withdraw_for_tax(
        account,
        &mut unmerged_runtime,
        Currency::from_f64(before_value),
        at(),
        valuation(),
        &mut unmerged_book,
    )
    .unwrap();
    for facet in [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedGainCA] {
        let income = |receipt: &sim::realization::AccountWithdrawal| {
            receipt
                .equity
                .income
                .iter()
                .filter(|line| line.facet == facet)
                .map(|line| line.amount)
                .sum()
        };
        near(income(&merged), income(&unmerged));
    }
    near(
        merged.equity.sells[0].tax.ca_gain,
        3125. - 125. * 3250. / 225.,
    );
}

#[test]
fn compaction_keeps_distinct_us_costs_and_recent_replacement_acquisitions() {
    for recent in [false, true] {
        let (mut book, mut runtime, account, old, added) =
            compaction_fixture("declared-A", Decimal::ONE);
        if recent {
            for lot in &mut runtime.equity.lots {
                lot.purchased_at = Some(at());
            }
        } else {
            runtime.equity.lots[1].basis.us_per_unit += 1.;
        }
        assert_eq!(
            coalesce_long_term(account, &mut runtime, at(), &mut book).unwrap(),
            0
        );
        assert_eq!(runtime.equity.lots.len(), 2);
        assert_eq!(
            book.native_position(account, old).unwrap().1,
            Decimal::from(100)
        );
        assert_eq!(
            book.native_position(account, added).unwrap().1,
            Decimal::from(25)
        );
    }
}

#[test]
fn compaction_keeps_distinct_tax_properties_and_native_unit_scales() {
    for (property, scale) in [
        ("different-property", Decimal::ONE),
        ("declared-A", Decimal::new(5, 1)),
    ] {
        let (mut book, mut runtime, account, old, added) = compaction_fixture(property, scale);
        let mut before = runtime.clone();
        let costs = [
            book.basis_for_lot(account, old).unwrap(),
            book.basis_for_lot(account, added).unwrap(),
        ];
        assert_eq!(
            coalesce_long_term(account, &mut runtime, at(), &mut book).unwrap(),
            0
        );
        runtime.equity.lots.sort_by_key(|lot| lot.id);
        before.equity.lots.sort_by_key(|lot| lot.id);
        assert_eq!(runtime, before);
        assert_eq!(
            book.native_position(account, old).unwrap().1,
            Decimal::from(100)
        );
        assert_eq!(
            book.native_position(account, added).unwrap().1,
            Decimal::from(25)
        );
        assert_eq!(
            [
                book.basis_for_lot(account, old).unwrap(),
                book.basis_for_lot(account, added).unwrap()
            ],
            costs
        );
    }
}

fn gift(sleeve: &Sleeve, quantity: f64) -> GiftLine {
    let lot = &sleeve.lots[0];
    GiftLine {
        lot_id: lot.id,
        symbol: lot.symbol.clone(),
        quantity,
        unit_fmv: sleeve.value() / sleeve.pricing_units() * lot.price_weight,
    }
}

fn withdrawal_fixture() -> (Book, RuntimeAccount, AccountId, LotId, LotId, Holdings) {
    withdrawal_fixture_with_policy(sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity)
}

fn withdrawal_fixture_with_policy(
    policy: sim::lot_selection::LotSelection,
) -> (Book, RuntimeAccount, AccountId, LotId, LotId, Holdings) {
    let (mut book, equity, account, eq_lot, mut holdings) = fixture();
    let mut state = PortfolioState::new(0., 1.);
    state.install_lot_selection(policy).unwrap();
    let mut runtime = state.accounts().next().unwrap().1.clone();
    runtime.equity = equity;
    let bd_lot = LotId::new();
    let bond = Lot {
        id: bd_lot,
        symbol: Symbol::new("BOND"),
        quantity: Quantity::new(Decimal::from(50)),
        basis: LotBasis {
            us_per_unit: Currency::from_f64(12.),
            ca_per_unit: Currency::from_f64(12.),
        },
        market_unit_price: Currency::from_f64(20.),
        acquired_at: at(),
        purchased_at: Some(at()),
    };
    book.acquire(
        PropertyBinding {
            account,
            lot: bd_lot,
            property: "bond-property".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        bond.symbol.clone(),
        Decimal::from(50),
        Currency::from_f64(600.),
    )
    .unwrap();
    runtime.bond = Sleeve::new(
        1000.,
        vec![RuntimeLot {
            fund_history: None,
            id: bd_lot,
            symbol: bond.symbol.clone(),
            quantity: 50.,
            basis: LotBasis::uniform(12.),
            price_weight: 20.,
            acquired_at: at(),
            purchased_at: Some(at()),
            asset_class: domain::asset_class::AssetClass::Bond,
        }],
    );
    holdings
        .per_account
        .get_mut(&account)
        .unwrap()
        .lots
        .push(bond);
    holdings.per_account.get_mut(&account).unwrap().balance = Currency::from_f64(3500.);
    (book, runtime, account, eq_lot, bd_lot, holdings)
}

fn withdrawal(amount: f64, gift: f64, priority: SleevePriority) -> Withdrawal {
    Withdrawal {
        amount,
        priority,
        at: at(),
        valuation: valuation(),
        charitable_inkind: gift,
    }
}

fn purchase_fixture() -> (Book, RuntimeAccount, AccountId, LotId, Holdings) {
    use sim::portfolio_state::purchases::{Instrument, PurchasePolicy};
    let (book, _, account, old, holdings) = fixture();
    let mut state = PortfolioState::from_holdings(&holdings);
    state
        .install_purchase_policies(&BTreeMap::from([(
            account,
            PurchasePolicy {
                equity: BTreeMap::from([
                    (
                        Symbol::new("A"),
                        Instrument {
                            fraction: 0.5,
                            opening_price_usd: 25.,
                        },
                    ),
                    (
                        Symbol::new("C"),
                        Instrument {
                            fraction: 0.5,
                            opening_price_usd: 50.,
                        },
                    ),
                ]),
                bond: BTreeMap::from([(
                    Symbol::new("VGSH"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 20.,
                    },
                )]),
            },
        )]))
        .unwrap();
    (
        book,
        state.account(&account).unwrap().clone(),
        account,
        old,
        holdings,
    )
}

fn purchase(account: AccountId, amount: f64) -> Purchase {
    Purchase {
        asset: domain::asset_class::AssetClass::Equity,
        amount,
        at: at(),
        valuation: valuation(),
        bindings: [("A", "declared-A"), ("C", "declared-C")]
            .into_iter()
            .map(|(symbol, property)| {
                (
                    Symbol::new(symbol),
                    PropertyBinding {
                        account,
                        lot: LotId::new(),
                        property: property.into(),
                        shares_per_native_unit: Decimal::ONE,
                    },
                )
            })
            .collect(),
    }
}

fn rebalance_request(account: AccountId, runtime: &RuntimeAccount, target: f64) -> Rebalance {
    let plan = sim::rebalance::plan_rebalance(
        runtime.equity.value(),
        runtime.bond.value(),
        target,
        0.,
        0.,
    );
    let bindings = if plan.bond_buy > 0. {
        BTreeMap::from([(
            Symbol::new("VGSH"),
            PropertyBinding {
                account,
                lot: LotId::new(),
                property: "declared-VGSH".into(),
                shares_per_native_unit: Decimal::ONE,
            },
        )])
    } else if plan.equity_buy > 0. {
        purchase(account, plan.equity_buy).bindings
    } else {
        BTreeMap::new()
    };
    Rebalance {
        plan,
        bindings,
        at: at(),
        valuation: valuation(),
    }
}

#[test]
fn shared_rebalance_plan_moves_both_ways_without_creating_wealth() {
    let (mut book, mut runtime, account, old, _) = purchase_fixture();
    let request = rebalance_request(account, &runtime, 0.6);
    let first = rebalance(account, &mut runtime, request, &mut book).unwrap();
    near(runtime.equity.value(), 1500.);
    near(runtime.bond.value(), 1000.);
    near(runtime.balance(), 2500.);
    near(first.sale.sells[0].quantity, 40.);
    near(first.sale.sells[0].tax.ca_gain, 400.);
    assert_eq!(first.purchases[0].quantity.amount(), Decimal::from(50));
    assert_eq!(
        book.native_position(account, old).unwrap().1,
        Decimal::from(60)
    );
    let request = rebalance_request(account, &runtime, 0.8);
    let second = rebalance(account, &mut runtime, request, &mut book).unwrap();
    near(runtime.equity.value(), 2000.);
    near(runtime.bond.value(), 500.);
    near(runtime.balance(), 2500.);
    near(second.sale.sells[0].tax.ca_gain, 0.);
    assert_eq!(second.purchases.len(), 2);
    assert_eq!(second.purchases[0].quantity.amount(), Decimal::from(10));
    assert_eq!(second.purchases[1].quantity.amount(), Decimal::from(5));
    near(
        book.basis_for_lot(account, old).unwrap().to_f64_lossy(),
        2650. / 170.,
    );
}

#[test]
fn complete_rebalance_exit_and_reentry_preserve_unit_quotes() {
    let (mut book, mut runtime, account, old, _) = purchase_fixture();
    let request = rebalance_request(account, &runtime, 0.);
    let first = rebalance(account, &mut runtime, request, &mut book).unwrap();
    assert!(runtime.equity.lots.is_empty());
    near(runtime.equity.unheld_quotes[&Symbol::new("A")], 25.);
    assert_eq!(book.native_position(account, old).unwrap().1, Decimal::ZERO);
    assert_eq!(first.purchases[0].quantity.amount(), Decimal::from(125));
    let request = rebalance_request(account, &runtime, 1.);
    let second = rebalance(account, &mut runtime, request, &mut book).unwrap();
    assert!(runtime.bond.lots.is_empty());
    near(runtime.balance(), 2500.);
    near(second.purchases[0].unit_price_real_usd, 25.);
    near(second.purchases[1].unit_price_real_usd, 50.);
    assert_eq!(second.purchases[0].quantity.amount(), Decimal::from(50));
    assert_eq!(second.purchases[1].quantity.amount(), Decimal::from(25));
    near(runtime.bond.unheld_quotes[&Symbol::new("VGSH")], 20.);
}

#[test]
fn failed_rebalance_purchase_rolls_back_the_funding_sale() {
    let (mut book, mut runtime, account, old, holdings) = purchase_fixture();
    let original = runtime.clone();
    let original_book = book.rebase_holdings(&holdings).unwrap();
    let mut request = rebalance_request(account, &runtime, 0.6);
    request.bindings.get_mut(&Symbol::new("VGSH")).unwrap().lot = old;
    assert!(rebalance(account, &mut runtime, request, &mut book).is_err());
    assert_eq!(runtime, original);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
}

#[test]
fn rebalance_rejects_unfunded_buy_and_oversized_sale_and_preserves_a_noop() {
    let (mut book, mut runtime, account, _, holdings) = purchase_fixture();
    let original = runtime.clone();
    let original_book = book.rebase_holdings(&holdings).unwrap();
    for oversized in [false, true] {
        let mut request = rebalance_request(account, &runtime, 0.6);
        if oversized {
            request.plan.equity_sell = 3000.;
            request.plan.bond_buy = 3000.;
        } else {
            request.plan.bond_buy += 1.;
        }
        assert!(rebalance(account, &mut runtime, request, &mut book).is_err());
        assert_eq!(runtime, original);
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
    }
    let request = rebalance_request(account, &runtime, 1.);
    let result = rebalance(account, &mut runtime, request, &mut book).unwrap();
    assert!(result.sale.sells.is_empty());
    assert!(result.purchases.is_empty());
    assert_eq!(runtime, original);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
}

#[test]
fn named_purchase_joins_the_existing_owner_pool_and_can_be_sold_later() {
    let (mut book, mut runtime, account, old, _) = purchase_fixture();
    let old_basis = runtime.equity.lots[0].basis;
    let acquired =
        credit_purchase(account, &mut runtime, purchase(account, 1000.), &mut book).unwrap();
    assert_eq!(acquired.len(), 2);
    near(runtime.balance(), 3500.);
    assert_eq!(runtime.equity.lots[0].basis, old_basis);
    for (received, shares, price) in [(&acquired[0], 20, 25.), (&acquired[1], 10, 50.)] {
        assert_eq!(received.quantity.amount(), Decimal::from(shares));
        near(received.amount_real_usd, 500.);
        near(received.unit_price_real_usd, price);
        assert_eq!(
            received.cost_nominal_cad.unwrap().amount(),
            Decimal::from(500)
        );
        assert_eq!(
            book.native_position(account, received.lot_id).unwrap().1,
            received.quantity.amount()
        );
    }
    // C$3000 prior owner-wide cost + C$500 new A, over 220 canonical shares.
    near(
        book.basis_for_lot(account, old).unwrap().to_f64_lossy(),
        3500. / 220.,
    );
    let sale = withdraw_for_tax(
        account,
        &mut runtime,
        Currency::from_f64(3500.),
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    near(
        sale.equity
            .income
            .iter()
            .filter(|line| line.facet == TaxFacet::RealizedGainCA)
            .map(|line| line.amount)
            .sum(),
        120. * (25. - 3500. / 220.),
    );
    assert_eq!(runtime.balance(), 0.);
    assert!(
        book.account_positions(account)
            .unwrap()
            .all(|(_, _, quantity)| quantity == Decimal::ZERO)
    );
}

#[test]
fn generated_purchase_preserves_exact_units_and_funded_cost_in_large_owner_pool() {
    use rust_decimal::prelude::{FromPrimitive, ToPrimitive};
    let (mut book, mut runtime, account, old, holdings) = purchase_fixture();
    let other = *holdings
        .per_account
        .keys()
        .find(|id| **id != account)
        .unwrap();
    book.acquire(
        PropertyBinding {
            account: other,
            lot: LotId::new(),
            property: "declared-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("A"),
        Decimal::from(100_000_000_000_000_i64),
        Currency::from_f64(5000.),
    )
    .unwrap();
    let amount = 2. * 25. * 0.00019930649909938314;
    let request = purchase(account, amount);
    let binding = &request.bindings[&Symbol::new("A")];
    let raw = Decimal::from_f64(amount / 2. / 25.).unwrap();
    let before = book.clone();
    assert_eq!(
        book.acquisition_shares(binding, raw).unwrap(),
        Some(Quantity::new(raw))
    );
    assert_eq!(book, before);
    let mut sourced = book.clone();
    sim::realization::pooled::record_acquisition(
        binding.clone(),
        Symbol::new("A"),
        Quantity::new(raw),
        amount / 2.,
        valuation(),
        &mut sourced,
    )
    .unwrap();
    assert_eq!(
        sourced.native_position(account, binding.lot).unwrap().1,
        raw
    );
    let opening_value = runtime.balance();
    let old_basis = runtime
        .equity
        .lots
        .iter()
        .find(|l| l.id == old)
        .unwrap()
        .basis;
    let acquired = credit_purchase(account, &mut runtime, request, &mut book).unwrap();
    assert_eq!(acquired[0].quantity.amount(), raw);
    assert_eq!(
        book.owner_pool_shares(account, old)
            .unwrap()
            .amount()
            .checked_sub(&before.owner_pool_shares(account, old).unwrap().amount())
            .unwrap(),
        acquired[0].quantity.amount()
    );
    for receipt in acquired {
        let lot = runtime
            .equity
            .lots
            .iter()
            .find(|l| l.id == receipt.lot_id)
            .unwrap();
        assert_eq!(
            book.native_position(account, lot.id).unwrap().1,
            receipt.quantity.amount()
        );
        assert_eq!(lot.quantity, receipt.quantity.amount().to_f64().unwrap());
        assert_eq!(receipt.amount_real_usd, amount / 2.);
        assert!((lot.basis.us_per_unit * lot.quantity - receipt.amount_real_usd).abs() < 1e-17);
        near(
            lot.basis.ca_per_unit * lot.quantity,
            receipt.cost_nominal_cad.unwrap().to_f64_lossy(),
        );
        assert_eq!(lot.basis.us_per_unit, receipt.unit_price_real_usd);
    }
    assert_eq!(
        runtime
            .equity
            .lots
            .iter()
            .find(|l| l.id == old)
            .unwrap()
            .basis,
        old_basis
    );
    assert!(
        (runtime.balance() - opening_value - amount).abs() <= runtime.balance() * 8. * f64::EPSILON
    );
    let before = runtime.clone();
    let book_before = book.clone();
    assert!(
        credit_purchase(account, &mut runtime, purchase(account, 1e-32), &mut book)
            .unwrap()
            .is_empty()
    );
    assert_eq!(runtime, before);
    assert_eq!(book, book_before);
}

#[test]
fn purchase_cost_uses_current_fx_and_inflation_and_exact_source_dollars() {
    let (mut book, mut runtime, account, _, _) = purchase_fixture();
    let mut request = purchase(account, 17.01);
    request.valuation = AccountingValuation::new(Decimal::from(2), Decimal::new(5, 1)).unwrap();
    let acquired = credit_purchase(account, &mut runtime, request, &mut book).unwrap();
    for (receipt, shares) in [
        (&acquired[0], Decimal::new(3402, 4)),
        (&acquired[1], Decimal::new(1701, 4)),
    ] {
        use rust_decimal::prelude::ToPrimitive;
        near(
            receipt.quantity.amount().to_f64().unwrap(),
            shares.to_f64().unwrap(),
        );
        near(
            receipt.cost_nominal_cad.unwrap().to_f64_lossy(),
            8.505 * 2. / 0.5,
        );
        let lot = runtime
            .equity
            .lots
            .iter()
            .find(|lot| lot.id == receipt.lot_id)
            .unwrap();
        near(lot.basis.us_per_unit, receipt.unit_price_real_usd);
        near(lot.basis.ca_per_unit, receipt.unit_price_real_usd / 0.5);
        assert_eq!(
            book.native_position(account, lot.id).unwrap().1,
            receipt.quantity.amount()
        );
    }
    near(runtime.balance(), 2517.01);
}

#[test]
fn failed_second_purchase_registration_rolls_back_the_whole_basket() {
    let (mut book, mut runtime, account, old, holdings) = purchase_fixture();
    let before = runtime.clone();
    let original_book = book.rebase_holdings(&holdings).unwrap();
    let mut request = purchase(account, 1000.);
    request.bindings.get_mut(&Symbol::new("C")).unwrap().lot = old;
    assert!(credit_purchase(account, &mut runtime, request, &mut book).is_err());
    assert_eq!(runtime, before);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
}

#[test]
fn missing_purchase_binding_or_quote_cannot_create_partial_holdings() {
    for missing_quote in [false, true] {
        let (mut book, mut runtime, account, _, holdings) = purchase_fixture();
        let mut request = purchase(account, 1000.);
        if missing_quote {
            runtime.equity.unheld_quotes.remove(&Symbol::new("C"));
        } else {
            request.bindings.remove(&Symbol::new("C"));
        }
        let before = runtime.clone();
        let original_book = book.rebase_holdings(&holdings).unwrap();
        assert!(credit_purchase(account, &mut runtime, request, &mut book).is_err());
        assert_eq!(runtime, before);
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
    }
}

#[test]
fn tax_payment_uses_shared_sourcing_and_commits_both_sleeves() {
    for policy in [
        sim::lot_selection::LotSelection::Proportional,
        sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity,
    ] {
        for (payment, remaining, ca_gain) in [
            (0., 3500., 0.),
            (1250., 2250., 500.),
            (3500., 0., 1400.),
            (4000., 0., 1400.),
        ] {
            let (mut book, mut runtime, account, eq, bd, _) =
                withdrawal_fixture_with_policy(policy);
            let receipt = withdraw_for_tax(
                account,
                &mut runtime,
                Currency::from_f64(payment),
                at(),
                valuation(),
                &mut book,
            )
            .unwrap();
            assert!(receipt.gifts.is_empty());
            assert_eq!(receipt.charitable_fmv, 0.);
            near(runtime.balance(), remaining);
            near(receipt.amount, 3500. - remaining);
            near(runtime.equity.value(), remaining * 2500. / 3500.);
            near(runtime.bond.value(), remaining * 1000. / 3500.);
            near(
                receipt
                    .equity
                    .income
                    .iter()
                    .chain(&receipt.bond.income)
                    .filter(|line| line.facet == TaxFacet::RealizedGainCA)
                    .map(|line| line.amount)
                    .sum(),
                ca_gain,
            );
            for (id, sleeve) in [(eq, &runtime.equity), (bd, &runtime.bond)] {
                use rust_decimal::prelude::ToPrimitive;
                near(
                    book.native_position(account, id)
                        .unwrap()
                        .1
                        .to_f64()
                        .unwrap(),
                    sleeve.lots.iter().map(|l| l.quantity).sum(),
                );
            }
        }
    }
}

#[test]
fn tax_payment_uses_the_source_inflation_and_fx() {
    let (mut book, mut runtime, account, _, _, _) = withdrawal_fixture();
    let source = AccountingValuation::new(Decimal::from(2), Decimal::new(5, 1)).unwrap();
    let receipt = withdraw_for_tax(
        account,
        &mut runtime,
        Currency::from_f64(1750.),
        at(),
        source,
        &mut book,
    )
    .unwrap();
    near(receipt.equity.sells[0].tax.us_gain, 900.);
    near(receipt.bond.sells[0].tax.us_gain, 200.);
    // Real-USD proceeds -> nominal CAD less pooled nominal cost -> real CAD.
    near(receipt.equity.sells[0].tax.ca_gain, 2125.);
    near(receipt.bond.sells[0].tax.ca_gain, 850.);
    near(runtime.balance(), 1750.);
}

#[test]
fn almost_full_tax_payment_keeps_a_remainder_smaller_than_the_sale_quantity_ulp() {
    for policy in [
        sim::lot_selection::LotSelection::Proportional,
        sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity,
    ] {
        let (mut book, mut runtime, account, eq, bd, _) = withdrawal_fixture_with_policy(policy);
        book.dispose(account, bd, Decimal::from(50), Currency::zero())
            .unwrap();
        runtime.bond = Sleeve::default();
        let remainder = Decimal::new(25, 15);
        let payment = Currency::new(Decimal::from(2500) - remainder);
        // The native f64 sale quantity cannot distinguish this from 100 shares.
        assert_eq!(100. - 1e-15, 100.);
        let receipt =
            withdraw_for_tax(account, &mut runtime, payment, at(), valuation(), &mut book).unwrap();
        assert_eq!(receipt.equity.sells[0].quantity, 100.);
        assert_eq!(
            receipt.equity.sells[0].native_quantity().amount(),
            Decimal::from(100) - Decimal::new(1, 15)
        );
        assert_eq!(runtime.equity.lots.len(), 1);
        assert!(runtime.equity.value() > 0.);
        assert_eq!(
            book.native_position(account, eq).unwrap().1,
            Decimal::new(1, 15)
        );
        assert_eq!(runtime.equity.lots[0].quantity, 1e-15);
        assert_eq!(runtime.equity.value(), 2.5e-14);
        let remaining = runtime.balance();
        withdraw_for_consumption(
            account,
            &mut runtime,
            withdrawal(remaining, 0., SleevePriority::EquityFirst),
            &mut book,
        )
        .unwrap();
        assert_eq!(runtime.balance(), 0.);
        assert_eq!(book.native_position(account, eq).unwrap().1, Decimal::ZERO);
    }
}

#[test]
fn failed_tax_payment_bond_leg_leaves_both_ledgers_unchanged() {
    let (mut book, mut runtime, account, _, _, holdings) = withdrawal_fixture();
    runtime.bond.lots[0].id = LotId::new();
    let original = runtime.clone();
    let original_book = book.rebase_holdings(&holdings).unwrap();
    assert!(
        withdraw_for_tax(
            account,
            &mut runtime,
            Currency::from_f64(1750.),
            at(),
            valuation(),
            &mut book
        )
        .is_err()
    );
    assert_eq!(runtime, original);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), original_book);
}

#[test]
fn complete_withdrawal_commits_gifts_and_both_sleeves_under_shared_sourcing() {
    for (amount, gift, priority, eq_left, bd_left, ca_gain) in [
        (1250., 500., SleevePriority::EquityFirst, 50., 50., 300.),
        (1250., 500., SleevePriority::BondFirst, 80., 12.5, 300.),
        (1250., 500., SleevePriority::ProRata, 60., 37.5, 300.),
        (3500., 500., SleevePriority::ProRata, 0., 0., 1200.),
        (2500., 2500., SleevePriority::ProRata, 0., 50., 0.),
        (0., 0., SleevePriority::ProRata, 100., 50., 0.),
    ] {
        let (mut book, mut runtime, account, eq, bd, _) = withdrawal_fixture();
        let receipt = withdraw_for_consumption(
            account,
            &mut runtime,
            withdrawal(amount, gift, priority),
            &mut book,
        )
        .unwrap();
        near(runtime.balance(), 3500. - amount);
        near(receipt.charitable_fmv, gift);
        near(receipt.amount, amount);
        for (sleeve, lot, quantity) in
            [(&runtime.equity, eq, eq_left), (&runtime.bond, bd, bd_left)]
        {
            near(sleeve.lots.iter().map(|l| l.quantity).sum(), quantity);
            assert_eq!(
                book.native_position(account, lot).unwrap().1,
                Decimal::from_f64_retain(quantity).unwrap()
            );
        }
        near(
            receipt
                .equity
                .income
                .iter()
                .chain(&receipt.bond.income)
                .filter(|line| line.facet == TaxFacet::RealizedGainCA)
                .map(|line| line.amount)
                .sum(),
            ca_gain,
        );
        if eq_left == 0. {
            assert!(runtime.equity.lots.is_empty());
        }
        if bd_left == 0. {
            assert!(runtime.bond.lots.is_empty());
        }
    }
}

#[test]
fn failed_bond_sale_rolls_back_earlier_equity_gift_and_sale() {
    let (mut book, mut runtime, account, eq, bd, holdings) = withdrawal_fixture();
    // A native lot absent from bound custody fails only when the bond leg
    // reaches accounting, after the equity gift and sale have been staged.
    runtime.bond.lots[0].id = LotId::new();
    let before = runtime.clone();
    let before_book = book.rebase_holdings(&holdings).unwrap();
    assert!(
        withdraw_for_consumption(
            account,
            &mut runtime,
            withdrawal(1250., 500., SleevePriority::ProRata),
            &mut book
        )
        .is_err()
    );
    assert_eq!(runtime, before);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), before_book);
    assert_eq!(
        book.native_position(account, eq).unwrap().1,
        Decimal::from(100)
    );
    assert_eq!(
        book.native_position(account, bd).unwrap().1,
        Decimal::from(50)
    );
}

#[test]
fn full_gift_and_sale_withdrawal_consumes_fractional_custody_exactly() {
    let (mut book, mut runtime, account, eq, bd, _) = withdrawal_fixture();
    book.dispose(account, eq, Decimal::new(8999, 2), Currency::zero())
        .unwrap();
    runtime.equity.lots[0].quantity = 10.01;
    runtime.equity.set_value(250.25);
    let receipt = withdraw_for_consumption(
        account,
        &mut runtime,
        withdrawal(1250.25, 62.5625, SleevePriority::ProRata),
        &mut book,
    )
    .unwrap();
    near(receipt.charitable_fmv, 62.5625);
    near(receipt.equity.sells[0].tax.ca_gain, 75.075);
    near(receipt.bond.sells[0].tax.ca_gain, 400.);
    assert_eq!(runtime.balance(), 0.);
    assert!(runtime.equity.lots.is_empty());
    assert!(runtime.bond.lots.is_empty());
    assert_eq!(book.native_position(account, eq).unwrap().1, Decimal::ZERO);
    assert_eq!(book.native_position(account, bd).unwrap().1, Decimal::ZERO);
}

#[test]
fn withdrawal_rejects_live_custody_missing_from_the_runtime_account() {
    let (mut book, mut runtime, account, _, _, holdings) = withdrawal_fixture();
    runtime.bond = Sleeve::default();
    let before = runtime.clone();
    let before_book = book.rebase_holdings(&holdings).unwrap();
    let error = withdraw_for_consumption(
        account,
        &mut runtime,
        withdrawal(2500., 500., SleevePriority::EquityFirst),
        &mut book,
    )
    .unwrap_err();
    assert_eq!(error, "withdrawal omits live pooled custody");
    assert_eq!(runtime, before);
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), before_book);
}

#[test]
fn pooled_withdrawal_preserves_us_lot_choice_and_supports_the_next_withdrawal() {
    let (mut book, mut runtime, account, old, _, _) = withdrawal_fixture();
    let fresh = LotId::new();
    book.acquire(
        PropertyBinding {
            account,
            lot: fresh,
            property: "declared-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("A"),
        Decimal::from(50),
        Currency::from_f64(1250.),
    )
    .unwrap();
    let mut lot = runtime.equity.lots[0].clone();
    lot.id = fresh;
    lot.quantity = 50.;
    lot.basis.us_per_unit = 24.;
    lot.basis.ca_per_unit = 25.;
    runtime.equity.lots.push(lot);
    runtime.equity.set_value(runtime.equity.value() + 1250.);
    let first = withdraw_for_consumption(
        account,
        &mut runtime,
        withdrawal(1000., 250., SleevePriority::EquityFirst),
        &mut book,
    )
    .unwrap();
    assert_eq!(first.gifts[0].lot_id, old);
    assert_eq!(first.equity.sells.len(), 1);
    assert_eq!(first.equity.sells[0].lot_id, fresh);
    near(first.equity.sells[0].tax.us_gain, 30.);
    near(first.equity.sells[0].tax.ca_gain, 240.);
    assert_eq!(
        book.native_position(account, old).unwrap().1,
        Decimal::from(90)
    );
    assert_eq!(
        book.native_position(account, fresh).unwrap().1,
        Decimal::from(20)
    );
    let next = withdraw_for_consumption(
        account,
        &mut runtime,
        withdrawal(250., 0., SleevePriority::EquityFirst),
        &mut book,
    )
    .unwrap();
    assert!(next.gifts.is_empty());
    assert_eq!(next.equity.sells[0].lot_id, fresh);
    near(next.equity.sells[0].tax.ca_gain, 80.);
    near(runtime.balance(), 3500.);
}

#[test]
fn gift_then_sale_removes_custody_but_only_sale_creates_income() {
    let (mut book, mut sleeve, account, lot, _) = fixture();
    let source = gift(&sleeve, 20.);
    let removed = remove_gifts(account, &sleeve, std::slice::from_ref(&source), &mut book).unwrap();
    assert_eq!(removed.len(), 1);
    assert_eq!(removed[0].source, source);
    assert_eq!(
        removed[0].consumed_cost_nominal_cad.amount(),
        Decimal::from(300)
    );
    sleeve.lots[0].quantity = removed[0].retained_quantity;
    sleeve.set_value(sleeve.value() - source.quantity * source.unit_fmv);
    near(sleeve.lots[0].quantity, 80.);
    let sale = realize_selected_lots(
        account,
        &sleeve,
        &[LotDecrement {
            lot_id: lot,
            shares: 30.,
        }],
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    assert_eq!(sale.realization.sells.len(), 1);
    near(sale.realization.sells[0].quantity, 30.);
    near(sale.realization.sells[0].tax.ca_gain, 300.);
    near(sale.realization.sells[0].tax.us_gain, 540.);
    near(sale.retained_quantities[&lot], 50.);
    near(
        sale.realization
            .income
            .iter()
            .find(|l| l.facet == TaxFacet::RealizedGainCA)
            .unwrap()
            .amount,
        300.,
    );
    // The untouched account retains the same C$15 canonical unit cost.
    assert_eq!(
        book.basis_for_lot(account, lot).unwrap().amount(),
        Decimal::from(15)
    );
}

#[test]
fn invalid_gift_batches_leave_custody_and_pool_unchanged() {
    let (mut book, sleeve, account, _, holdings) = fixture();
    let before = book.rebase_holdings(&holdings).unwrap();
    let valid = gift(&sleeve, 20.);
    let mut unknown = valid.clone();
    unknown.lot_id = LotId::new();
    let mut wrong_quote = valid.clone();
    wrong_quote.unit_fmv += 1.;
    let mut wrong_symbol = valid.clone();
    wrong_symbol.symbol = Symbol::new("B");
    for gifts in [
        vec![valid.clone(), unknown],
        vec![valid.clone(), valid],
        vec![wrong_quote],
        vec![wrong_symbol],
    ] {
        assert!(remove_gifts(account, &sleeve, &gifts, &mut book).is_err());
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), before);
    }
}

#[test]
fn complete_fractional_gift_removes_exact_custody_and_retains_other_positions() {
    let (mut book, _, account, existing, _) = fixture();
    let lot = LotId::new();
    book.acquire(
        PropertyBinding {
            account,
            lot,
            property: "separate-B".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("B"),
        Decimal::new(1001, 2),
        Currency::new(Decimal::new(1001, 1)),
    )
    .unwrap();
    let sleeve = Sleeve::new(
        200.2,
        vec![RuntimeLot {
            fund_history: None,
            id: lot,
            symbol: Symbol::new("B"),
            quantity: 10.01,
            price_weight: 20.,
            basis: LotBasis::uniform(10.),
            acquired_at: at(),
            purchased_at: Some(at()),
            asset_class: domain::asset_class::AssetClass::Equity,
        }],
    );
    let removed = remove_gifts(account, &sleeve, &[gift(&sleeve, 10.01)], &mut book).unwrap();
    assert_eq!(removed[0].retained_quantity, 0.);
    assert_eq!(
        removed[0].consumed_cost_nominal_cad.amount(),
        Decimal::new(1001, 1)
    );
    assert_eq!(book.native_position(account, lot).unwrap().1, Decimal::ZERO);
    assert_eq!(
        book.native_position(account, existing).unwrap().1,
        Decimal::from(100)
    );
    assert_eq!(
        book.basis_for_lot(account, existing).unwrap().amount(),
        Decimal::from(15)
    );
}

#[test]
fn opening_and_later_sales_use_one_pool_across_an_intervening_acquisition() {
    let (mut book, mut sleeve, account, lot, _) = fixture();
    let selected = [LotDecrement {
        lot_id: lot,
        shares: 50.,
    }];
    let old = sim::realization::realize_selected_lots_at_fx(&sleeve, &selected, at(), 1.).unwrap();
    let first =
        realize_selected_lots(account, &sleeve, &selected, at(), valuation(), &mut book).unwrap();
    assert_eq!(
        first.realization.sells[0].tax.us_gain,
        old.sells[0].tax.us_gain
    );
    near(first.realization.sells[0].tax.ca_gain, 500.);
    assert!(
        realize_selected_lots(account, &sleeve, &selected, at(), valuation(), &mut book).is_err()
    );
    sleeve.lots[0].quantity = first.retained_quantities[&lot];
    // Price rises to $30 before a new 50-share purchase. The other account's
    // 100 canonical shares remain in the same taxpayer pool.
    sleeve.lots[0].price_weight = 30.;
    let fresh = LotId::new();
    book.acquire(
        PropertyBinding {
            account,
            lot: fresh,
            property: "declared-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("A"),
        Decimal::from(50),
        Currency::from_f64(1500.),
    )
    .unwrap();
    sleeve.lots.push(RuntimeLot {
        fund_history: None,
        id: fresh,
        symbol: Symbol::new("A"),
        quantity: 50.,
        basis: LotBasis::uniform(30.),
        acquired_at: at(),
        purchased_at: Some(at()),
        asset_class: domain::asset_class::AssetClass::Equity,
        price_weight: 30.,
    });
    sleeve.set_value(3000.);
    let next = realize_selected_lots(
        account,
        &sleeve,
        &[
            LotDecrement {
                lot_id: lot,
                shares: 10.,
            },
            LotDecrement {
                lot_id: fresh,
                shares: 10.,
            },
        ],
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    for sale in &next.realization.sells {
        near(sale.tax.ca_gain, 112.5);
    }
    near(next.realization.sells[0].tax.us_gain, 230.);
    near(next.realization.sells[1].tax.us_gain, 0.);
    near(
        next.realization
            .income
            .iter()
            .find(|l| l.facet == TaxFacet::RealizedGainCA)
            .unwrap()
            .amount,
        225.,
    );
}

#[test]
fn nominal_cad_pool_uses_source_fx_and_us_price_level_for_tax_observation() {
    let (mut book, mut sleeve, account, lot, _) = fixture();
    sleeve.set_value(1500.); // 100 shares at today's-USD $15.
    let source = AccountingValuation::new(Decimal::from(2), Decimal::new(5, 1)).unwrap();
    let result = realize_selected_lots(
        account,
        &sleeve,
        &[LotDecrement {
            lot_id: lot,
            shares: 50.,
        }],
        at(),
        source,
        &mut book,
    )
    .unwrap();
    // $750 real proceeds -> $1500 nominal USD -> C$3000 nominal proceeds;
    // C$750 pooled cost -> C$2250 nominal gain -> C$1125 tax observation.
    near(result.realization.sells[0].tax.ca_gain, 1125.);
    near(
        result
            .realization
            .income
            .iter()
            .find(|l| l.facet == TaxFacet::RealizedGainCA)
            .unwrap()
            .amount,
        1125.,
    );
}

#[test]
fn cad_custody_is_not_silently_priced_as_usd() {
    let (mut book, sleeve, account, lot, holdings) = fixture_currency(CurrencyFacet::Cad);
    let before = book.rebase_holdings(&holdings).unwrap();
    assert!(
        realize_selected_lots(
            account,
            &sleeve,
            &[LotDecrement {
                lot_id: lot,
                shares: 50.
            }],
            at(),
            valuation(),
            &mut book
        )
        .is_err()
    );
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), before);
}

#[test]
fn later_invalid_custody_does_not_partially_commit_a_batch() {
    let (mut book, mut sleeve, account, lot, holdings) = fixture();
    let before = book.rebase_holdings(&holdings).unwrap();
    let mut unknown = sleeve.lots[0].clone();
    unknown.id = LotId::new();
    let selected = [
        LotDecrement {
            lot_id: lot,
            shares: 10.,
        },
        LotDecrement {
            lot_id: unknown.id,
            shares: 10.,
        },
    ];
    sleeve.lots.push(unknown);
    sleeve.set_value(sleeve.value() * 2.);
    assert!(
        realize_selected_lots(account, &sleeve, &selected, at(), valuation(), &mut book).is_err()
    );
    assert_eq!(book.rebase_holdings(&holdings).unwrap(), before);
}

#[test]
fn complete_sale_consumes_exact_source_units_despite_float_display_rounding() {
    let (mut book, _, account, _, _) = fixture();
    let lot = LotId::new();
    let q = Decimal::new(1001, 2);
    book.acquire(
        PropertyBinding {
            account,
            lot,
            property: "separate-B".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("B"),
        q,
        Currency::from_f64(100.1),
    )
    .unwrap();
    let sleeve = Sleeve::new(
        200.2,
        vec![RuntimeLot {
            fund_history: None,
            id: lot,
            symbol: Symbol::new("B"),
            quantity: 10.01,
            price_weight: 20.,
            basis: LotBasis::uniform(10.),
            acquired_at: at(),
            purchased_at: Some(at()),
            asset_class: domain::asset_class::AssetClass::Equity,
        }],
    );
    let result = realize_selected_lots(
        account,
        &sleeve,
        &[LotDecrement {
            lot_id: lot,
            shares: 10.01,
        }],
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    assert_eq!(result.retained_quantities[&lot], 0.);
    assert_eq!(book.native_position(account, lot).unwrap().1, Decimal::ZERO);
    assert!(
        book.acquire(
            PropertyBinding {
                account,
                lot,
                property: "separate-B".into(),
                shares_per_native_unit: Decimal::ONE
            },
            Symbol::new("B"),
            q,
            Currency::from_f64(100.1)
        )
        .is_err()
    );
    assert_eq!(book.native_position(account, lot).unwrap().1, Decimal::ZERO);
}

fn replacement_request(source: LotId) -> Replacement {
    Replacement {
        source,
        segments: vec![
            ReplacementSegment {
                us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: 0.,
                end: 20.,
                us: 40.,
                ca: 0.,
                holding_start: Some(Date::from_ymd(2019, 1, 1).unwrap()),
            },
            ReplacementSegment {
                us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: 10.,
                end: 30.,
                us: 0.,
                ca: 200.,
                holding_start: None,
            },
        ],
        valuation: AccountingValuation::new(Decimal::new(15, 1), Decimal::new(8, 1)).unwrap(),
        seed: 51,
    }
}

#[test]
fn replacement_compaction_cannot_destroy_an_admitted_exact_partition() {
    let (mut book, _, account, lot, holdings) = fixture();
    let mut runtime = PortfolioState::from_holdings(&holdings)
        .account(&account)
        .unwrap()
        .clone();
    let before_value = runtime.balance();
    let before_basis = book.basis_for_lot(account, lot).unwrap();
    let request = Replacement {
        source: lot,
        segments: [(1e-27, 45.), (45., 90.)]
            .into_iter()
            .map(|(start, end)| ReplacementSegment {
                us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start,
                end,
                us: 45.,
                ca: 0.,
                holding_start: None,
            })
            .collect(),
        valuation: valuation(),
        seed: 113,
    };
    // Every individual interval fits Decimal. Merging the identical-cost
    // middle intervals requires 90 - 1e-27, whose coefficient does not fit.
    let ids = apply_replacement(account, &mut runtime, request, &mut 0, &mut book).unwrap();
    assert_eq!(ids.len(), 4);
    assert_eq!(runtime.balance(), before_value);
    assert_eq!(book.basis_for_lot(account, lot).unwrap(), before_basis);
    let total = tax::quantity::ExactUnits::total(
        ids.iter()
            .map(|id| book.native_position(account, *id).unwrap().1),
    )
    .unwrap();
    assert_eq!(total, Decimal::from(100));
    assert_eq!(book.archive().restore().unwrap(), book);
    let sold = withdraw_for_tax(
        account,
        &mut runtime,
        Currency::from_f64(before_value),
        at(),
        valuation(),
        &mut book,
    )
    .unwrap();
    near(sold.equity.sells.iter().map(|s| s.tax.us_gain).sum(), 1710.);
    assert!(
        ids.iter()
            .all(|id| book.native_position(account, *id).unwrap().1 == Decimal::ZERO)
    );
}

#[test]
fn crossed_replacement_parts_preserve_us_lots_and_adjust_the_shared_ca_pool() {
    let (mut book, _, account, lot, holdings) = fixture();
    let mut runtime = PortfolioState::from_holdings(&holdings)
        .account(&account)
        .unwrap()
        .clone();
    let mut counter = 0;
    let request = replacement_request(lot);
    let valuation = request.valuation;
    let ids = apply_replacement(account, &mut runtime, request, &mut counter, &mut book).unwrap();
    assert_eq!(ids.len(), 4);
    assert_eq!(counter, 3);
    assert_eq!(runtime.balance(), 2500.);
    assert_eq!(
        runtime.equity.lots.iter().map(|l| l.quantity).sum::<f64>(),
        100.
    );
    near(
        runtime
            .equity
            .lots
            .iter()
            .map(|l| l.quantity * l.basis.us_per_unit)
            .sum(),
        740.,
    );
    for l in &runtime.equity.lots {
        assert_eq!(l.purchased_at, Some(Date::from_ymd(2020, 1, 1).unwrap()));
        near(l.basis.ca_per_unit, 11.);
    }
    for (a, held) in &holdings.per_account {
        if *a != account {
            // Same owner's other custodian has half a canonical share per unit.
            assert_eq!(
                book.basis_for_lot(*a, held.lots[0].id).unwrap(),
                Currency::from_f64(8.25)
            );
        }
    }
    let sale = withdraw_for_tax(
        account,
        &mut runtime,
        Currency::from_f64(2500.),
        at(),
        valuation,
        &mut book,
    )
    .unwrap();
    near(sale.equity.sells.iter().map(|s| s.tax.us_gain).sum(), 1760.);
    near(sale.equity.sells.iter().map(|s| s.tax.ca_gain).sum(), 2025.);
}

#[test]
fn replacement_rejection_restores_both_ledgers_and_the_id_counter() {
    for failure in ["overlap", "collision", "cost overflow"] {
        let (mut book, _, account, lot, holdings) = fixture();
        let mut runtime = PortfolioState::from_holdings(&holdings)
            .account(&account)
            .unwrap()
            .clone();
        let mut request = replacement_request(lot);
        if failure == "collision" {
            let retired = LotId::from_path_local(request.seed, 0);
            book.acquire(
                PropertyBinding {
                    account,
                    lot: retired,
                    property: "B".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
                Symbol::new("B"),
                Decimal::ONE,
                Currency::from_f64(1.),
            )
            .unwrap();
            book.dispose(account, retired, Decimal::ONE, Currency::from_f64(1.))
                .unwrap();
        } else if failure == "cost overflow" {
            request.segments[1].ca = 7e28;
        } else {
            request.segments.push(ReplacementSegment {
                us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: 19.,
                end: 21.,
                us: 1.,
                ca: 0.,
                holding_start: None,
            });
        }
        let before = runtime.clone();
        let rebased = book.rebase_holdings(&holdings).unwrap();
        let mut counter = 0;
        assert!(
            apply_replacement(account, &mut runtime, request, &mut counter, &mut book).is_err()
        );
        assert_eq!(runtime, before);
        assert_eq!(book.rebase_holdings(&holdings).unwrap(), rebased);
        assert_eq!(counter, 0);
    }
}

#[test]
fn fractional_replacement_endpoints_do_not_create_or_erase_custody() {
    let (mut book, _, account, lot, holdings) = fixture();
    let mut runtime = PortfolioState::from_holdings(&holdings)
        .account(&account)
        .unwrap()
        .clone();
    let mut request = replacement_request(lot);
    request.segments = vec![ReplacementSegment {
        us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
        exact_span: None,
        start: 0.1,
        end: 0.3,
        us: 1.,
        ca: 0.,
        holding_start: None,
    }];
    let ids = apply_replacement(account, &mut runtime, request, &mut 0, &mut book).unwrap();
    let total: Decimal = ids
        .iter()
        .map(|id| book.native_position(account, *id).unwrap().1)
        .sum();
    assert_eq!(total, Decimal::from(100));
    assert_eq!(
        book.native_position(account, ids[1]).unwrap().1,
        Decimal::new(2, 1)
    );
    assert_eq!(
        book.basis_for_lot(account, ids[0]).unwrap(),
        Currency::from_f64(15.)
    );
}

#[test]
fn replacement_basis_uses_the_exact_custody_width_not_subtracted_display_coordinates() {
    let (mut book, _, account, lot, holdings) = fixture();
    let mut runtime = PortfolioState::from_holdings(&holdings)
        .account(&account)
        .unwrap()
        .clone();
    let before_value = runtime.balance();
    let before_ca_basis = book.basis_for_lot(account, lot).unwrap();
    let mut request = replacement_request(lot);
    request.segments = vec![ReplacementSegment {
        us_treatment: sim::portfolio_state::UsReplacementTreatment::TaxableBasis,
        exact_span: None,
        start: 0.1,
        end: 0.1000000001,
        us: 1e-8,
        ca: 0.,
        holding_start: None,
    }];
    assert_ne!(request.segments[0].end - request.segments[0].start, 1e-10);
    let ids = apply_replacement(account, &mut runtime, request, &mut 0, &mut book).unwrap();
    assert_eq!(ids.len(), 3);
    let adjusted = runtime.equity.lots.iter().find(|p| p.id == ids[1]).unwrap();
    assert_eq!(
        book.native_position(account, adjusted.id).unwrap().1,
        Decimal::new(1, 10)
    );
    assert_eq!(adjusted.quantity, 1e-10);
    // $1e-8 over exactly 1e-10 shares adds $100/share to the original $7.
    // Using the f64 endpoint difference instead previously yielded 107.0000056…
    assert_eq!(adjusted.basis.us_per_unit, 107.);
    assert_eq!(runtime.balance(), before_value);
    assert_eq!(book.basis_for_lot(account, lot).unwrap(), before_ca_basis);
    let held = tax::quantity::ExactUnits::total(
        ids.iter()
            .map(|id| book.native_position(account, *id).unwrap().1),
    )
    .unwrap();
    assert_eq!(held, Decimal::from(100));
    assert_eq!(book.archive().restore().unwrap(), book);
}

#[test]
fn fragmented_security_withdrawal_keeps_exact_custody_and_requested_value() {
    let (mut book, mut runtime, account, eq, bd, _) = withdrawal_fixture();
    book.dispose(account, eq, Decimal::from(100), Currency::zero())
        .unwrap();
    book.dispose(account, bd, Decimal::from(50), Currency::zero())
        .unwrap();
    runtime.equity = Sleeve::default();
    runtime.bond = Sleeve::default();
    for _ in 0..4096 {
        let id = LotId::new();
        book.acquire(
            PropertyBinding {
                account,
                lot: id,
                property: "fragmented-fixture".into(),
                shares_per_native_unit: Decimal::ONE,
            },
            Symbol::new("FRAG"),
            Decimal::new(1, 1),
            Currency::new(Decimal::new(1, 1)),
        )
        .unwrap();
        runtime.equity.lots.push(RuntimeLot {
            fund_history: None,
            id,
            symbol: Symbol::new("FRAG"),
            quantity: 0.1,
            price_weight: 1.,
            basis: LotBasis::uniform(1.),
            acquired_at: at(),
            purchased_at: Some(at()),
            asset_class: domain::asset_class::AssetClass::Equity,
        });
    }
    runtime.equity.set_value(409.6);
    withdraw_for_consumption(
        account,
        &mut runtime,
        withdrawal(368.64, 0., SleevePriority::EquityFirst),
        &mut book,
    )
    .unwrap();
    assert!((runtime.balance() - 40.96).abs() <= 409.6 * 8. * f64::EPSILON);
    for lot in runtime.equity.lots {
        assert_eq!(
            book.native_position(account, lot.id).unwrap().1.to_f64(),
            Some(lot.quantity)
        );
    }
}

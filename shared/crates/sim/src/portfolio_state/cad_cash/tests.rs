use super::*;
use crate::portfolio_state::{AccountFold, archive};
use domain::{
    currency::{ExchangeRate, USD},
    time::{Date, Timestamp},
};
use tax::us::currency::{BasisMethod, Custody};

fn value<C: domain::currency::CurrencyTag>(n: i64) -> Currency<C> {
    Currency::new(Decimal::from(n))
}
fn date() -> Date {
    Date::from_ymd(2026, 10, 1).unwrap()
}

fn fixture() -> (PortfolioState, AccountId, AccountId, MemberId) {
    let cad = AccountId::new();
    let usd = AccountId::new();
    let owner = MemberId::new();
    let mut state = PortfolioState::new(0., 0.);
    state.accounts.clear();
    for (id, balance, currency) in [
        (cad, 1000., CurrencyFacet::Cad),
        (usd, 100., CurrencyFacet::Usd),
    ] {
        let mut account = RuntimeAccount::from_scalar(balance, 0., AccountType::Cash);
        account.bond.lots.clear();
        account.currency = currency;
        account.cash_growth = CashGrowth::ConstantNominal;
        state.accounts.insert(id, account);
    }
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(8, 1),
        Timestamp::from_date(date()),
    )));
    // Opened from custody: its currency books keep the proved books beside them.
    state.keep_custody_books(BTreeMap::new());
    let usd_book = tax::ca::currency::usd_cash::Book::from_opening(
        [(
            usd,
            tax::ca::currency::usd_cash::Custody {
                owner,
                units: value(100),
            },
        )]
        .into(),
        &[(owner, value(125))].into(),
    )
    .unwrap();
    let cad_book = Book::from_opening(
        BasisMethod::ConsistentProRataBankAccounts,
        [(
            cad,
            Custody {
                owner,
                units: value(1000),
                cost: value(600),
            },
        )]
        .into(),
    )
    .unwrap();
    state
        .install_currency_cash_books(
            Some(usd_book),
            Some(InvestmentCash::section988_investment(cad_book)),
            &[(cad, owner), (usd, owner)].into(),
        )
        .unwrap();
    (state, cad, usd, owner)
}

fn fold(
    state: &mut PortfolioState,
    income: f64,
    draw: f64,
    attribution: &BTreeMap<AccountId, Currency<USD>>,
) {
    state
        .try_fold_bound_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: state.total_balance() + income - draw,
            stock_fraction: 0.,
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.,
            returns_b: 0.,
            withdrawal_total: draw,
            attribution,
            income,
        })
        .unwrap();
}

fn close(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-9, "{actual} != {expected}");
}

#[test]
fn usd_receipt_preserves_exact_units_through_native_checkpoint_and_full_withdrawal() {
    let (mut state, _, usd, _) = fixture();
    let valuation = state.accounting_valuation();
    currency_cash::credit(
        usd,
        state.accounts.get_mut(&usd).unwrap(),
        1e-28,
        state.usd_cash_book.as_mut().unwrap(),
        valuation,
    )
    .unwrap();
    let held = state.usd_cash_book().unwrap().custody(usd).unwrap().units;
    assert!(held.amount().to_decimal().is_none());
    assert!(held.amount() > Decimal::from(100));
    let saved = serde_json::to_vec(&state.archive().unwrap()).unwrap();
    let saved: archive::Archive = serde_json::from_slice(&saved).unwrap();
    let mut restored = saved.restore(None).unwrap();
    assert_eq!(restored, state);
    for state in [&mut state, &mut restored] {
        let result = state.withdraw_currency_cash(usd, value(100)).unwrap();
        assert_eq!(result.amount, 100.);
        assert!(
            state
                .usd_cash_book()
                .unwrap()
                .custody(usd)
                .unwrap()
                .units
                .amount()
                .is_zero()
        );
        assert_eq!(state.account(&usd).unwrap().balance(), 0.);
    }
    assert_eq!(state, restored);
}

#[test]
fn household_reserve_counts_native_currencies_at_current_fx_without_moving_them() {
    use crate::portfolio_state::{CashReserveCoverage, funding::FundingPolicy};
    let (mut state, cad, usd, _) = fixture();
    state.set_funding_policy(FundingPolicy::UnrestrictedOnly);
    state
        .install_bound_cash_reserve(usd, 850., CashReserveCoverage::EligibleHouseholdCash)
        .unwrap();
    close(state.cash_buffer_held_usd(), 900.);
    let before = state.clone();
    assert!(state.fund_bound_cash_buffer(date()).unwrap().is_empty());
    assert_eq!(state, before);
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(7, 1),
        Timestamp::from_date(date()),
    )));
    close(state.cash_buffer_held_usd(), 800.);
    state.grow_with_nominal_contracts(0., 0., 1., &BTreeMap::new());
    close(state.cash_buffer_held_usd(), 400.);
    assert_eq!(
        state
            .cad_cash_book()
            .unwrap()
            .book()
            .custody(cad)
            .unwrap()
            .units,
        value(1000)
    );
    let saved = state.archive().unwrap();
    let restored = saved.restore(None).unwrap();
    assert_eq!(state, restored);
    state.accounts.get_mut(&cad).unwrap().overlay_managed = true;
    close(state.cash_buffer_held_usd(), 50.);
}

#[test]
fn income_fills_only_the_household_reserve_deficit() {
    use crate::portfolio_state::{CashReserveCoverage, funding::FundingPolicy};
    let (mut state, cad, usd, _) = fixture();
    state.set_funding_policy(FundingPolicy::UnrestrictedOnly);
    state
        .install_bound_cash_reserve(usd, 1000., CashReserveCoverage::EligibleHouseholdCash)
        .unwrap();
    fold(&mut state, 200., 0., &BTreeMap::new());
    // Opening USD100 + CAD1000 × .8 already supplies USD900. Only USD100
    // belongs in the reserve recipient; the remaining saved pay follows the
    // existing non-buffer destination (CAD cash in this all-cash fixture).
    close(state.accounts[&usd].balance(), 200.);
    close(state.accounts[&cad].balance(), 1125.);
    close(state.total_balance(), 1100.);
    state.validate_currency_cash().unwrap();
}

#[test]
fn shared_fx_inflation_withdrawal_and_checkpoint_preserve_units_and_cost() {
    let (mut state, cad, _, _) = fixture();
    close(state.total_balance(), 900.);
    // Fixed currency units, independent of both market legs and inflation.
    state.grow_with_nominal_contracts(0.7, -0.4, 1., &BTreeMap::new());
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(9, 1),
        Timestamp::from_date(date()),
    )));
    state.validate_currency_cash().unwrap();
    close(state.total_balance(), 500.);
    assert_eq!(
        state
            .cad_cash_book()
            .unwrap()
            .book()
            .custody(cad)
            .unwrap()
            .units,
        value(1000)
    );
    // Household USD45 = native CAD50 real = CAD100 nominal. USD90 proceeds,
    // historical cost60, gain30 nominal / CPI2 = USD15 real tax observation.
    fold(&mut state, 0., 45., &[(cad, value(45))].into());
    close(state.total_balance(), 455.);
    let receipt = state
        .consumption_withdrawals
        .as_ref()
        .unwrap()
        .last()
        .unwrap();
    close(receipt.1.amount, 50.);
    assert_eq!(
        receipt.1.bond.income[0].facet,
        TaxFacet::CurrencyInvestmentGainUS
    );
    close(receipt.1.bond.income[0].amount, 15.);
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!(held.units, value(900));
    assert_eq!(held.cost, value(540));
    let bytes = serde_json::to_vec(&state.archive().unwrap()).unwrap();
    let saved: archive::Archive = serde_json::from_slice(&bytes).unwrap();
    let mut restored = saved.restore(None).unwrap();
    assert_eq!(restored, state);
    for target in [&mut state, &mut restored] {
        let amount = Currency::<USD>::from_f64_retain(target.account(&cad).unwrap().balance());
        let receipts = target.withdraw_tax_attribution(&[(cad, amount)].into(), date());
        close(receipts[0].1.bond.income[0].amount, 135.);
        let held = target.cad_cash_book().unwrap().book().custody(cad).unwrap();
        assert_eq!(held.units, value(0));
        assert_eq!(held.cost, value(0));
    }
    assert_eq!(restored, state);
}

#[test]
fn mixed_cash_default_draw_and_single_cad_saved_income_conserve_usd() {
    let (mut state, cad, usd, owner) = fixture();
    fold(&mut state, 0., 90., &BTreeMap::new());
    close(state.total_balance(), 810.);
    close(state.account(&cad).unwrap().balance(), 900.);
    close(state.account(&usd).unwrap().balance(), 90.);
    // Fresh CAD-only admission exercises the scalar-path bypass and saving FX.
    state.accounts.remove(&usd);
    state.usd_cash_book = None;
    state.recompute_aggregate_cache();
    fold(&mut state, 80., 0., &BTreeMap::new());
    close(state.total_balance(), 800.);
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!(held.units, value(1000));
    assert_eq!(
        held.cost.amount(),
        Decimal::from(540) + Decimal::from(100) * state.accounting_valuation().cad_to_usd()
    );
    assert_eq!(held.owner, owner);
    // Terminal policy must not quietly reuse the Canadian USD-currency rule.
    assert_eq!(
        state
            .terminal_currency_dispositions(owner, &BTreeMap::new())
            .unwrap_err(),
        "terminal CAD account is missing"
    );
}

#[test]
fn admission_and_late_flow_failure_are_atomic() {
    let (mut state, cad, usd, owner) = fixture();
    let usd_book = state.usd_cash_book.take().unwrap();
    let cad_book = state.cad_cash_book.take().unwrap();
    let before = state.clone();
    assert!(
        state
            .install_currency_cash_books(Some(usd_book.clone()), None, &[(usd, owner)].into())
            .is_err()
    );
    assert_eq!(state, before);
    assert!(
        state
            .install_currency_cash_books(
                Some(usd_book.clone()),
                Some(cad_book.clone()),
                &[(usd, owner), (cad, MemberId::new())].into()
            )
            .is_err()
    );
    assert_eq!(state, before);
    state
        .install_currency_cash_books(
            Some(usd_book),
            Some(cad_book),
            &[(usd, owner), (cad, owner)].into(),
        )
        .unwrap();
    let before = state.clone();
    // A valid credit cannot survive a later failed account operation.
    let outcome = state.staged_transaction(|staged| {
        let valuation = staged.accounting_valuation();
        credit(
            cad,
            staged.accounts.get_mut(&cad).unwrap(),
            20.,
            staged.cad_cash_book.as_mut().unwrap(),
            valuation,
        )?;
        Err::<(), _>("later failure")
    });
    assert_eq!(outcome, Err("later failure"));
    assert_eq!(state, before);
    assert!(state.install_bound_cash_buffer(cad, 10.).is_err());
    assert_eq!(state, before);
}

#[test]
fn opening_identity_binds_cad_cost_and_archive_cannot_drop_its_book() {
    let (state, cad, usd, owner) = fixture();
    let mut opening = crate::opening_sales::PooledOpening {
        fund_history: Default::default(),
        custody: tax::custody::Custody::open(&BTreeMap::new(), &Default::default(), &[]).unwrap(),
        valuation: state.accounting_valuation(),
        purchase_policies: BTreeMap::new(),
        purchase_properties: BTreeMap::new(),
        cash_growth: [
            (cad, CashGrowth::ConstantNominal),
            (usd, CashGrowth::ConstantNominal),
        ]
        .into(),
        usd_cash: state.usd_cash_book().cloned(),
        cad_cash: state.cad_cash_book().cloned(),
        cash_reserve: None,
        acquisition_history: Default::default(),
    };
    let names = tax::custody_identity::Names {
        accounts: [(cad, "cad-bank".into()), (usd, "usd-bank".into())].into(),
        members: [(owner, "owner".into())].into(),
        lots: BTreeMap::new(),
    };
    let before = opening.named_binding_sha256(&names).unwrap();
    let bound = opening.binding_sha256().unwrap();
    opening.cad_cash = Some(InvestmentCash::section988_investment(
        Book::from_opening(
            BasisMethod::ConsistentProRataBankAccounts,
            [(
                cad,
                Custody {
                    owner,
                    units: value(1000),
                    cost: value(650),
                },
            )]
            .into(),
        )
        .unwrap(),
    ));
    assert_ne!(before, opening.named_binding_sha256(&names).unwrap());
    assert_ne!(bound, opening.binding_sha256().unwrap());
    let saved = serde_json::to_value(state.archive().unwrap()).unwrap();
    let mut changed = saved.clone();
    changed["cad_cash_book"] = serde_json::Value::Null;
    let invalid: archive::Archive = serde_json::from_value(changed).unwrap();
    assert!(
        invalid.restore(None).is_err(),
        "accepted omitted cad_cash_book"
    );
}

fn structure(state: &PortfolioState) -> BTreeMap<AccountId, portfolio::Account> {
    state
        .accounts
        .iter()
        .map(|(id, account)| {
            let owner = if account.currency == CurrencyFacet::Cad {
                state
                    .cad_cash_book()
                    .unwrap()
                    .book()
                    .custody(*id)
                    .unwrap()
                    .owner
            } else {
                state.usd_cash_book().unwrap().custody(*id).unwrap().owner
            };
            (
                *id,
                portfolio::Account {
                    id: *id,
                    legal_owners: [owner].into(),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
                    account_type: AccountType::Cash,
                    brokerage: None,
                    opened_at: date(),
                    closed_at: None,
                    currency: account.currency,
                },
            )
        })
        .collect()
}

#[test]
fn inherited_cad_uses_nominal_death_fx_and_terminal_mark_validates_owner_without_us_gain() {
    let (mut state, cad, usd, from) = fixture();
    let to = MemberId::new();
    let mut accounts = structure(&state);
    state.grow_with_nominal_contracts(0., 0., 1., &BTreeMap::new());
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(75, 2),
        Timestamp::from_date(date()),
    )));
    let before = state.clone();
    state
        .pass_currency_cash(from, to, &accounts, tax::treatment::Passing::CarryOver)
        .unwrap();
    for account in accounts.values_mut() {
        account.legal_owners = [to].into();
        account.tax_attribution = domain::tax_attribution::TaxAttribution::SoleOwner(to);
    }
    close(state.total_balance(), before.total_balance());
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!(
        held,
        Custody {
            owner: to,
            units: value(1000),
            cost: value(750)
        }
    );
    // Canadian USD cost carries over; it must not receive the CAD/US step-up.
    assert_eq!(
        state.usd_cash_book().unwrap().owner_cost(to).unwrap(),
        value(125)
    );
    let terminal = state.terminal_currency_dispositions(to, &accounts).unwrap();
    assert_eq!(terminal.len(), 1);
    assert_eq!(terminal[0].account, usd);
    let mut incorrect = accounts.clone();
    incorrect.get_mut(&cad).unwrap().tax_attribution =
        domain::tax_attribution::TaxAttribution::SoleOwner(from);
    assert!(
        state
            .terminal_currency_dispositions(to, &incorrect)
            .is_err()
    );
    let snapshot = state.clone();
    assert!(
        state
            .pass_currency_cash(to, from, &incorrect, tax::treatment::Passing::CarryOver)
            .is_err()
    );
    assert_eq!(state, snapshot);
    let saved = state.archive().unwrap();
    assert_eq!(saved.restore(None).unwrap(), state);
    // Paying at the inherited FX has no US currency gain (no inflation gain).
    let receipts = state.withdraw_tax_attribution(&[(cad, value(50))].into(), date());
    assert!(receipts[0].1.bond.income.is_empty());
    assert_eq!(
        state
            .cad_cash_book()
            .unwrap()
            .book()
            .custody(cad)
            .unwrap()
            .cost,
        value(675)
    );
}

#[test]
fn exchange_keeps_each_basis_in_its_own_currency_and_refuses_atomically() {
    let (mut state, cad, usd, owner) = fixture();
    let before = state.clone();
    for sale in [
        Exchange::SellCad(0),
        Exchange::SellCad(100_001),
        Exchange::SellUsd(100),
    ] {
        assert!(state.exchange_cash(cad, usd, sale, "bad", date()).is_err());
        assert_eq!(state, before);
    }
    let event = state
        .exchange_cash(cad, usd, Exchange::SellCad(50_000), "out", date())
        .unwrap();
    let cashflow::CashflowEvent::IncomeObserved {
        member,
        amount,
        facets,
        ..
    } = event
    else {
        panic!()
    };
    assert_eq!(member, owner);
    assert_eq!(facets.tax, TaxFacet::CurrencyInvestmentGainUS);
    assert_eq!(amount.amount(), Decimal::from(100));
    assert_eq!(
        state.usd_cash_book().unwrap().owner_cost(owner).unwrap(),
        value(625)
    );
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!((held.units, held.cost), (value(500), value(300)));
    close(state.total_balance(), before.total_balance());

    let saved = serde_json::to_vec(&state.archive().unwrap()).unwrap();
    let saved: archive::Archive = serde_json::from_slice(&saved).unwrap();
    assert_eq!(saved.restore(None).unwrap(), state);

    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(5, 1),
        Timestamp::from_date(date()),
    )));
    let event = state
        .exchange_cash(usd, cad, Exchange::SellUsd(20_000), "back", date())
        .unwrap();
    let cashflow::CashflowEvent::IncomeObserved { amount, facets, .. } = event else {
        panic!()
    };
    assert_eq!(facets.tax, TaxFacet::CurrencyCapitalGainCA);
    assert_eq!(amount.amount(), Decimal::from(150));
    assert_eq!(
        state.usd_cash_book().unwrap().owner_cost(owner).unwrap(),
        value(375)
    );
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!((held.units, held.cost), (value(900), value(500)));
}

#[test]
fn exchange_requires_a_positive_observable_rate_before_mutation() {
    let (mut state, cad, usd, _) = fixture();
    let tomorrow = Date::from_ymd(2026, 10, 2).unwrap();
    for quote in [
        None,
        Some(ExchangeRate::new(
            Decimal::ZERO,
            Timestamp::from_date(date()),
        )),
        Some(ExchangeRate::new(
            Decimal::ONE,
            Timestamp::from_date(tomorrow),
        )),
    ] {
        state.set_cad_to_usd(quote);
        let before = state.clone();
        assert!(
            state
                .exchange_cash(cad, usd, Exchange::SellCad(100), "bad", date())
                .is_err()
        );
        assert_eq!(state, before);
    }
}

#[test]
fn reciprocal_exchange_cannot_turn_two_canadian_cents_into_three() {
    let (mut state, cad, usd, _) = fixture();
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(75, 2),
        Timestamp::from_date(date()),
    )));
    let before = state.usd_cash_book().unwrap().custody(usd).unwrap();
    state
        .exchange_cash(cad, usd, Exchange::SellCad(2), "out", date())
        .unwrap();
    let dollars = state
        .usd_cash_book()
        .unwrap()
        .custody(usd)
        .unwrap()
        .units
        .amount();
    assert_eq!(dollars.to_decimal(), Some(Decimal::new(10001, 2)));
    state
        .exchange_cash(usd, cad, Exchange::SellUsd(1), "back", date())
        .unwrap();
    assert_eq!(state.usd_cash_book().unwrap().custody(usd).unwrap(), before);
    let held = state.cad_cash_book().unwrap().book().custody(cad).unwrap();
    assert_eq!(held.units.amount(), Decimal::new(99999, 2));
}

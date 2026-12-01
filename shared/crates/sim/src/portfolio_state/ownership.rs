//! Atomic application of the existing spousal inheritance convention.
//! Eligibility/residency and account attribution remain caller-owned facts.
use super::PortfolioState;
use domain::{
    AccountType,
    id::{AccountId, MemberId},
    tax_attribution::TaxAttribution,
    time::Date,
};
use portfolio::Account;
use rust_decimal::prelude::ToPrimitive;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb_book::Book;

impl PortfolioState {
    /// Apply the existing eligible spousal convention across account ownership,
    /// US inherited basis/holding character and Canadian cost carryover. No
    /// liquidation or cashflow is created. Returns already-retitled accounts;
    /// callers emit their ownership events without replaying custody changes.
    /// Does not establish IRC 1014 / ITA 70(6) eligibility or joint attribution.
    pub fn roll_over_pooled_accounts(
        &mut self,
        from: MemberId,
        to: MemberId,
        at: Date,
        structure: &mut BTreeMap<AccountId, Account>,
        book: &mut Book,
    ) -> Result<Vec<AccountId>, &'static str> {
        use crate::realization::pooled::{validate_custody_account, validate_result};
        if self.pooled_book.is_some() {
            return Err("use the installed pooled ownership transaction");
        }
        if from == to {
            return Err("inheritance requires a different owner");
        }
        self.validate_usd_cash()?;
        let affected: Vec<_> = structure
            .iter()
            .filter_map(|(id, account)| {
                (account.tax_attribution == TaxAttribution::SoleOwner(from)).then_some(*id)
            })
            .collect();
        if affected.is_empty() {
            return Err("inheritance owner has no accounts");
        }
        let taxable: BTreeSet<_> = affected
            .iter()
            .copied()
            .filter(|id| {
                matches!(
                    structure[id].account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                )
            })
            .collect();
        for id in &taxable {
            if book.tax_owner(*id)? != from {
                return Err("inheritance source ownership differs from tax book");
            }
        }
        for (id, owner) in book
            .tax_accounts()
            .chain(book.observed_accounts())
            .filter(|(_, owner)| *owner == from || *owner == to)
        {
            let declared = structure
                .get(&id)
                .ok_or("inheritance account structure is missing")?;
            if declared.id != id
                || declared.tax_attribution != TaxAttribution::SoleOwner(owner)
                || (matches!(
                    declared.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                ) != book.tax_owner(id).is_ok())
            {
                return Err("inheritance ownership differs from bound account structure");
            }
            let held = self
                .accounts
                .get(&id)
                .ok_or("inheritance runtime account is missing")?;
            if declared.currency != held.currency || declared.account_type != held.account_type {
                return Err("inheritance account attributes differ from runtime custody");
            }
            validate_custody_account(id, held, book)?;
            validate_result(id, held, held, book)?;
        }
        let mut staged = self.clone();
        let mut staged_book = book.clone();
        let mut staged_structure = structure.clone();
        if let Some(currency) = &mut staged.usd_cash_book {
            for (id, held) in currency.accounts() {
                let account = structure
                    .get(&id)
                    .ok_or("currency inheritance account structure is missing")?;
                if account.id != id
                    || account.tax_attribution != TaxAttribution::SoleOwner(held.owner)
                    || account.account_type != AccountType::Cash
                    || account.currency != domain::currency::CurrencyFacet::Usd
                {
                    return Err("currency inheritance ownership differs from custody");
                }
            }
            if currency.accounts().any(|(_, held)| held.owner == from) {
                let carried: BTreeSet<_> =
                    currency.carry_owner_cost(from, to)?.into_iter().collect();
                let expected: BTreeSet<_> = affected
                    .iter()
                    .copied()
                    .filter(|id| {
                        structure[id].account_type == AccountType::Cash
                            && structure[id].currency == domain::currency::CurrencyFacet::Usd
                    })
                    .collect();
                if carried != expected {
                    return Err("currency inheritance omits source cash accounts");
                }
            }
        }
        // Same shared eligible-inheritance convention as securities. CAD is
        // Canada's functional currency; its US historical currency cost resets
        // to nominal date-of-death FMV, including a downward adjustment. The
        // surviving spouse's own accounts retain their existing USD costs.
        let valuation = staged.accounting_valuation();
        if let Some(currency) = &mut staged.cad_cash_book {
            for (id, held) in currency.book().accounts() {
                let account = structure
                    .get(&id)
                    .ok_or("CAD inheritance account structure is missing")?;
                if account.id != id
                    || account.tax_attribution != TaxAttribution::SoleOwner(held.owner)
                    || account.account_type != AccountType::Cash
                    || account.currency != domain::currency::CurrencyFacet::Cad
                {
                    return Err("CAD inheritance ownership differs from custody");
                }
            }
            if currency
                .book()
                .accounts()
                .any(|(_, held)| held.owner == from)
            {
                let inherited: BTreeSet<_> = currency
                    .inherit_owner_at_fmv(from, to, valuation)?
                    .into_iter()
                    .collect();
                let expected: BTreeSet<_> = affected
                    .iter()
                    .copied()
                    .filter(|id| {
                        structure[id].account_type == AccountType::Cash
                            && structure[id].currency == domain::currency::CurrencyFacet::Cad
                    })
                    .collect();
                if inherited != expected {
                    return Err("CAD inheritance omits source cash accounts");
                }
            }
        }
        staged.replacement_journal.close_spousal_scope(from, at);
        staged.replacement_journal.prune(at);
        if staged.replacement_journal.has_owner_loss_window(from) {
            staged.replacement_journal.interrupt_owner_windows(
                from,
                to,
                at,
                valuation,
                &staged_book,
            )?;
        }
        if !taxable.is_empty() {
            let carried: BTreeSet<_> = staged_book
                .carry_owner_cost(from, to)?
                .into_iter()
                .collect();
            if carried != taxable {
                return Err("inheritance omits taxable source accounts");
            }
        }
        // Record the same ownership action for admitted non-taxable custody.
        // This observes the existing inheritance policy; it grants no new tax
        // treatment, withdrawal eligibility or replacement-basis entitlement.
        let observed: Vec<_> = staged_book
            .observed_accounts()
            .filter_map(|(id, owner)| (owner == from).then_some(id))
            .collect();
        for id in observed {
            staged_book.observe_retitle(id, from, to)?;
        }
        for id in &affected {
            let account = staged_structure.get_mut(id).unwrap();
            account.legal_owners = [to].into();
            account.tax_attribution = TaxAttribution::SoleOwner(to);
            staged.step_up_us_basis_to_fmv(id, at);
        }
        let price_level = rust_decimal::Decimal::from_f64_retain(staged.basis_price_level())
            .filter(|level| *level > rust_decimal::Decimal::ZERO)
            .ok_or("invalid inheritance price level")?;
        for (id, _) in staged_book.tax_accounts().filter(|(_, owner)| *owner == to) {
            let held = staged
                .accounts
                .get_mut(&id)
                .ok_or("inheritance recipient account is missing")?;
            for lot in held
                .equity
                .lots
                .iter_mut()
                .chain(&mut held.bond.lots)
                .filter(|lot| lot.quantity > 0.)
            {
                lot.basis.ca_per_unit = staged_book
                    .basis_for_lot(id, lot.id)?
                    .amount()
                    .checked_div(price_level)
                    .and_then(|basis| basis.to_f64())
                    .ok_or("inherited Canadian basis is unrepresentable")?;
            }
            validate_result(id, held, held, &staged_book)?;
        }
        staged.validate_usd_cash()?;
        *self = staged;
        *book = staged_book;
        *structure = staged_structure;
        Ok(affected)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::accounting::AccountingValuation;
    use domain::{
        currency::{Currency, CurrencyFacet},
        id::LotId,
        quantity::Quantity,
        symbol::Symbol,
    };
    use portfolio::{AccountHoldings, Holdings, Lot, LotBasis};
    use rust_decimal::Decimal;

    struct Fixture {
        state: PortfolioState,
        book: Book,
        accounts: BTreeMap<AccountId, Account>,
        holdings: Holdings,
        from: MemberId,
        to: MemberId,
        source: AccountId,
        recipient: AccountId,
        sheltered: AccountId,
    }
    fn date(month: u32, day: u32) -> Date {
        Date::from_ymd(2026, month, day).unwrap()
    }
    fn fixture() -> Fixture {
        let from = MemberId::new();
        let to = MemberId::new();
        let mut accounts = BTreeMap::new();
        let mut holdings = Holdings::default();
        let mut bindings = vec![];
        let mut ids = vec![];
        for (owner, kind, cost, quantity, price) in [
            (from, AccountType::Taxable, 10., 100, 25.),
            (to, AccountType::Taxable, 30., 100, 25.),
            (from, AccountType::RothIra, 7., 50, 10.),
        ] {
            let account = AccountId::new();
            let lot = LotId::new();
            ids.push(account);
            accounts.insert(
                account,
                Account {
                    id: account,
                    legal_owners: [owner].into(),
                    tax_attribution: TaxAttribution::SoleOwner(owner),
                    account_type: kind,
                    brokerage: None,
                    opened_at: date(1, 1),
                    closed_at: None,
                    currency: CurrencyFacet::Usd,
                },
            );
            holdings.per_account.insert(
                account,
                AccountHoldings {
                    balance: Currency::from_f64(quantity as f64 * price),
                    lots: vec![Lot {
                        id: lot,
                        symbol: Symbol::new("A"),
                        quantity: Quantity::new(Decimal::from(quantity)),
                        basis: LotBasis {
                            us_per_unit: Currency::from_f64(cost),
                            ca_per_unit: Currency::from_f64(cost),
                        },
                        market_unit_price: Currency::from_f64(price),
                        acquired_at: date(5, 31),
                        purchased_at: Some(date(5, 31)),
                    }],
                },
            );
            if kind == AccountType::Taxable {
                bindings.push(tax::ca::acb_book::PropertyBinding {
                    account,
                    lot,
                    property: "declared-A".into(),
                    shares_per_native_unit: Decimal::ONE,
                });
            }
        }
        let book = Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
        let state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        Fixture {
            state,
            book,
            accounts,
            holdings,
            from,
            to,
            source: ids[0],
            recipient: ids[1],
            sheltered: ids[2],
        }
    }

    fn native_reserve_fixture(target: f64) -> (Fixture, [AccountId; 3]) {
        use super::super::{RuntimeAccount, cash::CashGrowth, funding::FundingPolicy};
        use tax::ca::currency::usd_cash::{Book as CashBook, Custody};
        let mut f = fixture();
        f.state.set_tax_fx_pinned(false);
        f.state
            .set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
                Decimal::ONE,
                domain::time::Timestamp::from_date(date(6, 1)),
            )));
        f.state.set_funding_policy(FundingPolicy::UnrestrictedOnly);
        f.state.install_pooled_book(f.book.clone()).unwrap();
        let cash = [AccountId::new(), AccountId::new(), AccountId::new()];
        let mut custody = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for (id, owner, amount) in [
            (cash[0], f.from, 100.),
            (cash[1], f.from, 500.),
            (cash[2], f.to, 1000.),
        ] {
            let mut runtime = RuntimeAccount::from_scalar(amount, 0., AccountType::Cash);
            runtime.equity.lots.clear();
            runtime.bond.lots.clear();
            f.state.accounts.insert(id, runtime);
            custody.insert(
                id,
                Custody {
                    owner,
                    units: Currency::from_f64(amount),
                },
            );
            owners.insert(id, owner);
        }
        f.state
            .install_cash_growth(
                &cash
                    .into_iter()
                    .map(|id| (id, CashGrowth::ConstantNominal))
                    .collect(),
            )
            .unwrap();
        let book = CashBook::from_opening(
            custody,
            &BTreeMap::from([
                (f.from, Currency::from_f64(900.)),
                (f.to, Currency::from_f64(2000.)),
            ]),
        )
        .unwrap();
        f.state.install_usd_cash_book(book, &owners).unwrap();
        f.state.install_bound_cash_buffer(cash[0], target).unwrap();
        f.state.recompute_aggregate_cache();
        (f, cash)
    }

    #[test]
    fn household_reserve_counts_both_owners_but_refill_sales_keep_their_owner() {
        use crate::portfolio_state::CashReserveCoverage;
        for (target, sold) in [(1500., 0.), (2000., 400.)] {
            let (mut f, cash) = native_reserve_fixture(target);
            f.state.cash_buffer.as_mut().unwrap().coverage =
                CashReserveCoverage::EligibleHouseholdCash;
            let before = f.state.clone();
            assert_eq!(f.state.cash_buffer_held_usd(), 1600.);
            let receipts = f.state.fund_bound_cash_buffer(date(6, 2)).unwrap();
            assert_eq!(receipts.iter().map(|(_, r)| r.amount).sum::<f64>(), sold);
            assert!(receipts.iter().all(|(id, _)| *id == f.source));
            let book = f.state.usd_cash_book().unwrap();
            assert_eq!(
                book.custody(cash[0]).unwrap().units,
                Currency::from_f64(100. + sold)
            );
            for id in &cash[1..] {
                assert_eq!(
                    book.custody(*id),
                    before.usd_cash_book().unwrap().custody(*id)
                );
            }
            assert_eq!(f.state.total_balance(), before.total_balance());
            if sold == 0. {
                assert_eq!(f.state, before);
            }
        }
    }

    #[test]
    fn native_reserve_transfers_cash_before_sales_and_preserves_owner_cost() {
        for (target, expected_cash, sold) in [
            (500., 500., 0.),
            (1500., 1500., 900.),
            (5000., 3100., 2500.),
        ] {
            let (mut f, cash) = native_reserve_fixture(target);
            let before = f.state.clone();
            let receipts = f.state.fund_bound_cash_buffer(date(6, 2)).unwrap();
            assert_eq!(receipts.len(), usize::from(sold > 0.));
            if sold > 0. {
                assert_eq!(receipts[0].0, f.source);
                assert!((receipts[0].1.amount - sold).abs() < 1e-9);
                assert!(
                    receipts[0]
                        .1
                        .equity
                        .income
                        .iter()
                        .all(|line| line.facet != cashflow::TaxFacet::CurrencyCapitalGainCA)
                );
            }
            let book = f.state.usd_cash_book().unwrap();
            assert_eq!(
                book.custody(cash[0]).unwrap().units,
                Currency::from_f64(expected_cash)
            );
            assert_eq!(
                book.owner_cost(f.from).unwrap(),
                Currency::from_f64(900. + sold)
            );
            assert_eq!(book.owner_cost(f.to).unwrap(), Currency::from_f64(2000.));
            assert_eq!(
                book.custody(cash[2]),
                before.usd_cash_book().unwrap().custody(cash[2])
            );
            assert_eq!(
                f.state.accounts[&f.recipient],
                before.accounts[&f.recipient]
            );
            assert_eq!(
                f.state.accounts[&f.sheltered],
                before.accounts[&f.sheltered]
            );
            assert!((f.state.total_balance() - before.total_balance()).abs() < 1e-9);
            assert!(
                f.state
                    .fund_bound_cash_buffer(date(6, 2))
                    .unwrap()
                    .is_empty()
            );
        }
    }

    #[test]
    fn portfolio_archive_preserves_bound_cash_and_subsequent_reserve_sales() {
        for target in [500., 1500., 5000.] {
            let (mut fixture, _) = native_reserve_fixture(target);
            let mut control = fixture.state.clone();
            let bytes = serde_json::to_vec(&fixture.state.archive().unwrap()).unwrap();
            let saved: crate::portfolio_state::archive::Archive =
                serde_json::from_slice(&bytes).unwrap();
            fixture.state = saved
                .restore(control.original_acquisition_history())
                .unwrap();
            assert_eq!(fixture.state, control);
            assert_eq!(
                fixture.state.fund_bound_cash_buffer(date(6, 2)).unwrap(),
                control.fund_bound_cash_buffer(date(6, 2)).unwrap(),
            );
            assert_eq!(fixture.state, control);
            let bytes = serde_json::to_vec(&fixture.state.archive().unwrap()).unwrap();
            let saved: crate::portfolio_state::archive::Archive =
                serde_json::from_slice(&bytes).unwrap();
            fixture.state = saved
                .restore(control.original_acquisition_history())
                .unwrap();
            assert_eq!(fixture.state, control);
        }
    }

    #[test]
    fn household_reserve_keeps_dividends_invested_when_other_cash_meets_target() {
        let (mut f, _) = native_reserve_fixture(1500.);
        f.state.cash_buffer.as_mut().unwrap().coverage =
            crate::portfolio_state::CashReserveCoverage::EligibleHouseholdCash;
        install_test_purchase_policies(&mut f);
        let before = f.state.clone();
        f.state
            .try_emit_bound_account_dividends(
                &crate::foreign_dividend::DividendYields {
                    us_qualified: 0.02,
                    ca_eligible: 0.,
                    foreign_qualified: 0.,
                    foreign_ordinary: 0.,
                    withholding_qualified: 0.,
                    withholding_ordinary: 0.,
                },
                date(7, 1),
            )
            .unwrap();
        assert_eq!(f.state.usd_cash_book(), before.usd_cash_book());
        assert_eq!(
            f.state.accounts[&f.source].balance(),
            before.accounts[&f.source].balance()
        );
        assert_eq!(f.state.total_balance(), before.total_balance());
    }

    #[test]
    fn native_reserve_dividends_retain_owner_and_do_not_create_currency_gains() {
        let (mut f, cash) = native_reserve_fixture(1500.);
        install_test_purchase_policies(&mut f);
        let before = f.state.clone();
        let yields = crate::foreign_dividend::DividendYields {
            us_qualified: 0.02,
            ca_eligible: 0.,
            foreign_qualified: 0.,
            foreign_ordinary: 0.,
            withholding_qualified: 0.,
            withholding_ordinary: 0.,
        };
        let receipts = f
            .state
            .try_emit_bound_account_dividends(&yields, date(7, 1))
            .unwrap();
        assert_eq!(receipts.len(), 3);
        let book = f.state.usd_cash_book().unwrap();
        assert_eq!(
            book.custody(cash[0]).unwrap().units,
            Currency::from_f64(150.)
        );
        assert_eq!(book.owner_cost(f.from).unwrap(), Currency::from_f64(950.));
        assert_eq!(book.owner_cost(f.to).unwrap(), Currency::from_f64(2000.));
        assert!((f.state.accounts[&f.source].balance() - 2450.).abs() < 1e-9);
        assert!((f.state.accounts[&f.recipient].balance() - 2500.).abs() < 1e-9);
        assert!((f.state.accounts[&f.sheltered].balance() - 500.).abs() < 1e-9);
        assert!((f.state.total_balance() - before.total_balance()).abs() < 1e-9);
        // Failure to bind the other owner's reinvestment must restore even
        // the currency credit, quotes and acquisition identities.
        f.state = before;
        std::sync::Arc::make_mut(&mut f.state.pooled_purchase_properties).clear();
        let before = f.state.clone();
        assert!(
            f.state
                .try_emit_bound_account_dividends(&yields, date(7, 1))
                .is_err()
        );
        assert_eq!(f.state, before);
    }

    #[test]
    fn native_reserve_rejects_owner_transfers_and_rolls_back_late_failure() {
        let (mut f, cash) = native_reserve_fixture(1500.);
        let before = f.state.clone();
        assert!(
            f.state
                .transfer_currency_cash(cash[2], cash[0], 100.)
                .is_err()
        );
        assert_eq!(f.state, before);
        assert!(f.state.install_bound_cash_buffer(cash[1], 100.).is_err());
        assert_eq!(f.state, before);
        // A source admitted by the generic planner but unsupported by this
        // USD reserve must fail after the staged same-owner cash transfer.
        f.state.accounts.get_mut(&f.source).unwrap().currency = CurrencyFacet::Cad;
        let before = f.state.clone();
        assert!(f.state.fund_bound_cash_buffer(date(6, 2)).is_err());
        assert_eq!(f.state, before);
    }

    #[test]
    fn cash_and_securities_inherit_together_without_resetting_currency_cost() {
        use super::super::{RuntimeAccount, cash::CashGrowth};
        use domain::currency::ExchangeRate;
        use domain::time::Timestamp;
        use tax::ca::currency::usd_cash::{Book as CashBook, Custody};
        let mut f = fixture();
        f.state.set_tax_fx_pinned(false);
        f.state.set_cad_to_usd(Some(ExchangeRate::new(
            Decimal::ONE,
            Timestamp::from_date(date(6, 1)),
        )));
        f.state.install_pooled_book(f.book.clone()).unwrap();
        let cash = [AccountId::new(), AccountId::new()];
        for (id, owner) in cash.into_iter().zip([f.from, f.to]) {
            f.accounts.insert(
                id,
                Account {
                    id,
                    legal_owners: [owner].into(),
                    tax_attribution: TaxAttribution::SoleOwner(owner),
                    account_type: AccountType::Cash,
                    brokerage: None,
                    opened_at: date(1, 1),
                    closed_at: None,
                    currency: CurrencyFacet::Usd,
                },
            );
            let mut runtime = RuntimeAccount::from_scalar(1000., 0., AccountType::Cash);
            runtime.equity.lots.clear();
            runtime.bond.lots.clear();
            f.state.accounts.insert(id, runtime);
        }
        f.state
            .install_cash_growth(
                &cash
                    .into_iter()
                    .map(|id| (id, CashGrowth::ConstantNominal))
                    .collect(),
            )
            .unwrap();
        let currency = CashBook::from_opening(
            BTreeMap::from([
                (
                    cash[0],
                    Custody {
                        owner: f.from,
                        units: Currency::from_f64(1000.),
                    },
                ),
                (
                    cash[1],
                    Custody {
                        owner: f.to,
                        units: Currency::from_f64(1000.),
                    },
                ),
            ]),
            &BTreeMap::from([
                (f.from, Currency::from_f64(1500.)),
                (f.to, Currency::from_f64(2000.)),
            ]),
        )
        .unwrap();
        f.state
            .install_usd_cash_book(
                currency.clone(),
                &BTreeMap::from([(cash[0], f.from), (cash[1], f.to)]),
            )
            .unwrap();
        let wealth = f.state.total_balance();
        let initial = f.state.clone();
        let structure = f.accounts.clone();
        // Failure in a later security check must not commit the staged cash merge.
        f.accounts.get_mut(&f.recipient).unwrap().currency = CurrencyFacet::Cad;
        assert!(
            f.state
                .roll_over_bound_accounts(f.from, f.to, date(6, 1), &mut f.accounts)
                .is_err()
        );
        assert_eq!(f.state.usd_cash_book().unwrap(), &currency);
        assert_eq!(f.state.pooled_book(), initial.pooled_book());
        f.accounts = structure.clone();
        f.accounts.get_mut(&cash[0]).unwrap().tax_attribution = TaxAttribution::SoleOwner(f.to);
        let invalid_structure = f.accounts.clone();
        assert!(
            f.state
                .roll_over_bound_accounts(f.from, f.to, date(6, 1), &mut f.accounts)
                .is_err()
        );
        assert_eq!(f.accounts, invalid_structure);
        assert_eq!(f.state.usd_cash_book().unwrap(), &currency);
        f.accounts = structure;
        let mut log = events::EventLog::in_memory();
        let mut counter = 0;
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let mut ctx = crate::runner::EmitCtx {
            log: &mut log,
            t: Timestamp::from_date(date(6, 1)),
            actor: &actor,
            seed: 23,
            event_id_counter: &mut counter,
        };
        crate::runner::roll_over_to_spouse(f.from, f.to, &mut f.accounts, &mut f.state, &mut ctx);
        let affected: Vec<_> = ctx
            .log
            .iter()
            .map(
                |env| match portfolio::codec::account::decode(env).unwrap() {
                    portfolio::AccountEvent::Retitled { account, .. } => account,
                    _ => panic!("rollover must emit ownership only"),
                },
            )
            .collect();
        assert!(affected.contains(&cash[0]));
        assert!(!affected.contains(&cash[1]));
        assert_eq!(f.state.total_balance(), wealth);
        assert_eq!(
            f.state.pooled_book().unwrap().tax_owner(f.source).unwrap(),
            f.to
        );
        let inherited = f.state.usd_cash_book().unwrap();
        assert_eq!(
            inherited.owner_cost(f.to).unwrap(),
            Currency::from_f64(3500.)
        );
        assert!(inherited.owner_cost(f.from).is_err());
        for id in cash {
            assert_eq!(inherited.custody(id).unwrap().owner, f.to);
            assert_eq!(
                inherited.custody(id).unwrap().units,
                Currency::from_f64(1000.)
            );
            assert_eq!(
                f.accounts[&id].tax_attribution,
                TaxAttribution::SoleOwner(f.to)
            );
        }
        // A later payment uses the recipient's combined pool.
        let receipts = f.state.withdraw_tax_attribution(
            &BTreeMap::from([(cash[0], Currency::from_f64(100.))]),
            date(6, 2),
        );
        assert_eq!(receipts.len(), 1);
        let gain: f64 = receipts[0]
            .1
            .bond
            .income
            .iter()
            .filter(|line| line.facet == cashflow::TaxFacet::CurrencyCapitalGainCA)
            .map(|line| line.amount)
            .sum();
        assert!((gain + 75.).abs() < 1e-9);
        assert_eq!(initial.usd_cash_book().unwrap(), &currency);
        let before = ctx.log.len();
        f.accounts.get_mut(&cash[0]).unwrap().tax_attribution = TaxAttribution::SoleOwner(f.from);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                crate::runner::realize_deemed_disposition(f.to, &f.accounts, &f.state, &mut ctx);
            }))
            .is_err()
        );
        assert_eq!(
            ctx.log.len(),
            before,
            "unbound terminal ownership must fail before any estate observations"
        );
        f.accounts.get_mut(&cash[0]).unwrap().tax_attribution = TaxAttribution::SoleOwner(f.to);
        let closing = f.state.clone();
        crate::runner::realize_deemed_disposition(f.to, &f.accounts, &f.state, &mut ctx);
        let marks: Vec<_> = ctx
            .log
            .iter()
            .filter_map(|env| cashflow::codec::decode(env).ok())
            .filter_map(|event| match event {
                cashflow::CashflowEvent::IncomeObserved {
                    amount,
                    facets,
                    member,
                    ..
                } if facets.tax == cashflow::TaxFacet::CurrencyCapitalGainCA => {
                    assert_eq!(member, f.to);
                    assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
                    assert_eq!(
                        facets.path_dependence,
                        cashflow::PathDependenceFacet::Nominal
                    );
                    Some(amount.amount())
                }
                _ => None,
            })
            .collect();
        assert_eq!(marks.len(), 2);
        assert_eq!(marks.into_iter().sum::<Decimal>(), Decimal::from(-1425));
        assert_eq!(f.state, closing);
    }

    #[test]
    fn installed_book_survives_path_cloning_and_reads_cost_changed_in_another_account() {
        use super::super::purchases::{Instrument, PurchasePolicy};
        use domain::currency::ExchangeRate;
        use domain::time::Timestamp;
        let mut f = fixture();
        f.state.set_tax_fx_pinned(false);
        f.state.set_cad_to_usd(Some(ExchangeRate::new(
            Decimal::ONE,
            Timestamp::from_date(date(6, 1)),
        )));
        f.state.install_pooled_book(f.book.clone()).unwrap();
        f.state
            .roll_over_bound_accounts(f.from, f.to, date(6, 1), &mut f.accounts)
            .unwrap();
        assert_eq!(
            f.state.pooled_book().unwrap().tax_owner(f.source).unwrap(),
            f.to
        );
        f.state
            .install_purchase_policies(
                &[(
                    f.source,
                    PurchasePolicy {
                        equity: [(
                            Symbol::new("A"),
                            Instrument {
                                fraction: 1.,
                                opening_price_usd: 25.,
                            },
                        )]
                        .into(),
                        bond: [(
                            Symbol::new("BND"),
                            Instrument {
                                fraction: 1.,
                                opening_price_usd: 100.,
                            },
                        )]
                        .into(),
                    },
                )]
                .into(),
            )
            .unwrap();
        f.state
            .apply_security_returns(&[("A".to_owned(), 2.)].into());
        f.state
            .credit_bound_purchase(
                f.source,
                crate::realization::pooled::Purchase {
                    asset: domain::asset_class::AssetClass::Equity,
                    amount: 500.,
                    at: date(6, 1),
                    valuation: f.state.accounting_valuation(),
                    bindings: [(
                        Symbol::new("A"),
                        tax::ca::acb_book::PropertyBinding {
                            account: f.source,
                            lot: LotId::new(),
                            property: "declared-A".into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
            )
            .unwrap();
        // The recipient's native display has not been refreshed by a purchase
        // in a different account, so terminal tax must consult the owner pool.
        assert_eq!(
            f.state.accounts[&f.recipient].equity.lots[0]
                .basis
                .ca_per_unit,
            20.
        );
        let expected_cost = 4500. / 210. * 100.;
        assert!((f.state.current_ca_cost(f.recipient).unwrap() - expected_cost).abs() < 1e-9);
        let mut fork = f.state.clone();
        let old = f.state.clone();
        let withdrawals = fork.withdraw_tax_attribution(
            &[(f.recipient, Currency::from_f64(500.))].into(),
            date(6, 2),
        );
        assert_eq!(withdrawals.len(), 1);
        assert!(
            (withdrawals[0].1.equity.sells[0].tax.ca_gain - (500. - expected_cost / 10.)).abs()
                < 1e-9
        );
        let id = f.holdings.per_account[&f.recipient].lots[0].id;
        assert_eq!(
            fork.pooled_book()
                .unwrap()
                .native_position(f.recipient, id)
                .unwrap()
                .1,
            Decimal::from(90)
        );
        assert_eq!(f.state, old);
        let before_compaction = fork.pooled_book().unwrap().clone();
        fork.coalesce_long_term_lots(date(8, 1));
        assert_eq!(fork.pooled_book().unwrap(), &before_compaction);
    }

    #[test]
    fn installed_pool_rejects_inconsistent_admission_and_unmigrated_custody_writes() {
        let mut f = fixture();
        let mut invalid = f.state.clone();
        invalid.accounts.get_mut(&f.source).unwrap().equity.lots[0].quantity -= 1.;
        let before = invalid.clone();
        assert!(invalid.install_pooled_book(f.book.clone()).is_err());
        assert_eq!(invalid, before);
        f.state.install_pooled_book(f.book.clone()).unwrap();
        let before = f.state.clone();
        assert!(f.state.install_pooled_book(f.book.clone()).is_err());
        assert_eq!(f.state, before);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f
                .state
                .clone_without_lots()))
            .is_err()
        );
        assert_eq!(f.state, before);
        let missing = AccountId::new();
        assert!(
            f.state
                .withdraw_bound_for_tax(missing, Currency::from_f64(100.), date(6, 1))
                .is_err()
        );
        assert_eq!(f.state, before); // Includes the restored, still-attached Book.
    }

    fn install_test_purchase_policies(f: &mut Fixture) {
        use super::super::purchases::{Instrument, PurchasePolicy, PurchaseProperty};
        let policies = [f.source, f.recipient]
            .into_iter()
            .map(|id| {
                (
                    id,
                    PurchasePolicy {
                        equity: [(
                            Symbol::new("A"),
                            Instrument {
                                fraction: 1.,
                                opening_price_usd: 25.,
                            },
                        )]
                        .into(),
                        bond: [(
                            Symbol::new("BND"),
                            Instrument {
                                fraction: 1.,
                                opening_price_usd: 100.,
                            },
                        )]
                        .into(),
                    },
                )
            })
            .collect();
        f.state.install_purchase_policies(&policies).unwrap();
        let properties = [f.source, f.recipient]
            .into_iter()
            .map(|id| {
                (
                    id,
                    [
                        (
                            Symbol::new("A"),
                            PurchaseProperty {
                                property: "declared-A".into(),
                                shares_per_native_unit: Decimal::ONE,
                            },
                        ),
                        (
                            Symbol::new("BND"),
                            PurchaseProperty {
                                property: "declared-bond".into(),
                                shares_per_native_unit: Decimal::from(2),
                            },
                        ),
                    ]
                    .into(),
                )
            })
            .collect();
        f.state
            .install_pooled_purchase_properties(&properties)
            .unwrap();
    }

    fn automatic_fixture() -> Fixture {
        let mut f = fixture();
        f.state.set_tax_fx_pinned(false);
        f.state
            .set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
                Decimal::ONE,
                domain::time::Timestamp::from_date(date(6, 1)),
            )));
        f.state
            .set_funding_policy(super::super::funding::FundingPolicy::UnrestrictedOnly);
        f.state.install_pooled_book(f.book.clone()).unwrap();
        f.state
            .roll_over_bound_accounts(f.from, f.to, date(6, 1), &mut f.accounts)
            .unwrap();
        install_test_purchase_policies(&mut f);
        f
    }

    fn fold(
        state: &mut PortfolioState,
        income: f64,
        withdrawal: f64,
        account: Option<AccountId>,
    ) -> Result<(), &'static str> {
        let attribution = account
            .map(|id| [(id, Currency::from_f64(withdrawal))].into())
            .unwrap_or_default();
        state.try_fold_bound_accounts(super::super::AccountFold {
            at: date(6, 2),
            aggregate_ending_balance: 0.,
            stock_fraction: 1.,
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.,
            returns_b: 0.,
            withdrawal_total: withdrawal,
            attribution: &attribution,
            income,
        })
    }

    #[test]
    fn observed_retirement_purchase_reaches_assessor_without_inventing_taxable_basis() {
        use crate::opening_sales::history::{
            AcquisitionHistory, canadian_evidence::DeclaredScope, canadian_policy::Policy,
        };
        use crate::portfolio_state::wash_sale::canadian_window::ClosingCustody;
        use crate::portfolio_state::{
            CanadianLossPolicy, CanadianLossResolution, CanadianWindowObservation,
        };
        let mut f = fixture();
        let old = f.holdings.per_account[&f.sheltered].lots[0].id;
        let binding = tax::ca::acb_book::PropertyBinding {
            account: f.sheltered,
            lot: old,
            property: "declared-A".into(),
            shares_per_native_unit: Decimal::ONE,
        };
        f.book
            .bind_observed_holdings(
                &[(f.sheltered, f.accounts[&f.sheltered].clone())].into(),
                &f.holdings,
                std::slice::from_ref(&binding),
            )
            .unwrap();
        let mut installed = f.state.clone();
        installed.install_pooled_book(f.book.clone()).unwrap();
        assert_eq!(installed.pooled_book(), Some(&f.book));
        f.book.begin_accounting_date(date(11, 1)).unwrap();
        f.state.set_tax_fx_pinned(false);
        f.state
            .set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
                Decimal::ONE,
                domain::time::Timestamp::from_date(date(11, 1)),
            )));
        f.state.apply_security_returns(&[("A".into(), 0.1)].into());
        f.book.begin_accounting_date(date(12, 15)).unwrap();
        let valuation = f.state.accounting_valuation();
        let sale = f
            .state
            .withdraw_pooled_for_consumption(
                f.source,
                crate::realization::pooled::Withdrawal {
                    amount: 50.,
                    priority: crate::withdrawal_sourcing::SleevePriority::EquityFirst,
                    at: date(12, 15),
                    valuation,
                    charitable_inkind: 0.,
                },
                &mut f.book,
            )
            .unwrap()
            .equity
            .sells
            .remove(0);
        assert!(sale.tax.ca_gain < 0.);
        let today = Date::from_ymd(2027, 1, 18).unwrap();
        let observation = CanadianWindowObservation {
            account: f.source,
            member: f.from,
            disposed_at: date(12, 15),
            closes_at: Date::from_ymd(2027, 1, 14).unwrap(),
            source_sale: sale,
            source_valuation: valuation,
            model_observed_from: Some(date(11, 1)),
            model_purchases: vec![],
            closing_custody: ClosingCustody::MissingBook,
        };
        let policy = Policy::new(
            "a".repeat(64),
            AcquisitionHistory::default(),
            vec![DeclaredScope {
                source_member: f.from,
                property: "declared-A".into(),
                accounts: f.accounts.keys().copied().collect(),
                from: date(11, 1),
                through: today,
                source_sha256: "b".repeat(64),
            }],
        )
        .unwrap();
        let mut no_purchase = f.book.clone();
        no_purchase.begin_accounting_date(today).unwrap();
        assert!(
            matches!(policy.resolve(&no_purchase, &observation, today).unwrap(),
            CanadianLossResolution::Ready(_, _, codes) if codes.is_empty())
        );
        f.book.begin_accounting_date(date(12, 16)).unwrap();
        f.book
            .observe_purchase(
                tax::ca::acb_book::PropertyBinding {
                    lot: LotId::new(),
                    ..binding
                },
                Symbol::new("A"),
                Decimal::from(5),
            )
            .unwrap();
        let mut mixed = f.book.clone();
        mixed
            .acquire(
                tax::ca::acb_book::PropertyBinding {
                    account: f.source,
                    lot: LotId::new(),
                    property: "declared-A".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
                Symbol::new("A"),
                Decimal::from(5),
                Currency::from_f64(12.5),
            )
            .unwrap();
        // Keep two same-owner compartments, then change ownership in only one.
        // Taxable pool carries must not transfer observed sheltered purchases;
        // account retitles must not transfer the taxable purchase weights.
        let mut carried_cases = vec![];
        for taxable in [false, true] {
            let mut carried = mixed.clone();
            if taxable {
                carried.carry_owner_cost(f.from, f.to).unwrap();
            } else {
                carried.observe_retitle(f.sheltered, f.from, f.to).unwrap();
                // A second recorded carry must follow the first, once only.
                carried
                    .observe_retitle(f.sheltered, f.to, MemberId::new())
                    .unwrap();
            }
            carried.begin_accounting_date(today).unwrap();
            carried_cases.push((taxable, carried));
        }
        mixed.begin_accounting_date(today).unwrap();
        f.book.begin_accounting_date(today).unwrap();
        let before = f.book.clone();
        assert!(matches!(
            policy.resolve(&f.book, &observation, today).unwrap(),
            CanadianLossResolution::Unresolved("non_taxable_replacement_treatment_unresolved")
        ));
        let window = policy
            .basis_window(&f.book, &observation, today)
            .unwrap()
            .unwrap();
        assert_eq!(window.modeled.non_taxable_accounts, [f.sheltered].into());
        assert_eq!(
            window.acquired_property_shares().unwrap().unwrap().amount(),
            Decimal::from(5)
        );
        assert_eq!(f.book, before);
        let assumed = policy
            .clone()
            .assuming_relative_owner_weights_at_window_close()
            .assuming_no_usable_basis_for_accounts([f.sheltered].into());
        assert!(
            matches!(assumed.resolve(&no_purchase, &observation, today).unwrap(),
            CanadianLossResolution::Ready(_, _, codes) if codes.is_empty())
        );
        let CanadianLossResolution::Ready(evidence, treatment, codes) =
            assumed.resolve(&f.book, &observation, today).unwrap()
        else {
            panic!("declared sheltered treatment should resolve observed loss");
        };
        let code = crate::opening_sales::history::canadian_policy::NO_USABLE_BASIS_ASSUMPTION;
        assert!(codes.contains(code));
        assert!(treatment.destinations.is_empty());
        assert!(treatment.uncapitalized.amount() > Decimal::ZERO);
        assert_eq!(treatment.uncapitalized_reason.as_deref(), Some(code));
        // The existing canonical ledger posts the source-year denial once;
        // no sheltered or taxable basis is created by this assumption.
        use tax::ca::superficial_loss::finalize::{Ledger, Outcome};
        let mut ledger = Ledger::default();
        let outcome = ledger
            .finalize(&mut f.book, evidence.clone(), |_| Ok(treatment.clone()))
            .unwrap();
        assert!(
            matches!(outcome, Outcome::Finalized { assessment: Some(_), ref income, .. }
            if !income.is_empty())
        );
        assert_eq!(f.book, before);
        assert!(matches!(
            ledger
                .finalize(&mut f.book, evidence, |_| Ok(treatment.clone()))
                .unwrap(),
            Outcome::AlreadyFinalized
        ));
        let record = ledger.finalized_records().next().unwrap();
        assert_eq!(record.treatment, &treatment);
        assert_eq!(
            record.assessment.unwrap().denied_nominal_cad,
            treatment.uncapitalized
        );
        // Same owner, two compartments: five taxable and five Roth purchases.
        // The Roth weight cannot become an ordinary taxable basis destination.
        let CanadianLossResolution::Ready(evidence, mixed_treatment, codes) =
            assumed.resolve(&mixed, &observation, today).unwrap()
        else {
            panic!("mixed declared compartments should resolve");
        };
        assert!(codes.contains(code));
        assert_eq!(mixed_treatment.destinations.len(), 1);
        assert_eq!(mixed_treatment.destinations[0].account, f.source);
        assert_eq!(
            mixed_treatment.destinations[0].amount,
            mixed_treatment.uncapitalized
        );
        assert_eq!(mixed_treatment.uncapitalized, treatment.uncapitalized);
        for (taxable, carried) in carried_cases {
            assert!(matches!(
                assumed.resolve(&carried, &observation, today).unwrap(),
                CanadianLossResolution::Unresolved(
                    "unsupported_basis_recipient_or_ownership_change"
                )
            ));
            let mode = assumed.clone().assuming_recorded_carries_at_window_close();
            let before = carried.clone();
            let CanadianLossResolution::Ready(_, allocated, codes) =
                mode.resolve(&carried, &observation, today).unwrap()
            else {
                panic!("declared ownership carry must retain both compartments")
            };
            assert_eq!(carried, before);
            assert!(
                codes.contains(crate::opening_sales::history::canadian_policy::CARRY_ASSUMPTION)
            );
            let mut expected = mixed_treatment.clone();
            for destination in &mut expected.destinations {
                destination.effective = carried.accounting_point().unwrap();
            }
            assert_eq!(allocated, expected);
            assert_eq!(
                carried
                    .tax_owner(allocated.destinations[0].account)
                    .unwrap(),
                if taxable { f.to } else { f.from }
            );
            // Carry mode alone cannot silently classify a sheltered account.
            assert!(matches!(
                policy
                    .clone()
                    .assuming_recorded_carries_at_window_close()
                    .resolve(&carried, &observation, today)
                    .unwrap(),
                CanadianLossResolution::Unresolved("non_taxable_replacement_treatment_unresolved")
            ));
        }
        let mut ledger = Ledger::default();
        assert!(matches!(
            ledger
                .finalize(&mut mixed, evidence, |_| Ok(mixed_treatment.clone()))
                .unwrap(),
            Outcome::Finalized { .. }
        ));
        let record = ledger.finalized_records().next().unwrap();
        assert_eq!(
            record.assessment.unwrap().denied_nominal_cad.amount(),
            record.treatment.uncapitalized.amount()
                + record.treatment.destinations[0].amount.amount()
        );
    }

    fn observed_fixture() -> Fixture {
        let mut f = fixture();
        let first = &mut f.holdings.per_account.get_mut(&f.sheltered).unwrap().lots[0];
        first.acquired_at = Date::from_ymd(2024, 1, 1).unwrap();
        first.purchased_at = Some(first.acquired_at);
        first.quantity = Quantity::new(Decimal::from(25));
        let mut second = first.clone();
        second.id = LotId::new();
        f.holdings
            .per_account
            .get_mut(&f.sheltered)
            .unwrap()
            .lots
            .push(second);
        f.state = PortfolioState::from_holdings_with_accounts(&f.holdings, &f.accounts);
        let bindings: Vec<_> = f.holdings.per_account[&f.sheltered]
            .lots
            .iter()
            .map(|lot| tax::ca::acb_book::PropertyBinding {
                account: f.sheltered,
                lot: lot.id,
                property: "declared-A".into(),
                shares_per_native_unit: Decimal::new(3, 1),
            })
            .collect();
        f.book
            .bind_observed_holdings(
                &[(f.sheltered, f.accounts[&f.sheltered].clone())].into(),
                &f.holdings,
                &bindings,
            )
            .unwrap();
        f.book.begin_accounting_date(date(11, 1)).unwrap();
        f
    }

    #[test]
    fn household_account_event_commits_or_restores_every_account_and_book() {
        use crate::realization::pooled::withdraw_for_tax_staged;
        // Success, an operation failure, and a final custody-validation failure
        // all exercise real taxable and retirement disposals in one transaction.
        for failure in 0..3 {
            let mut f = observed_fixture();
            f.state.accounts.get_mut(&f.source).unwrap().equity.lots[0]
                .basis
                .us_per_unit = 200.;
            let before = f.state.clone();
            let before_book = f.book.clone();
            let valuation = f.state.accounting_valuation();
            let result = f.state.pooled_accounts_transaction(
                valuation,
                &mut f.book,
                |accounts, journal, book| {
                    let receipt = withdraw_for_tax_staged(
                        f.source,
                        accounts.get_mut(&f.source).unwrap(),
                        Currency::from_f64(20.),
                        date(11, 1),
                        valuation,
                        book,
                    )?;
                    journal.record_withdrawal(f.source, f.from, &receipt, date(11, 1), valuation);
                    withdraw_for_tax_staged(
                        f.sheltered,
                        accounts.get_mut(&f.sheltered).unwrap(),
                        Currency::from_f64(10.),
                        date(11, 1),
                        valuation,
                        book,
                    )?;
                    if failure == 1 {
                        return Err("later account operation failed");
                    }
                    if failure == 2 {
                        accounts.get_mut(&f.sheltered).unwrap().equity.lots[0].quantity += 1.;
                    }
                    Ok(())
                },
            );
            if failure == 0 {
                result.unwrap();
                assert_eq!(
                    f.state.accounts[&f.source].balance(),
                    before.accounts[&f.source].balance() - 20.
                );
                assert_eq!(
                    f.state.accounts[&f.sheltered].balance(),
                    before.accounts[&f.sheltered].balance() - 10.
                );
                assert_ne!(f.state.replacement_journal, before.replacement_journal);
                assert_ne!(f.book, before_book);
                assert_eq!(f.book.archive().restore().unwrap(), f.book);
            } else {
                assert!(result.is_err());
                assert_eq!(f.state, before);
                assert_eq!(f.book, before_book);
            }
        }
    }

    #[test]
    fn household_account_event_rejects_invalid_other_custody_before_mutating() {
        let mut f = observed_fixture();
        f.state.accounts.get_mut(&f.sheltered).unwrap().equity.lots[0].quantity += 1.;
        let before = f.state.clone();
        let before_book = f.book.clone();
        let mut called = false;
        let result = f.state.pooled_accounts_transaction(
            f.state.accounting_valuation(),
            &mut f.book,
            |_, _, _| {
                called = true;
                Ok(())
            },
        );
        assert!(result.is_err());
        assert!(!called);
        assert_eq!(f.state, before);
        assert_eq!(f.book, before_book);
    }

    #[test]
    fn observed_retirement_checkpoint_requires_consistent_runtime_custody() {
        let f = observed_fixture();
        let mut saved = serde_json::to_value(f.state.archive().unwrap()).unwrap();
        saved["pooled_book"] = serde_json::to_value(f.book.archive()).unwrap();
        saved["pooled_book"]["baseline"]["observed"]["positions"][0][1]["native_units"] =
            serde_json::json!("26");
        let saved: super::super::archive::Archive = serde_json::from_value(saved).unwrap();
        assert!(saved.restore(None).is_err());
    }

    #[test]
    fn ira_denial_posts_only_exact_custody_partition_and_preserves_all_costs() {
        use crate::portfolio_state::{ReplacementSegment, UsReplacementTreatment};
        use crate::realization::pooled::{Replacement, apply_replacement};
        for kind in [AccountType::RothIra, AccountType::TraditionalIra] {
            let mut f = observed_fixture();
            let id = f.sheltered;
            let mut account = f.state.accounts[&id].clone();
            account.account_type = kind;
            let original = account.equity.lots[0].clone();
            let before = f.book.clone();
            let price = account.equity.common_quote();
            let request = Replacement {
                source: original.id,
                segments: vec![ReplacementSegment {
                    us_treatment: UsReplacementTreatment::IraPermanentDenial,
                    exact_span: None,
                    start: 5.,
                    end: 15.,
                    us: 300.,
                    ca: 0.,
                    holding_start: None,
                }],
                valuation: cashflow::accounting::AccountingValuation::new(
                    Decimal::ONE,
                    Decimal::ONE,
                )
                .unwrap(),
                seed: 718,
            };
            let ids = apply_replacement(id, &mut account, request, &mut 0, &mut f.book).unwrap();
            assert_eq!(ids.len(), 3);
            assert_eq!(account.equity.value(), f.state.accounts[&id].equity.value());
            assert_eq!(account.equity.common_quote(), price);
            assert_eq!(
                account.equity.lots.iter().map(|l| l.quantity).sum::<f64>(),
                50.
            );
            for lot in &account.equity.lots {
                assert_eq!(lot.basis, original.basis);
                assert_eq!(lot.acquired_at, original.acquired_at);
                assert_eq!(lot.purchased_at, original.purchased_at);
            }
            for tax_account in [f.source, f.recipient] {
                for lot in &f.holdings.per_account[&tax_account].lots {
                    assert_eq!(
                        f.book.basis_for_lot(tax_account, lot.id),
                        before.basis_for_lot(tax_account, lot.id)
                    );
                    assert_eq!(
                        f.book.native_position(tax_account, lot.id),
                        before.native_position(tax_account, lot.id)
                    );
                }
            }
            assert!(f.book.tax_owner(id).is_err());
            assert_eq!(f.book.clone(), f.book.archive().restore().unwrap());
        }
    }

    #[test]
    fn ira_replacement_wrong_posting_destination_is_atomic() {
        use crate::portfolio_state::{ReplacementSegment, UsReplacementTreatment};
        use crate::realization::pooled::{Replacement, apply_replacement};
        for invalid in 0..5 {
            let mut f = observed_fixture();
            let id = if invalid == 4 { f.source } else { f.sheltered };
            let mut account = f.state.accounts[&id].clone();
            if invalid == 3 {
                account.account_type = AccountType::Plan457b;
            }
            let source = account.equity.lots[0].id;
            let mut segment = ReplacementSegment {
                us_treatment: UsReplacementTreatment::IraPermanentDenial,
                exact_span: None,
                start: 5.,
                end: 15.,
                us: 300.,
                ca: 0.,
                holding_start: None,
            };
            match invalid {
                0 => segment.us_treatment = UsReplacementTreatment::TaxableBasis,
                1 => segment.holding_start = Some(date(1, 1)),
                2 => segment.ca = 5.,
                _ => (),
            }
            let before_account = account.clone();
            let before_book = f.book.clone();
            let mut counter = 17;
            let request = Replacement {
                source,
                segments: vec![segment],
                valuation: cashflow::accounting::AccountingValuation::new(
                    Decimal::ONE,
                    Decimal::ONE,
                )
                .unwrap(),
                seed: 718,
            };
            assert!(
                apply_replacement(id, &mut account, request, &mut counter, &mut f.book).is_err()
            );
            assert_eq!(counter, 17);
            assert_eq!(f.book, before_book);
            assert_eq!(
                serde_json::to_value(account).unwrap(),
                serde_json::to_value(before_account).unwrap()
            );
        }
    }

    fn observed_purchase_fixture() -> Fixture {
        use super::super::purchases::PurchaseProperty;
        let mut f = observed_fixture();
        f.state.set_tax_fx_pinned(false);
        f.state
            .set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
                Decimal::ONE,
                domain::time::Timestamp::from_date(date(11, 1)),
            )));
        f.state.install_pooled_book(f.book.clone()).unwrap();
        install_test_purchase_policies(&mut f);
        let mut policy = f.state.accounts[&f.source]
            .purchase_policy
            .as_deref()
            .unwrap()
            .clone();
        policy
            .equity
            .get_mut(&Symbol::new("A"))
            .unwrap()
            .opening_price_usd = 10.;
        f.state
            .install_purchase_policies(&[(f.sheltered, policy)].into())
            .unwrap();
        f.state
            .install_pooled_purchase_properties(
                &[(
                    f.sheltered,
                    [
                        (
                            Symbol::new("A"),
                            PurchaseProperty {
                                property: "declared-A".into(),
                                shares_per_native_unit: Decimal::new(3, 1),
                            },
                        ),
                        (
                            Symbol::new("BND"),
                            PurchaseProperty {
                                property: "declared-bond".into(),
                                shares_per_native_unit: Decimal::from(2),
                            },
                        ),
                    ]
                    .into(),
                )]
                .into(),
            )
            .unwrap();
        f
    }

    fn household_match_fixture() -> Fixture {
        let mut f = observed_purchase_fixture();
        f.state.accounts.get_mut(&f.source).unwrap().equity.lots[0]
            .basis
            .us_per_unit = 200.;
        f.state
            .begin_canadian_finalization_from_opening(None, date(11, 1), &[], &[])
            .unwrap();
        f.state.begin_household_us_matching().unwrap();
        f
    }

    #[test]
    fn household_us_ira_matches_before_and_after_sale_in_common_property_units() {
        for (before_sale, spouse) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut f = household_match_fixture();
            if spouse {
                f.state
                    .pooled_book
                    .as_mut()
                    .unwrap()
                    .observe_retitle(f.sheltered, f.from, f.to)
                    .unwrap();
            }
            f.state
                .bind_us_replacement_household(&super::super::wash_sale::spousal::test_household(
                    f.from,
                    f.to,
                    date(1, 1),
                    None,
                ))
                .unwrap();
            if before_sale {
                f.state
                    .credit_bound_investment(f.sheltered, 100., date(11, 1), "test")
                    .unwrap();
            }
            f.state
                .withdraw_bound_for_tax(f.source, Currency::from_f64(150.), date(11, 1))
                .unwrap();
            if !before_sale {
                f.state
                    .credit_bound_investment(f.sheltered, 100., date(11, 1), "test")
                    .unwrap();
            }
            // Six taxable native shares lost $1,050. Ten IRA native units
            // represent THREE of the same property shares, not ten.
            let reversed = f.state.take_acquisition_reversals();
            assert_eq!(reversed.len(), 1);
            assert_eq!(reversed[0].member, f.from);
            assert!((reversed[0].amount - 525.).abs() < 1e-9);
            assert_eq!(
                f.state
                    .us_replacement_status()
                    .assumptions_used
                    .contains(super::super::wash_sale::spousal::SPOUSE_IRA_ASSUMPTION),
                spouse
            );
            let restored = f.state.archive().unwrap().restore(None).unwrap();
            assert_eq!(restored, f.state);
            f.state = restored;
            // Another purchase consumes only the remaining source capacity.
            f.state
                .credit_bound_investment(f.sheltered, 100., date(11, 1), "test-2")
                .unwrap();
            let reversed = f.state.take_acquisition_reversals();
            assert_eq!(reversed.len(), 1);
            assert!((reversed[0].amount - 525.).abs() < 1e-9);
            f.state
                .credit_bound_investment(f.sheltered, 100., date(11, 1), "test-3")
                .unwrap();
            assert!(f.state.take_acquisition_reversals().is_empty());
            for lot in f.state.accounts[&f.sheltered].lots_iter() {
                if lot.purchased_at == Some(date(11, 1)) {
                    assert_eq!(lot.basis.us_per_unit, 10.);
                    assert_eq!(lot.acquired_at, date(11, 1));
                }
            }
            assert!(
                f.state
                    .pooled_book()
                    .unwrap()
                    .tax_owner(f.sheltered)
                    .is_err()
            );
            assert_eq!(f.state.archive().unwrap().restore(None).unwrap(), f.state);
        }
    }

    #[test]
    fn household_us_does_not_infer_another_taxpayers_scope() {
        let mut f = household_match_fixture();
        f.state
            .credit_bound_investment(f.recipient, 150., date(11, 1), "other-owner")
            .unwrap();
        f.state
            .withdraw_bound_for_tax(f.source, Currency::from_f64(150.), date(11, 1))
            .unwrap();
        assert!(f.state.take_acquisition_reversals().is_empty());
        f.state
            .credit_bound_investment(f.sheltered, 100., date(11, 1), "same-owner-ira")
            .unwrap();
        assert!((f.state.take_acquisition_reversals()[0].amount - 525.).abs() < 1e-9);
    }

    #[test]
    fn household_us_unrepresentable_cross_unit_cut_restores_the_purchase() {
        let mut f = household_match_fixture();
        // One property share cannot cut a 0.3-share/native-unit IRA lot at an
        // exact Decimal quantity: 1 / 0.3 repeats. No rounded capacity, loss
        // omission or half-committed purchase is acceptable.
        f.state
            .withdraw_bound_for_tax(f.source, Currency::from_f64(25.), date(11, 1))
            .unwrap();
        let before = f.state.clone();
        assert_eq!(
            f.state
                .credit_bound_investment(f.sheltered, 100., date(11, 1), "unrepresentable")
                .unwrap_err(),
            "US replacement requires an unrepresentable exact custody partition"
        );
        assert_eq!(f.state, before);
    }

    #[test]
    fn household_us_archive_rejects_changed_coordinate_or_retirement_authority() {
        let mut f = household_match_fixture();
        f.state
            .withdraw_bound_for_tax(f.source, Currency::from_f64(150.), date(11, 1))
            .unwrap();
        f.state
            .credit_bound_investment(f.sheltered, 100., date(11, 1), "partial")
            .unwrap();
        let saved = serde_json::to_value(f.state.archive().unwrap()).unwrap();
        for changed in 0..3 {
            let mut value = saved.clone();
            match changed {
                0 => value["replacement_journal"]["household_us"] = serde_json::json!(false),
                1 => {
                    value["replacement_journal"]["sales"][0][1][0]["us_property_scale"] =
                        serde_json::json!("2")
                }
                _ => value["replacement_journal"]["schema_version"] = serde_json::json!(3),
            }
            let archived: super::super::archive::Archive = serde_json::from_value(value).unwrap();
            assert!(archived.restore(None).is_err());
        }
    }

    fn observed_distribution(
        state: &mut PortfolioState,
        id: AccountId,
        asset: domain::asset_class::AssetClass,
        amount: f64,
        at: Date,
    ) -> Result<(), &'static str> {
        state.pooled_state_transaction(|staged| {
            let valuation = staged.accounting_valuation();
            super::super::accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut staged.replacement_journal,
                book: staged.pooled_book.as_mut(),
                cash_book: None,
                cad_cash_book: None,
                properties: &staged.pooled_purchase_properties,
            }
            .distribution(id, &mut staged.accounts, amount, asset)?;
            staged.recompute_aggregate_cache();
            Ok(())
        })
    }

    #[test]
    fn observed_retirement_funding_and_distributions_use_shared_execution_and_history() {
        use domain::asset_class::AssetClass;
        let mut f = observed_purchase_fixture();
        let tax_lot = f.holdings.per_account[&f.source].lots[0].id;
        let original_cost = f
            .state
            .pooled_book()
            .unwrap()
            .basis_for_lot(f.source, tax_lot)
            .unwrap();
        let original_units = f
            .state
            .pooled_book()
            .unwrap()
            .owner_pool_shares(f.source, tax_lot)
            .unwrap();
        let purchases = f
            .state
            .credit_bound_investment(f.sheltered, 45., date(11, 1), "funded")
            .unwrap();
        assert_eq!(purchases.len(), 1);
        assert_eq!(purchases[0].amount_real_usd, 45.);
        assert_eq!(purchases[0].quantity.amount(), Decimal::new(45, 1));
        assert_eq!(purchases[0].cost_nominal_cad, None);
        observed_distribution(
            &mut f.state,
            f.sheltered,
            AssetClass::Equity,
            17.,
            date(11, 1),
        )
        .unwrap();
        observed_distribution(
            &mut f.state,
            f.sheltered,
            AssetClass::Bond,
            30.,
            date(11, 1),
        )
        .unwrap();
        let book = f.state.pooled_book().unwrap();
        assert_eq!(
            book.basis_for_lot(f.source, tax_lot).unwrap(),
            original_cost
        );
        assert_eq!(
            book.owner_pool_shares(f.source, tax_lot).unwrap(),
            original_units
        );
        assert!(
            book.basis_for_lot(f.sheltered, purchases[0].lot_id)
                .is_err()
        );
        assert!(book.sale_transactions().next().is_none());
        assert!((f.state.accounts[&f.sheltered].balance() - 592.).abs() < 1e-9);
        // The taxable branch retains its explicit CAD cost receipt.
        let taxable = f
            .state
            .credit_bound_investment(f.source, 25., date(11, 1), "funded")
            .unwrap();
        assert_eq!(
            taxable[0].cost_nominal_cad.unwrap().amount(),
            Decimal::from(25)
        );

        let saved = f
            .state
            .replacement_journal
            .archive(f.state.pooled_book())
            .unwrap();
        let json = serde_json::to_value(&saved).unwrap();
        let observed_rows: Vec<_> = json["acquisitions"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r[0][0] == serde_json::to_value(f.sheltered).unwrap())
            .collect();
        assert_eq!(observed_rows.len(), 3);
        assert!(
            observed_rows
                .iter()
                .all(|r| r[1]["us_purchase_eligible"] == false && !r[1]["exact"].is_null())
        );
        let mut cold = f.state.clone();
        cold.pooled_book = Some(f.state.pooled_book().unwrap().archive().restore().unwrap());
        cold.replacement_journal = saved
            .restore(cold.pooled_book(), None, &cold.accounts)
            .unwrap();
        assert_eq!(cold, f.state);
        for state in [&mut f.state, &mut cold] {
            state
                .close_canadian_windows_before_turn(date(11, 2))
                .unwrap();
            state.apply_security_returns(&[("A".into(), 1.1)].into());
            state
                .try_apply_bound_exogenous_credit(
                    &[
                        (f.source, Currency::from_f64(13.)),
                        (f.sheltered, Currency::from_f64(13.)),
                    ]
                    .into(),
                    date(11, 2),
                )
                .unwrap();
        }
        assert_eq!(cold, f.state);
        crate::realization::pooled::validate_result(
            f.sheltered,
            &cold.accounts[&f.sheltered],
            &cold.accounts[&f.sheltered],
            cold.pooled_book().unwrap(),
        )
        .unwrap();
    }

    #[test]
    fn observed_retirement_purchase_failures_and_corrupt_matching_authority_are_rejected() {
        use domain::asset_class::AssetClass;
        let mut f = observed_purchase_fixture();
        // A late error after minting must not keep the funded value or history.
        std::sync::Arc::make_mut(&mut f.state.pooled_purchase_properties)
            .get_mut(&f.sheltered)
            .unwrap()
            .remove(&Symbol::new("BND"));
        let before = f.state.clone();
        assert!(
            observed_distribution(
                &mut f.state,
                f.sheltered,
                AssetClass::Bond,
                30.,
                date(11, 1)
            )
            .is_err()
        );
        assert_eq!(f.state, before);
        let bought = f
            .state
            .credit_bound_investment(f.sheltered, 25., date(11, 1), "funded")
            .unwrap();
        let saved = serde_json::to_value(
            f.state
                .replacement_journal
                .archive(f.state.pooled_book())
                .unwrap(),
        )
        .unwrap();
        for (field, bad) in [
            ("us_purchase_eligible", serde_json::json!(true)),
            ("exact", serde_json::Value::Null),
        ] {
            let mut damaged = saved.clone();
            damaged["acquisitions"][0][1][field] = bad;
            let damaged: super::super::wash_sale::archive::Archive =
                serde_json::from_value(damaged).unwrap();
            assert!(
                damaged
                    .restore(f.state.pooled_book(), None, &f.state.accounts)
                    .is_err()
            );
        }
        let before = f.state.clone();
        assert!(
            f.state
                .credit_bound_purchase(
                    f.sheltered,
                    crate::realization::pooled::Purchase {
                        asset: AssetClass::Equity,
                        amount: 25.,
                        at: date(11, 1),
                        valuation: f.state.accounting_valuation(),
                        bindings: [(
                            Symbol::new("A"),
                            tax::ca::acb_book::PropertyBinding {
                                account: f.sheltered,
                                lot: bought[0].lot_id,
                                property: "declared-A".into(),
                                shares_per_native_unit: Decimal::new(3, 1),
                            }
                        )]
                        .into(),
                    }
                )
                .is_err()
        );
        assert_eq!(f.state, before);
    }

    #[test]
    fn observed_retirement_native_purchase_is_visible_in_household_property_window() {
        let mut f = observed_purchase_fixture();
        f.state.apply_security_returns(&[("A".into(), 0.2)].into());
        let sale = f
            .state
            .withdraw_bound_for_consumption(
                f.source,
                crate::realization::pooled::Withdrawal {
                    amount: 10.,
                    priority: crate::withdrawal_sourcing::SleevePriority::EquityFirst,
                    at: date(11, 1),
                    valuation: f.state.accounting_valuation(),
                    charitable_inkind: 0.,
                },
            )
            .unwrap();
        assert!(sale.equity.sells[0].tax.ca_gain < 0.);
        let purchase = f
            .state
            .credit_bound_investment(f.sheltered, 45., date(11, 1), "funded")
            .unwrap();
        let book = f.state.pooled_book.as_mut().unwrap();
        book.begin_accounting_date(date(12, 2)).unwrap();
        let window = book
            .observe_property_window(
                sale.equity.sells[0].acb_transaction.unwrap(),
                &[f.source, f.sheltered].into(),
                date(10, 2),
                date(12, 1),
            )
            .unwrap();
        assert_eq!(window.non_taxable_accounts, [f.sheltered].into());
        assert_eq!(window.acquisitions.len(), 1);
        assert_eq!(window.acquisitions[0].account, f.sheltered);
        assert_eq!(
            window.observed_acquired_shares().unwrap().amount(),
            Decimal::new(675, 2)
        );
        assert_eq!(
            book.native_position(f.sheltered, purchase[0].lot_id)
                .unwrap()
                .1,
            Decimal::new(225, 1)
        );
        assert!(!window.covers_requested_history());
    }

    fn run_observed_turn(
        f: &mut Fixture,
        actions: &[crate::action::Action],
        log: &mut events::EventLog,
    ) {
        let owners = f
            .accounts
            .iter()
            .map(|(id, account)| {
                let TaxAttribution::SoleOwner(owner) = account.tax_attribution else {
                    unreachable!()
                };
                (*id, owner)
            })
            .collect();
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let mut counter = 100 + log.iter().count() as u64;
        let mut context = crate::runner::EmitCtx {
            log,
            t: domain::time::Timestamp::from_date(date(11, 1)),
            actor: &actor,
            seed: 718,
            event_id_counter: &mut counter,
        };
        crate::runner::realize_net_flow(
            &mut crate::runner::RebalanceState::new(0., 1),
            false,
            crate::runner::SellEmission::Forensic,
            actions,
            &mut f.state,
            &mut context,
            &owners,
            false,
        );
    }

    #[test]
    fn observed_retirement_runner_rebalances_and_withdraws_with_existing_wrapper_tax_treatment() {
        for kind in [AccountType::RothIra, AccountType::Plan457b] {
            let mut f = observed_purchase_fixture();
            f.state.accounts.get_mut(&f.sheltered).unwrap().account_type = kind;
            f.accounts.get_mut(&f.sheltered).unwrap().account_type = kind;
            f.state
                .credit_bound_investment(f.sheltered, 20., date(11, 1), "funded")
                .unwrap();
            let tax_lot = f.holdings.per_account[&f.source].lots[0].id;
            let original_cost = f
                .state
                .pooled_book()
                .unwrap()
                .basis_for_lot(f.source, tax_lot)
                .unwrap();
            let original_units = f
                .state
                .pooled_book()
                .unwrap()
                .owner_pool_shares(f.source, tax_lot)
                .unwrap();
            let mut log = events::EventLog::in_memory();
            let target = [(f.sheltered, 0.75)].into();
            run_observed_turn(
                &mut f,
                &[crate::action::Action::Allocation(
                    crate::action::AllocationDecision {
                        stock_fraction: 1.,
                        per_account: target,
                    },
                )],
                &mut log,
            );
            assert!((f.state.accounts[&f.sheltered].equity.value() - 390.).abs() < 1e-9);
            assert!((f.state.accounts[&f.sheltered].bond.value() - 130.).abs() < 1e-9);
            assert_eq!(log.iter().count(), 0);

            f.state
                .try_fold_bound_accounts(super::super::AccountFold {
                    at: date(11, 1),
                    aggregate_ending_balance: 0.,
                    stock_fraction: 1.,
                    per_account_stock_fraction: &BTreeMap::new(),
                    returns_a: 0.,
                    returns_b: 0.,
                    withdrawal_total: 120.,
                    attribution: &[(f.sheltered, Currency::from_f64(120.))].into(),
                    income: 0.,
                })
                .unwrap();
            let receipts = f.state.consumption_withdrawals.as_ref().unwrap();
            let receipt = &receipts
                .iter()
                .find(|(id, _)| *id == f.sheltered)
                .unwrap()
                .1;
            for sale in receipt.equity.sells.iter().chain(&receipt.bond.sells) {
                assert!(sale.exact_quantity.is_some());
                assert_eq!(sale.acb_transaction, None);
                assert_eq!((sale.tax.us_gain, sale.tax.ca_gain), (0., 0.));
            }
            assert!(receipt.equity.income.is_empty() && receipt.bond.income.is_empty());
            assert!((f.state.accounts[&f.sheltered].balance() - 400.).abs() < 1e-9);
            run_observed_turn(&mut f, &[], &mut log);

            let receipts = f.state.withdraw_tax_attribution(
                &[(f.sheltered, Currency::from_f64(30.))].into(),
                date(11, 1),
            );
            assert_eq!(receipts[0].1.amount, 30.);
            assert!((f.state.accounts[&f.sheltered].balance() - 370.).abs() < 1e-9);
            f.state.consumption_withdrawals = Some(receipts);
            run_observed_turn(&mut f, &[], &mut log);
            let income: Vec<_> = log
                .iter()
                .filter_map(|env| cashflow::codec::decode(env).ok())
                .filter_map(|event| {
                    if let cashflow::CashflowEvent::IncomeObserved { amount, facets, .. } = event {
                        Some((amount, facets.tax))
                    } else {
                        None
                    }
                })
                .collect();
            if kind == AccountType::RothIra {
                assert!(income.is_empty());
            } else {
                assert_eq!(income.len(), 2);
                assert!(
                    income
                        .iter()
                        .all(|(_, facet)| *facet == cashflow::TaxFacet::Plan457bDistribution)
                );
                assert_eq!(
                    income
                        .iter()
                        .map(|(amount, _)| amount.amount())
                        .sum::<Decimal>(),
                    Decimal::from(150)
                );
            }
            let book = f.state.pooled_book().unwrap();
            assert_eq!(
                book.basis_for_lot(f.source, tax_lot).unwrap(),
                original_cost
            );
            assert_eq!(
                book.owner_pool_shares(f.source, tax_lot).unwrap(),
                original_units
            );
            assert_eq!(book.sale_transactions().count(), 0);
            assert_eq!(book.archive().restore().unwrap(), *book);
            let saved = f.state.replacement_journal.archive(Some(book)).unwrap();
            assert_eq!(
                saved.restore(Some(book), None, &f.state.accounts).unwrap(),
                f.state.replacement_journal
            );
            let archived = f.state.archive().unwrap();
            assert_eq!(archived.restore(None).unwrap(), f.state);
            let remaining = f.state.accounts[&f.sheltered].balance();
            f.state
                .withdraw_bound_for_consumption(
                    f.sheltered,
                    crate::realization::pooled::Withdrawal {
                        amount: remaining,
                        priority: crate::withdrawal_sourcing::SleevePriority::ProRata,
                        at: date(11, 1),
                        valuation: f.state.accounting_valuation(),
                        charitable_inkind: 0.,
                    },
                )
                .unwrap();
            assert_eq!(f.state.accounts[&f.sheltered].balance(), 0.);
            assert!(
                f.state
                    .pooled_book()
                    .unwrap()
                    .account_positions(f.sheltered)
                    .unwrap()
                    .all(|(_, _, units)| units.is_zero())
            );
        }
    }

    #[test]
    fn observed_retirement_almost_full_tax_debit_preserves_exact_positive_remainder() {
        let mut f = observed_purchase_fixture();
        let debit = Decimal::from(500) - Decimal::new(1, 15);
        let receipt = f
            .state
            .withdraw_bound_for_tax(f.sheltered, Currency::new(debit), date(11, 1))
            .unwrap();
        assert_eq!(receipt.amount, 500.); // The display rounds; custody must not.
        assert!(
            receipt
                .equity
                .sells
                .iter()
                .all(|sale| sale.native_quantity().amount() < Decimal::from(25))
        );
        let remaining = f.state.accounts[&f.sheltered].balance();
        assert!(remaining > 0. && remaining < 1e-12);
        let book = f.state.pooled_book().unwrap();
        assert!(
            book.account_positions(f.sheltered)
                .unwrap()
                .all(|(_, _, units)| units > Decimal::ZERO)
        );
        assert_eq!(f.state.archive().unwrap().restore(None).unwrap(), f.state);
    }

    #[test]
    fn observed_retirement_unknown_or_mismatched_source_currency_cannot_price_trades() {
        for currency in [None, Some(CurrencyFacet::Cad)] {
            let mut f = observed_fixture();
            let mut encoded = serde_json::to_value(f.book.archive()).unwrap();
            if let Some(currency) = currency {
                encoded["baseline"]["observed"]["currencies"] =
                    serde_json::to_value(BTreeMap::from([(f.sheltered, currency)])).unwrap();
            } else {
                encoded["baseline"]["observed"]
                    .as_object_mut()
                    .unwrap()
                    .remove("currencies");
            }
            let saved: tax::ca::acb_book::audit::archive::Archive =
                serde_json::from_value(encoded).unwrap();
            let book = saved.restore().unwrap();
            // Readable historical custody is not authority to assume USD.
            assert_eq!(
                book.native_position(f.sheltered, f.holdings.per_account[&f.sheltered].lots[0].id)
                    .unwrap()
                    .1,
                Decimal::from(25)
            );
            let before = f.state.clone();
            assert!(f.state.install_pooled_book(book.clone()).is_err());
            assert_eq!(f.state, before);
            let mut archived = serde_json::to_value(f.state.archive().unwrap()).unwrap();
            archived["pooled_book"] = serde_json::to_value(book.archive()).unwrap();
            let archived: super::super::archive::Archive =
                serde_json::from_value(archived).unwrap();
            assert!(archived.restore(None).is_err());
        }
    }

    #[test]
    fn observed_retirement_compaction_uses_shared_conservation_without_an_acquisition() {
        let mut f = observed_fixture();
        let tax_lot = f.holdings.per_account[&f.source].lots[0].id;
        f.book
            .dispose(f.source, tax_lot, Decimal::ONE, Currency::from_f64(5.))
            .unwrap();
        let sale = f.book.sale_transactions().next().unwrap();
        let pools = f.book.owner_pool_shares(f.source, tax_lot).unwrap();
        let basis = f.book.basis_for_lot(f.source, tax_lot).unwrap();
        let held = f.state.accounts.get_mut(&f.sheltered).unwrap();
        let before = held.clone();
        assert_eq!(
            crate::realization::pooled::coalesce_long_term(
                f.sheltered,
                held,
                date(11, 1),
                &mut f.book
            )
            .unwrap(),
            1
        );
        assert_eq!(held.balance(), before.balance());
        assert_eq!(held.equity.lots.len(), 1);
        assert_eq!(held.equity.lots[0].quantity, 50.);
        crate::realization::pooled::validate_result(f.sheltered, &before, held, &f.book).unwrap();
        f.book.begin_accounting_date(date(12, 2)).unwrap();
        let window = f
            .book
            .observe_property_window(
                sale,
                &[f.source, f.sheltered].into(),
                date(10, 2),
                date(12, 1),
            )
            .unwrap();
        assert!(window.acquisitions.is_empty());
        assert_eq!(
            window
                .closing_positions
                .iter()
                .filter(|p| p.account == f.sheltered)
                .count(),
            1
        );
        assert_eq!(f.book.owner_pool_shares(f.source, tax_lot).unwrap(), pools);
        assert_eq!(f.book.basis_for_lot(f.source, tax_lot).unwrap(), basis);
        assert_eq!(f.book.archive().restore().unwrap(), f.book);
        let before_book = f.book.clone();
        held.equity.lots[0].quantity += 1.;
        let invalid = held.clone();
        assert!(
            crate::realization::pooled::coalesce_long_term(
                f.sheltered,
                held,
                date(11, 1),
                &mut f.book
            )
            .is_err()
        );
        assert_eq!(*held, invalid);
        assert_eq!(f.book, before_book);
    }

    #[test]
    fn observed_retirement_rollover_updates_history_atomically_without_tax_basis() {
        let mut f = observed_fixture();
        let held = f.state.accounts[&f.sheltered].clone();
        let before = (f.state.clone(), f.book.clone(), f.accounts.clone());
        f.accounts.get_mut(&f.sheltered).unwrap().tax_attribution = TaxAttribution::SoleOwner(f.to);
        let invalid_structure = f.accounts.clone();
        assert!(
            f.state
                .roll_over_pooled_accounts(f.from, f.to, date(11, 1), &mut f.accounts, &mut f.book)
                .is_err()
        );
        assert_eq!(f.state, before.0);
        assert_eq!(f.book, before.1);
        assert_eq!(f.accounts, invalid_structure);
        f.accounts = before.2;
        let affected = f
            .state
            .roll_over_pooled_accounts(f.from, f.to, date(11, 1), &mut f.accounts, &mut f.book)
            .unwrap();
        assert!(affected.contains(&f.sheltered));
        assert_eq!(f.book.custody_owner(f.sheltered).unwrap(), f.to);
        assert!(f.book.tax_owner(f.sheltered).is_err());
        let after = &f.state.accounts[&f.sheltered];
        assert_eq!(after.balance(), held.balance());
        for (old, new) in held.equity.lots.iter().zip(&after.equity.lots) {
            assert_eq!(old.id, new.id);
            assert_eq!(old.quantity, new.quantity);
            assert_eq!(old.basis.ca_per_unit, new.basis.ca_per_unit);
            assert!(f.book.basis_for_lot(f.sheltered, new.id).is_err());
        }
        assert_eq!(f.book.archive().restore().unwrap(), f.book);
    }

    #[test]
    fn household_checkpoint_preserves_retirement_purchases_without_taxable_pools() {
        let mut f = automatic_fixture();
        let mut basket = f.state.accounts[&f.source]
            .purchase_policy
            .as_ref()
            .unwrap()
            .as_ref()
            .clone();
        basket
            .equity
            .get_mut(&Symbol::new("A"))
            .unwrap()
            .opening_price_usd = 10.;
        f.state
            .install_purchase_policies(&[(f.sheltered, basket)].into())
            .unwrap();
        f.state
            .close_canadian_windows_before_turn(date(6, 2))
            .unwrap();
        // Exercise both acquisition representations in the same household.
        let credits = [
            (f.source, Currency::from_f64(125.)),
            (f.sheltered, Currency::from_f64(75.)),
        ]
        .into();
        f.state
            .try_apply_bound_exogenous_credit(&credits, date(6, 2))
            .unwrap();
        let saved = f
            .state
            .archive()
            .expect("mixed taxable/retirement checkpoint");
        let bytes = serde_json::to_vec(&saved).unwrap();
        let saved: crate::portfolio_state::archive::Archive =
            serde_json::from_slice(&bytes).unwrap();
        // Account-specific admission must not relax taxable precision or allow
        // retirement records to claim precision from an unrelated taxable pool.
        let original = serde_json::to_value(&saved).unwrap();
        let acquisition_index = |id: AccountId| {
            original["replacement_journal"]["acquisitions"]
                .as_array()
                .unwrap()
                .iter()
                .position(|r| r[0][0] == serde_json::to_value(id).unwrap())
                .unwrap()
        };
        let taxable = acquisition_index(f.source);
        let retirement = acquisition_index(f.sheltered);
        for (index, exact) in [
            (taxable, serde_json::Value::Null),
            (
                retirement,
                original["replacement_journal"]["acquisitions"][taxable][1]["exact"].clone(),
            ),
        ] {
            let mut damaged = original.clone();
            damaged["replacement_journal"]["acquisitions"][index][1]["exact"] = exact;
            let damaged: crate::portfolio_state::archive::Archive =
                serde_json::from_value(damaged).unwrap();
            assert!(
                damaged
                    .restore(f.state.original_acquisition_history())
                    .is_err()
            );
        }
        let mut restored = saved
            .restore(f.state.original_acquisition_history())
            .unwrap();
        assert_eq!(restored, f.state);
        for state in [&mut f.state, &mut restored] {
            assert!(state.pooled_book().unwrap().tax_owner(f.sheltered).is_err());
            state
                .close_canadian_windows_before_turn(date(7, 2))
                .unwrap();
            state.apply_security_returns(&[("A".into(), 1.1)].into());
            state
                .try_apply_bound_exogenous_credit(&credits, date(7, 2))
                .unwrap();
        }
        assert_eq!(restored, f.state);
        assert_eq!(
            serde_json::to_vec(&restored.archive().unwrap()).unwrap(),
            serde_json::to_vec(&f.state.archive().unwrap()).unwrap()
        );
    }

    #[test]
    fn automatic_purchases_preserve_native_ids_and_pool_source_cost() {
        let mut f = automatic_fixture();
        let mut native = f.state.clone();
        native.pooled_book = None;
        let before_cost = f.state.current_ca_cost(f.source).unwrap()
            + f.state.current_ca_cost(f.recipient).unwrap();
        let before_value = f.state.balance;
        let credits = [
            (f.source, Currency::from_f64(125.)),
            (f.recipient, Currency::from_f64(75.)),
        ]
        .into();
        native.apply_exogenous_credit(&credits, date(6, 2));
        f.state.apply_exogenous_credit(&credits, date(6, 2));
        assert_eq!(f.state.balance, native.balance);
        assert_eq!(f.state.balance, before_value + 200.);
        for id in [f.source, f.recipient] {
            let actual: Vec<_> = f.state.accounts[&id]
                .lots_iter()
                .map(|l| (l.id, l.quantity, l.basis.us_per_unit))
                .collect();
            let expected: Vec<_> = native.accounts[&id]
                .lots_iter()
                .map(|l| (l.id, l.quantity, l.basis.us_per_unit))
                .collect();
            assert_eq!(actual, expected);
        }
        let cost = f.state.current_ca_cost(f.source).unwrap()
            + f.state.current_ca_cost(f.recipient).unwrap();
        assert!((cost - before_cost - 200.).abs() < 1e-9);
        // Consumed pay does not manufacture a sale or acquisition.
        let custody = f.state.pooled_book().unwrap().clone();
        fold(&mut f.state, 100., 100., None).unwrap();
        assert_eq!(f.state.pooled_book().unwrap(), &custody);
        fold(&mut f.state, 100., 0., None).unwrap();
        let cost = f.state.current_ca_cost(f.source).unwrap()
            + f.state.current_ca_cost(f.recipient).unwrap();
        assert!((cost - before_cost - 300.).abs() < 1e-9);
        assert_eq!(f.state.balance, before_value + 300.);
    }

    #[test]
    fn folded_loss_and_automatic_repurchase_share_one_journal() {
        let mut f = automatic_fixture();
        f.state
            .apply_security_returns(&[("A".to_owned(), 0.5)].into());
        fold(&mut f.state, 0., 125., Some(f.source)).unwrap();
        let receipts = f.state.take_consumption_withdrawals().unwrap();
        assert_eq!(receipts.len(), 1);
        let sale = &receipts[0].1.equity.sells[0];
        assert!((sale.tax.us_gain + 125.).abs() < 1e-9);
        assert!((sale.tax.ca_gain + 75.).abs() < 1e-9);
        assert_eq!(sale.quantity, 10.);
        f.state
            .apply_exogenous_credit(&[(f.source, Currency::from_f64(125.))].into(), date(6, 3));
        let reversals = f.state.take_acquisition_reversals();
        assert_eq!(reversals.len(), 2);
        for (facet, amount) in [
            (cashflow::TaxFacet::RealizedLTCGUS, 125.),
            (cashflow::TaxFacet::RealizedGainCA, 75.),
        ] {
            let reversed: f64 = reversals
                .iter()
                .filter(|r| r.facet == facet)
                .map(|r| r.amount)
                .sum();
            assert!((reversed - amount).abs() < 1e-9);
        }
        assert!(f.state.take_acquisition_reversals().is_empty());
        // A second acquisition cannot consume the first sale's shares again.
        f.state
            .apply_exogenous_credit(&[(f.source, Currency::from_f64(125.))].into(), date(6, 4));
        assert!(f.state.take_acquisition_reversals().is_empty());
    }

    #[test]
    fn sampled_income_keeps_nominal_pool_cost_and_credits_only_reinvested_cash() {
        use domain::asset_class::AssetClass;
        let mut f = automatic_fixture();
        f.state
            .credit_bound_purchase(
                f.source,
                crate::realization::pooled::Purchase {
                    asset: AssetClass::Bond,
                    amount: 1000.,
                    at: date(6, 1),
                    valuation: f.state.accounting_valuation(),
                    bindings: [(
                        Symbol::new("BND"),
                        tax::ca::acb_book::PropertyBinding {
                            account: f.source,
                            lot: LotId::new(),
                            property: "declared-bond".into(),
                            shares_per_native_unit: Decimal::from(2),
                        },
                    )]
                    .into(),
                },
            )
            .unwrap();
        let total_cost = |state: &PortfolioState| {
            state.current_ca_cost(f.source).unwrap() + state.current_ca_cost(f.recipient).unwrap()
        };
        let opening_cost = total_cost(&f.state);
        let mut native = f.state.clone();
        native.pooled_book = None;
        let month = super::super::investment_income::MarketMonth {
            stocks: 0.05,
            bonds: 0.01,
            inflation: 0.02,
            bill_nominal_price_return: None,
            bond_income: 0.01,
            at: date(7, 1),
        };
        let mut rejected = f.state.clone();
        std::sync::Arc::make_mut(&mut rejected.pooled_purchase_properties).clear();
        let before = rejected.clone();
        assert!(
            rejected
                .try_grow_bound_market_income(month, &BTreeMap::new(), &BTreeMap::new())
                .is_err()
        );
        assert_eq!(rejected, before); // Includes the price level and distribution receipts.
        native.grow_with_market_income(month, &BTreeMap::new(), &BTreeMap::new());
        f.state
            .grow_with_market_income(month, &BTreeMap::new(), &BTreeMap::new());
        assert!((f.state.balance - native.balance).abs() < 1e-9);
        let receipts = f.state.take_investment_income();
        assert_eq!(receipts, native.take_investment_income());
        assert_eq!(receipts.len(), 1);
        let level = f.state.basis_price_level();
        assert!(
            (total_cost(&f.state) * level - opening_cost - receipts[0].gross_usd * level).abs()
                < 1e-8
        );
        // Net dividend cash fills the buffer first; only the invested remainder
        // creates shares/cost. Withholding reduces wealth, not original basis.
        f.state.install_cash_buffer(10., CurrencyFacet::Usd);
        let before_cost = total_cost(&f.state) * level;
        let before_value = f.state.balance;
        let dividends = f.state.emit_account_dividends(
            &crate::foreign_dividend::DividendYields {
                us_qualified: 0.,
                ca_eligible: 0.,
                foreign_qualified: 0.02,
                foreign_ordinary: 0.,
                withholding_qualified: 0.002,
                withholding_ordinary: 0.,
            },
            date(7, 1),
        );
        let taxable: Vec<_> = dividends
            .iter()
            .filter(|r| r.tax == crate::foreign_dividend::AccountDividendTax::Current)
            .collect();
        let gross: f64 = taxable.iter().map(|r| r.emission.total_gross()).sum();
        let withheld: f64 = taxable.iter().map(|r| r.emission.total_withholding()).sum();
        let all_withheld: f64 = dividends
            .iter()
            .map(|r| r.emission.total_withholding())
            .sum();
        assert!(
            (total_cost(&f.state) * level - before_cost - (gross - withheld - 10.) * level).abs()
                < 1e-8
        );
        assert!((f.state.balance - before_value + all_withheld).abs() < 1e-8);
        let buffer = f.state.cash_buffer().unwrap();
        assert_eq!(f.state.accounts[&buffer.account_id].balance(), 10.);
        for lot in &f.state.accounts[&f.source].bond.lots {
            assert_eq!(
                f.state
                    .pooled_book()
                    .unwrap()
                    .property_units(f.source, lot.id)
                    .unwrap()
                    .1,
                Decimal::from(2)
            );
        }
    }

    #[test]
    fn failed_distribution_restores_prices_custody_and_receipts() {
        let mut f = automatic_fixture();
        std::sync::Arc::make_mut(&mut f.state.pooled_purchase_properties).clear();
        let before = f.state.clone();
        assert!(
            f.state
                .try_emit_bound_account_dividends(
                    &crate::foreign_dividend::DividendYields {
                        us_qualified: 0.02,
                        ca_eligible: 0.,
                        foreign_qualified: 0.,
                        foreign_ordinary: 0.,
                        withholding_qualified: 0.,
                        withholding_ordinary: 0.
                    },
                    date(7, 1)
                )
                .is_err()
        );
        assert_eq!(f.state, before);
    }

    #[test]
    fn automatic_binding_and_late_fold_failures_leave_the_whole_state_unchanged() {
        let mut f = automatic_fixture();
        let before = f.state.clone();
        let mut changed = (*f.state.pooled_purchase_properties).clone();
        changed
            .get_mut(&f.source)
            .unwrap()
            .get_mut(&Symbol::new("A"))
            .unwrap()
            .shares_per_native_unit = Decimal::from(2);
        assert!(
            f.state
                .install_pooled_purchase_properties(&changed)
                .is_err()
        );
        assert_eq!(f.state, before);
        let mut unbound = before.clone();
        std::sync::Arc::make_mut(&mut unbound.pooled_purchase_properties).clear();
        let before_unbound = unbound.clone();
        assert!(
            unbound
                .install_pooled_purchase_properties(&changed)
                .is_err()
        );
        assert_eq!(unbound, before_unbound);
        assert!(fold(&mut f.state, -10., 0., None).is_err());
        assert_eq!(f.state, before);
        // A multi-account credit fails after one funded account has succeeded.
        let (first, last) = if f.source < f.recipient {
            (f.source, f.recipient)
        } else {
            (f.recipient, f.source)
        };
        std::sync::Arc::make_mut(&mut f.state.pooled_purchase_properties).remove(&last);
        let before = f.state.clone();
        assert!(
            f.state
                .try_apply_bound_exogenous_credit(
                    &[
                        (first, Currency::from_f64(100.)),
                        (last, Currency::from_f64(100.))
                    ]
                    .into(),
                    date(6, 2)
                )
                .is_err()
        );
        assert_eq!(f.state, before);
        // Same native fold: reject missing acquisition identity after growth,
        // restoring market values, receipts and the attached book together.
        std::sync::Arc::make_mut(&mut f.state.pooled_purchase_properties).remove(&first);
        let before = f.state.clone();
        assert!(fold(&mut f.state, 100., 0., None).is_err());
        assert_eq!(f.state, before);
    }

    #[test]
    fn automatic_rebalance_commits_both_directions_and_reserves_ids_only_on_success() {
        let mut f = automatic_fixture();
        let opening = f.state.balance;
        let mut counter = 20;
        for target in [0.5, 0.9] {
            let account = &f.state.accounts[&f.source];
            let plan = crate::rebalance::plan_rebalance(
                account.equity.value(),
                account.bond.value(),
                target,
                0.,
                0.,
            );
            let result = f
                .state
                .rebalance_bound_automatically(f.source, plan, date(6, 2), 900, &mut counter)
                .unwrap();
            assert_eq!(result.purchases.len(), 1);
            let account = &f.state.accounts[&f.source];
            assert!((account.equity.value() / account.balance() - target).abs() < 1e-9);
            assert!((f.state.balance - opening).abs() < 1e-9);
            assert_eq!(
                result.purchases[0].lot_id,
                LotId::from_path_local(900, counter - 1)
            );
        }
        let before = f.state.clone();
        let old_counter = counter;
        let invalid = crate::rebalance::RebalancePlan {
            equity_sell: 100.,
            bond_buy: 101.,
            ..Default::default()
        };
        assert!(
            f.state
                .rebalance_bound_automatically(f.source, invalid, date(6, 2), 900, &mut counter)
                .is_err()
        );
        assert_eq!(f.state, before);
        assert_eq!(counter, old_counter);
        let plan = crate::rebalance::plan_rebalance(2250., 250., 0.5, 0., 0.);
        counter = u64::MAX;
        assert!(
            f.state
                .rebalance_bound_automatically(f.source, plan, date(6, 2), 900, &mut counter)
                .is_err()
        );
        assert_eq!(f.state, before);
        assert_eq!(counter, u64::MAX);
    }

    #[test]
    fn reserve_funding_conserves_cash_and_records_actual_source_sales_once() {
        let mut f = automatic_fixture();
        f.state.install_cash_buffer(3000., CurrencyFacet::Usd);
        let first = f.source.min(f.recipient);
        let second = f.source.max(f.recipient);
        let plan = crate::rebalance::plan_rebalance(2500., 0., 0.5, 0., 0.);
        f.state
            .rebalance_bound_automatically(first, plan, date(6, 2), 999, &mut 1)
            .unwrap();
        let before = f.state.balance;
        let receipts = f.state.fund_bound_cash_buffer(date(6, 2)).unwrap();
        assert_eq!(receipts.len(), 3); // first: bonds then equity; second: equity.
        assert_eq!(receipts.iter().map(|r| r.1.amount).sum::<f64>(), 3000.);
        assert_eq!(f.state.accounts[&first].balance(), 0.);
        assert_eq!(f.state.accounts[&second].balance(), 2000.);
        let buffer = f.state.cash_buffer().unwrap();
        assert_eq!(f.state.accounts[&buffer.account_id].balance(), 3000.);
        assert_eq!(f.state.balance, before);
        let state = f.state.clone();
        assert!(
            f.state
                .fund_bound_cash_buffer(date(6, 2))
                .unwrap()
                .is_empty()
        );
        assert_eq!(f.state, state);
        // A later source missing custody cannot leave earlier funding committed.
        let mut broken = automatic_fixture();
        broken.state.install_cash_buffer(3000., CurrencyFacet::Usd);
        let later = broken.source.max(broken.recipient);
        broken.state.accounts.get_mut(&later).unwrap().equity.lots[0].quantity -= 1.;
        let before = broken.state.clone();
        assert!(broken.state.fund_bound_cash_buffer(date(6, 2)).is_err());
        assert_eq!(broken.state, before);
    }

    #[test]
    fn shared_runner_turnover_emits_committed_sales_without_a_second_drain() {
        use crate::action::{Action, AllocationDecision};
        use crate::runner::{EmitCtx, RebalanceState, SellEmission, realize_net_flow};
        let mut f = automatic_fixture();
        f.state.install_cash_buffer(1000., CurrencyFacet::Usd);
        let opening = f.state.clone();
        let owners = f
            .accounts
            .iter()
            .filter_map(|(id, a)| {
                if let TaxAttribution::SoleOwner(owner) = a.tax_attribution {
                    Some((*id, owner))
                } else {
                    None
                }
            })
            .collect();
        let mut outcomes = vec![];
        for mode in [SellEmission::Forensic, SellEmission::Skip] {
            let mut state = opening.clone();
            let mut log = events::EventLog::in_memory();
            let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
            let mut counter = 1;
            let mut ctx = EmitCtx {
                log: &mut log,
                t: domain::time::Timestamp::from_date(date(6, 2)),
                actor: &actor,
                seed: 400,
                event_id_counter: &mut counter,
            };
            realize_net_flow(
                &mut RebalanceState::new(0., 1),
                false,
                mode,
                &[Action::Allocation(AllocationDecision {
                    stock_fraction: 0.5,
                    per_account: BTreeMap::new(),
                })],
                &mut state,
                &mut ctx,
                &owners,
                true,
            );
            let sales = log
                .iter()
                .filter_map(|e| portfolio::codec::trade::decode(e).ok())
                .filter(|e| matches!(e, portfolio::TradeEvent::Sell { .. }))
                .count();
            assert_eq!(sales, if mode == SellEmission::Forensic { 3 } else { 0 });
            let mut us_gain = 0.;
            let mut ca_gain = 0.;
            for env in log.iter() {
                if let Ok(cashflow::CashflowEvent::IncomeObserved {
                    member,
                    amount,
                    facets,
                    ..
                }) = cashflow::codec::decode(env)
                {
                    assert_eq!(member, f.to);
                    match facets.tax {
                        cashflow::TaxFacet::RealizedLTCGUS | cashflow::TaxFacet::RealizedSTCGUS => {
                            us_gain += amount.to_f64_lossy()
                        }
                        cashflow::TaxFacet::RealizedGainCA => ca_gain += amount.to_f64_lossy(),
                        _ => panic!("unexpected turnover income"),
                    }
                }
            }
            assert!((us_gain + 250.).abs() < 1e-8);
            assert!((ca_gain - 500.).abs() < 1e-8);
            assert_eq!(state.balance, opening.balance);
            let mut normalized = vec![];
            for id in [f.source, f.recipient] {
                let account = &state.accounts[&id];
                assert_eq!(account.equity.value(), 1250.);
                normalized.push((
                    account.balance(),
                    account
                        .lots_iter()
                        .map(|l| l.quantity * l.basis.us_per_unit)
                        .sum::<f64>(),
                    state.current_ca_cost(id).unwrap(),
                ));
            }
            assert!(state.take_acquisition_reversals().is_empty());
            outcomes.push(normalized);
        }
        assert_eq!(outcomes[0], outcomes[1]);
    }

    fn opening_fixture() -> (Fixture, events::EventLog) {
        use crate::{
            opening_sales::{OpeningPurchase, OpeningSale},
            realization::pooled,
        };
        use domain::{asset_class::AssetClass, id::EventId, time::Timestamp};
        let mut f = automatic_fixture();
        f.state
            .apply_security_returns(&[("A".to_owned(), 0.5)].into());
        let mut book = f.state.pooled_book.take().unwrap();
        book.begin_accounting_date(date(6, 2)).unwrap();
        let valuation = f.state.accounting_valuation();
        let account = f.state.accounts.get_mut(&f.source).unwrap();
        let sale = pooled::withdraw_for_consumption(
            f.source,
            account,
            pooled::Withdrawal {
                amount: 1250.,
                priority: crate::withdrawal_sourcing::SleevePriority::EquityFirst,
                at: date(6, 2),
                valuation,
                charitable_inkind: 0.,
            },
            &mut book,
        )
        .unwrap();
        let bought = pooled::credit_purchase(
            f.source,
            account,
            pooled::Purchase {
                asset: AssetClass::Equity,
                amount: 1250.,
                at: date(6, 2),
                valuation,
                bindings: [(
                    Symbol::new("A"),
                    tax::ca::acb_book::PropertyBinding {
                        account: f.source,
                        lot: LotId::new(),
                        property: "declared-A".into(),
                        shares_per_native_unit: Decimal::ONE,
                    },
                )]
                .into(),
            },
            &mut book,
        )
        .unwrap();
        f.state.recompute_aggregate_cache();
        f.state.install_pooled_book(book).unwrap();
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let at = Timestamp::from_date(date(6, 2));
        let mut log = events::EventLog::in_memory();
        for account in f.accounts.values() {
            log.append(portfolio::build_account_event(
                &portfolio::AccountEvent::Opened {
                    id: account.id,
                    legal_owners: account.legal_owners.clone(),
                    tax_attribution: account.tax_attribution.clone(),
                    account_type: account.account_type,
                    brokerage: None,
                    opened_at: date(1, 1),
                    currency: account.currency,
                },
                EventId::new(),
                Timestamp::from_date(date(1, 1)),
                actor.clone(),
            ))
            .unwrap();
        }
        for line in sale.equity.sells {
            log.append(
                OpeningSale {
                    account: f.source,
                    owner: f.to,
                    line,
                    valuation,
                }
                .encode(EventId::new(), at, actor.clone()),
            )
            .unwrap();
        }
        for line in sale.equity.income {
            log.append(cashflow::codec::encode_accounted(
                &cashflow::CashflowEvent::IncomeObserved {
                    id: "opening-trade".into(),
                    category: "capital_gains".into(),
                    member: f.to,
                    amount: Currency::from_f64(line.amount),
                    at: at.date(),
                    facets: cashflow::FacetBag {
                        category: cashflow::CategoryFacet::TaxObservation,
                        path_dependence: cashflow::PathDependenceFacet::Independent,
                        tax: line.facet,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                        currency: crate::realization::gain_currency(line.facet),
                    },
                },
                valuation,
                EventId::new(),
                at,
                at,
                actor.clone(),
            ))
            .unwrap();
        }
        log.append(market::codec::encode(
            &market::MarketEvent::ReturnsObserved {
                symbol: Symbol::new("SYNTH_CADUSD"),
                return_: domain::rate::ReturnRate::new(Decimal::ONE),
            },
            EventId::new(),
            at,
            at,
            actor.clone(),
        ))
        .unwrap();
        for purchase in bought {
            log.append(
                OpeningPurchase {
                    account: f.source,
                    lot_id: purchase.lot_id,
                    symbol: purchase.symbol,
                    quantity: purchase.quantity.amount().to_f64().unwrap(),
                    valuation,
                }
                .encode(EventId::new(), at, actor.clone()),
            )
            .unwrap();
        }
        (f, log)
    }

    #[test]
    fn opening_seed_preserves_retired_source_identity_and_applies_replacement_once() {
        let (mut f, log) = opening_fixture();
        let before_value = f.state.balance;
        let source_id = f.holdings.per_account[&f.source].lots[0].id;
        assert_eq!(
            f.state
                .pooled_book()
                .unwrap()
                .native_position(f.source, source_id)
                .unwrap()
                .1,
            Decimal::ZERO
        );
        let before_cost = f.state.current_ca_cost(f.source).unwrap()
            + f.state.current_ca_cost(f.recipient).unwrap();
        crate::opening_sales::seed(&mut f.state, &log, &f.accounts, Some(date(6, 2))).unwrap();
        assert_eq!(f.state.balance, before_value);
        let cost = f.state.current_ca_cost(f.source).unwrap()
            + f.state.current_ca_cost(f.recipient).unwrap();
        // Scope is absent: the shared closing ledger retains the CA loss;
        // merely buying the same ticker cannot establish a $750 basis addition.
        assert_eq!(cost, before_cost);
        assert_eq!(f.state.canadian_finalization_status().open_sale_windows, 1);
        let seeded = f.state.clone();
        assert!(
            crate::opening_sales::seed(&mut f.state, &log, &f.accounts, Some(date(6, 2))).is_err()
        );
        assert_eq!(f.state, seeded);
        assert_eq!(f.state.strategy_snapshot(), f.state);
        let reversals = f.state.take_acquisition_reversals();
        assert_eq!(reversals.len(), 1);
        for (facet, expected) in [
            (cashflow::TaxFacet::RealizedLTCGUS, 1250.),
            (cashflow::TaxFacet::RealizedGainCA, 0.),
        ] {
            assert!(
                (reversals
                    .iter()
                    .filter(|r| r.facet == facet)
                    .map(|r| r.amount)
                    .sum::<f64>()
                    - expected)
                    .abs()
                    < 1e-8
            );
        }
        f.state
            .close_canadian_windows_before_turn(date(6, 3))
            .unwrap();
        f.state
            .apply_exogenous_credit(&[(f.source, Currency::from_f64(125.))].into(), date(6, 3));
        assert!(f.state.take_acquisition_reversals().is_empty());
    }

    #[test]
    fn opening_seed_rejects_unbound_sale_without_partial_journal_changes() {
        let (mut f, log) = opening_fixture();
        let mut bad = events::EventLog::in_memory();
        for env in log.iter() {
            if let Ok(mut sale) = crate::opening_sales::OpeningSale::decode(env) {
                sale.line.lot_id = LotId::new();
                bad.append(sale.encode(
                    domain::id::EventId::new(),
                    env.occurred_at,
                    env.actor.clone(),
                ))
                .unwrap();
            } else {
                bad.append(env.clone()).unwrap();
            }
        }
        let before = f.state.clone();
        assert!(
            crate::opening_sales::seed(&mut f.state, &bad, &f.accounts, Some(date(6, 2))).is_err()
        );
        assert_eq!(f.state, before);
    }

    #[test]
    fn full_and_kernel_runners_keep_pooled_opening_adjustments_and_turnover_in_sync() {
        use crate::action::{Action, AllocationDecision};
        use domain::time::Timestamp;
        let (mut f, log) = opening_fixture();
        crate::opening_sales::seed(&mut f.state, &log, &f.accounts, Some(date(6, 2))).unwrap();
        let initial = f.state.clone();
        let turns = vec![
            Timestamp::from_date(date(6, 2)),
            Timestamp::from_date(date(7, 2)),
        ];
        let strategy = crate::MockStrategy::new(
            events::StrategyId("pooled-opening-parity".into()),
            Action::Allocation(AllocationDecision {
                stock_fraction: 0.5,
                per_account: BTreeMap::new(),
            }),
        );
        let full = crate::MCRunner::with_strategy_and_portfolio(
            crate::MockSampler::new(vec![]),
            strategy.clone(),
            turns.clone(),
            initial.clone(),
        )
        .run_path(&log, 391);
        let driver = crate::FrozenDriver {
            seed: 391,
            turn_timestamps: turns.clone(),
            emissions: vec![vec![], vec![]],
        };
        let kernel = crate::KernelRunner::new(strategy, turns, initial.clone())
            .with_forensic_sells()
            .run_path_with_rewriter(&log, &driver, &mut crate::IdentityRewriter);
        let mut outcomes = vec![];
        for result in [full, kernel] {
            assert_eq!(result.portfolio_state.balance, initial.balance);
            let mut observations = BTreeMap::<String, f64>::new();
            let mut reversals = 0;
            for env in result.log.iter() {
                if let Ok(cashflow::CashflowEvent::IncomeObserved {
                    id, amount, facets, ..
                }) = cashflow::codec::decode(env)
                {
                    if id.to_string() == "wash_sale_reversal" {
                        reversals += 1;
                    }
                    *observations.entry(format!("{:?}", facets.tax)).or_default() +=
                        amount.to_f64_lossy();
                }
            }
            assert_eq!(reversals, 1);
            assert!(
                (observations["RealizedLTCGUS"] + 625.).abs() < 1e-8,
                "income: {observations:?}"
            );
            assert!((observations["RealizedSTCGUS"] + 875.).abs() < 1e-8);
            // Opening loss750 remains unfinalized. Subsequent sale of half
            // the 3250-cost pool for1250 realizes another375 of raw loss.
            assert!((observations["RealizedGainCA"] + 1125.).abs() < 1e-8);
            let costs = [f.source, f.recipient]
                .map(|id| result.portfolio_state.current_ca_cost(id).unwrap());
            assert!((costs.iter().sum::<f64>() - 2875.).abs() < 1e-8);
            outcomes.push((observations, costs));
        }
        assert_eq!(outcomes[0], outcomes[1]);
        assert_eq!(f.state, initial); // Path-local execution cannot mutate its seed.
    }

    #[test]
    fn log_initializer_binds_post_execution_custody_before_seeding_history() {
        use domain::{id::EventId, time::Timestamp};
        let (f, mut log) = opening_fixture();
        let at = Timestamp::from_date(date(6, 2));
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        for (id, account) in f.state.accounts() {
            let cost: f64 = account
                .lots_iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum();
            log.append(portfolio::build_account_event(
                &portfolio::AccountEvent::Contributed {
                    id: *id,
                    amount: Currency::from_f64(account.balance() + cost),
                    source: None,
                },
                EventId::new(),
                at,
                actor.clone(),
            ))
            .unwrap();
            for lot in account.lots_iter() {
                let quantity = f
                    .state
                    .pooled_book()
                    .unwrap()
                    .native_position(*id, lot.id)
                    .map(|(_, q)| q)
                    .unwrap_or_else(|_| Decimal::from_f64_retain(lot.quantity).unwrap());
                let sleeve = if lot.asset_class == domain::asset_class::AssetClass::Bond {
                    &account.bond
                } else {
                    &account.equity
                };
                let price = sleeve.purchase_quote(lot.symbol.as_str()).0;
                for event in [
                    portfolio::TradeEvent::Buy {
                        account: *id,
                        symbol: lot.symbol.clone(),
                        lot_id: lot.id,
                        quantity: Quantity::new(quantity),
                        unit_cost: Currency::from_f64(lot.basis.us_per_unit),
                    },
                    portfolio::TradeEvent::OpeningLotBasis {
                        account: *id,
                        lot_id: lot.id,
                        us_per_unit: Currency::from_f64(lot.basis.us_per_unit),
                        ca_per_unit: Currency::from_f64(lot.basis.ca_per_unit),
                        market_unit_price: Currency::from_f64(price),
                        provenance: portfolio::events::OpeningBasisProvenance(
                            "synthetic executed snapshot".into(),
                        ),
                    },
                    portfolio::TradeEvent::OpeningLotAcquisition {
                        account: *id,
                        lot_id: lot.id,
                        purchased_at: lot.purchased_at,
                    },
                ] {
                    log.append(portfolio::build_trade_event(
                        &event,
                        EventId::new(),
                        Timestamp::from_date(lot.acquired_at),
                        actor.clone(),
                    ))
                    .unwrap();
                }
            }
        }
        let purchase_policies = [f.source, f.recipient]
            .into_iter()
            .map(|id| {
                let mut policy = f.state.accounts[&id]
                    .purchase_policy
                    .as_ref()
                    .unwrap()
                    .as_ref()
                    .clone();
                policy
                    .equity
                    .get_mut(&Symbol::new("A"))
                    .unwrap()
                    .opening_price_usd = 12.5;
                (id, policy)
            })
            .collect();
        let input = crate::opening_sales::PooledOpening {
            fund_history: Default::default(),
            canadian_loss_policy: None,
            acquisition_history: Default::default(),
            cash_reserve: None,
            cad_cash: None,
            usd_cash: None,
            cash_growth: BTreeMap::new(),
            book: f.state.pooled_book().unwrap().clone(),
            valuation: f.state.accounting_valuation(),
            purchase_policies,
            purchase_properties: (*f.state.pooled_purchase_properties).clone(),
        };
        let state = crate::opening_sales::initial_state(&log, Some(at.date()), Some(input.clone()))
            .unwrap();
        assert_eq!(state.balance, f.state.balance);
        let cost =
            state.current_ca_cost(f.source).unwrap() + state.current_ca_cost(f.recipient).unwrap();
        assert!((cost - 3250.).abs() < 1e-8);
        let result = crate::MCRunner::with_strategy_from_pooled_log(
            crate::MockSampler::new(vec![]),
            crate::NoStrategy,
            vec![at],
            &log,
            input.clone(),
        )
        .unwrap()
        .run_path(&log, 281);
        assert_eq!(result.portfolio_state.balance, state.balance);
        assert_eq!(result.log.iter().filter(|e| matches!(cashflow::codec::decode(e),
            Ok(cashflow::CashflowEvent::IncomeObserved {id, ..}) if id.to_string() == "wash_sale_reversal")).count(), 1);
        let mut missing = input.clone();
        missing.purchase_properties.remove(&f.source);
        assert!(crate::opening_sales::initial_state(&log, Some(at.date()), Some(missing)).is_err());
        let mut wrong_fx = input.clone();
        wrong_fx.valuation = AccountingValuation::new(Decimal::ONE, Decimal::from(2)).unwrap();
        assert!(
            crate::opening_sales::initial_state(&log, Some(at.date()), Some(wrong_fx)).is_err()
        );
        let mut wrong_owner = input.clone();
        wrong_owner
            .book
            .carry_owner_cost(f.to, MemberId::new())
            .unwrap();
        assert!(
            crate::opening_sales::initial_state(&log, Some(at.date()), Some(wrong_owner)).is_err()
        );
        assert!(crate::opening_sales::initial_state(&log, None, Some(input)).is_err());
    }

    #[test]
    fn spousal_rollover_joins_ca_pools_without_resetting_survivors_us_basis() {
        let mut f = fixture();
        let value = f.state.total_balance();
        let changed = f
            .state
            .roll_over_pooled_accounts(f.from, f.to, date(6, 1), &mut f.accounts, &mut f.book)
            .unwrap();
        assert_eq!(
            changed.into_iter().collect::<BTreeSet<_>>(),
            [f.source, f.sheltered].into()
        );
        assert_eq!(f.state.total_balance(), value);
        for account in [f.source, f.recipient, f.sheltered] {
            assert_eq!(
                f.accounts[&account].tax_attribution,
                TaxAttribution::SoleOwner(f.to)
            );
            assert_eq!(f.accounts[&account].legal_owners, [f.to].into());
        }
        let inherited = &f.state.accounts[&f.source].equity.lots[0];
        let survivor = &f.state.accounts[&f.recipient].equity.lots[0];
        assert_eq!(inherited.basis.us_per_unit, 25.);
        assert_eq!(survivor.basis.us_per_unit, 30.);
        assert_eq!(inherited.basis.ca_per_unit, 20.);
        assert_eq!(survivor.basis.ca_per_unit, 20.);
        assert_eq!(
            f.state.accounts[&f.sheltered].equity.lots[0]
                .basis
                .ca_per_unit,
            7.
        );
        assert_eq!(inherited.purchased_at, Some(date(5, 31)));
        assert!(crate::realization::is_long_term(
            inherited.acquired_at,
            date(6, 1)
        ));
        assert!(!crate::realization::is_long_term(
            survivor.acquired_at,
            date(6, 1)
        ));
        let valuation = AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap();
        let first = f
            .state
            .withdraw_pooled_for_tax(
                f.source,
                Currency::from_f64(2500.),
                date(6, 1),
                valuation,
                &mut f.book,
            )
            .unwrap();
        let second = f
            .state
            .withdraw_pooled_for_tax(
                f.recipient,
                Currency::from_f64(2500.),
                date(6, 1),
                valuation,
                &mut f.book,
            )
            .unwrap();
        assert_eq!(first.equity.sells[0].tax.us_gain, 0.);
        assert_eq!(first.equity.sells[0].tax.ca_gain, 500.);
        assert_eq!(second.equity.sells[0].tax.us_gain, -500.);
        assert_eq!(second.equity.sells[0].tax.ca_gain, 500.);
        assert_eq!(f.state.total_balance(), 500.);
    }

    #[test]
    fn inheritance_preserves_unresolved_canadian_evidence_and_original_taxpayer() {
        use super::super::wash_sale::canadian_window::ClosingCustody;

        for closed_before_death in [false, true] {
            let mut f = fixture();
            // A Canadian loss with a US gain: no active US matching capacity.
            // Canadian eligibility is deliberately not supplied by this test.
            f.state
                .accounts
                .get_mut(&f.source)
                .unwrap()
                .equity
                .set_value(500.);
            f.state.accounts.get_mut(&f.source).unwrap().equity.lots[0]
                .basis
                .us_per_unit = 1.;
            f.state.recompute_aggregate_cache();
            f.state.install_pooled_book(f.book).unwrap();
            f.state.begin_canadian_window_finalization().unwrap();
            f.state
                .close_canadian_windows_before_turn(date(6, 1))
                .unwrap();
            let sold = f
                .state
                .withdraw_bound_for_tax(f.source, Currency::from_f64(50.), date(6, 1))
                .unwrap();
            let sale = &sold.equity.sells[0];
            assert!(sale.tax.us_gain > 0. && sale.tax.ca_gain < 0.);
            let transaction = sale.acb_transaction.unwrap();
            let death = if closed_before_death {
                date(7, 2)
            } else {
                date(6, 2)
            };
            f.state.close_canadian_windows_before_turn(death).unwrap();
            let unresolved = f.state.canadian_finalization_status();
            assert_eq!(
                unresolved.open_sale_windows + unresolved.closed_unresolved_sales,
                1
            );
            let value = f.state.total_balance();
            f.state
                .roll_over_bound_accounts(f.from, f.to, death, &mut f.accounts)
                .unwrap();
            assert_eq!(f.state.total_balance(), value);
            assert_eq!(f.state.canadian_finalization_status(), unresolved);
            assert_eq!(
                f.state.pooled_book().unwrap().tax_owner(f.source).unwrap(),
                f.to
            );
            // Restart neither drops the queue nor rewrites its historical owner.
            let archived = serde_json::to_value(f.state.archive().unwrap()).unwrap();
            let restored: crate::portfolio_state::archive::Archive =
                serde_json::from_value(archived).unwrap();
            f.state = restored.restore(None).unwrap();
            f.state
                .close_canadian_windows_before_turn(date(7, 3))
                .unwrap();
            let pending: Vec<_> = f.state.pending_canadian_finalizations().collect();
            assert_eq!(pending.len(), 1);
            assert_eq!(pending[0].member, f.from);
            assert_eq!(pending[0].source_sale.acb_transaction, Some(transaction));
            if closed_before_death {
                assert!(matches!(
                    pending[0].closing_custody,
                    ClosingCustody::Observed(_)
                ));
            } else {
                assert_eq!(pending[0].closing_custody, ClosingCustody::OwnerChanged);
            }
            let recorded = pending[0]
                .accounted_sale(f.state.pooled_book().unwrap())
                .unwrap();
            assert_eq!(recorded.member, f.from);
            assert!(recorded.gain.amount() < Decimal::ZERO);
            assert_eq!(
                f.state
                    .canadian_finalization_blocker(None)
                    .unwrap()
                    .unwrap()
                    .reason,
                "no_bound_policy"
            );
            assert_eq!(f.state.canadian_finalization_records().count(), 0);
            assert!(f.state.take_acquisition_reversals().is_empty());
            f.state.archive().unwrap();
        }
    }

    #[test]
    fn inherited_us_loss_retains_explicit_treatment_and_never_matches_survivor_purchase() {
        use super::super::purchases::{Instrument, PurchasePolicy};
        use domain::asset_class::AssetClass;
        for (assume_death_closure, prior_purchase) in
            [(false, false), (true, false), (false, true), (true, true)]
        {
            let mut f = fixture();
            f.state.accounts.get_mut(&f.source).unwrap().equity.lots[0]
                .basis
                .us_per_unit = 40.;
            f.state.install_pooled_book(f.book).unwrap();
            f.state.begin_canadian_window_finalization().unwrap();
            f.state.begin_household_us_matching().unwrap();
            f.state
                .bind_us_replacement_household(&super::super::wash_sale::spousal::test_household(
                    f.from,
                    f.to,
                    date(1, 1),
                    None,
                ))
                .unwrap();
            if assume_death_closure {
                f.state
                    .assume_us_loss_windows_end_at_spousal_death()
                    .unwrap();
            }
            f.state
                .close_canadian_windows_before_turn(date(6, 1))
                .unwrap();
            let receipt = f
                .state
                .withdraw_bound_for_tax(f.source, Currency::from_f64(250.), date(6, 1))
                .unwrap();
            assert_eq!(receipt.equity.sells[0].tax.us_gain, -150.);
            let policy = PurchasePolicy {
                equity: [(
                    Symbol::new("A"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 25.,
                    },
                )]
                .into(),
                bond: [(
                    Symbol::new("BND"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 1.,
                    },
                )]
                .into(),
            };
            if prior_purchase {
                f.state
                    .install_purchase_policies(&[(f.recipient, policy.clone())].into())
                    .unwrap();
                let purchase = crate::realization::pooled::Purchase {
                    asset: AssetClass::Equity,
                    amount: 100.,
                    at: date(6, 1),
                    valuation: f.state.accounting_valuation(),
                    bindings: [(
                        Symbol::new("A"),
                        tax::ca::acb_book::PropertyBinding {
                            account: f.recipient,
                            lot: LotId::new(),
                            property: "declared-A".into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                };
                f.state
                    .with_pooled_book(|state, book| {
                        state.credit_pooled_purchase(f.recipient, purchase, book)
                    })
                    .unwrap();
                let reversals = f.state.take_acquisition_reversals();
                assert_eq!(reversals.len(), 1);
                assert_eq!(reversals[0].member, f.from);
                assert_eq!(reversals[0].source_at, Some(date(6, 1)));
                assert_eq!(reversals[0].amount, 60.);
            }
            let before = f.state.total_balance();
            f.state
                .close_canadian_windows_before_turn(date(6, 2))
                .unwrap();
            f.state
                .roll_over_bound_accounts(f.from, f.to, date(6, 2), &mut f.accounts)
                .unwrap();
            assert_eq!(f.state.total_balance(), before);
            assert_eq!(
                serde_json::to_value(f.state.archive().unwrap()).unwrap()["replacement_journal"]["spousal_scope"]
                    [0]["ended_at"],
                "2026-06-02"
            );
            assert!(
                f.state
                    .assume_us_loss_windows_end_at_spousal_death()
                    .is_err()
            );
            let records = |state: &PortfolioState| {
                if assume_death_closure {
                    assert!(state.unresolved_inherited_losses().is_empty());
                    assert!(
                        state
                            .us_replacement_status()
                            .assumptions_used
                            .contains(crate::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION)
                    );
                    state.closed_inherited_losses().to_vec()
                } else {
                    assert!(state.closed_inherited_losses().is_empty());
                    assert!(
                        !state
                            .us_replacement_status()
                            .assumptions_used
                            .contains(crate::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION)
                    );
                    state.unresolved_inherited_losses().to_vec()
                }
            };
            let unresolved = records(&f.state);
            assert_eq!(unresolved.len(), 1);
            assert_eq!(unresolved[0].seller, f.from);
            assert_eq!(unresolved[0].heir, f.to);
            assert_eq!(unresolved[0].source, receipt.equity.sells[0]);
            assert_eq!(
                unresolved[0].unmatched_us_shares,
                if prior_purchase { 6. } else { 10. }
            );
            assert_eq!(
                unresolved[0].unmatched_loss_nominal_usd,
                Currency::from_f64(if prior_purchase { 90. } else { 150. })
            );
            f.state
                .install_purchase_policies(&[(f.source, policy)].into())
                .unwrap();
            f.state
                .close_canadian_windows_before_turn(date(6, 3))
                .unwrap();
            let purchase = crate::realization::pooled::Purchase {
                asset: AssetClass::Equity,
                amount: 250.,
                at: date(6, 3),
                valuation: f.state.accounting_valuation(),
                bindings: [(
                    Symbol::new("A"),
                    tax::ca::acb_book::PropertyBinding {
                        account: f.source,
                        lot: LotId::new(),
                        property: "declared-A".into(),
                        shares_per_native_unit: Decimal::ONE,
                    },
                )]
                .into(),
            };
            let acquired = f
                .state
                .with_pooled_book(|state, book| {
                    state.credit_pooled_purchase(f.source, purchase, book)
                })
                .unwrap();
            assert_eq!(f.state.total_balance(), before + 250.);
            let bought = f.state.accounts[&f.source]
                .equity
                .lots
                .iter()
                .find(|l| l.id == acquired[0].lot_id)
                .unwrap();
            assert_eq!(bought.basis.us_per_unit, 25.);
            assert!(f.state.take_acquisition_reversals().is_empty());
            assert_eq!(records(&f.state), unresolved);
            // Calendar expiry cannot turn unknown treatment into a cleared audit.
            f.state.replacement_journal.prune(date(8, 1));
            f.state
                .close_canadian_windows_before_turn(date(8, 1))
                .unwrap();
            let archive = serde_json::to_value(f.state.archive().unwrap()).unwrap();
            let restored: crate::portfolio_state::archive::Archive =
                serde_json::from_value(archive.clone()).unwrap();
            assert_eq!(records(&restored.restore(None).unwrap()), unresolved);
            let key = if assume_death_closure {
                "closed_inherited_losses"
            } else {
                "inherited_losses"
            };
            if assume_death_closure {
                for field in [
                    "spousal_death_loss_convention",
                    "spousal_scope",
                    "us_assumptions",
                ] {
                    let mut corrupted = archive.clone();
                    corrupted["replacement_journal"]
                        .as_object_mut()
                        .unwrap()
                        .remove(field);
                    let invalid: crate::portfolio_state::archive::Archive =
                        serde_json::from_value(corrupted).unwrap();
                    assert!(invalid.restore(None).is_err(), "missing {field}");
                }
            }
            let mut corrupt = archive;
            let record = &mut corrupt["replacement_journal"][key][0];
            record["seller"] = record["heir"].clone();
            let invalid: crate::portfolio_state::archive::Archive =
                serde_json::from_value(corrupt).unwrap();
            assert!(invalid.restore(None).is_err());
        }
    }

    #[test]
    fn incompatible_structure_or_pending_loss_window_cannot_partially_inherit() {
        for pending_loss in [false, true] {
            let mut f = fixture();
            if pending_loss {
                let lot = f.state.accounts[&f.source].equity.lots[0].clone();
                f.state.record_sales(
                    f.source,
                    f.from,
                    &[crate::realization::SellLine {
                        lot_id: lot.id,
                        exact_quantity: None,
                        acb_transaction: None,
                        quantity: 1.,
                        unit_proceeds: 5.,
                        tax: crate::realization::SoldLotTax {
                            symbol: lot.symbol,
                            acquired_at: date(1, 1),
                            purchased_at: Some(date(1, 1)),
                            us_short_term_loss_as_long_term: 0.,
                            us_facet: cashflow::TaxFacet::RealizedSTCGUS,
                            us_gain: -5.,
                            ca_gain: -5.,
                        },
                    }],
                    date(5, 31),
                    AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
                );
            } else {
                f.accounts.get_mut(&f.recipient).unwrap().currency = CurrencyFacet::Cad;
            }
            let before = f.state.clone();
            let structure = f.accounts.clone();
            let bases = f.book.rebase_holdings(&f.holdings).unwrap();
            assert!(
                f.state
                    .roll_over_pooled_accounts(
                        f.from,
                        f.to,
                        date(6, 1),
                        &mut f.accounts,
                        &mut f.book
                    )
                    .is_err()
            );
            assert_eq!(f.state, before);
            assert_eq!(f.accounts, structure);
            assert_eq!(f.book.rebase_holdings(&f.holdings).unwrap(), bases);
            assert_eq!(f.book.tax_owner(f.source).unwrap(), f.from);
            if pending_loss {
                // Expired loss windows can be pruned by the same journal policy.
                f.state
                    .roll_over_pooled_accounts(
                        f.from,
                        f.to,
                        date(7, 2),
                        &mut f.accounts,
                        &mut f.book,
                    )
                    .unwrap();
            }
        }
    }
}

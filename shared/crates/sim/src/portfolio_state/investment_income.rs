//! Distribution accounting for a real-return bond sleeve. The market supplies
//! cash income separately from total return: price appreciation is never
//! inferred to be interest. Values and receipts are in the simulation's real
//! numeraire; nominal acquisition basis is re-expressed at each growth step.
//!
//! This supports ordinary cash distributions, not TIPS principal accretion.
//! Inflation-indexed debt needs its own OID/deflation ledger and cannot opt in
//! merely by providing its total return as a distribution yield.
use super::{PortfolioState, RuntimeAccount};
use crate::foreign_dividend::{AccountDividendTax, account_tax};
use domain::{AccountType, asset_class::AssetClass, id::AccountId, time::Date};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InvestmentIncomeReceipt {
    pub account: AccountId,
    pub gross_usd: f64,
    /// Current taxable cash must have a character; sheltered reinvestments
    /// make no claim about qualified dividends or capital distributions.
    pub kind: Option<crate::account_market::IncomeKind>,
    pub tax: AccountDividendTax,
    /// Source-state prices, retained even if a later operation advances the book.
    pub valuation: cashflow::accounting::AccountingValuation,
}

/// The core sampled month. Routed funds override their own account/sleeve only.
#[derive(Clone, Copy, Debug)]
pub struct MarketMonth {
    pub stocks: f64,
    pub bonds: f64,
    pub inflation: f64,
    pub bond_income: f64,
    /// Present only for a declared bill-price leg, before USD deflation.
    /// Account-specific funds override the core proxy and retain price risk.
    pub bill_nominal_price_return: Option<f64>,
    pub at: Date,
}

impl PortfolioState {
    /// Change units, not nominal cost: a $100 nominal basis at P=1.1 is
    /// $90.91 in today's purchasing-power units. Apply before growth, after
    /// opening cash settlement, so freshly acquired lots share the convention.
    /// No value, quantity, owner, access rule or acquisition date changes.
    pub(super) fn reexpress_basis(&mut self, inflation: f64) {
        let factor = 1. + inflation;
        assert!(
            factor.is_finite() && factor > 0.,
            "invalid price-level change"
        );
        self.basis_price_level.advance(inflation);
        for account in self.accounts.values_mut() {
            for lot in account.equity.lots.iter_mut().chain(&mut account.bond.lots) {
                lot.basis.us_per_unit /= factor;
                lot.basis.ca_per_unit /= factor;
                if let Some(history) = &mut lot.fund_history {
                    history.capital_per_unit /= factor;
                }
            }
        }
        self.replacement_journal.reexpress(factor);
    }

    /// Total-return growth followed by an ex-distribution price adjustment and
    /// same-account reinvestment. `bond_income` is cash income divided by the
    /// end-of-period *cum-distribution* bond value, not an annual yield.
    /// For a rolling bill: i_nominal / (1 + i_nominal).
    /// Credited pensions use their saved contract and receive no market coupon.
    pub fn grow_with_bond_income(
        &mut self,
        stocks: f64,
        bonds: f64,
        inflation: f64,
        annual_credits: &BTreeMap<AccountId, f64>,
        bond_income: f64,
        at: Date,
    ) {
        self.grow_with_market_income(
            MarketMonth {
                stocks,
                bonds,
                inflation,
                bill_nominal_price_return: None,
                bond_income,
                at,
            },
            annual_credits,
            &BTreeMap::new(),
        );
    }

    /// One growth/distribution implementation for core bills, account-specific
    /// bond funds and whole reinvesting retirement funds. Cash is already in
    /// total return: remove it from price and mint equal new-basis units once.
    pub fn grow_with_market_income(
        &mut self,
        month: MarketMonth,
        annual_credits: &BTreeMap<AccountId, f64>,
        markets: &BTreeMap<AccountId, crate::account_market::Observation>,
    ) {
        if self.bound_accounting() {
            self.try_grow_bound_market_income(month, annual_credits, markets)
                .expect("pooled market income");
        } else {
            self.grow_with_market_income_staged(month, annual_credits, markets)
                .expect("native market income");
        }
    }

    pub fn try_grow_bound_market_income(
        &mut self,
        month: MarketMonth,
        annual_credits: &BTreeMap<AccountId, f64>,
        markets: &BTreeMap<AccountId, crate::account_market::Observation>,
    ) -> Result<(), &'static str> {
        self.staged_transaction(|state| {
            state.grow_with_market_income_staged(month, annual_credits, markets)
        })
    }

    fn grow_with_market_income_staged(
        &mut self,
        month: MarketMonth,
        annual_credits: &BTreeMap<AccountId, f64>,
        markets: &BTreeMap<AccountId, crate::account_market::Observation>,
    ) -> Result<(), &'static str> {
        use crate::account_market::{IncomeKind, Observation};
        assert!(
            month.bond_income.is_finite() && (0. ..1.).contains(&month.bond_income),
            "invalid bond distribution fraction"
        );
        assert!(
            self.investment_income.is_empty(),
            "unconsumed investment income"
        );
        let bill_quotes: BTreeMap<_, _> = self
            .accounts
            .iter()
            .map(|(id, a)| (*id, (a.bond.common_quote(), a.bond.unheld_quotes.clone())))
            .collect();
        self.grow_account_markets(
            month.stocks,
            month.bonds,
            month.inflation,
            annual_credits,
            markets,
        );
        let valuation = self.accounting_valuation();
        let fx = self.tax_cad_to_usd();
        let mut accounting = super::accounting_flow::FlowAccounting {
            at: month.at,
            valuation,
            journal: &mut self.replacement_journal,
            books: &self.proved,
            // The month's growth is part of its fold: the distributions it
            // reinvests come after the fold's sales.
            defer_purchases: true,
            cash_book: self.usd_cash_book.as_mut(),
            cad_cash_book: self.cad_cash_book.as_mut(),
        };
        let account_ids: Vec<_> = self.accounts.keys().copied().collect();
        for id in &account_ids {
            let account = self.accounts.get_mut(id).unwrap();
            if account.overlay_managed
                || annual_credits.contains_key(id)
                || matches!(
                    account.account_type,
                    AccountType::Cash | AccountType::Ucrp | AccountType::InsuranceCashValue
                )
            {
                continue;
            }
            let (fraction, kind, whole, capital_fraction, capital_tax) = match markets.get(id) {
                Some(Observation::Bond {
                    cash_fraction,
                    income,
                    capital_fraction,
                    capital_distributions,
                    ..
                }) => (
                    *cash_fraction,
                    *income,
                    false,
                    *capital_fraction,
                    *capital_distributions,
                ),
                Some(Observation::Reinvesting { cash_fraction, .. }) => (
                    *cash_fraction,
                    IncomeKind::OrdinaryDividendUs,
                    true,
                    0.,
                    None,
                ),
                Some(Observation::ReinvestingBond { cash_fraction, .. }) => (
                    *cash_fraction,
                    IncomeKind::OrdinaryDividendUs,
                    false,
                    0.,
                    None,
                ),
                None => (month.bond_income, IncomeKind::Interest, false, 0., None),
            };
            // Attribute capital cash to the shares that earned it, before
            // the reinvestment can create new shares. Fund history uses the
            // same real USD units as the US basis and sale receipts.
            if capital_tax
                == Some(crate::account_market::CapitalDistributionTax::UsRicLongTermCaForeignIncome)
                && account_tax(account.account_type).is_some_and(AccountDividendTax::taxed)
            {
                let quote = account.bond.common_quote();
                let usd = match account.currency {
                    domain::currency::CurrencyFacet::Usd => 1.,
                    domain::currency::CurrencyFacet::Cad => fx,
                };
                for lot in &mut account.bond.lots {
                    let history = lot.fund_history.get_or_insert_with(|| {
                        tax::us::fund_loss::CashCapitalHistory::new(month.at)
                    });
                    history.record_modeled_period(
                        month.at,
                        quote * lot.price_weight * capital_fraction * usd,
                    )?;
                }
            }
            let capital_cash = account.bond.value() * capital_fraction;
            let bond_cash = account.bond.value() * fraction;
            let equity_cash = if whole {
                account.equity.value() * fraction
            } else {
                0.
            };
            let gross = bond_cash + equity_cash;
            account.bond.advance_unheld_quotes(1. - fraction);
            if whole {
                account.equity.advance_unheld_quotes(1. - fraction);
            }
            let bond_quote = if markets.contains_key(id) {
                account.bond.common_quote() * (1. - fraction)
            } else if let Some(nominal_price_return) = month.bill_nominal_price_return {
                if !nominal_price_return.is_finite()
                    || nominal_price_return <= -1.
                    || nominal_price_return > 0.
                {
                    return Err("invalid bill nominal price leg");
                }
                let (old_quote, unheld) = &bill_quotes[id];
                for (symbol, price) in unheld {
                    account.bond.unheld_quotes.insert(
                        symbol.clone(),
                        price * (1. + nominal_price_return) / (1. + month.inflation),
                    );
                }
                old_quote * (1. + nominal_price_return) / (1. + month.inflation)
            } else {
                account.bond.common_quote() * (1. - fraction)
            };
            if gross == 0. {
                if account.bond.pricing_units() > 0. {
                    account.bond.retain_source_quote(bond_quote)?;
                }
                continue;
            }
            let tax = account_tax(account.account_type)
                .expect("unsupported account investment income tax treatment");
            let rate = match account.currency {
                domain::currency::CurrencyFacet::Usd => 1.,
                domain::currency::CurrencyFacet::Cad => fx,
            };
            // Capture both sleeve amounts before either reinvestment changes
            // the account. Total wealth and the look-through mix are conserved.
            account.bond.set_value(account.bond.value() - bond_cash);
            if account.bond.pricing_units() > 0. {
                account.bond.retain_source_quote(bond_quote)?;
            }
            accounting.distribution(*id, &mut self.accounts, bond_cash, AssetClass::Bond)?;
            if equity_cash > 0. {
                let account = self.accounts.get_mut(id).unwrap();
                let equity_quote = account.equity.common_quote() * (1. - fraction);
                account
                    .equity
                    .set_value(account.equity.value() - equity_cash);
                if account.equity.pricing_units() > 0. {
                    account.equity.retain_source_quote(equity_quote)?;
                }
                accounting.distribution(
                    *id,
                    &mut self.accounts,
                    equity_cash,
                    AssetClass::Equity,
                )?;
            }
            let taxable_capital = if tax.taxed() { capital_cash } else { 0. };
            if gross > taxable_capital {
                self.investment_income.push(InvestmentIncomeReceipt {
                    account: *id,
                    gross_usd: (gross - taxable_capital) * rate,
                    kind: tax.taxed().then_some(kind),
                    tax,
                    valuation,
                });
            }
            if taxable_capital > 0. {
                self.investment_income.push(InvestmentIncomeReceipt {
                    account: *id,
                    gross_usd: taxable_capital * rate,
                    kind: Some(
                        capital_tax
                            .expect("unclassified taxable fund capital distribution")
                            .income_kind(),
                    ),
                    tax,
                    valuation,
                });
            }
        }
        self.recompute_aggregate_cache();
        Ok(())
    }

    pub fn take_investment_income(&mut self) -> Vec<InvestmentIncomeReceipt> {
        std::mem::take(&mut self.investment_income)
    }

    /// Price level at which the current nominal acquisition basis is expressed
    /// in real units. Opening and pre-growth realizations use this state, not
    /// the future end-of-month level already emitted by the market sampler.
    pub fn basis_price_level(&self) -> f64 {
        self.basis_price_level.value()
    }

    /// Valuation of this accounting state, not the market sampler's future row.
    pub fn accounting_valuation(&self) -> cashflow::accounting::AccountingValuation {
        cashflow::accounting::AccountingValuation::new(
            rust_decimal::Decimal::from_f64_retain(self.basis_price_level()).unwrap(),
            rust_decimal::Decimal::from_f64_retain(self.tax_cad_to_usd()).unwrap(),
        )
        .expect("portfolio accounting prices must be positive")
    }
}

impl RuntimeAccount {
    pub(super) fn reinvest_distribution(
        &mut self,
        native: f64,
        at: Date,
        fx: f64,
        account: AccountId,
        asset: AssetClass,
    ) -> Vec<domain::id::LotId> {
        use std::hash::{DefaultHasher, Hash, Hasher};
        if self.purchase_policy.is_some() {
            let source = match asset {
                AssetClass::Equity => "equity-dividend",
                AssetClass::Bond => "bond-interest",
                _ => panic!("unsupported distribution asset"),
            };
            return self.purchase_named(asset, native, at, fx, |symbol, sleeve, dollars| {
                super::purchases::purchase_identity(account, at, source, symbol, sleeve, dollars)
            });
        }
        let (sleeve, symbol, source) = match asset {
            AssetClass::Equity => (&mut self.equity, "SYNTH_STOCKS", "equity-dividend"),
            AssetClass::Bond => (&mut self.bond, "SYNTH_BONDS", "bond-interest"),
            _ => panic!("unsupported distribution asset"),
        };
        let before = sleeve.lots.len();
        let hash = |half: u8| {
            let mut h = DefaultHasher::new();
            (half, account, at, source, before, native.to_bits()).hash(&mut h);
            h.finish()
        };
        sleeve.credit_minting_lot(native, at, asset, symbol, fx);
        if let Some(lot) = sleeve.lots.get_mut(before) {
            lot.id = domain::id::LotId::from_path_local(hash(0), hash(1));
            if self.currency == domain::currency::CurrencyFacet::Cad {
                lot.basis.us_per_unit *= fx;
                lot.basis.ca_per_unit *= fx;
            }
            return vec![lot.id];
        }
        vec![]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::realization::realize_taxable_withdrawal_at_fx;
    use cashflow::TaxFacet;
    use rust_decimal::prelude::ToPrimitive;

    fn date(month: u32) -> Date {
        Date::from_ymd(2026, month, 1).unwrap()
    }
    fn step(
        book: &mut PortfolioState,
        nominal: f64,
        inflation: f64,
        month: u32,
    ) -> Vec<InvestmentIncomeReceipt> {
        book.grow_with_market_income(
            MarketMonth {
                stocks: 0.,
                bonds: (1. + nominal) / (1. + inflation) - 1.,
                inflation,
                bond_income: nominal.max(0.) / (1. + nominal),
                bill_nominal_price_return: Some(nominal.min(0.)),
                at: date(month),
            },
            &BTreeMap::new(),
            &BTreeMap::new(),
        );
        book.take_investment_income()
    }
    fn us_gain(book: &PortfolioState, id: AccountId, month: u32) -> f64 {
        let sleeve = &book.accounts[&id].bond;
        realize_taxable_withdrawal_at_fx(sleeve, sleeve.value(), date(month), book.tax_cad_to_usd())
            .income
            .iter()
            .filter(|l| matches!(l.facet, TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS))
            .map(|l| l.amount)
            .sum()
    }

    #[test]
    fn ric_loss_uses_earned_cash_before_drip_and_survives_inflation_and_archive() {
        for payout_month in [1, 2] {
            use crate::account_market::{CapitalDistributionTax, IncomeKind, Observation};
            use crate::realization::{LotDecrement, realize_selected_lots_at_fx};
            let mut book = PortfolioState::new(0., 0.);
            let id = *book.account_ids().next().unwrap();
            book.accounts.get_mut(&id).unwrap().bond.credit_minting_lot(
                1000.,
                date(1),
                AssetClass::Bond,
                "SYNTH_BONDS",
                1.,
            );
            book.recompute_aggregate_cache();
            let original = book.accounts[&id].bond.lots[0].id;
            let routes = |capital| {
                BTreeMap::from([(
                    id,
                    Observation::Bond {
                        real_return: -0.1,
                        cash_fraction: capital,
                        capital_fraction: capital,
                        income: IncomeKind::OrdinaryDividendUs,
                        capital_distributions: Some(
                            CapitalDistributionTax::UsRicLongTermCaForeignIncome,
                        ),
                    },
                )])
            };
            book.grow_with_market_income(
                MarketMonth {
                    stocks: 0.,
                    bonds: 0.,
                    inflation: 0.,
                    bond_income: 0.,
                    bill_nominal_price_return: None,
                    at: date(payout_month),
                },
                &BTreeMap::new(),
                &routes(0.02),
            );
            let cash = book.take_investment_income();
            assert_eq!(cash.len(), 1);
            assert!((cash[0].gross_usd - 18.).abs() < 1e-10);
            let lots = &book.accounts[&id].bond.lots;
            assert_eq!(lots.len(), 2);
            // $18 over ten $100 shares.
            assert!((lots[0].fund_history.as_ref().unwrap().capital_per_unit - 1.8).abs() < 1e-12);
            // Newly reinvested shares did not earn the payout that bought them.
            assert_eq!(lots[1].fund_history.as_ref().unwrap().capital_per_unit, 0.);
            let quantity = lots[0].quantity;
            book.reexpress_basis(0.1);
            let sleeve = &mut book.accounts.get_mut(&id).unwrap().bond;
            sleeve.set_value(sleeve.value() / 1.1);
            book.recompute_aggregate_cache();
            let saved = serde_json::to_vec(&book.archive().unwrap()).unwrap();
            let restored = serde_json::from_slice::<super::super::archive::Archive>(&saved)
                .unwrap()
                .restore(None)
                .unwrap();
            assert_eq!(book, restored);
            let sale = realize_selected_lots_at_fx(
                &restored.accounts[&id].bond,
                &[LotDecrement {
                    lot_id: original,
                    shares: quantity / 2.,
                }],
                date(3),
                1.,
            )
            .unwrap();
            let tax = &sale.sells[0].tax;
            assert_eq!(tax.us_facet, TaxFacet::RealizedSTCGUS);
            assert!((tax.us_short_term_loss_as_long_term * 1.1 - 9.).abs() < 1e-10);
            assert!((tax.us_gain * 1.1 + 59.).abs() < 1e-10);
            let [long, short] = tax.us_income();
            assert!((long.amount * 1.1 + 9.).abs() < 1e-10);
            assert!((short.amount * 1.1 + 50.).abs() < 1e-10);
            assert_eq!(book.accounts[&id].bond.lots[0].quantity, quantity);
        }
    }

    #[test]
    fn ric_young_opening_lot_with_missing_history_cannot_be_sold_as_verified_zero() {
        use crate::account_market::{CapitalDistributionTax, IncomeKind, Observation};
        use crate::realization::{LotDecrement, realize_selected_lots_at_fx};
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let lot = &mut book.accounts.get_mut(&id).unwrap().bond.lots[0];
        lot.acquired_at = date(1);
        lot.purchased_at = Some(date(1));
        assert!(lot.fund_history.is_none());
        let sold = LotDecrement {
            lot_id: lot.id,
            shares: lot.quantity,
        };
        book.grow_with_market_income(
            MarketMonth {
                stocks: 0.,
                bonds: 0.,
                inflation: 0.,
                bond_income: 0.,
                bill_nominal_price_return: None,
                at: date(2),
            },
            &BTreeMap::new(),
            &BTreeMap::from([(
                id,
                Observation::Bond {
                    real_return: -0.1,
                    cash_fraction: 0.,
                    capital_fraction: 0.,
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_distributions: Some(
                        CapitalDistributionTax::UsRicLongTermCaForeignIncome,
                    ),
                },
            )]),
        );
        assert_eq!(
            realize_selected_lots_at_fx(&book.accounts[&id].bond, &[sold], date(3), 1.)
                .unwrap_err(),
            "RIC loss requires pre-simulation distribution history"
        );
    }

    #[test]
    fn fund_history_is_not_erased_by_compaction_or_inheritance() {
        let mut book = PortfolioState::new(0., 0.);
        let id = *book.account_ids().next().unwrap();
        for _ in 0..2 {
            book.accounts.get_mut(&id).unwrap().bond.credit_minting_lot(
                500.,
                date(1),
                AssetClass::Bond,
                "SYNTH_BONDS",
                1.,
            );
        }
        book.recompute_aggregate_cache();
        let lots = &mut book.accounts.get_mut(&id).unwrap().bond.lots;
        lots[0]
            .fund_history
            .as_mut()
            .unwrap()
            .record(date(2), 0.02)
            .unwrap();
        lots[1]
            .fund_history
            .as_mut()
            .unwrap()
            .record(date(2), 0.01)
            .unwrap();
        let histories: Vec<_> = lots.iter().map(|l| l.fund_history.clone()).collect();
        book.coalesce_long_term_lots(date(3));
        assert_eq!(book.accounts[&id].bond.lots.len(), 2);
        book.step_up_us_basis(&id, 1.0, date(3));
        assert_eq!(
            book.accounts[&id]
                .bond
                .lots
                .iter()
                .map(|l| l.fund_history.clone())
                .collect::<Vec<_>>(),
            histories
        );
        for lot in &book.accounts[&id].bond.lots {
            assert!(crate::realization::is_long_term(lot.acquired_at, date(3)));
            assert_eq!(lot.purchased_at, Some(date(1)));
        }
        // Equal histories permit the ordinary compactor again; no price,
        // quantity, or acquisition rule was replaced by a fund-specific one.
        let lots = &mut book.accounts.get_mut(&id).unwrap().bond.lots;
        lots[1].fund_history = lots[0].fund_history.clone();
        book.coalesce_long_term_lots(date(3));
        assert_eq!(book.accounts[&id].bond.lots.len(), 1);
        // $1,000 of synthetic shares at $100 a share.
        assert_eq!(book.accounts[&id].bond.lots[0].quantity, 10.);
    }

    #[test]
    fn source_price_level_tracks_growth_and_stays_with_the_receipt() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        assert_eq!(book.basis_price_level(), 1.); // opening/pre-growth state
        let first = step(&mut book, 0.04, 0.10, 1)[0];
        assert_eq!(first.valuation.usd_price_level().to_f64().unwrap(), 1.1);
        assert!(
            (first.gross_usd * first.valuation.usd_price_level().to_f64().unwrap() - 40.).abs()
                < 1e-10
        );
        assert_eq!(book.clone_without_lots().basis_price_level(), 1.1);
        let second = step(&mut book, 0.02, -0.20, 2)[0];
        assert_eq!(book.basis_price_level(), 1.1 * 0.8);
        assert_eq!(
            second.valuation.usd_price_level(),
            rust_decimal::Decimal::from_f64_retain(book.basis_price_level()).unwrap()
        );
        assert_eq!(first.valuation.usd_price_level().to_f64().unwrap(), 1.1); // no retrospective revaluation
        assert!(
            (second.gross_usd * second.valuation.usd_price_level().to_f64().unwrap() - 20.8).abs()
                < 1e-10
        );
        assert!(us_gain(&book, id, 2).abs() < 1e-8);
    }

    #[test]
    fn bill_interest_is_nominal_yield_in_real_units_not_real_total_return() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let receipt = step(&mut book, 0.04, 0.10, 1)[0];
        // Negative real return still earns positive taxable nominal interest.
        assert!((book.total_balance() - 1040. / 1.1).abs() < 1e-9);
        assert!((receipt.gross_usd - 40. / 1.1).abs() < 1e-9);
        assert_eq!(receipt.tax, AccountDividendTax::Current);
        assert!(us_gain(&book, id, 1).abs() < 1e-9);
        assert!(book.take_investment_income().is_empty());
    }

    #[test]
    fn par_bill_reinvestment_cannot_create_us_loss_candidates() {
        for nominal in [0., 0.01] {
            let mut book = PortfolioState::new(1000., 0.);
            let id = *book.account_ids().next().unwrap();
            for month in 1..=12 {
                let inflation = if month % 2 == 0 { -0.02 } else { 0.03 };
                step(&mut book, nominal, inflation, month);
                let sleeve = &book.accounts[&id].bond;
                let receipt = realize_taxable_withdrawal_at_fx(
                    sleeve,
                    sleeve.value() * 0.1,
                    date(month),
                    book.tax_cad_to_usd(),
                );
                assert!(!receipt.sells.is_empty());
                // At $100 a share the basis and the price differ in the last
                // bit; a loss that rounds to no cent is no loss.
                for sale in receipt.sells {
                    assert!(
                        sale.tax.us_gain.abs() < 1e-9,
                        "month {month}, coupon {nominal}: {}",
                        sale.tax.us_gain
                    );
                }
            }
        }
    }

    #[test]
    fn declared_bill_price_loss_remains_a_real_loss() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        step(&mut book, -1e-9, 0.03, 1);
        let gain = us_gain(&book, id, 1);
        assert!(gain < 0.);
        assert!((gain + 1e-6 / 1.03).abs() < 1e-12);
    }

    #[test]
    fn repeated_reinvestment_does_not_tax_interest_twice_on_sale() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        for month in 1..=12 {
            // Alternate inflation/deflation while nominal bills pay interest.
            let inflation = if month % 2 == 0 { -0.02 } else { 0.03 };
            let before = book.total_balance();
            let receipt = step(&mut book, 0.01, inflation, month)[0];
            assert!((receipt.gross_usd - before * 0.01 / (1. + inflation)).abs() < 1e-8);
            assert!(us_gain(&book, id, month).abs() < 1e-8);
        }
    }

    #[test]
    fn zero_coupon_preserves_nominal_basis_without_phantom_real_loss() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        assert!(step(&mut book, 0., 0.1, 1).is_empty());
        assert!((book.total_balance() - 1000. / 1.1).abs() < 1e-8);
        assert!(us_gain(&book, id, 1).abs() < 1e-8);
    }

    #[test]
    fn original_embedded_gain_survives_interest_and_unit_change() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        for lot in &mut book.accounts.get_mut(&id).unwrap().bond.lots {
            lot.basis.us_per_unit *= 0.6;
        }
        step(&mut book, 0.04, 0.1, 1);
        assert!((us_gain(&book, id, 1) - 400. / 1.1).abs() < 1e-8);
    }

    #[test]
    fn negative_price_return_is_not_fabricated_as_negative_cash_interest() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        book.grow_with_bond_income(0., 0.99 / 1.03 - 1., 0.03, &BTreeMap::new(), 0., date(1));
        assert!(book.take_investment_income().is_empty());
        assert!((us_gain(&book, id, 1) - (-10. / 1.03)).abs() < 1e-8);
    }

    #[test]
    fn retirement_interest_stays_inside_wrapper_and_cannot_fill_buffer() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        book.accounts.get_mut(&id).unwrap().account_type = AccountType::RothIra;
        book.set_funding_policy(super::super::funding::FundingPolicy::UnrestrictedOnly);
        book.install_cash_buffer(500., domain::currency::CurrencyFacet::Usd);
        let buffer = book.cash_buffer().unwrap().account_id;
        book.accounts.get_mut(&buffer).unwrap().credit_cash(200.);
        book.recompute_aggregate_cache();
        let receipt = step(&mut book, 0.04, 0.1, 1)[0];
        assert_eq!(receipt.tax, AccountDividendTax::Deferred);
        assert!(!book.can_fund(&id));
        assert_eq!(book.accounts[&buffer].balance(), 200.);
        assert!((book.accounts[&id].balance() - 1040. / 1.1).abs() < 1e-8);
    }

    #[test]
    fn reserved_credited_account_earns_only_contract_under_changing_markets() {
        for inflation in [0.003, -0.002] {
            let mut book = PortfolioState::new(1000., 0.);
            let id = *book.account_ids().next().unwrap();
            book.accounts.get_mut(&id).unwrap().account_type = AccountType::Plan457b;
            let credits = BTreeMap::from([(id, 0.06)]);
            for month in 1..=12 {
                let market = if month % 2 == 0 { 0.3 } else { -0.2 };
                book.grow_with_bond_income(market, -market, inflation, &credits, 0.01, date(month));
                assert!(book.take_investment_income().is_empty());
            }
            let nominal = book.total_balance() * (1. + inflation).powi(12);
            assert!((nominal - 1060.).abs() < 1e-8);
            assert_eq!(
                book.account(&id).unwrap().account_type,
                AccountType::Plan457b
            );
        }
    }

    #[test]
    fn credited_pension_is_not_also_paid_market_interest() {
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        book.accounts.get_mut(&id).unwrap().account_type = AccountType::Ucrp;
        book.grow_with_bond_income(0.5, 0.4, 0.1, &BTreeMap::from([(id, 0.06)]), 0.2, date(1));
        assert!(book.take_investment_income().is_empty());
        assert!((book.total_balance() - 1000. * 1.06_f64.powf(1. / 12.) / 1.1).abs() < 1e-8);
    }

    #[test]
    fn routed_funds_and_credited_contracts_each_receive_one_complete_return() {
        use crate::account_market::{IncomeKind, Observation};
        let mut book = PortfolioState::new(1000., 0.5);
        let core = *book.account_ids().next().unwrap();
        let mut add = |stock, kind| {
            let other = PortfolioState::new(1000., stock);
            let (id, mut account) = other.accounts.into_iter().next().unwrap();
            account.account_type = kind;
            book.accounts.insert(id, account);
            id
        };
        let bond = add(0.5, AccountType::Taxable);
        let whole = add(0.8, AccountType::Plan457b);
        let credit = add(0.6, AccountType::Plan457b);
        book.recompute_aggregate_cache();
        let routes = BTreeMap::from([
            (
                bond,
                Observation::Bond {
                    real_return: -0.1,
                    cash_fraction: 0.02,
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_fraction: 0.,
                    capital_distributions: None,
                },
            ),
            (
                whole,
                Observation::Reinvesting {
                    real_return: 0.05,
                    cash_fraction: 0.03,
                },
            ),
        ]);
        book.grow_with_market_income(
            MarketMonth {
                stocks: 0.2,
                bonds: 0.01,
                inflation: 0.1,
                bill_nominal_price_return: None,
                bond_income: 0.01 / 1.01,
                at: date(1),
            },
            &BTreeMap::from([(credit, 0.06)]),
            &routes,
        );
        assert!((book.accounts[&core].balance() - 1105.).abs() < 1e-9);
        assert!((book.accounts[&bond].balance() - 1050.).abs() < 1e-9);
        assert!((book.accounts[&whole].balance() - 1050.).abs() < 1e-9);
        let contracted = 1000. * 1.06_f64.powf(1. / 12.) / 1.1;
        assert!((book.accounts[&credit].balance() - contracted).abs() < 1e-9);
        let income = book.take_investment_income();
        assert_eq!(income.len(), 3);
        let observed = |id| income.iter().find(|r| r.account == id).unwrap();
        assert!((observed(core).gross_usd - 5.).abs() < 1e-10);
        assert!((observed(bond).gross_usd - 9.).abs() < 1e-10);
        assert_eq!(observed(bond).kind, Some(IncomeKind::OrdinaryDividendUs));
        assert_eq!(observed(whole).kind, None);
        assert!((observed(whole).gross_usd - 31.5).abs() < 1e-10);
        assert_eq!(observed(whole).tax, AccountDividendTax::Deferred);
        assert!(!book.can_rebalance(&whole));
        assert!(!book.can_rebalance(&credit));
        let before_whole = book.accounts[&whole].clone();
        let before_credit = book.accounts[&credit].clone();
        // A core issuer shock and foreign-dividend withholding cannot also be
        // applied to a whole fund or a fixed credited-interest contract.
        book.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.2)]));
        let yields = crate::foreign_dividend::DividendYields {
            us_qualified: 0.,
            ca_eligible: 0.,
            foreign_qualified: 0.02,
            foreign_ordinary: 0.,
            withholding_qualified: 0.01,
            withholding_ordinary: 0.,
        };
        let dividends = book.emit_account_dividends(&yields, date(1));
        assert_eq!(dividends.len(), 2);
        assert_eq!(book.accounts[&whole], before_whole);
        assert_eq!(book.accounts[&credit], before_credit);
        assert_eq!(
            book.clone_without_lots().independent_market_accounts,
            book.independent_market_accounts
        );
    }

    #[test]
    fn fund_cash_and_sale_gain_reconcile_to_total_nominal_return() {
        use crate::account_market::{IncomeKind, Observation};
        let mut book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        book.grow_with_market_income(
            MarketMonth {
                stocks: 0.,
                bonds: 0.8,
                inflation: 0.1,
                bill_nominal_price_return: None,
                bond_income: 0.3,
                at: date(1),
            },
            &BTreeMap::new(),
            &BTreeMap::from([(
                id,
                Observation::Bond {
                    real_return: -0.1,
                    cash_fraction: 0.02,
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_fraction: 0.,
                    capital_distributions: None,
                },
            )]),
        );
        let cash = book.take_investment_income()[0];
        assert!((cash.gross_usd - 18.).abs() < 1e-10);
        let nominal_ending = book.total_balance() * book.basis_price_level();
        let nominal_income = cash.gross_usd * book.basis_price_level();
        let nominal_sale_gain = us_gain(&book, id, 1) * book.basis_price_level();
        assert!((nominal_income + nominal_sale_gain - (nominal_ending - 1000.)).abs() < 1e-8);
        assert!((nominal_sale_gain + 29.8).abs() < 1e-8);
    }

    #[test]
    fn reinvesting_bond_sleeve_preserves_stock_exposure_and_retirement_cash_boundary() {
        use crate::account_market::Observation;
        // Same total return with and without reported distributions must leave
        // the same sheltered wealth; missing detail must not fabricate income.
        for cash_fraction in [0., 0.02] {
            let mut book = PortfolioState::new(1000., 0.5);
            let id = *book.account_ids().next().unwrap();
            book.accounts.get_mut(&id).unwrap().account_type = AccountType::Plan457b;
            book.set_funding_policy(super::super::funding::FundingPolicy::UnrestrictedOnly);
            book.install_cash_buffer(200., domain::currency::CurrencyFacet::Usd);
            let buffer = book.cash_buffer().unwrap().account_id;
            book.grow_with_market_income(
                MarketMonth {
                    stocks: 0.1,
                    bonds: 0.5,
                    inflation: 0.,
                    bill_nominal_price_return: None,
                    bond_income: 0.2,
                    at: date(1),
                },
                &BTreeMap::new(),
                &BTreeMap::from([(
                    id,
                    Observation::ReinvestingBond {
                        real_return: -0.05,
                        cash_fraction,
                    },
                )]),
            );
            let account = book.account(&id).unwrap();
            assert!((account.equity.value() - 550.).abs() < 1e-8);
            assert!((account.bond.value() - 475.).abs() < 1e-8);
            assert_eq!(book.account(&buffer).unwrap().balance(), 0.);
            assert!(!book.can_fund(&id));
            assert!(!book.independent_market_accounts.contains(&id));
            let receipts = book.take_investment_income();
            if cash_fraction == 0. {
                assert!(receipts.is_empty());
            } else {
                assert_eq!(receipts.len(), 1);
                assert_eq!(receipts[0].tax, AccountDividendTax::Deferred);
                assert_eq!(receipts[0].kind, None);
                assert!((receipts[0].gross_usd - 9.5).abs() < 1e-8);
            }
        }
        let mut taxable = PortfolioState::new(1000., 0.6);
        let id = *taxable.account_ids().next().unwrap();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                taxable.grow_account_markets(
                    0.1,
                    0.,
                    0.,
                    &BTreeMap::new(),
                    &BTreeMap::from([(
                        id,
                        Observation::ReinvestingBond {
                            real_return: 0.1,
                            cash_fraction: 0.,
                        },
                    )]),
                );
            }))
            .is_err()
        );
        assert!((taxable.total_balance() - 1000.).abs() < 1e-8);
    }

    #[test]
    fn mixed_fund_distributions_reinvest_once_and_preserve_each_tax_character() {
        use crate::account_market::{CapitalDistributionTax, IncomeKind, Observation};
        for wrapper in [AccountType::Taxable, AccountType::Plan457b] {
            for capital_fraction in [0.01, 0.03] {
                let mut book = PortfolioState::new(1000., 0.);
                let id = *book.account_ids().next().unwrap();
                book.accounts.get_mut(&id).unwrap().account_type = wrapper;
                book.grow_with_market_income(
                    MarketMonth {
                        stocks: 0.,
                        bonds: 0.8,
                        inflation: 0.1,
                        bill_nominal_price_return: None,
                        bond_income: 0.3,
                        at: date(1),
                    },
                    &BTreeMap::new(),
                    &BTreeMap::from([(
                        id,
                        Observation::Bond {
                            real_return: -0.1,
                            cash_fraction: 0.03,
                            income: IncomeKind::OrdinaryDividendUs,
                            capital_fraction,
                            // Sheltered reinvestments need no current-income classification.
                            capital_distributions: (wrapper == AccountType::Taxable)
                                .then_some(CapitalDistributionTax::UsRicLongTermCaForeignIncome),
                        },
                    )]),
                );
                let receipts = book.take_investment_income();
                assert!((book.total_balance() - 900.).abs() < 1e-10);
                assert!((receipts.iter().map(|r| r.gross_usd).sum::<f64>() - 27.).abs() < 1e-10);
                if wrapper == AccountType::Taxable {
                    let capital = receipts
                        .iter()
                        .find(|r| r.kind == Some(IncomeKind::CapitalGainDistributionUs))
                        .unwrap();
                    assert!((capital.gross_usd - 900. * capital_fraction).abs() < 1e-10);
                    let ordinary: f64 = receipts
                        .iter()
                        .filter(|r| r.kind == Some(IncomeKind::OrdinaryDividendUs))
                        .map(|r| r.gross_usd)
                        .sum();
                    assert!((ordinary - 900. * (0.03 - capital_fraction)).abs() < 1e-10);
                    // Distribution tax plus a complete sale reconciles to nominal
                    // investment profit, with inflation and both new-basis legs.
                    let nominal_cash = receipts.iter().map(|r| r.gross_usd).sum::<f64>()
                        * book.basis_price_level();
                    let nominal_gain = us_gain(&book, id, 1) * book.basis_price_level();
                    assert!((nominal_cash + nominal_gain + 10.).abs() < 1e-8);
                } else {
                    assert_eq!(receipts.len(), 1);
                    assert_eq!(receipts[0].kind, None);
                    assert_eq!(receipts[0].tax, AccountDividendTax::Deferred);
                }
            }
        }
    }

    #[test]
    fn buffer_establishment_cannot_liquidate_independent_or_retirement_accounts() {
        use super::super::funding::FundingPolicy;
        for independent in [false, true] {
            let mut book = PortfolioState::new(1000., 0.8);
            let id = *book.account_ids().next().unwrap();
            book.accounts.get_mut(&id).unwrap().account_type = AccountType::Plan457b;
            book.set_funding_policy(FundingPolicy::Continuation {
                dates: std::sync::Arc::new(BTreeMap::from([(id, date(1))])),
                as_of: date(1),
            });
            if independent {
                book.set_independent_market_accounts(std::collections::BTreeSet::from([id]));
            }
            book.install_cash_buffer(200., domain::currency::CurrencyFacet::Usd);
            assert!(book.can_fund(&id));
            assert!(crate::runner::plan_buffer_topup(&book).is_empty());
            // Available unrestricted investments can establish the reserve.
            book.accounts.get_mut(&id).unwrap().account_type = AccountType::Taxable;
            let plan = crate::runner::plan_buffer_topup(&book);
            if independent {
                assert!(plan.is_empty());
            } else {
                assert!((plan.iter().map(|(_, _, value)| value).sum::<f64>() - 200.).abs() < 1e-8);
            }
        }
    }

    #[test]
    fn whole_fund_withdrawal_sells_units_without_changing_its_internal_mix() {
        use crate::portfolio_state::AccountFold;
        use crate::withdrawal_sourcing::SleevePriority;
        for priority in [SleevePriority::BondFirst, SleevePriority::EquityFirst] {
            let mut book = PortfolioState::new(1000., 0.8);
            let id = *book.account_ids().next().unwrap();
            book.accounts.get_mut(&id).unwrap().account_type = AccountType::Plan457b;
            book.set_independent_market_accounts(std::collections::BTreeSet::from([id]));
            book.set_sleeve_priority(priority);
            let before = book.accounts[&id].stock_fraction();
            book.fold_accounts(AccountFold {
                at: date(1),
                aggregate_ending_balance: 900.,
                stock_fraction: 0.,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: 0.,
                returns_b: 0.,
                withdrawal_total: 100.,
                attribution: &BTreeMap::new(),
                income: 0.,
            });
            assert_eq!(book.accounts[&id].stock_fraction(), before);
            assert!((book.total_balance() - 900.).abs() < 1e-8);
            assert!(!book.can_rebalance(&id));
        }
    }
}

//! Explicit future purchase instruments. These declarations supply property
//! names and opening unit quotes, not a return model or tax eligibility claim.
use super::{PortfolioState, RuntimeAccount, RuntimeLot, Sleeve};
use domain::{
    AccountType,
    asset_class::AssetClass,
    currency::CurrencyFacet,
    id::{AccountId, LotId},
    symbol::Symbol,
    time::Date,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, sync::Arc};

/// Admitted identical-property identity and common shares per modeled unit.
/// Supplied separately from market quotes; never inferred from the ticker.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PurchaseProperty {
    pub property: String,
    pub shares_per_native_unit: rust_decimal::Decimal,
}

pub type PurchaseProperties = BTreeMap<AccountId, BTreeMap<Symbol, PurchaseProperty>>;

pub(super) fn purchase_identity(
    account: AccountId,
    at: Date,
    source: &str,
    symbol: &Symbol,
    sleeve: &Sleeve,
    dollars: f64,
) -> LotId {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let hash = |half: u8| {
        let mut h = DefaultHasher::new();
        (
            half,
            account,
            at,
            source,
            symbol.as_str(),
            sleeve.lots.len(),
            sleeve.lots.last().map(|l| l.id),
            dollars.to_bits(),
        )
            .hash(&mut h);
        h.finish()
    };
    LotId::from_path_local(hash(0), hash(1))
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instrument {
    pub fraction: f64,
    /// Nominal USD per actual share at the opening valuation.
    pub opening_price_usd: f64,
}

/// Each basket is normalized within its sleeve. The ordinary allocation
/// controller still decides how much belongs in stocks versus bonds.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PurchasePolicy {
    pub equity: BTreeMap<Symbol, Instrument>,
    pub bond: BTreeMap<Symbol, Instrument>,
}
impl PurchasePolicy {
    pub fn validate(&self) -> Result<(), &'static str> {
        for basket in [&self.equity, &self.bond] {
            if basket.is_empty()
                || basket.iter().any(|(symbol, instrument)| {
                    symbol.as_str().trim().is_empty()
                        || symbol.as_str().starts_with("SYNTH_")
                        || !instrument.fraction.is_finite()
                        || instrument.fraction <= 0.
                        || !instrument.opening_price_usd.is_finite()
                        || instrument.opening_price_usd <= 0.
                })
                || (basket.values().map(|v| v.fraction).sum::<f64>() - 1.).abs() > 1e-12
            {
                return Err(
                    "purchase baskets require named instruments, positive quotes and normalized positive weights",
                );
            }
        }
        if self
            .equity
            .keys()
            .any(|symbol| self.bond.contains_key(symbol))
        {
            return Err("one owned instrument cannot be separate stock and bond purchases");
        }
        Ok(())
    }
    pub(crate) fn basket(&self, asset: AssetClass) -> &BTreeMap<Symbol, Instrument> {
        match asset {
            AssetClass::Equity => &self.equity,
            AssetClass::Bond => &self.bond,
            _ => panic!("unsupported purchase sleeve"),
        }
    }
}

impl PortfolioState {
    /// Bind once, before path evaluation. Existing holdings/bases are never
    /// relabeled or rescaled. Admission is atomic across all declared accounts.
    pub fn install_purchase_policies(
        &mut self,
        policies: &BTreeMap<AccountId, PurchasePolicy>,
    ) -> Result<(), &'static str> {
        let price_level = self.basis_price_level();
        for (id, policy) in policies {
            policy.validate()?;
            let account = self
                .accounts
                .get(id)
                .ok_or("purchase policy account is absent")?;
            if account.currency != CurrencyFacet::Usd
                || account.overlay_managed
                || matches!(
                    account.account_type,
                    AccountType::Cash | AccountType::Ucrp | AccountType::InsuranceCashValue
                )
                || self.independent_market_accounts.contains(id)
            {
                return Err("purchase baskets require a supported USD market account");
            }
            if let Some(existing) = &account.purchase_policy {
                if existing.as_ref() != policy {
                    return Err("purchase policy changed after admission");
                }
                continue;
            }
            for (sleeve, basket) in [
                (&account.equity, &policy.equity),
                (&account.bond, &policy.bond),
            ] {
                if sleeve.value() > 0. && sleeve.pricing_units() <= 0. {
                    return Err("purchase policy requires priced opening holdings");
                }
                let live = sleeve.disposal_quotes();
                for (symbol, instrument) in basket {
                    let price = instrument.opening_price_usd / price_level;
                    if let Some(actual) = live
                        .get(symbol)
                        .or_else(|| sleeve.unheld_quotes.get(symbol))
                        && (actual - price).abs() > 1e-8 * price.max(1.)
                    {
                        return Err("purchase opening quote differs from the book");
                    }
                }
            }
        }
        for (id, policy) in policies {
            let account = self.accounts.get_mut(id).unwrap();
            if account.purchase_policy.is_some() {
                continue;
            }
            for (sleeve, basket) in [
                (&mut account.equity, &policy.equity),
                (&mut account.bond, &policy.bond),
            ] {
                let live = sleeve.disposal_quotes();
                for (symbol, instrument) in basket {
                    if !live.contains_key(symbol) {
                        sleeve
                            .unheld_quotes
                            .insert(symbol.clone(), instrument.opening_price_usd / price_level);
                    }
                }
            }
            account.purchase_policy = Some(Arc::new(policy.clone()));
        }
        Ok(())
    }
}

impl PortfolioState {
    /// Each account's future purchases name a property for exactly the
    /// instruments of its baskets, as the opening's custody does.
    pub(crate) fn check_purchase_properties(
        &self,
        declared: &PurchaseProperties,
    ) -> Result<(), &'static str> {
        for (id, properties) in declared {
            let account = self.accounts.get(id).ok_or("purchase account is missing")?;
            let policy = account
                .purchase_policy
                .as_ref()
                .ok_or("named purchase policy is absent")?;
            if properties.len() != policy.equity.len() + policy.bond.len()
                || policy
                    .equity
                    .keys()
                    .chain(policy.bond.keys())
                    .any(|symbol| !properties.contains_key(symbol))
                || properties.values().any(|p| {
                    p.property.trim().is_empty()
                        || p.shares_per_native_unit <= rust_decimal::Decimal::ZERO
                })
            {
                return Err("future purchase properties must cover the exact instrument baskets");
            }
        }
        Ok(())
    }
}

impl RuntimeAccount {
    /// Use the shared lot-minting/basis code and continuously modeled quotes.
    /// Callers supply final deterministic identities, before recording history.
    pub(super) fn purchase_named(
        &mut self,
        asset: AssetClass,
        amount: f64,
        at: Date,
        fx: f64,
        mut identity: impl FnMut(&Symbol, &Sleeve, f64) -> LotId,
    ) -> Vec<LotId> {
        self.purchase_named_staged(asset, amount, at, fx, |symbol, sleeve, dollars| {
            Ok(identity(symbol, sleeve, dollars))
        })
        .expect("valid named purchase")
    }

    /// Shared minting policy for staged transactions. Discard the staged
    /// account on failure; identity callbacks must likewise be transaction-local.
    pub(crate) fn purchase_named_staged(
        &mut self,
        asset: AssetClass,
        amount: f64,
        at: Date,
        fx: f64,
        mut identity: impl FnMut(&Symbol, &Sleeve, f64) -> Result<LotId, &'static str>,
    ) -> Result<Vec<LotId>, &'static str> {
        if !matches!(asset, AssetClass::Equity | AssetClass::Bond)
            || !amount.is_finite()
            || !fx.is_finite()
            || fx <= 0.
        {
            return Err("invalid named purchase coordinates");
        }
        let policy = self
            .purchase_policy
            .as_ref()
            .ok_or("named purchase policy is absent")?;
        let basket = policy.basket(asset);
        let sleeve = match asset {
            AssetClass::Equity => &mut self.equity,
            AssetClass::Bond => &mut self.bond,
            _ => panic!("unsupported purchase sleeve"),
        };
        if amount <= 0. {
            return Ok(vec![]);
        }
        let mut remaining = amount;
        let mut ids = Vec::with_capacity(basket.len());
        for (index, (symbol, instrument)) in basket.iter().enumerate() {
            let dollars = if index + 1 == basket.len() {
                remaining
            } else {
                amount * instrument.fraction
            };
            remaining -= dollars;
            if !dollars.is_finite() || dollars <= 0. {
                return Err("unrepresentable purchase split");
            }
            let held = sleeve
                .lots
                .iter()
                .any(|lot| lot.quantity > 0. && lot.symbol == *symbol);
            if !held
                && !sleeve
                    .unheld_quotes
                    .get(symbol)
                    .is_some_and(|price| price.is_finite() && *price > 0.)
            {
                return Err("named purchase quote is missing or invalid");
            }
            let (price, _) = sleeve.purchase_quote(symbol.as_str());
            if !price.is_finite()
                || price <= 0.
                || !(dollars / price).is_finite()
                || dollars / price <= 0.
                || !(price / fx).is_finite()
                || !(sleeve.value() + dollars).is_finite()
            {
                return Err("unrepresentable named purchase");
            }
            let id = identity(symbol, sleeve, dollars)?;
            let before = sleeve.lots.len();
            sleeve.credit_minting_lot(dollars, at, asset, symbol.as_str(), fx);
            let lot: &mut RuntimeLot = sleeve
                .lots
                .get_mut(before)
                .ok_or("named purchase requires a minted lot")?;
            lot.id = id;
            ids.push(id);
        }
        Ok(ids)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn date(day: u32) -> Date {
        Date::from_ymd(2026, 6, day).unwrap()
    }
    fn policy() -> PurchasePolicy {
        let i = |fraction, opening_price_usd| Instrument {
            fraction,
            opening_price_usd,
        };
        PurchasePolicy {
            equity: BTreeMap::from([
                (Symbol::new("VTI"), i(0.4, 50.)),
                (Symbol::new("VEA"), i(0.6, 20.)),
            ]),
            bond: BTreeMap::from([(Symbol::new("VGSH"), i(1., 10.))]),
        }
    }
    fn book() -> (PortfolioState, AccountId) {
        let mut book = PortfolioState::new(1000., 0.5);
        let id = *book.accounts.keys().next().unwrap();
        book.install_purchase_policies(&BTreeMap::from([(id, policy())]))
            .unwrap();
        (book, id)
    }
    fn near(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-9, "{a} != {b}");
    }
    /// The three sales' losses matched to the cent, each rounded down: no
    /// more than their exact share, and less by under a cent each.
    fn within_cents(a: f64, exact: f64) {
        assert!(a <= exact + 1e-9 && a > exact - 0.03, "{a} vs {exact}");
    }

    fn seed_losses(book: &mut PortfolioState, id: AccountId) {
        use crate::realization::{SellLine, SoldLotTax};
        let sales = ["VTI", "VEA", "VGSH"].map(|symbol| SellLine {
            lot_id: LotId::new(),
            exact_quantity: None,
            acb_transaction: None,
            quantity: 100.,
            unit_proceeds: 10.,
            tax: SoldLotTax {
                symbol: Symbol::new(symbol),
                acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                purchased_at: Some(Date::from_ymd(2020, 1, 1).unwrap()),
                us_short_term_loss_as_long_term: 0.,
                us_facet: cashflow::TaxFacet::RealizedLTCGUS,
                us_gain: -200.,
                ca_gain: -300.,
            },
        });
        book.record_sales(
            id,
            domain::id::MemberId::new(),
            &sales,
            date(1),
            book.accounting_valuation(),
        );
    }

    fn total_basis(book: &PortfolioState, id: AccountId, ca: bool) -> f64 {
        book.account(&id)
            .unwrap()
            .lots_iter()
            .map(|lot| {
                lot.quantity
                    * if ca {
                        lot.basis.ca_per_unit
                    } else {
                        lot.basis.us_per_unit
                    }
            })
            .sum()
    }

    #[test]
    fn saved_income_exogenous_and_both_distribution_channels_capture_original_shares() {
        use domain::currency::Currency;
        for channel in 0..5 {
            let (mut candidate, id) = book();
            if channel == 4 {
                let mut reserved = candidate.account(&id).unwrap().clone();
                reserved.account_type = AccountType::RothIra;
                candidate.accounts.insert(AccountId::new(), reserved);
                candidate
                    .set_funding_policy(super::super::funding::FundingPolicy::UnrestrictedOnly);
                candidate.recompute_aggregate_cache();
            }
            let mut reference = candidate.clone();
            seed_losses(&mut candidate, id);
            let valuation = candidate.accounting_valuation();
            let mut replay = candidate.clone();
            let operate = |book: &mut PortfolioState| match channel {
                0 | 4 => book.fold_accounts(super::super::AccountFold {
                    at: date(2),
                    aggregate_ending_balance: book.total_balance() + 100.,
                    stock_fraction: 0.5,
                    per_account_stock_fraction: &BTreeMap::new(),
                    returns_a: 0.,
                    returns_b: 0.,
                    withdrawal_total: 0.,
                    attribution: &BTreeMap::new(),
                    income: 100.,
                }),
                1 => book.apply_exogenous_credit(
                    &BTreeMap::from([(id, Currency::from_f64(100.))]),
                    date(2),
                ),
                2 => book.grow_with_bond_income(0., 0., 0., &BTreeMap::new(), 0.01, date(2)),
                _ => {
                    book.emit_account_dividends(
                        &crate::foreign_dividend::DividendYields {
                            us_qualified: 0.01,
                            ca_eligible: 0.,
                            foreign_qualified: 0.,
                            foreign_ordinary: 0.,
                            withholding_qualified: 0.,
                            withholding_ordinary: 0.,
                        },
                        date(2),
                    );
                }
            };
            operate(&mut candidate);
            operate(&mut reference);
            operate(&mut replay);
            assert_eq!(candidate, replay, "channel {channel} must replay exactly");
            near(candidate.total_balance(), reference.total_balance());
            let shares: f64 = reference
                .account(&id)
                .unwrap()
                .lots_iter()
                .filter(|l| l.purchased_at == Some(date(2)))
                .map(|l| l.quantity)
                .sum();
            assert!(shares > 0.);
            // Each of the three sales' losses is matched to the cent, rounded
            // down with the rounding carried: within a cent of its share.
            within_cents(
                total_basis(&candidate, id, false) - total_basis(&reference, id, false),
                shares * 2.,
            );
            let reversals = candidate.take_acquisition_reversals();
            assert!(
                reversals
                    .iter()
                    .all(|r| r.at == date(2) && r.valuation == valuation)
            );
            within_cents(
                reversals
                    .iter()
                    .filter(|r| r.facet == cashflow::TaxFacet::RealizedLTCGUS)
                    .map(|r| r.amount)
                    .sum(),
                shares * 2.,
            );
            // Canada decides once the period has ended, from what is held
            // then (ITA s. 54(b)).
            let closed = Date::from_ymd(2026, 7, 2).unwrap();
            candidate.settle_unbound_canada(closed);
            reference.settle_unbound_canada(closed);
            within_cents(
                total_basis(&candidate, id, true) - total_basis(&reference, id, true),
                shares * 3.,
            );
            let reversals = candidate.take_acquisition_reversals();
            assert!(reversals.iter().all(|r| r.at == closed
                && r.source_at == Some(date(1))
                && r.facet == cashflow::TaxFacet::RealizedGainCA));
            within_cents(reversals.iter().map(|r| r.amount).sum(), shares * 3.);
            assert!(candidate.take_acquisition_reversals().is_empty());
            assert!(reference.take_acquisition_reversals().is_empty());
        }
    }

    #[test]
    fn acquired_basis_is_applied_before_a_later_same_turn_withdrawal() {
        let (mut candidate, id) = book();
        let mut reference = candidate.clone();
        seed_losses(&mut candidate, id);
        for book in [&mut candidate, &mut reference] {
            book.apply_exogenous_credit(
                &BTreeMap::from([(id, domain::currency::Currency::from_f64(100.))]),
                date(2),
            );
        }
        let fold = |book: &mut PortfolioState| {
            book.fold_accounts(super::super::AccountFold {
                at: date(2),
                aggregate_ending_balance: 1050.,
                stock_fraction: 0.5,
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: 0.,
                returns_b: 0.,
                withdrawal_total: 50.,
                attribution: &BTreeMap::new(),
                income: 0.,
            })
        };
        fold(&mut candidate);
        fold(&mut reference);
        let original_shares = 0.4 + 1.5 + 5.; // Actual $50/$20/$10 basket quotes.
        let surviving: f64 = candidate
            .account(&id)
            .unwrap()
            .lots_iter()
            .filter(|l| l.purchased_at == Some(date(2)))
            .map(|l| l.quantity)
            .sum();
        assert!(surviving < original_shares);
        let gain = |book: &mut PortfolioState| -> f64 {
            book.take_consumption_withdrawals()
                .unwrap()
                .into_iter()
                .map(|(_, receipt)| {
                    receipt
                        .equity
                        .sells
                        .iter()
                        .chain(&receipt.bond.sells)
                        .map(|sale| sale.tax.us_gain)
                        .sum::<f64>()
                })
                .sum()
        };
        let avoided_gain = gain(&mut reference) - gain(&mut candidate);
        assert!(avoided_gain > 0.);
        near(
            total_basis(&candidate, id, false) - total_basis(&reference, id, false) + avoided_gain,
            original_shares * 2.,
        );
        let receipts = candidate.take_acquisition_reversals();
        near(
            receipts
                .iter()
                .filter(|r| r.facet == cashflow::TaxFacet::RealizedLTCGUS)
                .map(|r| r.amount)
                .sum(),
            original_shares * 2.,
        );
        near(candidate.total_balance(), reference.total_balance());
    }

    #[test]
    fn acquisition_reversals_keep_source_valuation_after_later_inflation() {
        let (mut book, id) = book();
        seed_losses(&mut book, id);
        let valuation = book.accounting_valuation();
        book.apply_exogenous_credit(
            &BTreeMap::from([(id, domain::currency::Currency::from_f64(100.))]),
            date(2),
        );
        book.grow_with_nominal_contracts(0., 0., 0.1, &BTreeMap::new());
        assert_ne!(book.accounting_valuation(), valuation);
        let receipts = book.take_acquisition_reversals();
        assert!(receipts.iter().all(|r| r.valuation == valuation));
        near(
            receipts
                .iter()
                .filter(|r| r.facet == cashflow::TaxFacet::RealizedLTCGUS)
                .map(|r| r.amount)
                .sum(),
            13.8,
        );
    }

    #[test]
    fn creation_time_partial_matches_split_exact_shares_with_replayable_identities() {
        use crate::realization::{SellLine, SoldLotTax};
        let (mut book, id) = book();
        book.record_sales(
            id,
            domain::id::MemberId::new(),
            &[SellLine {
                lot_id: LotId::new(),
                exact_quantity: None,
                acb_transaction: None,
                quantity: 0.04,
                unit_proceeds: 50.,
                tax: SoldLotTax {
                    symbol: Symbol::new("VTI"),
                    acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                    purchased_at: Some(Date::from_ymd(2020, 1, 1).unwrap()),
                    us_short_term_loss_as_long_term: 0.,
                    us_facet: cashflow::TaxFacet::RealizedLTCGUS,
                    us_gain: -0.08,
                    ca_gain: -0.12,
                },
            }],
            date(1),
            book.accounting_valuation(),
        );
        let mut replay = book.clone();
        for book in [&mut book, &mut replay] {
            book.apply_exogenous_credit(
                &BTreeMap::from([(id, domain::currency::Currency::from_f64(100.))]),
                date(2),
            );
        }
        assert_eq!(book, replay);
        let parts: Vec<_> = book
            .account(&id)
            .unwrap()
            .equity
            .lots
            .iter()
            .filter(|lot| lot.symbol.as_str() == "VTI")
            .collect();
        assert_eq!(parts.len(), 2);
        near(parts[0].quantity, 0.04);
        near(parts[1].quantity, 0.36);
        near(parts[0].basis.us_per_unit, 52.);
        near(parts[1].basis.us_per_unit, 50.);
        assert_ne!(parts[0].id, parts[1].id);
        assert!(parts.iter().all(|lot| lot.purchased_at == Some(date(2))));
        near(
            book.account(&id).unwrap().equity.purchase_quote("VTI").0,
            50.,
        );
        near(book.total_balance(), 1100.);
    }

    #[test]
    fn admission_is_atomic_preserves_holdings_and_cannot_reset_quotes() {
        let mut book = PortfolioState::new(1000., 0.5);
        let before = book.clone();
        let id = *book.accounts.keys().next().unwrap();
        assert!(
            book.install_purchase_policies(&BTreeMap::from([
                (id, policy()),
                (AccountId::new(), policy())
            ]))
            .is_err()
        );
        assert_eq!(book, before);
        book.install_purchase_policies(&BTreeMap::from([(id, policy())]))
            .unwrap();
        assert_eq!(
            book.accounts[&id].equity.lots,
            before.accounts[&id].equity.lots
        );
        assert_eq!(book.accounts[&id].bond.lots, before.accounts[&id].bond.lots);
        near(book.balance, before.balance);
        book.grow_with_nominal_contracts(0.1, 0.2, 0., &BTreeMap::new());
        let grown = book.clone();
        book.install_purchase_policies(&BTreeMap::from([(id, policy())]))
            .unwrap();
        assert_eq!(book, grown);
        let mut changed = policy();
        changed
            .equity
            .get_mut(&Symbol::new("VTI"))
            .unwrap()
            .opening_price_usd = 60.;
        assert!(
            book.install_purchase_policies(&BTreeMap::from([(id, changed)]))
                .is_err()
        );
        assert_eq!(book, grown);
        let mut invalid = policy();
        invalid
            .equity
            .get_mut(&Symbol::new("VTI"))
            .unwrap()
            .fraction = 0.5;
        assert!(invalid.validate().is_err());
        invalid = policy();
        invalid.bond = BTreeMap::from([(
            Symbol::new("VTI"),
            Instrument {
                fraction: 1.,
                opening_price_usd: 50.,
            },
        )]);
        assert!(invalid.validate().is_err());
    }

    #[test]
    fn named_rebalance_uses_continuously_sampled_property_quotes_and_exact_ids() {
        let (mut book, id) = book();
        book.grow_with_nominal_contracts(1., 0., 0., &BTreeMap::new());
        book.apply_security_returns(&BTreeMap::from([
            ("SYNTH_STOCKS".into(), 1.),
            ("VTI".into(), 0.5),
            ("VEA".into(), 2.),
        ]));
        book.accounts.get_mut(&id).unwrap().bond.lots[0].quantity -= 100.;
        let mut replay = book.clone();
        let bought = book.apply_rebalance_with_acquisitions(&id, 0., 100., date(2), 123, &mut 1);
        let same = replay.apply_rebalance_with_acquisitions(&id, 0., 100., date(2), 123, &mut 1);
        assert_eq!(bought, same);
        assert_eq!(book, replay);
        assert_eq!(bought.len(), 2);
        let account = &book.accounts[&id];
        near(account.balance(), 1500.);
        near(account.equity.value(), 1100.);
        near(account.bond.value(), 400.);
        for (symbol, quantity, price) in [("VEA", 0.75, 80.), ("VTI", 0.8, 50.)] {
            let lot = account
                .equity
                .lots
                .iter()
                .find(|l| l.symbol.as_str() == symbol)
                .unwrap();
            assert!(bought.contains(&lot.id));
            near(lot.quantity, quantity);
            near(lot.basis.us_per_unit, price);
            near(account.equity.purchase_quote(symbol).0, price);
            assert_eq!(lot.purchased_at, Some(date(2)));
        }
    }

    #[test]
    fn saved_income_and_distributions_buy_the_same_declared_baskets() {
        let (mut book, id) = book();
        let account = book.accounts.get_mut(&id).unwrap();
        let old = account.equity.lots[0].clone();
        account.credit_investment(20., date(2), 1., id, "saved-income");
        account.reinvest_distribution(20., date(2), 1., id, AssetClass::Equity);
        account.reinvest_distribution(5., date(2), 1., id, AssetClass::Bond);
        assert_eq!(account.equity.lots[0], old);
        near(account.balance(), 1045.);
        for (symbol, quantity) in [("VTI", 0.24), ("VEA", 0.9), ("VGSH", 1.5)] {
            near(
                account
                    .lots_iter()
                    .filter(|l| l.symbol.as_str() == symbol)
                    .map(|l| l.quantity)
                    .sum(),
                quantity,
            );
        }
        let ids: std::collections::BTreeSet<_> = account.lots_iter().map(|l| l.id).collect();
        assert_eq!(ids.len(), account.lots_iter().count());
    }

    #[test]
    fn every_security_in_a_rebalance_reaches_the_share_matcher() {
        use crate::realization::{SellLine, SoldLotTax};
        use cashflow::TaxFacet;
        let (mut book, id) = book();
        let sales = [("VTI", -200.), ("VEA", -500.)].map(|(symbol, gain)| SellLine {
            lot_id: LotId::new(),
            exact_quantity: None,
            acb_transaction: None,
            quantity: 100.,
            unit_proceeds: 10.,
            tax: SoldLotTax {
                symbol: Symbol::new(symbol),
                acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                purchased_at: None,
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain: gain,
                ca_gain: 0.,
            },
        });
        book.record_sales(
            id,
            domain::id::MemberId::new(),
            &sales,
            date(1),
            book.accounting_valuation(),
        );
        book.accounts.get_mut(&id).unwrap().bond.lots[0].quantity -= 100.;
        let mut counter = 1;
        let bought =
            book.apply_rebalance_with_acquisitions(&id, 0., 100., date(2), 123, &mut counter);
        book.capture_rebalance_acquisitions(id, AssetClass::Equity, bought, date(2));
        let reversal: f64 = book
            .take_acquisition_reversals()
            .iter()
            .map(|r| r.amount)
            .sum();
        near(reversal, 16.6);
        for (symbol, basis) in [("VTI", 52.), ("VEA", 25.)] {
            let lot = book.accounts[&id]
                .equity
                .lots
                .iter()
                .find(|l| l.symbol.as_str() == symbol)
                .unwrap();
            near(lot.basis.us_per_unit, basis);
        }
    }
}

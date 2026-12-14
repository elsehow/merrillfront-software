//! Source-price continuity through priced custody changes and full disposal.
//! Aggregate rounding must not change an already-established security quote.
//! These are modeled unit prices, not verified household tax-property identities.

use super::Sleeve;
use domain::symbol::Symbol;
use std::collections::{BTreeMap, BTreeSet};

/// The same compensated pricing sum for valuation and custody compaction.
/// Keeping both coordinates identical preserves all subsequent additions.
#[derive(Clone, Copy, Default)]
pub(crate) struct PricingUnits {
    sum: f64,
    correction: f64,
}
impl PricingUnits {
    pub(crate) fn adding(mut self, units: f64) -> Self {
        let next = self.sum + units;
        self.correction += if self.sum.abs() >= units.abs() {
            (self.sum - next) + units
        } else {
            (units - next) + self.sum
        };
        self.sum = next;
        self
    }
    pub(crate) fn total(self) -> f64 {
        if self.sum.is_finite() {
            self.sum + self.correction
        } else {
            self.sum
        }
    }
    pub(super) fn identical(self, other: Self) -> bool {
        self.sum.to_bits() == other.sum.to_bits()
            && self.correction.to_bits() == other.correction.to_bits()
    }
}

/// A priced custody operation can round its aggregate value without changing
/// the security quote. Keep that quote with the exact displayed state it priced.
#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(try_from = "UncheckedQuoteAnchor")]
pub struct QuoteAnchor {
    price: f64,
    value: f64,
    units: f64,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct UncheckedQuoteAnchor {
    price: f64,
    value: f64,
    units: f64,
}

impl QuoteAnchor {
    fn checked(price: f64, value: f64, units: f64) -> Result<Self, &'static str> {
        let marked = price * units;
        if !price.is_finite()
            || price <= 0.
            || !units.is_finite()
            || units <= 0.
            || !value.is_finite()
            || value <= 0.
            || !marked.is_finite()
            || (marked - value).abs() > value.abs().max(1.) * 8. * f64::EPSILON
        {
            return Err("source quote differs from priced custody");
        }
        Ok(Self {
            price,
            value,
            units,
        })
    }
}

impl TryFrom<UncheckedQuoteAnchor> for QuoteAnchor {
    type Error = &'static str;
    fn try_from(raw: UncheckedQuoteAnchor) -> Result<Self, Self::Error> {
        Self::checked(raw.price, raw.value, raw.units)
    }
}

impl super::PortfolioState {
    /// A synthetic fund has a price before any particular account buys it.
    /// Seed the same opening quote in the unheld sleeves. They follow all
    /// subsequent market and ex-distribution rows, even while empty. This
    /// uses the existing checkpointed unheld quotes, with no phantom lots.
    pub(crate) fn bind_index_quotes(&mut self) -> Result<(), &'static str> {
        use domain::asset_class::AssetClass;
        for class in [AssetClass::Equity, AssetClass::Bond] {
            let symbol = super::synthetic_symbol(class, domain::AccountType::Taxable);
            let mut price: Option<f64> = None;
            let mut missing = vec![];
            for (id, account) in &mut self.accounts {
                if account.overlay_managed
                    || super::constant_priced(account.account_type)
                    || self.replacement_journal.security(&symbol, *id).1.is_some()
                {
                    continue;
                }
                let sleeve = if class == AssetClass::Equity {
                    &mut account.equity
                } else {
                    &mut account.bond
                };
                let common = sleeve.common_quote();
                let mut held = false;
                for lot in sleeve
                    .lots
                    .iter()
                    .filter(|l| l.quantity > 0. && l.symbol == symbol)
                {
                    let quote = common * lot.price_weight;
                    if !quote.is_finite() || quote <= 0. {
                        return Err("invalid synthetic index opening quote");
                    }
                    if let Some(first) = price
                        && (first - quote).abs() > 1e-10 * first.max(1.)
                    {
                        return Err("conflicting synthetic index opening quotes");
                    }
                    price.get_or_insert(quote);
                    held = true;
                }
                if !held && account.purchase_policy.is_none() {
                    missing.push(sleeve);
                }
            }
            let price = price.unwrap_or(f64::from(portfolio::units::SYNTHETIC_SHARE_PRICE));
            for sleeve in missing {
                sleeve.unheld_quotes.entry(symbol.clone()).or_insert(price);
            }
        }
        Ok(())
    }
}

impl Sleeve {
    /// Source quote if the priced state is unchanged; otherwise the current
    /// aggregate establishes a new quote (for example an external market mark).
    pub(crate) fn common_quote(&self) -> f64 {
        self.quote_for_units(self.pricing_units())
    }

    // Pricing units sum across the entire sleeve. Callers that just
    // checked for a live position already have this total.
    fn quote_for_units(&self, units: f64) -> f64 {
        if let Some(anchor) = self.quote_anchor
            && anchor.value == self.value()
            && anchor.units == units
        {
            return anchor.price;
        }
        if units > 0. { self.value() / units } else { 0. }
    }

    /// Preserve an already-established price through a custody-only change.
    /// Reject an economic value mismatch rather than hiding it in a new quote.
    pub(crate) fn retain_source_quote(&mut self, price: f64) -> Result<(), &'static str> {
        let units = self.pricing_units();
        if units == 0. && self.value() == 0. {
            self.quote_anchor = None;
            return Ok(());
        }
        let anchor = QuoteAnchor::checked(price, self.value(), units)?;
        self.quote_anchor = (self.value() / units != price).then_some(anchor);
        Ok(())
    }

    /// Commit custody's priced value after a purchase. Bound the correction
    /// first; this prevents repeated sub-ULP credits accumulating into repricing.
    pub(crate) fn reconcile_source_quote(&mut self, price: f64) -> Result<(), &'static str> {
        self.retain_source_quote(price)?;
        self.set_value(price * self.pricing_units());
        self.retain_source_quote(price)
    }

    /// Capture before changing quantities OR value. Never snapshot the
    /// intermediate state between a quantity drain and its dollar debit.
    pub(crate) fn disposal_quotes(&self) -> BTreeMap<Symbol, f64> {
        let units = self.pricing_units();
        if self.value() <= 0. || units <= 0. {
            return BTreeMap::new();
        }
        let scale = self.quote_for_units(units);
        let mut quotes = BTreeMap::new();
        for lot in self.lots.iter().filter(|lot| lot.quantity > 0.) {
            quotes
                .entry(lot.symbol.clone())
                .or_insert(scale * lot.price_weight);
        }
        quotes
    }

    /// Keep only prices whose last units left. No second source of live prices.
    pub(crate) fn retain_exited_quotes(&mut self, before: BTreeMap<Symbol, f64>) {
        let live: BTreeSet<_> = self
            .lots
            .iter()
            .filter(|lot| lot.quantity > 0.)
            .map(|lot| &lot.symbol)
            .collect();
        self.unheld_quotes
            .retain(|symbol, _| !live.contains(symbol));
        self.unheld_quotes.extend(
            before
                .into_iter()
                .filter(|(symbol, _)| !live.contains(symbol)),
        );
    }

    pub(super) fn clear_positions(&mut self) {
        let before = self.disposal_quotes();
        self.set_value(0.);
        self.lots.clear();
        self.retain_exited_quotes(before);
    }

    /// The same leg return/ex-distribution factor as the held sleeve, including
    /// months with no position. This never changes money, shares or tax cost.
    pub(super) fn advance_unheld_quotes(&mut self, factor: f64) {
        for quote in self.unheld_quotes.values_mut() {
            *quote *= factor;
        }
    }

    pub(super) fn advance_unheld_security_quotes(&mut self, factors: &BTreeMap<String, f64>) {
        for (symbol, quote) in &mut self.unheld_quotes {
            let factor = *factors
                .get(symbol.as_str())
                .unwrap_or_else(|| panic!("security risk lacks unheld symbol {}", symbol.as_str()));
            assert!(
                factor.is_finite() && factor > 0.,
                "invalid security gross return"
            );
            *quote *= factor;
        }
    }

    /// The price of one unit of `symbol` here: a held lot's, or the quote kept
    /// since its last unit left. None if the sleeve has no price for it.
    pub(super) fn quote_of(&self, symbol: &Symbol) -> Option<f64> {
        let units = self.pricing_units();
        (self.value() > 0. && units > 0.)
            .then(|| {
                self.lots
                    .iter()
                    .find(|lot| lot.quantity > 0. && lot.symbol == *symbol)
                    .map(|lot| self.quote_for_units(units) * lot.price_weight)
            })
            .flatten()
            .or_else(|| self.unheld_quotes.get(symbol).copied())
            .filter(|price| price.is_finite() && *price > 0.)
    }

    /// Return (unit price, relative price weight) before minting. New synthetic
    /// properties establish their original coordinate once; an exited property
    /// reuses its continuously modeled price instead of restarting at inception.
    pub(super) fn purchase_quote(&self, symbol: &str) -> (f64, f64) {
        let units = self.pricing_units();
        let live_scale = (self.value() > 0. && units > 0.).then(|| self.quote_for_units(units));
        if let Some(scale) = live_scale
            && let Some(lot) = self
                .lots
                .iter()
                .find(|lot| lot.quantity > 0. && lot.symbol.as_str() == symbol)
        {
            return (scale * lot.price_weight, lot.price_weight);
        }
        let price = self
            .unheld_quotes
            .get(&Symbol::new(symbol))
            .copied()
            .unwrap_or(f64::from(portfolio::units::SYNTHETIC_SHARE_PRICE));
        assert!(
            price.is_finite() && price > 0.,
            "invalid acquisition unit quote"
        );
        (price, live_scale.map_or(1., |scale| price / scale))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::PortfolioState;
    use domain::{asset_class::AssetClass, currency::Currency, id::AccountId, time::Date};

    fn at() -> Date {
        Date::from_ymd(2026, 6, 1).unwrap()
    }
    fn book(stock: bool) -> (PortfolioState, AccountId) {
        let mut p = PortfolioState::new(10_000., if stock { 1. } else { 0. });
        let id = *p.accounts.keys().next().unwrap();
        let account = p.accounts.get_mut(&id).unwrap();
        let sleeve = if stock {
            &mut account.equity
        } else {
            &mut account.bond
        };
        sleeve.lots[0].quantity = 100.;
        sleeve.lots[0].basis.us_per_unit = 80.;
        (p, id)
    }
    fn approx(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-8, "{a} != {b}");
    }

    #[test]
    fn source_quote_survives_aggregate_rounding_and_checkpoint_roundtrip() {
        let (mut p, id) = book(true);
        let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
        let price = sleeve.common_quote();
        sleeve.set_value(sleeve.value().next_up());
        assert_ne!(sleeve.common_quote(), price);
        sleeve.retain_source_quote(price).unwrap();
        assert_eq!(sleeve.common_quote(), price);
        let json = serde_json::to_vec(sleeve).unwrap();
        let mut restored: Sleeve = serde_json::from_slice(&json).unwrap();
        assert_eq!(restored.common_quote(), price);
        let before = restored.clone();
        assert!(restored.retain_source_quote(price * 1.01).is_err());
        assert_eq!(restored, before);
        // A genuine subsequent market mark must invalidate the old snapshot.
        restored.set_value(restored.value() * 0.9);
        assert_ne!(restored.common_quote(), price);
        assert!(
            serde_json::from_value::<QuoteAnchor>(serde_json::json!({
                "price": 100., "value": 50., "units": 1.
            }))
            .is_err()
        );
    }

    #[test]
    fn scalar_reconciliation_cannot_invent_a_negative_bond_position() {
        for (opening, target) in [(11., 0.1), (11., 100.), (100_000., 999.)] {
            let mut p = PortfolioState::new(opening, 1.);
            let id = *p.accounts.keys().next().unwrap();
            let account = p.accounts.get_mut(&id).unwrap();
            let lots = account.equity.lots.clone();
            account.reconcile_to(target);
            assert_eq!(account.balance(), target);
            assert_eq!(account.bond.value(), 0.);
            assert!(account.bond.lots.is_empty());
            assert_eq!(account.equity.lots, lots);
            let trade = crate::rebalance::plan_rebalance(
                account.equity.value(),
                account.bond.value(),
                1.,
                0.,
                0.,
            );
            assert_eq!(trade, crate::rebalance::RebalancePlan::default());
            account.grow_sleeves(0.01, 0.02);
            assert_eq!(account.bond.value(), 0.);
            assert!(account.equity.value() > target);
        }
    }

    #[test]
    fn scalar_depletion_clears_rounding_custody_and_retains_purchase_price() {
        for (stock, priority) in [false, true].into_iter().flat_map(|stock| {
            [
                crate::withdrawal_sourcing::SleevePriority::ProRata,
                crate::withdrawal_sourcing::SleevePriority::EquityFirst,
                crate::withdrawal_sourcing::SleevePriority::BondFirst,
            ]
            .map(|priority| (stock, priority))
        }) {
            let (mut p, id) = book(stock);
            let account = p.accounts.get_mut(&id).unwrap();
            let sleeve = if stock {
                &mut account.equity
            } else {
                &mut account.bond
            };
            // The priced withdrawal and scalar budget round independently.
            // A terminal budget of zero may leave a positive sub-cent receipt.
            sleeve.lots[0].quantity = 1.04638520070921e-14;
            sleeve.set_value(sleeve.lots[0].quantity * 100.);
            let symbol = sleeve.lots[0].symbol.clone();
            account.reconcile_to_sourced(0., priority);
            assert_eq!(account.balance(), 0.);
            assert!(account.equity.lots.is_empty() && account.bond.lots.is_empty());
            account.grow_sleeves(0.01, 0.01);
            let sleeve = if stock {
                &mut account.equity
            } else {
                &mut account.bond
            };
            approx(sleeve.purchase_quote(symbol.as_str()).0, 101.);
            sleeve.credit_minting_lot(
                101.,
                at(),
                if stock {
                    AssetClass::Equity
                } else {
                    AssetClass::Bond
                },
                symbol.as_str(),
                1.,
            );
            approx(sleeve.lots[0].quantity, 1.);
            approx(sleeve.value(), 101.);
            let restored: Sleeve =
                serde_json::from_slice(&serde_json::to_vec(sleeve).unwrap()).unwrap();
            assert_eq!(restored, *sleeve);
        }
    }

    #[test]
    fn near_total_consumption_preserves_each_retained_sleeve_quote() {
        for fraction in [0.0531625, 0.5, 0.9468375] {
            let mut p = PortfolioState::new(850851.6775431416, fraction);
            let id = *p.accounts.keys().next().unwrap();
            let valuation = p.accounting_valuation();
            let account = p.accounts.get_mut(&id).unwrap();
            let prices = [account.equity.common_quote(), account.bond.common_quote()];
            let opening = account.balance();
            let receipt = account.withdraw_for_consumption(
                opening.next_down(),
                crate::withdrawal_sourcing::SleevePriority::ProRata,
                at(),
                valuation,
                0.,
            );
            assert!((opening - receipt.amount - account.balance()).abs() <= opening * f64::EPSILON);
            for (sleeve, price) in [(&account.equity, prices[0]), (&account.bond, prices[1])] {
                if sleeve.pricing_units() > 0. {
                    assert!(sleeve.value() > 0.);
                    assert_eq!(sleeve.common_quote(), price);
                }
            }
            account.grow_sleeves(0.01, 0.01);
        }
    }

    #[test]
    fn scalar_reconciliation_keeps_sub_ulp_bond_value() {
        let mut p = PortfolioState::new(1., 1.);
        let id = *p.accounts.keys().next().unwrap();
        let account = p.accounts.get_mut(&id).unwrap();
        account.bond = account.equity.clone();
        account.bond.lots[0].quantity = 1e-20;
        account.bond.set_value(1e-20);
        account.reconcile_to(2.);
        assert_eq!(account.balance(), 2.);
        assert_eq!(account.bond.value(), 2e-20);
        account.grow_sleeves(0.01, 0.01);
        assert!(account.bond.value() > 0.);
    }

    #[test]
    fn repeated_market_marks_do_not_accumulate_custody_rounding() {
        for stock in [false, true] {
            let (mut p, id) = book(stock);
            let account = p.accounts.get_mut(&id).unwrap();
            let sleeve = if stock {
                &mut account.equity
            } else {
                &mut account.bond
            };
            sleeve.set_value(12_345.67);
            sleeve.lots[0].quantity = sleeve.value();
            let original_lots = sleeve.lots.clone();
            let mut price = sleeve.common_quote();
            // A quiet multi-decade path used to grow value and quote separately,
            // eventually exceeding the custody invariant by floating-point drift.
            for _ in 0..1200 {
                price *= 1.003;
                account.grow_sleeves(0.003, 0.003);
                let sleeve = if stock {
                    &account.equity
                } else {
                    &account.bond
                };
                assert_eq!(sleeve.common_quote(), price);
                assert_eq!(sleeve.lots, original_lots);
                let restored: Sleeve =
                    serde_json::from_slice(&serde_json::to_vec(sleeve).unwrap()).unwrap();
                assert_eq!(restored, *sleeve);
            }
        }
    }

    #[test]
    fn repeated_purchases_preserve_source_prices_and_genuine_embedded_gain() {
        let (mut p, id) = book(true);
        let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
        let price = sleeve.common_quote();
        for _ in 0..100 {
            sleeve.credit_minting_lot(0.01, at(), AssetClass::Equity, "SYNTH_STOCKS", 1.);
            assert_eq!(sleeve.common_quote(), price);
        }
        let receipt =
            crate::realization::realize_taxable_withdrawal_at_fx(sleeve, sleeve.value(), at(), 1.);
        assert_eq!(receipt.sells[0].tax.us_gain, 2000.);
        assert!(receipt.sells[1..].iter().all(|sale| sale.tax.us_gain == 0.));
    }

    #[test]
    fn full_exit_market_and_dividend_then_reentry_keeps_share_units() {
        let (mut p, id) = book(true);
        let sold = crate::realization::realize_taxable_withdrawal_at_fx(
            &p.accounts[&id].equity,
            10_000.,
            at(),
            1.,
        );
        p.drain_lots(&id, &sold.decrements);
        p.apply_rebalance(&id, 10_000., 0., at(), 0, &mut 0);
        p.coalesce_long_term_lots(at());
        assert!(p.accounts[&id].equity.lots.is_empty());
        approx(
            p.accounts[&id].equity.unheld_quotes[&Symbol::new("SYNTH_STOCKS")],
            100.,
        );
        p.grow_with_bond_income(0.1, 0., 0., &BTreeMap::new(), 0., at());
        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.2)]));
        let receipts = p.emit_account_dividends(
            &crate::foreign_dividend::DividendYields {
                us_qualified: 0.1,
                ca_eligible: 0.,
                foreign_qualified: 0.,
                foreign_ordinary: 0.,
                withholding_qualified: 0.,
                withholding_ordinary: 0.,
            },
            at(),
        );
        assert!(receipts.is_empty());
        approx(p.accounts[&id].balance(), 10_000.); // No phantom wealth or cash dividend.
        let sold = crate::realization::realize_taxable_withdrawal_at_fx(
            &p.accounts[&id].bond,
            1188.,
            at(),
            1.,
        );
        p.drain_lots(&id, &sold.decrements);
        p.apply_rebalance(&id, 0., 1188., at(), 0, &mut 1);
        let sleeve = &p.accounts[&id].equity;
        approx(sleeve.lots[0].quantity, 10.);
        approx(sleeve.lots[0].basis.us_per_unit, 118.8);
        assert!(sleeve.unheld_quotes.is_empty());
        assert_eq!(sleeve.lots[0].purchased_at, Some(at()));
        approx(p.accounts[&id].balance(), 10_000.);
    }

    #[test]
    fn exited_quote_does_not_follow_a_different_held_company() {
        let (mut p, id) = book(true);
        let a = &mut p.accounts.get_mut(&id).unwrap().equity;
        a.set_value(12_000.);
        a.lots[0].symbol = Symbol::new("A");
        a.lots[0].price_weight = 100.;
        let first = a.lots[0].id;
        let mut b = a.lots[0].clone();
        b.id = domain::id::LotId::new();
        b.symbol = Symbol::new("B");
        b.quantity = 10.;
        b.price_weight = 200.;
        a.lots.push(b);
        p.drain_lots(
            &id,
            &[crate::realization::LotDecrement {
                lot_id: first,
                shares: 100.,
            }],
        );
        let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
        sleeve.set_value(sleeve.value() - 10_000.);
        p.grow_with_bond_income(0.1, 0., 0., &BTreeMap::new(), 0., at());
        p.apply_security_returns(&BTreeMap::from([("A".into(), 2.), ("B".into(), 0.5)]));
        let a = &mut p.accounts.get_mut(&id).unwrap().equity;
        approx(a.value(), 1100.);
        approx(a.unheld_quotes[&Symbol::new("A")], 220.);
        a.credit_minting_lot(2200., at(), AssetClass::Equity, "A", 1.);
        approx(a.lots.last().unwrap().quantity, 10.);
        approx(a.value(), 3300.);
        let b = a
            .lots
            .iter()
            .find(|lot| lot.symbol.as_str() == "B")
            .unwrap();
        approx(a.value() / a.pricing_units() * b.price_weight, 110.);
        assert!(a.unheld_quotes.is_empty());
    }

    #[test]
    fn consumption_gift_tax_and_exogenous_full_drains_preserve_quotes() {
        for mode in 0..3 {
            let (mut p, id) = book(true);
            let valuation = p.accounting_valuation();
            if mode == 0 {
                let account = p.accounts.get_mut(&id).unwrap();
                let receipt = account.withdraw_for_consumption(
                    10_000.,
                    crate::withdrawal_sourcing::SleevePriority::ProRata,
                    at(),
                    valuation,
                    5000.,
                );
                approx(receipt.charitable_fmv, 5000.);
            } else if mode == 1 {
                p.withdraw_tax_attribution(
                    &BTreeMap::from([(id, Currency::from_f64_retain(10_000.))]),
                    at(),
                );
            } else {
                p.accounts.get_mut(&id).unwrap().drain_pro_rata(0.);
            }
            let sleeve = &p.accounts[&id].equity;
            assert!(sleeve.lots.is_empty());
            approx(sleeve.value(), 0.);
            approx(sleeve.unheld_quotes[&Symbol::new("SYNTH_STOCKS")], 100.);
        }
    }

    #[test]
    fn unheld_bonds_keep_ex_distribution_price_without_earning_cash() {
        let (mut p, id) = book(false);
        p.accounts.get_mut(&id).unwrap().drain_pro_rata(0.);
        p.grow_with_bond_income(0., 0.1, 0., &BTreeMap::new(), 0.1 / 1.1, at());
        assert!(p.take_investment_income().is_empty());
        let sleeve = &mut p.accounts.get_mut(&id).unwrap().bond;
        approx(sleeve.unheld_quotes[&Symbol::new("SYNTH_BONDS")], 100.);
        sleeve.credit_minting_lot(500., at(), AssetClass::Bond, "SYNTH_BONDS", 1.);
        approx(sleeve.lots[0].quantity, 5.);
        approx(sleeve.lots[0].basis.us_per_unit, 100.);
    }

    #[test]
    fn partial_disposal_has_only_one_live_quote_source() {
        let (mut p, id) = book(true);
        let lot = p.accounts[&id].equity.lots[0].id;
        p.drain_lots(
            &id,
            &[crate::realization::LotDecrement {
                lot_id: lot,
                shares: 50.,
            }],
        );
        p.apply_rebalance(&id, 5000., 0., at(), 0, &mut 0);
        assert!(p.accounts[&id].equity.unheld_quotes.is_empty());
        approx(
            p.accounts[&id].equity.purchase_quote("SYNTH_STOCKS").0,
            100.,
        );
    }

    #[test]
    fn conflicting_opening_quotes_are_refused_unless_the_symbols_represent_different_funds() {
        let (mut p, _) = book(false);
        let (other, second) = book(false);
        p.accounts.extend(other.accounts);
        p.accounts.get_mut(&second).unwrap().bond.set_value(18_528.);
        assert_eq!(
            p.bind_index_quotes(),
            Err("conflicting synthetic index opening quotes")
        );
        p.bind_fund_routes(&crate::account_market::FundRoutes::new(
            [],
            [(second, false)],
        ));
        p.bind_index_quotes().unwrap();
    }

    #[test]
    fn first_purchase_in_another_account_uses_the_index_ex_distribution_quote() {
        let (mut p, first) = book(false);
        let (other, second) = book(true);
        p.accounts.extend(other.accounts);
        p.bind_index_quotes().unwrap();
        p.recompute_aggregate_cache();
        p.grow_with_bond_income(0., 0.25, 0., &BTreeMap::new(), 0.04, at());
        p.take_investment_income();
        // Both accounts see the same $120 bond price after reinvestment.
        // The second account has never held a bond.
        assert!(p.accounts[&second].bond.lots.is_empty());
        approx(
            p.accounts[&first].bond.purchase_quote("SYNTH_BONDS").0,
            120.,
        );
        approx(
            p.accounts[&second].bond.purchase_quote("SYNTH_BONDS").0,
            120.,
        );
        let sold = crate::realization::realize_taxable_withdrawal_at_fx(
            &p.accounts[&second].equity,
            600.,
            at(),
            1.,
        );
        p.drain_lots(&second, &sold.decrements);
        p.apply_rebalance(&second, 600., 0., at(), 0, &mut 0);
        let lot = &p.accounts[&second].bond.lots[0];
        approx(lot.quantity, 5.);
        approx(lot.basis.us_per_unit, 120.);
        p.grow_with_bond_income(0., 0.5, 0., &BTreeMap::new(), 0., at());
        for id in [first, second] {
            approx(p.accounts[&id].bond.purchase_quote("SYNTH_BONDS").0, 180.);
        }
    }

    #[test]
    fn a_balance_without_units_does_not_inflate_the_price_of_a_new_purchase() {
        let (mut p, id) = book(true);
        p.accounts.get_mut(&id).unwrap().bond.set_value(4_000.);
        let sold = crate::realization::realize_taxable_withdrawal_at_fx(
            &p.accounts[&id].equity,
            500.,
            at(),
            1.,
        );
        p.drain_lots(&id, &sold.decrements);
        let acquired = p.apply_rebalance_with_acquisitions(&id, 500., 0., at(), 0, &mut 0);
        assert!(acquired.is_empty());
        assert!(p.accounts[&id].bond.lots.is_empty());
        approx(p.accounts[&id].bond.value(), 4_500.);
        approx(p.accounts[&id].balance(), 14_000.);
    }

    #[test]
    fn held_and_unheld_quotes_follow_the_same_market_and_distribution_rows() {
        for stock in [false, true] {
            let (mut held, id) = book(stock);
            let mut exited = held.clone();
            exited.accounts.get_mut(&id).unwrap().drain_pro_rata(0.);
            // Named bond observations differ deliberately from the base leg.
            // Both books must use that observation and the same residual row.
            for (stocks, bonds, inflation, residual, distribution) in [
                (0.12, -0.03, 0.02, 1.1, 0.01),
                (-0.20, 0.05, -0.01, 0.8, 0.03),
                (0.03, 0.02, 0.01, 1.05, 0.02),
            ] {
                for p in [&mut held, &mut exited] {
                    p.grow_with_market_income(
                        crate::portfolio_state::investment_income::MarketMonth {
                            stocks,
                            bonds: 0.4,
                            inflation,
                            bill_nominal_price_return: None,
                            bond_income: 0.1,
                            at: at(),
                        },
                        &BTreeMap::new(),
                        &BTreeMap::from([(
                            id,
                            crate::account_market::Observation::Bond {
                                real_return: bonds,
                                cash_fraction: distribution,
                                income: crate::account_market::IncomeKind::Interest,
                                capital_fraction: 0.,
                                capital_distributions: None,
                            },
                        )]),
                    );
                    p.take_investment_income();
                    p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), residual)]));
                    p.emit_account_dividends(
                        &crate::foreign_dividend::DividendYields {
                            us_qualified: distribution,
                            ca_eligible: 0.,
                            foreign_qualified: 0.,
                            foreign_ordinary: 0.,
                            withholding_qualified: 0.,
                            withholding_ordinary: 0.,
                        },
                        at(),
                    );
                }
                let (live, unheld, symbol) = if stock {
                    (
                        &held.accounts[&id].equity,
                        &exited.accounts[&id].equity,
                        "SYNTH_STOCKS",
                    )
                } else {
                    (
                        &held.accounts[&id].bond,
                        &exited.accounts[&id].bond,
                        "SYNTH_BONDS",
                    )
                };
                approx(
                    live.purchase_quote(symbol).0,
                    unheld.purchase_quote(symbol).0,
                );
                approx(exited.total_balance(), 0.);
            }
        }
    }
}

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
    fn near(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-9, "{a} != {b}");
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
}

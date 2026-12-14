//! The record of a custody opening: who owns each account it binds, and what
//! property each lot is. It keeps no cost: each owner's Canadian cost of each
//! property is the proved books' (`portfolio::Books::canadian_pools`, ITA
//! s. 47(1)), and every sale's cost is taken on them.
//!
//! One property per security: each lot of a security is declared the same
//! property, and no two securities are declared one property. Canada pools
//! a taxpayer's identical properties (s. 47(1)); the household names them by
//! one security, so the books key each pool by that security alone.
//!
//! Callers supply the property of each lot; symbols, account labels and
//! prices are never used to invent one. This is custody, not a tax book or a
//! household completeness attestation; joint attribution is unsupported.
use domain::{
    AccountType,
    currency::CurrencyFacet,
    id::{AccountId, LotId, MemberId},
    symbol::Symbol,
    tax_attribution::TaxAttribution,
};
use portfolio::{Account, Holdings};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// The property a lot is, as its custody declares it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PropertyBinding {
    pub account: AccountId,
    pub lot: LotId,
    pub property: String,
    /// Shares of the property per native unit of the lot, as declared.
    pub shares_per_native_unit: Decimal,
}

/// An opening sale as the proved books made it, in hundred-millionths of a
/// share and cents: its shares, its proceeds in each country's currency and
/// the cost each country's record gave up. A run recomputes the sale's
/// receipt from it when it seeds the opening.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BookedSale {
    pub units: u64,
    pub proceeds: u64,
    pub ca_proceeds: u64,
    pub us_basis: u64,
    pub ca_basis: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
struct Position {
    owner: MemberId,
    symbol: Symbol,
    property: String,
    native_units: Decimal,
    shares_per_native_unit: Decimal,
}

/// Whether Canada keeps an account's cost in its owner's pools: a market
/// account Canada taxes as it arises (ITA s. 3, s. 47(1)), an ordinary
/// account, or a 529 plan or an HSA, which Canada does not shelter
/// (`crate::treatment::CANADA`; our reading, as its holder's).
pub fn pools_canadian_cost(kind: AccountType) -> bool {
    kind != AccountType::Cash && !crate::treatment::CANADA.shelters(kind)
}

fn taxable(kind: AccountType) -> bool {
    matches!(kind, AccountType::Taxable | AccountType::CaNonRegistered)
}

/// Every lot an opening binds, sold or not, with its owner and property; the
/// accounts it binds, those Canada pools in and those only observed (a
/// retirement account, whose purchases may replace a loss).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Custody {
    #[serde(serialize_with = "entries")]
    positions: BTreeMap<(AccountId, LotId), Position>,
    /// Accounts Canada pools in: ordinary accounts, 529 plans and HSAs.
    owners: BTreeMap<AccountId, MemberId>,
    /// Accounts observed only, outside every pool.
    observed: BTreeMap<AccountId, MemberId>,
    currencies: BTreeMap<AccountId, CurrencyFacet>,
    kinds: BTreeMap<AccountId, AccountType>,
    excluded_accounts: BTreeSet<AccountId>,
    /// Each lot's opening sale, as the books made it.
    #[serde(serialize_with = "entries")]
    sales: BTreeMap<(AccountId, LotId), BookedSale>,
}

fn entries<S: serde::Serializer, K: Serialize, V: Serialize>(
    map: &BTreeMap<K, V>,
    s: S,
) -> Result<S::Ok, S::Error> {
    map.iter().collect::<Vec<_>>().serialize(s)
}

impl Custody {
    /// Bind each ordinary account's opening custody: every lot holding shares
    /// needs exactly one binding, and the account one sole owner.
    pub fn open(
        accounts: &BTreeMap<AccountId, Account>,
        holdings: &Holdings,
        bindings: &[PropertyBinding],
    ) -> Result<Self, &'static str> {
        let mut declared = declared(bindings)?;
        let mut custody = Self {
            positions: BTreeMap::new(),
            owners: BTreeMap::new(),
            observed: BTreeMap::new(),
            currencies: BTreeMap::new(),
            kinds: BTreeMap::new(),
            sales: BTreeMap::new(),
            excluded_accounts: accounts
                .iter()
                .filter(|(_, a)| !taxable(a.account_type))
                .map(|(id, _)| *id)
                .collect(),
        };
        for (id, held) in &holdings.per_account {
            let account = accounts
                .get(id)
                .ok_or("custody holdings account has no structure")?;
            if account.id != *id {
                return Err("custody account identity differs");
            }
            if !taxable(account.account_type) {
                continue;
            }
            let TaxAttribution::SoleOwner(owner) = account.tax_attribution else {
                return Err("custody binding requires resolved sole tax ownership");
            };
            custody.owners.insert(*id, owner);
            custody.currencies.insert(*id, account.currency);
            custody.kinds.insert(*id, account.account_type);
            custody.bind_lots(*id, owner, held, &mut declared)?;
        }
        if !declared.is_empty() {
            return Err("custody binding names an absent, empty or excluded position");
        }
        custody.check_one_property_per_security()?;
        Ok(custody)
    }

    /// Bind complete opening custody of accounts outside the ordinary ones: a
    /// 529 plan or an HSA joins its owner's pools (Canada does not shelter
    /// it); a retirement account is observed only, its purchases replacing
    /// a loss as any account's do. Empty accounts are meaningful.
    pub fn bind_observed_holdings(
        &mut self,
        accounts: &BTreeMap<AccountId, Account>,
        holdings: &Holdings,
        bindings: &[PropertyBinding],
    ) -> Result<(), &'static str> {
        let mut declared = declared(bindings)?;
        let mut staged = self.clone();
        for (id, account) in accounts {
            if account.id != *id
                || !staged.excluded_accounts.contains(id)
                || taxable(account.account_type)
                || matches!(
                    account.account_type,
                    AccountType::Cash | AccountType::Ucrp | AccountType::InsuranceCashValue
                )
                || staged.observed.contains_key(id)
            {
                return Err("unsupported or already bound observed account");
            }
            let TaxAttribution::SoleOwner(owner) = account.tax_attribution else {
                return Err("observed custody requires declared sole ownership");
            };
            let held = holdings
                .per_account
                .get(id)
                .ok_or("observed account lacks opening holdings")?;
            staged.kinds.insert(*id, account.account_type);
            staged.currencies.insert(*id, account.currency);
            if pools_canadian_cost(account.account_type) {
                staged.excluded_accounts.remove(id);
                staged.owners.insert(*id, owner);
            } else {
                staged.observed.insert(*id, owner);
            }
            staged.bind_lots(*id, owner, held, &mut declared)?;
        }
        if !declared.is_empty() {
            return Err("observed binding names an absent or empty position");
        }
        staged.check_one_property_per_security()?;
        *self = staged;
        Ok(())
    }

    fn bind_lots(
        &mut self,
        account: AccountId,
        owner: MemberId,
        held: &portfolio::AccountHoldings,
        declared: &mut BTreeMap<(AccountId, LotId), &PropertyBinding>,
    ) -> Result<(), &'static str> {
        for lot in &held.lots {
            let units = lot.quantity.amount();
            if units < Decimal::ZERO {
                return Err("custody short position is unsupported");
            }
            if units == Decimal::ZERO {
                continue;
            }
            let binding = declared
                .remove(&(account, lot.id))
                .ok_or("custody position lacks a property binding")?;
            self.insert(binding, lot.symbol.clone(), units, owner)?;
        }
        Ok(())
    }

    fn insert(
        &mut self,
        binding: &PropertyBinding,
        symbol: Symbol,
        native_units: Decimal,
        owner: MemberId,
    ) -> Result<(), &'static str> {
        if self.positions.contains_key(&(binding.account, binding.lot))
            || binding.property.trim().is_empty()
            || symbol.as_str().trim().is_empty()
            || binding.shares_per_native_unit <= Decimal::ZERO
            || native_units <= Decimal::ZERO
        {
            return Err("invalid or reused custody binding");
        }
        self.positions.insert(
            (binding.account, binding.lot),
            Position {
                owner,
                symbol,
                property: binding.property.clone(),
                native_units,
                shares_per_native_unit: binding.shares_per_native_unit,
            },
        );
        Ok(())
    }

    /// Each security is one property, and each property one security.
    fn check_one_property_per_security(&self) -> Result<(), &'static str> {
        let mut by_symbol = BTreeMap::new();
        let mut by_property = BTreeMap::new();
        for p in self.positions.values() {
            if *by_symbol
                .entry(&p.symbol)
                .or_insert((&p.property, p.shares_per_native_unit))
                != (&p.property, p.shares_per_native_unit)
                || *by_property.entry(&p.property).or_insert(&p.symbol) != &p.symbol
            {
                return Err(
                    "custody declares a security two properties, or a property two securities",
                );
            }
        }
        Ok(())
    }

    /// A lot bought in a bound account at the opening.
    pub fn acquire(
        &mut self,
        binding: PropertyBinding,
        symbol: Symbol,
        native_units: Decimal,
    ) -> Result<(), &'static str> {
        let owner = self.custody_owner(binding.account)?;
        let mut staged = self.clone();
        staged.insert(&binding, symbol, native_units, owner)?;
        staged.check_one_property_per_security()?;
        *self = staged;
        Ok(())
    }

    /// Shares sold out of a bound lot at the opening. The lot stays bound,
    /// with what is left, so a lot all sold is still the custody's.
    pub fn sell(
        &mut self,
        account: AccountId,
        lot: LotId,
        units: Decimal,
    ) -> Result<(), &'static str> {
        let position = self
            .positions
            .get_mut(&(account, lot))
            .ok_or("unknown custody lot")?;
        if units <= Decimal::ZERO || units > position.native_units {
            return Err("custody sale exceeds its lot");
        }
        position.native_units -= units;
        Ok(())
    }

    /// Shares sold out of a bound lot at the opening, as the proved books
    /// sold them: [`Self::sell`], keeping the sale. A lot sells once.
    pub fn sell_booked(
        &mut self,
        account: AccountId,
        lot: LotId,
        units: Decimal,
        sale: BookedSale,
    ) -> Result<(), &'static str> {
        if self.sales.contains_key(&(account, lot)) {
            return Err("an opening lot sells once");
        }
        self.sell(account, lot, units)?;
        self.sales.insert((account, lot), sale);
        Ok(())
    }

    /// The opening sale of a lot, as the books made it.
    pub fn booked_sale(&self, account: AccountId, lot: LotId) -> Option<&BookedSale> {
        self.sales.get(&(account, lot))
    }

    /// Every opening sale, as the books made it.
    pub fn booked_sales(&self) -> impl Iterator<Item = ((AccountId, LotId), &BookedSale)> + '_ {
        self.sales.iter().map(|(key, sale)| (*key, sale))
    }

    /// The owner of any bound account.
    pub fn custody_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.owners
            .get(&account)
            .or_else(|| self.observed.get(&account))
            .copied()
            .ok_or("unknown custody owner")
    }

    /// The owner of an account Canada pools in.
    pub fn tax_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.owners
            .get(&account)
            .copied()
            .ok_or("unknown custody tax owner")
    }

    /// The accounts Canada pools in, with their owners.
    pub fn tax_accounts(&self) -> impl Iterator<Item = (AccountId, MemberId)> + '_ {
        self.owners.iter().map(|(id, owner)| (*id, *owner))
    }

    /// The accounts observed only, with their owners.
    pub fn observed_accounts(&self) -> impl Iterator<Item = (AccountId, MemberId)> + '_ {
        self.observed.iter().map(|(id, owner)| (*id, *owner))
    }

    /// The type of a bound account.
    pub fn account_type(&self, account: AccountId) -> Option<AccountType> {
        self.kinds.get(&account).copied()
    }

    /// The pricing currency of a bound account.
    pub fn account_currency(&self, account: AccountId) -> Option<CurrencyFacet> {
        self.currencies.get(&account).copied()
    }

    /// A bound lot's property and its shares per native unit.
    pub fn property_units(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<(&str, Decimal), &'static str> {
        let p = self
            .positions
            .get(&(account, lot))
            .ok_or("unknown custody lot")?;
        Ok((&p.property, p.shares_per_native_unit))
    }

    /// A bound lot's security and the native units it still holds.
    pub fn native_position(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<(&Symbol, Decimal), &'static str> {
        let p = self
            .positions
            .get(&(account, lot))
            .ok_or("unknown custody lot")?;
        Ok((&p.symbol, p.native_units))
    }

    /// One account's bound lots, sold out ones included.
    pub fn account_positions(
        &self,
        account: AccountId,
    ) -> Result<impl Iterator<Item = (LotId, &Symbol, Decimal)>, &'static str> {
        self.custody_owner(account)?;
        Ok(self.positions.iter().filter_map(move |((a, lot), p)| {
            (*a == account).then_some((*lot, &p.symbol, p.native_units))
        }))
    }

    /// The property each bound security is.
    pub fn properties(&self) -> BTreeMap<Symbol, String> {
        self.positions
            .values()
            .map(|p| (p.symbol.clone(), p.property.clone()))
            .collect()
    }

    /// Check native custody against the record: every lot holding shares in
    /// a bound account is bound, with the same units and security, and no
    /// bound lot holding shares is missing. An account neither bound nor
    /// excluded is refused.
    pub fn check_custody(&self, holdings: &Holdings) -> Result<(), &'static str> {
        let mut seen = BTreeSet::new();
        for (account, held) in &holdings.per_account {
            if self.custody_owner(*account).is_err() {
                if self.excluded_accounts.contains(account) {
                    continue;
                }
                return Err("native custody contains an unbound account");
            }
            for lot in &held.lots {
                if lot.quantity.amount() == Decimal::ZERO {
                    continue;
                }
                let p = self
                    .positions
                    .get(&(*account, lot.id))
                    .ok_or("unbound custody position")?;
                if !seen.insert((*account, lot.id))
                    || lot.quantity.amount() != p.native_units
                    || lot.symbol != p.symbol
                {
                    return Err("native custody differs from its record");
                }
            }
        }
        if self
            .positions
            .iter()
            .any(|(key, p)| p.native_units > Decimal::ZERO && !seen.contains(key))
        {
            return Err("native custody omits a bound position");
        }
        Ok(())
    }

    /// The record under saved names, so its identity does not depend on the
    /// ids one compilation gives the accounts, members and lots.
    pub fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        names.validate()?;
        let Self {
            positions,
            owners,
            observed,
            currencies,
            kinds,
            excluded_accounts,
            sales,
        } = self;
        let positions = positions
            .iter()
            .map(|((account, lot), p)| {
                Ok((
                    (names.account(*account)?, names.lot(*account, *lot)?),
                    (
                        names.member(p.owner)?,
                        &p.symbol,
                        &p.property,
                        p.native_units,
                        p.shares_per_native_unit,
                    ),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let owned = |map: &BTreeMap<AccountId, MemberId>| {
            map.iter()
                .map(|(account, owner)| Ok((names.account(*account)?, names.member(*owner)?)))
                .collect::<Result<BTreeMap<_, _>, &'static str>>()
        };
        let by_account = |map: &'a BTreeMap<AccountId, _>| {
            map.iter()
                .map(|(account, value)| Ok((names.account(*account)?, value)))
                .collect::<Result<BTreeMap<_, _>, &'static str>>()
        };
        let excluded = excluded_accounts
            .iter()
            .map(|id| names.account(*id))
            .collect::<Result<BTreeSet<_>, _>>()?;
        let sales = sales
            .iter()
            .map(|((account, lot), sale)| {
                Ok(((names.account(*account)?, names.lot(*account, *lot)?), sale))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        Ok((
            "named-custody-v1",
            positions,
            owned(owners)?,
            owned(observed)?,
            by_account(currencies)?,
            kinds
                .iter()
                .map(|(account, kind)| Ok((names.account(*account)?, kind)))
                .collect::<Result<BTreeMap<_, _>, &'static str>>()?,
            excluded,
            sales,
        ))
    }
}

fn declared(
    bindings: &[PropertyBinding],
) -> Result<BTreeMap<(AccountId, LotId), &PropertyBinding>, &'static str> {
    let mut declared = BTreeMap::new();
    for binding in bindings {
        if binding.property.trim().is_empty()
            || binding.shares_per_native_unit <= Decimal::ZERO
            || declared
                .insert((binding.account, binding.lot), binding)
                .is_some()
        {
            return Err("invalid or duplicate custody property binding");
        }
    }
    Ok(declared)
}

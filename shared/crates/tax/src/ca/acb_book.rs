//! Custody and unit binding around the one taxpayer ACB implementation.
//!
//! Callers must supply supported identical-property identities and conversions
//! to a common share unit. Symbols, account labels and market prices are not
//! used to invent them. This is a tax book, not a trade executor or household
//! completeness attestation. Joint/split attribution is explicitly unsupported.
use super::acb::{AcbProjection, RealizedAcbDisposition};
use crate::quantity::{ExactQuantity, ExactUnits};
use domain::{
    AccountType,
    currency::{CAD, Currency},
    id::{AccountId, LotId, MemberId},
    quantity::{Quantity, Share},
    tax_attribution::TaxAttribution,
};
use portfolio::{Account, Holdings};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
pub mod audit;
mod observed;

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PropertyBinding {
    pub account: AccountId,
    pub lot: LotId,
    pub property: String,
    /// Common property shares per one unit in the native lot.
    pub shares_per_native_unit: Decimal,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Position {
    owner: MemberId,
    symbol: domain::symbol::Symbol,
    property: String,
    native_units: Decimal,
    shares_per_native_unit: Decimal,
}

/// Explicit ownership epochs. Every acquisition needs a property/unit binding;
/// cost carryovers must be instructed, never inferred from changed custody.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct Book {
    pools: AcbProjection<Share>,
    positions: BTreeMap<(AccountId, LotId), Position>,
    owners: BTreeMap<AccountId, MemberId>,
    currencies: BTreeMap<AccountId, domain::currency::CurrencyFacet>,
    excluded_accounts: std::collections::BTreeSet<AccountId>,
    // Explicit custody observations outside the taxable pools. These use the
    // same dated journal, but never establish cost or tax entitlement.
    observed: observed::Custody,
    audit: Option<audit::History>,
}

fn taxable(kind: AccountType) -> bool {
    matches!(kind, AccountType::Taxable | AccountType::CaNonRegistered)
}

impl Book {
    /// Convert historical native units using this retained lot's declared
    /// property scale. Does not require those units to remain in live custody.
    /// Unit-coordinate support for ITA §47 pooling and ITA §54 window quantities.
    pub fn historical_property_shares(
        &self,
        account: AccountId,
        lot: LotId,
        units: Decimal,
    ) -> Result<Quantity<Share>, &'static str> {
        let (_, scale) = self.property_units(account, lot)?;
        if units < Decimal::ZERO {
            return Err("negative historical property units");
        }
        crate::arithmetic::exact_nonnegative_product(units, scale)
            .map(Quantity::new)
            .ok_or("historical property units lose precision")
    }

    /// Complete read-only binding, including retired custody and empty pools.
    /// Exhaustive destructuring makes new book fields an explicit schema change.
    /// Stable evidence binding for ITA §47 accounting; supplies no new tax facts.
    pub fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl serde::Serialize + 'a, &'static str> {
        Ok((
            "named-acb-accounting-v5",
            self.named_snapshot_binding(names)?,
            self.audit
                .as_ref()
                .map(|history| history.named_binding(names))
                .transpose()?,
        ))
    }

    fn named_snapshot_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl serde::Serialize + 'a, &'static str> {
        names.validate()?;
        let Self {
            pools,
            positions,
            owners,
            currencies,
            excluded_accounts,
            observed,
            audit: _,
        } = self;
        let positions = positions
            .iter()
            .map(|((account, lot), position)| {
                let Position {
                    owner,
                    symbol,
                    property,
                    native_units,
                    shares_per_native_unit,
                } = position;
                Ok((
                    (names.account(*account)?, names.lot(*account, *lot)?),
                    (
                        names.member(*owner)?,
                        symbol,
                        property,
                        native_units,
                        shares_per_native_unit,
                    ),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let owners = owners
            .iter()
            .map(|(account, owner)| Ok((names.account(*account)?, names.member(*owner)?)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let currencies = currencies
            .iter()
            .map(|(account, currency)| Ok((names.account(*account)?, currency)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let excluded = excluded_accounts
            .iter()
            .map(|id| names.account(*id))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        Ok((
            pools.named_binding(names)?,
            positions,
            owners,
            currencies,
            excluded,
            observed.named_binding(names)?,
        ))
    }

    /// Bind one native snapshot. Every positive taxable position needs one
    /// explicit property/unit binding; no inferred one-share-per-model-unit.
    /// CAD amounts are taken from the supplied basis, never translated at
    /// today's FX or substituted with USD cost.
    /// Adapter for ITA §47(1); ownership/property evidence remains caller-owned.
    pub fn from_holdings(
        accounts: &BTreeMap<AccountId, Account>,
        holdings: &Holdings,
        bindings: &[PropertyBinding],
    ) -> Result<Self, &'static str> {
        let mut declared = BTreeMap::new();
        for binding in bindings {
            if binding.property.trim().is_empty()
                || binding.shares_per_native_unit <= Decimal::ZERO
                || declared
                    .insert((binding.account, binding.lot), binding)
                    .is_some()
            {
                return Err("invalid or duplicate ACB property/unit binding");
            }
        }
        let mut book = Self {
            pools: AcbProjection::new(),
            positions: BTreeMap::new(),
            owners: BTreeMap::new(),
            currencies: BTreeMap::new(),
            audit: None,
            observed: Default::default(),
            excluded_accounts: accounts
                .iter()
                .filter(|(_, a)| !taxable(a.account_type))
                .map(|(id, _)| *id)
                .collect(),
        };
        for (id, held) in &holdings.per_account {
            let account = accounts
                .get(id)
                .ok_or("ACB holdings account has no structure")?;
            if account.id != *id {
                return Err("ACB account identity differs");
            }
            if !taxable(account.account_type) {
                continue;
            }
            let TaxAttribution::SoleOwner(owner) = account.tax_attribution else {
                return Err("ACB binding requires resolved sole tax ownership");
            };
            book.owners.insert(*id, owner);
            book.currencies.insert(*id, account.currency);
            for lot in &held.lots {
                let quantity = lot.quantity.amount();
                if quantity < Decimal::ZERO {
                    return Err("ACB short position is unsupported");
                }
                if quantity == Decimal::ZERO {
                    continue;
                }
                let binding = declared
                    .remove(&(*id, lot.id))
                    .ok_or("ACB position lacks a property/unit binding")?;
                let cost = quantity
                    .checked_mul(lot.basis.ca_per_unit.amount())
                    .filter(|c| *c >= Decimal::ZERO)
                    .ok_or("ACB source cost is invalid")?;
                book.acquire(
                    binding.clone(),
                    lot.symbol.clone(),
                    quantity,
                    Currency::new(cost),
                )?;
            }
        }
        if !declared.is_empty() {
            return Err("ACB binding names an absent, empty or excluded position");
        }
        Ok(book)
    }

    /// Register a new acquisition in a previously bound taxable account. Cost
    /// is nominal CAD at acquisition, including supported capitalized expenses.
    /// Reusing a disposed lot ID is not a new purchase. Updates are validated
    /// before mutating the pool or custody. Authority: ITA §47(1).
    pub fn acquire(
        &mut self,
        binding: PropertyBinding,
        symbol: domain::symbol::Symbol,
        native_units: Decimal,
        cost: Currency<CAD>,
    ) -> Result<(), &'static str> {
        let owner = *self
            .owners
            .get(&binding.account)
            .ok_or("ACB acquisition account is not bound")?;
        if self.positions.contains_key(&(binding.account, binding.lot))
            || binding.property.trim().is_empty()
            || symbol.as_str().trim().is_empty()
            || binding.shares_per_native_unit <= Decimal::ZERO
            || native_units <= Decimal::ZERO
            || cost.amount() < Decimal::ZERO
        {
            return Err("invalid or reused ACB acquisition binding");
        }
        let shares = self
            .acquisition_shares(&binding, native_units)?
            .ok_or("ACB pooled shares lose precision")?
            .amount();
        let prior_units = self.pools.units(owner, &binding.property).amount();
        let prior_cost = self.pools.total_acb(owner, &binding.property).amount();
        let units = prior_units.add(&ExactUnits::from_decimal(shares));
        prior_cost
            .checked_add(cost.amount())
            .and_then(|c| units.divide_money(c))
            .ok_or("ACB pooled cost overflow")?;
        self.pools
            .observe_cost(owner, &binding.property, Quantity::new(shares), cost);
        self.record(
            audit::Mutation::Acquire {
                binding: binding.clone(),
                symbol: symbol.clone(),
                units: native_units,
                cost,
            },
            None,
        );
        self.positions.insert(
            (binding.account, binding.lot),
            Position {
                owner,
                symbol,
                property: binding.property,
                native_units,
                shares_per_native_unit: binding.shares_per_native_unit,
            },
        );
        Ok(())
    }

    /// Check the native-to-property unit conversion without acquiring shares or
    /// changing cost. Owner-pool totals themselves use unbounded coefficients.
    /// Unit-conversion admission for ITA §47(1) accounting and ITA §54 custody
    /// evidence, including explicitly observed non-taxable accounts.
    pub fn acquisition_shares(
        &self,
        binding: &PropertyBinding,
        native_units: Decimal,
    ) -> Result<Option<Quantity<Share>>, &'static str> {
        self.validate_acquisition_binding(binding)?;
        if native_units <= Decimal::ZERO {
            return Err("invalid or reused ACB acquisition binding");
        }
        let Some(shares) = crate::arithmetic::exact_nonnegative_product(
            native_units,
            binding.shares_per_native_unit,
        )
        .filter(|q| *q > Decimal::ZERO) else {
            return Ok(None);
        };
        Ok(Some(Quantity::new(shares)))
    }

    /// Validate a proposed acquisition's identity before deciding whether a
    /// generated order has any representable positive fill. Does not register
    /// the lot, spend cash, create property units, or infer tax eligibility.
    /// Adapter identity evidence for ITA §47(1) identical-property pooling.
    pub fn validate_acquisition_binding(
        &self,
        binding: &PropertyBinding,
    ) -> Result<(), &'static str> {
        self.custody_owner(binding.account)?;
        if self.positions.contains_key(&(binding.account, binding.lot))
            || self
                .observed
                .positions
                .contains_key(&(binding.account, binding.lot))
            || binding.property.trim().is_empty()
            || binding.shares_per_native_unit <= Decimal::ZERO
        {
            return Err("invalid or reused ACB acquisition binding");
        }
        Ok(())
    }

    /// Native custody coordinates for a bound lot, separate from its canonical
    /// pooled shares. Adapter evidence for ITA §47(1), not property inference.
    pub fn native_position(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<(&domain::symbol::Symbol, Decimal), &'static str> {
        let p = self
            .positions
            .get(&(account, lot))
            .or_else(|| self.observed.positions.get(&(account, lot)))
            .ok_or("unknown ACB custody lot")?;
        Ok((&p.symbol, p.native_units))
    }

    /// Bound identical-property key and common shares per native unit. These
    /// are declared coordinates for ITA §47(1), not inferred from the symbol.
    pub fn property_units(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<(&str, Decimal), &'static str> {
        let position = self
            .positions
            .get(&(account, lot))
            .or_else(|| self.observed.positions.get(&(account, lot)))
            .ok_or("unknown ACB custody lot")?;
        Ok((&position.property, position.shares_per_native_unit))
    }

    /// Inspect one account's bound custody, including fully disposed lots.
    /// Accounting adapters use this to detect omitted live positions before
    /// accepting a new custody snapshot. Pooling remains taxpayer-wide under
    /// ITA §47(1); this iterator does not create account-specific cost pools.
    pub fn account_positions(
        &self,
        account: AccountId,
    ) -> Result<impl Iterator<Item = (LotId, &domain::symbol::Symbol, Decimal)>, &'static str> {
        self.custody_owner(account)?;
        Ok(self
            .positions
            .iter()
            .chain(self.observed.positions.iter())
            .filter_map(move |((a, lot), position)| {
                (*a == account).then_some((*lot, &position.symbol, position.native_units))
            }))
    }

    /// Repartition live custody within one account/property/unit convention.
    /// This is neither an acquisition nor a disposition: taxable custody leaves
    /// its ITA §47(1) pool unchanged; observed custody creates no pool. Ownership transfers, corporate
    /// actions and basis adjustments are separate operations, not inferred here.
    /// A destination may retain a source ID or use a never-used ID; retired IDs
    /// cannot be resurrected. Validate all quantities before changing custody.
    pub fn repartition(
        &mut self,
        account: AccountId,
        sources: &[LotId],
        destinations: &[(LotId, Decimal)],
    ) -> Result<(), &'static str> {
        let positions = if self.owners.contains_key(&account) {
            &mut self.positions
        } else if self.observed.owners.contains_key(&account) {
            &mut self.observed.positions
        } else {
            return Err("unknown custody repartition account");
        };
        if sources.is_empty() || destinations.is_empty() {
            return Err("empty ACB custody repartition");
        }
        let source_ids: std::collections::BTreeSet<_> = sources.iter().copied().collect();
        if source_ids.len() != sources.len() {
            return Err("duplicate ACB repartition source");
        }
        let first = positions
            .get(&(account, sources[0]))
            .ok_or("unknown ACB repartition source")?;
        let mut source_units = Vec::with_capacity(sources.len());
        for id in sources {
            let position = positions
                .get(&(account, *id))
                .ok_or("unknown ACB repartition source")?;
            if position.native_units <= Decimal::ZERO
                || position.owner != first.owner
                || position.property != first.property
                || position.symbol != first.symbol
                || position.shares_per_native_unit != first.shares_per_native_unit
            {
                return Err("ACB repartition requires the same live property and units");
            }
            source_units.push(position.native_units);
        }
        let total = ExactUnits::total(source_units).ok_or("negative ACB repartition source")?;
        let mut ids = std::collections::BTreeSet::new();
        for (id, quantity) in destinations {
            if *quantity <= Decimal::ZERO
                || !ids.insert(*id)
                || (positions.contains_key(&(account, *id)) && !source_ids.contains(id))
            {
                return Err("invalid or reused ACB repartition destination");
            }
            crate::arithmetic::exact_nonnegative_product(*quantity, first.shares_per_native_unit)
                .ok_or("ACB repartition destination property conversion loses precision")?;
        }
        let assigned = ExactUnits::total(destinations.iter().map(|(_, quantity)| *quantity))
            .ok_or("negative ACB repartition destination")?;
        if total != assigned {
            return Err("ACB repartition changes total custody");
        }
        let prototype = first.clone();
        for id in sources {
            positions.get_mut(&(account, *id)).unwrap().native_units = Decimal::ZERO;
        }
        for (id, quantity) in destinations {
            positions.insert(
                (account, *id),
                Position {
                    native_units: *quantity,
                    ..prototype.clone()
                },
            );
        }
        self.record(
            audit::Mutation::Repartition {
                account,
                sources: sources.to_vec(),
                destinations: destinations.to_vec(),
            },
            None,
        );
        Ok(())
    }

    /// Sole tax owner established at binding, used to attribute ITA §40(1)(a)
    /// realizations and §47(1) pool adjustments. No household owner inference.
    pub fn tax_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.owners
            .get(&account)
            .copied()
            .ok_or("unknown ACB tax owner")
    }

    /// Bound taxable account/owner coordinates under ITA §47(1). Excluded
    /// sheltered accounts are not represented as taxable cost pools.
    pub fn tax_accounts(&self) -> impl Iterator<Item = (AccountId, MemberId)> + '_ {
        self.owners
            .iter()
            .map(|(account, owner)| (*account, *owner))
    }

    /// Carry all of a declared sole owner's taxable custody and established
    /// property costs into the recipient's pools. Keeps accounts, lot IDs and
    /// native shares unchanged, including different native share scales.
    /// Caller establishes rollover eligibility; no deemed gain is inferred.
    /// Authority: ITA §70(6), with §47(1) recipient identical-property pooling.
    pub fn carry_owner_cost(
        &mut self,
        from: MemberId,
        to: MemberId,
    ) -> Result<Vec<AccountId>, &'static str> {
        if from == to {
            return Err("cost carryover requires a different owner");
        }
        let accounts: Vec<_> = self
            .owners
            .iter()
            .filter_map(|(account, owner)| (*owner == from).then_some(*account))
            .collect();
        if accounts.is_empty() {
            return Err("cost carryover owner has no bound accounts");
        }
        let mut property_units: BTreeMap<String, Vec<Decimal>> = BTreeMap::new();
        for ((account, _), position) in &self.positions {
            if position.owner != from || position.native_units.is_zero() {
                continue;
            }
            if self.owners.get(account) != Some(&from) {
                return Err("live custody owner differs from bound account");
            }
            let units = position
                .native_units
                .checked_mul(position.shares_per_native_unit)
                .filter(|units| *units > Decimal::ZERO)
                .ok_or("carryover custody is unrepresentable")?;
            property_units
                .entry(position.property.clone())
                .or_default()
                .push(units);
        }
        let properties: BTreeMap<_, _> = property_units
            .into_iter()
            .map(|(property, units)| {
                ExactUnits::total(units)
                    .map(|total| (property, total))
                    .ok_or("carryover custody loses shares")
            })
            .collect::<Result<_, _>>()?;
        for (property, units) in &properties {
            if self.pools.units(from, property).amount() != *units {
                return Err("carryover custody differs from the source pool");
            }
        }
        let mut pools = self.pools.clone();
        for property in properties.keys() {
            pools.carry_pool_cost(from, to, property)?;
        }
        self.pools = pools;
        for account in &accounts {
            self.owners.insert(*account, to);
        }
        for position in self
            .positions
            .values_mut()
            .filter(|p| p.owner == from && p.native_units > Decimal::ZERO)
        {
            position.owner = to;
        }
        // Retired identities keep their historical owner. They cannot be
        // reused for a purchase or mistaken for the recipient's old sale.
        self.record(audit::Mutation::Carry { from, to }, None);
        Ok(accounts)
    }

    /// Declared custody currency for pricing adapters feeding ITA §40(1)(a)
    /// proceeds; pool costs themselves always use nominal CAD.
    pub fn account_currency(
        &self,
        account: AccountId,
    ) -> Result<domain::currency::CurrencyFacet, &'static str> {
        self.currencies
            .get(&account)
            .or_else(|| self.observed.currencies.get(&account))
            .copied()
            .ok_or("unknown ACB custody account")
    }

    /// Current owner-wide common shares for the property bound to this lot.
    /// Reads the admitted taxpayer/property pool used by ITA §47(1).
    pub fn owner_pool_shares(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<ExactQuantity<Share>, &'static str> {
        let position = self
            .positions
            .get(&(account, lot))
            .ok_or("unknown ACB custody lot")?;
        Ok(self.pools.units(position.owner, &position.property))
    }

    /// Validate exact custody subtraction without mutating either ledger.
    /// None means the proposed units exceed Decimal arithmetic precision;
    /// adapters may quantize modeled orders, but sourced orders are not rounded.
    /// Conserves custody shares for ITA §47(1) disposition accounting and
    /// ITA §54 observations. Observed accounts have no taxable pool to consume.
    pub fn disposition_shares(
        &self,
        account: AccountId,
        lot: LotId,
        native_units: Decimal,
    ) -> Result<Option<Quantity<Share>>, &'static str> {
        let position = self
            .positions
            .get(&(account, lot))
            .or_else(|| self.observed.positions.get(&(account, lot)))
            .ok_or("unknown ACB custody lot")?;
        if native_units <= Decimal::ZERO || native_units > position.native_units {
            return Err("invalid ACB custody disposition");
        }
        let Some(shares) = crate::arithmetic::exact_nonnegative_product(
            native_units,
            position.shares_per_native_unit,
        )
        .filter(|q| *q > Decimal::ZERO) else {
            return Ok(None);
        };
        if self.owners.contains_key(&account)
            && self
                .pools
                .units(position.owner, &position.property)
                .amount()
                < shares
        {
            return Err("ACB disposition exceeds pooled units");
        }
        // A modeled partial order must also leave a lot whose declared unit
        // conversion can be represented in an individual tax receipt. Exact
        // owner-pool totals themselves no longer impose a precision limit.
        if crate::arithmetic::exact_nonnegative_product(
            position.native_units - native_units,
            position.shares_per_native_unit,
        )
        .is_none()
        {
            return Ok(None);
        }
        if crate::arithmetic::exact_nonnegative_sum(
            position.native_units - native_units,
            native_units,
        ) != Some(position.native_units)
        {
            return Ok(None);
        }
        Ok(Some(Quantity::new(shares)))
    }

    /// Dispose only shares actually held in this account/lot. The cost comes
    /// from the owner's entire property pool. Proceeds are already valued in
    /// CAD; the caller owns pricing, FX, fees and the matching US realization.
    /// Authority: ITA §40(1)(a) gain using ITA §47(1) pooled cost.
    pub fn dispose(
        &mut self,
        account: AccountId,
        lot: LotId,
        native_units: Decimal,
        proceeds: Currency<CAD>,
    ) -> Result<RealizedAcbDisposition, &'static str> {
        self.dispose_inner(account, lot, native_units, proceeds, true)
    }

    fn dispose_inner(
        &mut self,
        account: AccountId,
        lot: LotId,
        native_units: Decimal,
        proceeds: Currency<CAD>,
        income: bool,
    ) -> Result<RealizedAcbDisposition, &'static str> {
        self.tax_owner(account)?;
        if proceeds.amount() < Decimal::ZERO {
            return Err("invalid ACB custody disposition");
        }
        let shares = self
            .disposition_shares(account, lot, native_units)?
            .ok_or("ACB disposition shares lose precision")?
            .amount();
        let position = &self.positions[&(account, lot)];
        let member = position.owner;
        self.pools
            .acb_per_unit(position.owner, &position.property)
            .amount()
            .checked_mul(shares)
            .and_then(|cost| proceeds.amount().checked_sub(cost))
            .ok_or("ACB disposition amount overflow")?;
        let result = self.pools.observe_proceeds(
            position.owner,
            &position.property,
            Quantity::new(shares),
            proceeds,
        );
        self.positions
            .get_mut(&(account, lot))
            .unwrap()
            .native_units -= native_units;
        self.record(
            if income {
                audit::Mutation::Sell {
                    member,
                    account,
                    lot,
                    units: native_units,
                    proceeds,
                }
            } else {
                audit::Mutation::Remove {
                    account,
                    lot,
                    units: native_units,
                }
            },
            income.then_some(result.gain),
        );
        Ok(result)
    }

    /// Remove units and return consumed pooled cost without creating a gain
    /// observation. This is custody accounting under ITA §47(1), not a decision
    /// about a transfer's eligibility, exemption or deemed proceeds. A transfer
    /// between the same owner's accounts must retain/reassign that custody;
    /// calling this alone would incorrectly remove property from their pool.
    pub fn remove_units(
        &mut self,
        account: AccountId,
        lot: LotId,
        native_units: Decimal,
    ) -> Result<Currency<CAD>, &'static str> {
        let disposal = self.dispose_inner(account, lot, native_units, Currency::zero(), false)?;
        Ok(Currency::zero() - disposal.gain)
    }

    /// Add independently established cost to this live lot's taxpayer/property
    /// pool. No acquisition, sale or replacement eligibility is inferred.
    /// Authority: ITA §53(1), including §53(1)(f), with §47(1) pooling.
    pub fn increase_basis(
        &mut self,
        account: AccountId,
        lot: LotId,
        amount: Currency<CAD>,
    ) -> Result<(), &'static str> {
        let p = self
            .positions
            .get(&(account, lot))
            .ok_or("unknown ACB adjustment lot")?;
        if p.native_units <= Decimal::ZERO {
            return Err("basis adjustment requires live custody");
        }
        self.pools.increase_basis(p.owner, &p.property, amount)?;
        self.record(
            audit::Mutation::Basis {
                account,
                lot,
                amount,
            },
            None,
        );
        Ok(())
    }

    /// Return the pool's CAD cost expressed in this native lot's unit. US basis,
    /// acquisition dates, quote weights and security exposure are unaffected.
    /// Authority: ITA §47(1), common per-property cost for the taxpayer.
    pub fn basis_for_lot(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<Currency<CAD>, &'static str> {
        let p = self
            .positions
            .get(&(account, lot))
            .ok_or("unknown ACB custody lot")?;
        self.pools
            .acb_per_unit(p.owner, &p.property)
            .amount()
            .checked_mul(p.shares_per_native_unit)
            .map(Currency::new)
            .ok_or("ACB native basis overflow")
    }

    /// Materialize only CAD unit costs into a matching native custody snapshot.
    /// Validate every quantity before returning the copy; an unrelated/new lot
    /// or an unrecorded disposal must not silently receive the old pool cost.
    /// Adapter for ITA §47(1); native unit conversion does not change total ACB.
    pub fn rebase_holdings(&self, holdings: &Holdings) -> Result<Holdings, &'static str> {
        let mut seen = std::collections::BTreeSet::new();
        let mut result = holdings.clone();
        for (account, held) in &mut result.per_account {
            if !self.owners.contains_key(account) {
                if self.excluded_accounts.contains(account) {
                    continue;
                }
                return Err("native custody contains an unbound account");
            }
            for lot in &mut held.lots {
                if lot.quantity.amount() == Decimal::ZERO {
                    continue;
                }
                let p = self
                    .positions
                    .get(&(*account, lot.id))
                    .ok_or("unbound ACB custody position")?;
                if !seen.insert((*account, lot.id))
                    || lot.quantity.amount() != p.native_units
                    || lot.symbol != p.symbol
                {
                    return Err("native custody differs from the ACB book");
                }
                lot.basis.ca_per_unit = self.basis_for_lot(*account, lot.id)?;
            }
        }
        if self
            .positions
            .iter()
            .any(|(key, p)| p.native_units > Decimal::ZERO && !seen.contains(key))
        {
            return Err("native custody omits an ACB position");
        }
        Ok(result)
    }
}

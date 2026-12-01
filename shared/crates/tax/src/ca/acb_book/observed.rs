//! Custody-only evidence in the existing dated accounting history. No cost
//! pool, income, deductibility, affiliation or replacement entitlement follows
//! from observing a retirement account. Bindings come from admitted sources.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Custody {
    pub owners: BTreeMap<AccountId, MemberId>,
    // Older custody-only observations did not bind a pricing currency. They
    // remain readable evidence, but cannot enter a monetary execution adapter.
    #[serde(default)]
    pub currencies: BTreeMap<AccountId, domain::currency::CurrencyFacet>,
    #[serde(with = "positions")]
    pub positions: BTreeMap<(AccountId, LotId), Position>,
}

mod positions {
    use super::*;
    pub(super) fn serialize<S: serde::Serializer>(
        value: &BTreeMap<(AccountId, LotId), Position>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        value.iter().collect::<Vec<_>>().serialize(s)
    }
    pub(super) fn deserialize<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> Result<BTreeMap<(AccountId, LotId), Position>, D::Error> {
        let entries = Vec::<((AccountId, LotId), Position)>::deserialize(d)?;
        let result: BTreeMap<_, _> = entries.iter().cloned().collect();
        if result.len() != entries.len() {
            return Err(serde::de::Error::custom("duplicate observed custody lot"));
        }
        Ok(result)
    }
}

impl Custody {
    pub(super) fn validate(
        &self,
        excluded: &std::collections::BTreeSet<AccountId>,
    ) -> Result<(), &'static str> {
        if self.owners.keys().any(|id| !excluded.contains(id))
            || self
                .currencies
                .keys()
                .any(|id| !self.owners.contains_key(id))
        {
            return Err("observed custody must be outside taxable pools");
        }
        for ((account, _), p) in &self.positions {
            if self.owners.get(account) != Some(&p.owner)
                || p.symbol.as_str().trim().is_empty()
                || p.property.trim().is_empty()
                || p.native_units < Decimal::ZERO
                || p.shares_per_native_unit <= Decimal::ZERO
                || crate::arithmetic::exact_nonnegative_product(
                    p.native_units,
                    p.shares_per_native_unit,
                )
                .is_none()
            {
                return Err("invalid observed custody binding");
            }
        }
        Ok(())
    }

    pub(super) fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        let owners = self
            .owners
            .iter()
            .map(|(id, owner)| Ok((names.account(*id)?, names.member(*owner)?)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let positions = self
            .positions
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
        let currencies = self
            .currencies
            .iter()
            .map(|(id, currency)| Ok((names.account(*id)?, currency)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        Ok((owners, positions, currencies))
    }
}

impl Book {
    /// Accounts with admitted custody observations, without taxable cost pools.
    /// Evidence scope for ITA §54; no affiliation or exemption is inferred.
    pub fn observed_accounts(&self) -> impl Iterator<Item = (AccountId, MemberId)> + '_ {
        self.observed.owners.iter().map(|(id, owner)| (*id, *owner))
    }
    /// Admit complete opening custody for explicitly selected non-taxable
    /// accounts BEFORE starting dated execution. Empty accounts are meaningful.
    /// Every positive lot needs its own property/unit binding. This neither
    /// imports acquisition history nor declares that the scope is complete.
    /// Supplies custody facts for ITA §54, not an assessment under that section.
    pub fn bind_observed_holdings(
        &mut self,
        accounts: &BTreeMap<AccountId, Account>,
        holdings: &Holdings,
        bindings: &[PropertyBinding],
    ) -> Result<(), &'static str> {
        if self.audit.is_some() {
            return Err("observed opening custody must precede dated execution");
        }
        let mut declared = BTreeMap::new();
        for binding in bindings {
            if declared
                .insert((binding.account, binding.lot), binding)
                .is_some()
            {
                return Err("duplicate observed opening binding");
            }
        }
        let mut observed = self.observed.clone();
        for (id, account) in accounts {
            if account.id != *id
                || !self.excluded_accounts.contains(id)
                || taxable(account.account_type)
                || matches!(
                    account.account_type,
                    AccountType::Cash | AccountType::Ucrp | AccountType::InsuranceCashValue
                )
                || observed.owners.contains_key(id)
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
            observed.owners.insert(*id, owner);
            observed.currencies.insert(*id, account.currency);
            for lot in &held.lots {
                if lot.quantity.amount() == Decimal::ZERO {
                    continue;
                }
                let binding = declared
                    .remove(&(*id, lot.id))
                    .ok_or("observed position lacks a property/unit binding")?;
                if observed
                    .positions
                    .insert(
                        (*id, lot.id),
                        Position {
                            owner,
                            symbol: lot.symbol.clone(),
                            property: binding.property.clone(),
                            native_units: lot.quantity.amount(),
                            shares_per_native_unit: binding.shares_per_native_unit,
                        },
                    )
                    .is_some()
                {
                    return Err("duplicate observed opening position");
                }
            }
        }
        if !declared.is_empty() {
            return Err("observed binding names an absent or empty position");
        }
        observed.validate(&self.excluded_accounts)?;
        self.observed = observed;
        Ok(())
    }

    /// Record an actual execution in already-admitted non-taxable custody.
    /// Cost and tax treatment deliberately are not arguments to this operation.
    /// Purchase evidence for ITA §54; an ITA §53(1)(f) recipient is not inferred.
    pub fn observe_purchase(
        &mut self,
        binding: PropertyBinding,
        symbol: domain::symbol::Symbol,
        units: Decimal,
    ) -> Result<(), &'static str> {
        let owner = *self
            .observed
            .owners
            .get(&binding.account)
            .ok_or("unbound observed purchase account")?;
        if symbol.as_str().trim().is_empty() || self.acquisition_shares(&binding, units)?.is_none()
        {
            return Err("invalid or reused observed purchase binding");
        }
        self.observed.positions.insert(
            (binding.account, binding.lot),
            Position {
                owner,
                symbol: symbol.clone(),
                property: binding.property.clone(),
                native_units: units,
                shares_per_native_unit: binding.shares_per_native_unit,
            },
        );
        self.record(
            audit::Mutation::ObservedPurchase {
                binding,
                symbol,
                units,
            },
            None,
        );
        Ok(())
    }

    /// Record disposed units without producing a taxable disposition or gain.
    /// Custody evidence for the closing-ownership condition of ITA §54.
    pub fn observe_disposal(
        &mut self,
        account: AccountId,
        lot: LotId,
        units: Decimal,
    ) -> Result<(), &'static str> {
        if !self.observed.positions.contains_key(&(account, lot)) {
            return Err("unbound observed disposal");
        }
        self.disposition_shares(account, lot, units)?
            .ok_or("observed disposal loses precision")?;
        self.observed
            .positions
            .get_mut(&(account, lot))
            .unwrap()
            .native_units -= units;
        self.record(
            audit::Mutation::ObservedDisposal {
                account,
                lot,
                units,
            },
            None,
        );
        Ok(())
    }

    /// Observe a declared change in custody ownership. No deemed disposition,
    /// exemption or carryover treatment under ITA §70 is inferred. Retained
    /// dated operations preserve original acquisition owners for ITA §54.
    pub fn observe_retitle(
        &mut self,
        account: AccountId,
        from: MemberId,
        to: MemberId,
    ) -> Result<(), &'static str> {
        if from == to || self.observed.owners.get(&account) != Some(&from) {
            return Err("observed retitling differs from declared custody owner");
        }
        self.observed.owners.insert(account, to);
        for ((id, _), position) in &mut self.observed.positions {
            if *id == account {
                position.owner = to;
            }
        }
        self.record(audit::Mutation::ObservedRetitle { account, from, to }, None);
        Ok(())
    }

    /// Current declared custody owner for ITA §54 evidence. Observed ownership
    /// does not establish taxable ownership, affiliation or basis entitlement.
    pub fn custody_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.owners
            .get(&account)
            .or_else(|| self.observed.owners.get(&account))
            .copied()
            .ok_or("unknown observed custody owner")
    }
}

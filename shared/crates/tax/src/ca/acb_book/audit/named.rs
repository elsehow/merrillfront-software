//! Stable source names bind the complete history, never only its final balances.
use super::*;
use crate::custody_identity::Names;

#[derive(Serialize)]
enum NamedMutation<'a> {
    ObservedRetitle {
        account: &'a str,
        from: &'a str,
        to: &'a str,
    },
    ObservedPurchase {
        account: &'a str,
        lot: &'a str,
        property: &'a str,
        scale: Decimal,
        symbol: &'a domain::symbol::Symbol,
        units: Decimal,
    },
    ObservedDisposal {
        account: &'a str,
        lot: &'a str,
        units: Decimal,
    },
    Acquire {
        account: &'a str,
        lot: &'a str,
        property: &'a str,
        scale: Decimal,
        symbol: &'a domain::symbol::Symbol,
        units: Decimal,
        cost: Currency<CAD>,
    },
    Sell {
        member: &'a str,
        account: &'a str,
        lot: &'a str,
        units: Decimal,
        proceeds: Currency<CAD>,
    },
    Remove {
        account: &'a str,
        lot: &'a str,
        units: Decimal,
    },
    Repartition {
        account: &'a str,
        sources: Vec<&'a str>,
        destinations: Vec<(&'a str, Decimal)>,
    },
    Carry {
        from: &'a str,
        to: &'a str,
    },
    Basis {
        account: &'a str,
        lot: &'a str,
        amount: Currency<CAD>,
    },
}

impl Mutation {
    fn named<'a>(&'a self, names: &'a Names) -> Result<NamedMutation<'a>, &'static str> {
        Ok(match self {
            Self::ObservedRetitle { account, from, to } => NamedMutation::ObservedRetitle {
                account: names.account(*account)?,
                from: names.member(*from)?,
                to: names.member(*to)?,
            },
            Self::ObservedPurchase {
                binding,
                symbol,
                units,
            } => NamedMutation::ObservedPurchase {
                account: names.account(binding.account)?,
                lot: names.lot(binding.account, binding.lot)?,
                property: &binding.property,
                scale: binding.shares_per_native_unit,
                symbol,
                units: *units,
            },
            Self::ObservedDisposal {
                account,
                lot,
                units,
            } => NamedMutation::ObservedDisposal {
                account: names.account(*account)?,
                lot: names.lot(*account, *lot)?,
                units: *units,
            },
            Self::Acquire {
                binding,
                symbol,
                units,
                cost,
            } => NamedMutation::Acquire {
                account: names.account(binding.account)?,
                lot: names.lot(binding.account, binding.lot)?,
                property: &binding.property,
                scale: binding.shares_per_native_unit,
                symbol,
                units: *units,
                cost: *cost,
            },
            Self::Sell {
                member,
                account,
                lot,
                units,
                proceeds,
            } => NamedMutation::Sell {
                member: names.member(*member)?,
                account: names.account(*account)?,
                lot: names.lot(*account, *lot)?,
                units: *units,
                proceeds: *proceeds,
            },
            Self::Remove {
                account,
                lot,
                units,
            } => NamedMutation::Remove {
                account: names.account(*account)?,
                lot: names.lot(*account, *lot)?,
                units: *units,
            },
            Self::Repartition {
                account,
                sources,
                destinations,
            } => NamedMutation::Repartition {
                account: names.account(*account)?,
                sources: sources
                    .iter()
                    .map(|lot| names.lot(*account, *lot))
                    .collect::<Result<_, _>>()?,
                destinations: destinations
                    .iter()
                    .map(|(lot, units)| Ok((names.lot(*account, *lot)?, *units)))
                    .collect::<Result<_, &'static str>>()?,
            },
            Self::Carry { from, to } => NamedMutation::Carry {
                from: names.member(*from)?,
                to: names.member(*to)?,
            },
            Self::Basis {
                account,
                lot,
                amount,
            } => NamedMutation::Basis {
                account: names.account(*account)?,
                lot: names.lot(*account, *lot)?,
                amount: *amount,
            },
        })
    }
}

impl History {
    pub(in crate::ca::acb_book) fn named_binding<'a>(
        &'a self,
        names: &'a Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        let Self {
            baseline,
            opening_at,
            at,
            next,
            tail: _,
            additions,
            sale_index: _, // Derived lookup does not change the accounting identity.
            node_index: _, // Derived ordering of unchanged immutable nodes.
            replay_checkpoints: _, // Exact-prefix acceleration changes no recorded fact.
        } = self;
        if baseline.audit.is_some() {
            return Err("accounting checkpoint unexpectedly contains another history");
        }
        let entries = self
            .entries()
            .into_iter()
            .map(|entry| {
                let Entry {
                    id,
                    at,
                    mutation,
                    gain,
                } = entry;
                Ok((*id, *at, mutation.named(names)?, *gain))
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        let additions = additions
            .iter()
            .map(|(key, value)| {
                let BasisAddition {
                    id,
                    effective,
                    account,
                    lot,
                    amount,
                } = value;
                Ok((
                    key,
                    (
                        id,
                        effective,
                        names.account(*account)?,
                        names.lot(*account, *lot)?,
                        amount,
                    ),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        Ok((
            baseline.named_snapshot_binding(names)?,
            opening_at,
            at,
            next,
            additions,
            entries,
        ))
    }
}

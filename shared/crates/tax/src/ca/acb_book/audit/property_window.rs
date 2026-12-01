//! Read-only property/custody observations from the existing dated Book.
//! This is not a household completeness or legal eligibility certificate:
//! callers select the relevant accounts and separately admit affiliation,
//! identical property, rights, pre-checkpoint acquisitions and exceptions.
use super::*;
use crate::quantity::{ExactQuantity, ExactUnits};
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Acquisition {
    pub transaction: u64,
    pub at: Date,
    pub member: MemberId,
    pub account: AccountId,
    pub lot: LotId,
    pub native_units: Quantity<Share>,
    pub property_shares: Quantity<Share>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ClosingPosition {
    pub member: MemberId,
    pub account: AccountId,
    pub lot: LotId,
    pub native_units: Quantity<Share>,
    pub property_shares: Quantity<Share>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum OwnershipTransferKind {
    TaxablePoolCarry,
    ObservedAccountRetitle { account: AccountId },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OwnershipTransfer {
    pub transaction: u64,
    pub at: Date,
    pub from: MemberId,
    pub to: MemberId,
    pub scope: OwnershipTransferKind,
}

/// All quantities use the already-declared common property unit, not ticker
/// equivalence. Acquisitions remain in the record even if subsequently sold.
/// Closing custody includes older positions but not unrecorded rights.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PropertyWindow {
    pub source_transaction: u64,
    pub property: String,
    pub disposed_property_shares: Quantity<Share>,
    pub accounts: BTreeSet<AccountId>,
    /// Explicitly observed custody without a taxable pool. Any basis treatment
    /// for these accounts requires a separate admitted rule.
    pub non_taxable_accounts: BTreeSet<AccountId>,
    pub requested_from: Date,
    pub through: Date,
    /// The checkpoint does not establish acquisitions earlier on this same day.
    /// Broker history and model execution can therefore both contribute on it.
    pub checkpoint_date: Date,
    /// First possible recorded mutation. Pre-checkpoint facts (including the
    /// earlier part of checkpoint_date) are UNKNOWN, not zero acquisitions.
    pub observed_from: Date,
    pub acquisitions: Vec<Acquisition>,
    pub closing_positions: Vec<ClosingPosition>,
    /// Last executed operation through the completed closing day.
    pub closing_point: Point,
    /// Sales/removals from the source owner's property pool after this sale.
    pub pool_reductions_after_sale: Vec<u64>,
    /// Ownership changes affecting the selected accounts within the window.
    pub ownership_changes: Vec<u64>,
    /// Recorded direction distinguishes receiving older holdings from changing
    /// the owner of a source loss or a replacement acquisition.
    pub ownership_transfers: Vec<OwnershipTransfer>,
}

impl PropertyWindow {
    /// Coverage of these selected modeled accounts only, never household scope.
    /// Coverage diagnostic for ITA §54 evidence; does not establish legal scope.
    pub fn covers_requested_history(&self) -> bool {
        self.requested_from > self.checkpoint_date
    }

    /// Sums recorded acquisition quantities used by ITA §54 assessment.
    pub fn observed_acquired_shares(&self) -> Result<ExactQuantity<Share>, &'static str> {
        sum(self.acquisitions.iter().map(|p| p.property_shares.amount()))
    }

    /// Sums recorded closing custody used by ITA §54 assessment; excludes unknown rights.
    pub fn observed_closing_shares(&self) -> Result<ExactQuantity<Share>, &'static str> {
        sum(self
            .closing_positions
            .iter()
            .map(|p| p.property_shares.amount()))
    }
}

fn sum(values: impl Iterator<Item = Decimal>) -> Result<ExactQuantity<Share>, &'static str> {
    ExactUnits::total(values)
        .ok_or("property observation contains negative shares")
        .map(ExactQuantity::new)
}

fn shares(units: Decimal, scale: Decimal) -> Result<Quantity<Share>, &'static str> {
    if units < Decimal::ZERO || scale <= Decimal::ZERO {
        return Err("property observation requires nonnegative units and positive scale");
    }
    crate::arithmetic::exact_nonnegative_product(units, scale)
        .map(Quantity::new)
        .ok_or("property observation conversion is not exact")
}

impl Book {
    /// Recover exact purchases and end-of-day holdings for one recorded sale's
    /// declared property across explicitly bound custody accounts. Replays
    /// the same Book operations, including repartition and owner carry; never
    /// substitutes today's holdings or treats a basis addition as a purchase.
    ///
    /// The last observed accounting date is still an unfinished day. Unbound
    /// wrappers and absent accounts are errors, not silently omitted scope.
    /// A pre-checkpoint requested prefix remains explicitly uncovered.
    /// Supplies recorded quantities for ITA §54; affiliation remains separately admitted.
    pub fn observe_property_window(
        &self,
        source_transaction: u64,
        accounts: &BTreeSet<AccountId>,
        from: Date,
        through: Date,
    ) -> Result<PropertyWindow, &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("property observations require dated accounting history")?;
        let source = self.recorded_sale(source_transaction)?;
        if from > source.at || through < source.at || through >= history.at {
            return Err(
                "property observation requires a complete dated window containing its sale",
            );
        }
        if !accounts.contains(&source.account) {
            return Err("property observation scope omits the source account");
        }
        for account in accounts {
            if history.baseline.custody_owner(*account).is_err() {
                return Err(
                    "property observation scope includes an unrecorded or excluded account",
                );
            }
        }
        let (property, _) = self.property_units(source.account, source.lot)?;
        let mut result = PropertyWindow {
            source_transaction,
            property: property.to_owned(),
            disposed_property_shares: self.historical_property_shares(
                source.account,
                source.lot,
                source.native_units.amount(),
            )?,
            accounts: accounts.clone(),
            non_taxable_accounts: accounts
                .iter()
                .copied()
                .filter(|id| history.baseline.observed.owners.contains_key(id))
                .collect(),
            requested_from: from,
            through,
            checkpoint_date: history.opening_at,
            observed_from: from.max(history.opening_at),
            acquisitions: vec![],
            closing_positions: vec![],
            closing_point: Point::Opening,
            pool_reductions_after_sale: vec![],
            ownership_changes: vec![],
            ownership_transfers: vec![],
        };
        let nodes = history.nodes();
        // Do not skip an acquisition or ownership change on the starting day.
        let before_window = nodes.partition_point(|node| node.entry.at < from);
        let (mut replay, start) = history.replay_start(nodes, before_window);
        if let Some(previous) = start.checked_sub(1) {
            result.closing_point = Point::After(nodes[previous].entry.id);
        }
        for node in &nodes[start..] {
            let entry = &node.entry;
            if entry.at > through {
                break;
            }
            result.closing_point = Point::After(entry.id);
            match &entry.mutation {
                Mutation::ObservedRetitle {
                    account,
                    from: owner,
                    to,
                } if entry.at >= from && accounts.contains(account) => {
                    result.ownership_changes.push(entry.id);
                    result.ownership_transfers.push(OwnershipTransfer {
                        transaction: entry.id,
                        at: entry.at,
                        from: *owner,
                        to: *to,
                        scope: OwnershipTransferKind::ObservedAccountRetitle { account: *account },
                    });
                }
                Mutation::Sell { account, lot, .. } | Mutation::Remove { account, lot, .. }
                    if entry.id > source_transaction
                        && replay.tax_owner(*account)? == source.member
                        && replay.property_units(*account, *lot)?.0 == property =>
                {
                    result.pool_reductions_after_sale.push(entry.id);
                }
                Mutation::Carry { from: owner, to }
                    if entry.at >= from
                        && accounts.iter().any(|account| {
                            replay
                                .tax_owner(*account)
                                .is_ok_and(|member| member == *owner || member == *to)
                        }) =>
                {
                    result.ownership_changes.push(entry.id);
                    result.ownership_transfers.push(OwnershipTransfer {
                        transaction: entry.id,
                        at: entry.at,
                        from: *owner,
                        to: *to,
                        scope: OwnershipTransferKind::TaxablePoolCarry,
                    });
                }
                _ => {}
            }
            if let Mutation::Acquire { binding, units, .. }
            | Mutation::ObservedPurchase { binding, units, .. } = &entry.mutation
                && entry.at >= from
                && accounts.contains(&binding.account)
                && binding.property == property
            {
                result.acquisitions.push(Acquisition {
                    transaction: entry.id,
                    at: entry.at,
                    member: replay.custody_owner(binding.account)?,
                    account: binding.account,
                    lot: binding.lot,
                    native_units: Quantity::new(*units),
                    property_shares: shares(*units, binding.shares_per_native_unit)?,
                });
            }
            entry.mutation.apply(&mut replay)?;
        }
        for ((account, lot), position) in replay.positions.iter().chain(&replay.observed.positions)
        {
            if accounts.contains(account)
                && position.property == property
                && position.native_units > Decimal::ZERO
            {
                result.closing_positions.push(ClosingPosition {
                    member: position.owner,
                    account: *account,
                    lot: *lot,
                    native_units: Quantity::new(position.native_units),
                    property_shares: shares(
                        position.native_units,
                        position.shares_per_native_unit,
                    )?,
                });
            }
        }
        // Fail before returning a receipt whose totals cannot be represented.
        result.observed_acquired_shares()?;
        result.observed_closing_shares()?;
        Ok(result)
    }
}

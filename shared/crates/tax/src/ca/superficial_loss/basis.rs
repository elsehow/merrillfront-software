//! Explicit approximation for ordinary individual taxable recipient pools.
//!
//! ITA53(1)(f) and CRA2022-0940941C6 distinguish the household denial from
//! recipient attribution. This approximation weights each acquiring owner by
//! min(their window purchases, their closing holdings), then posts at window
//! close. It does NOT prove which fungible units survived intervening sales,
//! establish statutory timing, handle ownership changes, or admit legal scope.
//! The caller must retain an assumption warning whenever this route is needed.
//! The strict wrapper requires weights covering all affected units. The explicit
//! normalized wrapper treats positive weights as relative allocation weights;
//! both use one allocator and preserve the already-assessed household denial.
use super::{
    Assessment,
    finalize::{BasisTreatment, Destination},
};
use crate::{
    arithmetic::proportional_split_exact, ca::acb_book::audit::Point, quantity::ExactUnits,
};
use domain::{
    currency::Currency,
    id::{AccountId, LotId, MemberId},
};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct OwnerReplacement {
    pub acquired: ExactUnits,
    pub held: ExactUnits,
    /// Identifies the owner's common property pool, not US lot selection.
    pub account: AccountId,
    pub lot: LotId,
}

#[derive(Debug)]
pub struct OwnerAllocation {
    pub treatment: BasisTreatment,
    /// Positive relative weights were smaller than household affected units.
    /// This is a modeling assumption, not proof of replacement-unit ownership.
    pub normalized_shortfall: bool,
}

/// A separately observed recipient compartment. Ordinary taxable holdings
/// should already be grouped by owner; an explicitly assumed sheltered
/// compartment must not receive deferred cost in that owner's taxable pool.
#[derive(Debug)]
pub struct ReplacementRecipient {
    pub replacement: OwnerReplacement,
    pub usable_basis: bool,
}

/// Explicit scenario attribution across taxable and sheltered compartments.
/// The caller establishes the compartments and the no-usable-basis assumption;
/// this function only allocates the already-assessed denial, exactly once.
/// Allocates an ITA §54 denial and possible ITA §53(1)(f) basis; neither
/// provision establishes the caller's sheltered-compartment assumption here.
pub fn mixed_capped_at_close(
    assessment: &Assessment,
    recipients: Vec<ReplacementRecipient>,
    effective: Point,
    allow_normalization: bool,
    uncapitalized_reason: &str,
) -> Result<Option<OwnerAllocation>, &'static str> {
    if uncapitalized_reason.trim().is_empty() {
        return Err("uncapitalized replacement requires an explicit reason");
    }
    allocate(
        assessment,
        recipients,
        effective,
        allow_normalization,
        Some(uncapitalized_reason),
    )
}

fn taxable_recipients(owners: BTreeMap<MemberId, OwnerReplacement>) -> Vec<ReplacementRecipient> {
    owners
        .into_values()
        .map(|replacement| ReplacementRecipient {
            replacement,
            usable_basis: true,
        })
        .collect()
}

/// Pure recipient allocation of an ALREADY assessed denial. No second loss
/// assessment, mutation, or loss of unallocated basis. None means these owner
/// weights cannot account for all affected units; the case stays unresolved.
/// The caller establishes ownership, property, complete history and timing.
/// Assumed recipient allocation for ITA §53(1)(f), not statutory verification
/// of these owner weights or the chosen effective date.
pub fn owner_capped_at_close(
    assessment: &Assessment,
    owners: BTreeMap<MemberId, OwnerReplacement>,
    effective: Point,
) -> Result<Option<BasisTreatment>, &'static str> {
    allocate(
        assessment,
        taxable_recipients(owners),
        effective,
        false,
        None,
    )
    .map(|result| result.map(|allocation| allocation.treatment))
}

/// Explicit alternative attribution assumption, using the SAME allocator and
/// already-assessed household denial. Normalize positive owner weights even
/// when their sum is below affected units. This does not identify surviving
/// substituted units or validate that the recipients are legally entitled.
/// Empty weights still remain unresolved; deferred cost is never discarded.
/// Scenario approximation for ITA §53(1)(f); that provision is not authority
/// for this normalization rule. The caller must retain its assumption warning.
pub fn normalized_owner_capped_at_close(
    assessment: &Assessment,
    owners: BTreeMap<MemberId, OwnerReplacement>,
    effective: Point,
) -> Result<Option<OwnerAllocation>, &'static str> {
    allocate(
        assessment,
        taxable_recipients(owners),
        effective,
        true,
        None,
    )
}

fn allocate(
    assessment: &Assessment,
    recipients: Vec<ReplacementRecipient>,
    effective: Point,
    allow_normalization: bool,
    uncapitalized_reason: Option<&str>,
) -> Result<Option<OwnerAllocation>, &'static str> {
    let money = assessment.denied_nominal_cad.amount();
    if money < Decimal::ZERO {
        return Err("negative deferred basis");
    }
    if money.is_zero() {
        return Ok(Some(OwnerAllocation {
            treatment: BasisTreatment::none(),
            normalized_shortfall: false,
        }));
    }
    let mut accounts = BTreeSet::new();
    let mut weighted = Vec::new();
    let mut units = ExactUnits::default();
    for recipient in recipients {
        let owner = recipient.replacement;
        if !accounts.insert(owner.account) {
            return Err("basis recipient account belongs to multiple owners");
        }
        let weight = owner.acquired.min(owner.held);
        if !weight.is_zero() {
            units = units.add(&weight);
            weighted.push((owner.account, owner.lot, weight, recipient.usable_basis));
        }
    }
    let normalized_shortfall = units < assessment.affected_units.amount();
    if units.is_zero() || (normalized_shortfall && !allow_normalization) {
        return Ok(None);
    }
    let mut treatment = BasisTreatment::none();
    let mut cumulative_units = ExactUnits::default();
    let mut allocated = Decimal::ZERO;
    for (account, lot, weight, usable_basis) in weighted {
        cumulative_units = cumulative_units.add(&weight);
        // Use the ORIGINAL money grid for every cumulative boundary. Splitting
        // successively smaller remainders could introduce finer fractions that
        // cannot be added back to the original amount without rounding.
        let (cumulative_money, _) = proportional_split_exact(money, &cumulative_units, &units)
            .ok_or("deferred basis allocation cannot be represented")?;
        let amount = cumulative_money
            .checked_sub(allocated)
            .filter(|a| *a >= Decimal::ZERO)
            .ok_or("deferred basis allocation cannot be represented")?;
        if amount > Decimal::ZERO && usable_basis {
            treatment.destinations.push(Destination {
                account,
                lot,
                effective: effective.clone(),
                amount: Currency::new(amount),
            });
        } else if amount > Decimal::ZERO {
            treatment.uncapitalized = Currency::new(
                treatment
                    .uncapitalized
                    .amount()
                    .checked_add(amount)
                    .ok_or("uncapitalized replacement amount overflow")?,
            );
            treatment.uncapitalized_reason = Some(
                uncapitalized_reason
                    .ok_or("missing uncapitalized replacement reason")?
                    .into(),
            );
        }
        allocated = cumulative_money;
    }
    if allocated != money || cumulative_units != units {
        return Err("deferred basis allocation did not conserve its source");
    }
    Ok(Some(OwnerAllocation {
        treatment,
        normalized_shortfall,
    }))
}

#[cfg(test)]
mod tests;

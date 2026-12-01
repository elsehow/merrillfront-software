//! `AssetLocator` — tax-efficient asset placement across accounts.
//!
//! For each asset class, prefers the account type that minimizes tax
//! drag, then greedily fills target dollar amounts from preferred
//! account types first. Preference tiers (lower tier = more preferred):
//!
//! - **Equity** (LTCG / qualified dividends — already tax-favored in
//!   taxable; ordinary on deferred-account distribution): Roth →
//!   TFSA → Taxable → Deferred.
//! - **Bond** (interest is ordinary income; ordinary on deferred too):
//!   Deferred → TFSA → Roth → Taxable. Defer the ordinary-rate hit;
//!   keep tax-free buckets free for higher-growth assets.
//! - **REIT** (IRC § 856 distributions are mostly ordinary, like bonds):
//!   same ordering as Bond.
//! - **Cash** (low yield, tax effectively immaterial): the dedicated
//!   `AccountType::Cash` bucket first, then taxable, then anything else.
//!
//! `AccountType::Plan529` is **excluded** — education-only; the runtime
//! routes 529 separately.
//!
//! This is a static, single-pass greedy. It does not solve the full
//! tax-aware portfolio allocation problem (which would account for
//! correlations, expected returns, and conversion costs). It is a
//! useful baseline: testable in isolation, dominated by — and a
//! sanity-check on — any future joint optimizer.

use domain::currency::{Currency, USD};
use domain::id::AccountId;
use domain::{AccountType, AssetClass};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A portfolio allocation weight in [0, 1]. Validated at construction.
/// A boundary newtype in the spirit of `TaxLineKey` (ADR 0065) — asset
/// allocation weights are a real, validated concept, so they get a home
/// rather than a naked `Decimal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "Decimal", into = "Decimal")]
pub struct AllocationWeight(Decimal);

impl TryFrom<Decimal> for AllocationWeight {
    type Error = AssetLocationError;
    fn try_from(value: Decimal) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

impl From<AllocationWeight> for Decimal {
    fn from(value: AllocationWeight) -> Self {
        value.value()
    }
}

impl AllocationWeight {
    pub fn new(w: Decimal) -> Result<Self, AssetLocationError> {
        if w < Decimal::ZERO || w > Decimal::ONE {
            return Err(AssetLocationError::WeightOutOfRange(w));
        }
        Ok(Self(w))
    }
    pub fn value(&self) -> Decimal {
        self.0
    }
    pub fn zero() -> Self {
        Self(Decimal::ZERO)
    }
}

/// Target allocation across asset classes, as fractions summing to 1.0
/// within ADR 0006 epsilon (1e-6).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "TargetAllocationWire")]
pub struct TargetAllocation {
    pub equity: AllocationWeight,
    pub bond: AllocationWeight,
    pub reit: AllocationWeight,
    pub cash: AllocationWeight,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TargetAllocationWire {
    equity: AllocationWeight,
    bond: AllocationWeight,
    reit: AllocationWeight,
    cash: AllocationWeight,
}

impl TryFrom<TargetAllocationWire> for TargetAllocation {
    type Error = AssetLocationError;
    fn try_from(value: TargetAllocationWire) -> Result<Self, Self::Error> {
        Self {
            equity: value.equity,
            bond: value.bond,
            reit: value.reit,
            cash: value.cash,
        }
        .validated()
    }
}

/// Errors produced by `AssetLocator`.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum AssetLocationError {
    /// The target fractions do not sum to 1.0 within epsilon. The payload
    /// is the raw diagnostic sum (not a weight), kept as `Decimal` —
    /// mirroring `domain`'s `ContributionShareError::SumNotOne(Decimal)`.
    #[error("target allocation must sum to 1.0 (got {0})")]
    NotNormalized(Decimal),
    /// A single allocation weight is outside [0, 1].
    #[error("allocation weight {0} is outside [0, 1]")]
    WeightOutOfRange(Decimal),
}

impl TargetAllocation {
    /// Construct + validate that fractions sum to 1.0 within ADR 0006
    /// epsilon. Returns the original on success so this composes in
    /// builder chains: `TargetAllocation { .. }.validated()?`.
    pub fn validated(self) -> Result<Self, AssetLocationError> {
        let sum = self.equity.value() + self.bond.value() + self.reit.value() + self.cash.value();
        let eps = Decimal::new(1, 6); // 1e-6
        if (sum - Decimal::ONE).abs() > eps {
            return Err(AssetLocationError::NotNormalized(sum));
        }
        Ok(self)
    }
}

/// One row of the placement plan: put `amount` of `asset_class` into
/// `account_id`. The caller folds the plan into actual allocation
/// trades (out of scope for this module).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacementEntry {
    pub account_id: AccountId,
    pub asset_class: AssetClass,
    pub amount: Currency<USD>,
}

/// Per-account input: id, current balance to allocate, and tax type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AccountInput {
    pub id: AccountId,
    pub balance: Currency<USD>,
    pub account_type: AccountType,
}

/// Greedy tier-based asset locator. Stateless; the single entry point
/// is [`AssetLocator::locate`].
#[derive(Debug, Clone, Copy, Default)]
pub struct AssetLocator;

impl AssetLocator {
    /// Compute the per-account allocation that achieves `target` while
    /// preferring the tax-advantaged placement for each asset class.
    ///
    /// **Algorithm.** For each asset class in `[Equity, Bond, Reit,
    /// Cash]` order, walk preferred account types and fill from each
    /// account's remaining capacity until the class's target dollar
    /// amount (`target.<class> * total_balance`) is met.
    ///
    /// **Total preservation.** Sum of returned `amount` equals
    /// `target.<class> * total` per class, provided account capacity is
    /// sufficient. If capacity is insufficient (a class is
    /// under-allocated), the caller can detect this by summing
    /// per-class amounts vs target dollars.
    ///
    /// **Determinism.** Within a tier, accounts are ordered by
    /// `AccountId` (UUIDv7, monotonic by construction time).
    ///
    /// **Plan529 exclusion.** Accounts of type
    /// [`AccountType::Plan529`] receive no placement.
    pub fn locate(target: &TargetAllocation, accounts: &[AccountInput]) -> Vec<PlacementEntry> {
        // Currency has no `Sum`; fold to total the same as the old `.sum()`.
        let total = accounts
            .iter()
            .fold(Currency::<USD>::zero(), |acc, a| acc + a.balance);
        if total <= Currency::zero() {
            return Vec::new();
        }

        // `Currency<C> * Decimal -> Currency<C>` (weight is dimensionless).
        let target_dollars = [
            (AssetClass::Equity, total * target.equity.value()),
            (AssetClass::Bond, total * target.bond.value()),
            (AssetClass::Reit, total * target.reit.value()),
            (AssetClass::Cash, total * target.cash.value()),
        ];

        let mut remaining: BTreeMap<AccountId, Currency<USD>> =
            accounts.iter().map(|a| (a.id, a.balance)).collect();

        let mut plan: Vec<PlacementEntry> = Vec::new();
        for (asset_class, target_amt) in target_dollars {
            if target_amt <= Currency::zero() {
                continue;
            }
            let mut to_place = target_amt;
            let ranked = rank_accounts_for(asset_class, accounts);
            for id in ranked {
                if to_place <= Currency::zero() {
                    break;
                }
                let cap = remaining.get(&id).copied().unwrap_or(Currency::zero());
                let take = std::cmp::min(cap, to_place);
                if take > Currency::zero() {
                    plan.push(PlacementEntry {
                        account_id: id,
                        asset_class,
                        amount: take,
                    });
                    if let Some(slot) = remaining.get_mut(&id) {
                        // Currency has no `SubAssign`; reassign via `Sub`.
                        *slot = *slot - take;
                    }
                    to_place = to_place - take;
                }
            }
            // If `to_place > 0` here, greedy capacity is exhausted for
            // this class; the caller detects under-allocation by
            // summing returned amounts vs `target_amt`.
        }
        plan
    }
}

/// Order `accounts` by their tier preference for `asset_class` (lowest
/// tier first), tiebroken by `AccountId`. Plan529 is filtered out.
fn rank_accounts_for(asset_class: AssetClass, accounts: &[AccountInput]) -> Vec<AccountId> {
    let mut entries: Vec<(u8, AccountId)> = accounts
        .iter()
        .filter_map(|a| {
            let tier = tier_for(asset_class, &a.account_type)?;
            Some((tier, a.id))
        })
        .collect();
    entries.sort_by_key(|(tier, id)| (*tier, *id));
    entries.into_iter().map(|(_, id)| id).collect()
}

/// Tier preference for placing `asset_class` into an account of
/// `account_type`. Lower tier = more preferred. Returns `None` for
/// account types excluded from general placement (`Plan529`, which is
/// education-only, and `InsuranceCashValue`, which is non-market —
/// merrillfront-7iky).
fn tier_for(asset_class: AssetClass, account_type: &AccountType) -> Option<u8> {
    use AccountType as A;
    use AssetClass as C;
    let tier = match (asset_class, account_type) {
        // Plan529 — education-only; excluded from general placement.
        // Matched first so it short-circuits all classes.
        (_, A::Plan529 { .. }) => return None,

        // InsuranceCashValue — non-market: no market asset is ever located in
        // cash value, so it's excluded from general placement, like Plan529
        // (merrillfront-7iky). Matched first to short-circuit all classes.
        (_, A::InsuranceCashValue) => return None,

        // Equity: prefer tax-free (Roth/TFSA), then taxable (LTCG-favored),
        // then deferred (ordinary-rate hit on distribution wastes the
        // LTCG character), then Cash bucket as last resort.
        (C::Equity, A::RothIra) => 0,
        (C::Equity, A::Tfsa) => 1,
        (C::Equity, A::Taxable | A::CaNonRegistered) => 2,
        (C::Equity, A::TraditionalIra | A::Plan401k | A::Plan457b | A::Rrsp | A::Ucrp | A::Hsa) => {
            3
        }
        (C::Equity, A::Cash) => 4,

        // Bond + REIT: prefer deferred (defer ordinary-rate hit), then
        // tax-free, then taxable (worst — ordinary annually).
        (
            C::Bond | C::Reit,
            A::TraditionalIra | A::Plan401k | A::Plan457b | A::Rrsp | A::Ucrp | A::Hsa,
        ) => 0,
        (C::Bond | C::Reit, A::Tfsa) => 1,
        (C::Bond | C::Reit, A::RothIra) => 2,
        (C::Bond | C::Reit, A::Taxable | A::CaNonRegistered) => 3,
        (C::Bond | C::Reit, A::Cash) => 4,

        // Cash class: dedicated Cash bucket first, then taxable, then
        // anything else (Roth/TFSA/deferred — wasted yield-free space).
        (C::Cash, A::Cash) => 0,
        (C::Cash, A::Taxable | A::CaNonRegistered) => 1,
        (C::Cash, _) => 2,
    };
    Some(tier)
}

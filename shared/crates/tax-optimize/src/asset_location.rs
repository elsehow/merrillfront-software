//! Allocation weights and the target allocation across asset classes, as the
//! composition search reads them.

use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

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

/// Errors from validating a target allocation.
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

//! Canadian Adjusted Cost Base (ACB) projection.
//!
//! Authority:
//!   - ITA § 54 — "adjusted cost base" definition.
//!   - ITA § 47(1) — "identical properties": units of the same security owned
//!     by the same taxpayer are pooled across accounts; each unit uses the
//!     weighted average of all units acquired.
//!
//! Contrast with US lot tracking (specific-ID / FIFO / HIFO, in
//! `crates/portfolio/`): under § 47(1) Canadian dispositions consume ACB at
//! the *pooled per-unit* rate, and partial sales do **not** change the
//! per-unit ACB of the units that remain. This projection therefore folds
//! buy / sell observations into a single `AcbPool` per
//! `(MemberId, security)` rather than maintaining individual lots.
//!
//! This is the shared exact-decimal pooling primitive. The caller supplies a
//! verified tax owner and identical-property key. A household or an account
//! is not a taxpayer identity. This helper does not establish property identity,
//! beneficial ownership, superficial-loss eligibility or report completeness.

use crate::quantity::ExactQuantity;
use domain::currency::{CAD, Currency};
use domain::id::MemberId;
use domain::quantity::UnitTag;
use std::collections::BTreeMap;

// `Quantity<U>` / `Currency<C>` derive `Copy`, but the derive macro emits a
// spurious `U: Copy` bound (the `PhantomData<U>` field is always `Copy`). The
// `UnitTag` trait does not require `Copy`, so to use `Quantity<U>` by value we
// bind `U: UnitTag + Copy` here. Every concrete tag (`Share`/`Bond`/
// `OptionContract`) derives `Copy`, so this is satisfied at all call sites.

/// Per-(taxpayer, identical-property) pooled cost-base under ITA § 47(1).
///
/// Generic over the unit tag `U` (e.g. [`domain::quantity::Share`]): totals
/// are [`ExactQuantity<U>`] and all money is [`Currency<CAD>`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = ""))]
pub struct AcbPool<U: UnitTag + Copy> {
    /// Units currently held in the pool.
    pub units: ExactQuantity<U>,
    /// Per-unit Adjusted Cost Base (ITA § 54).
    pub acb_per_unit: Currency<CAD>,
}

impl<U: UnitTag + Copy> AcbPool<U> {
    /// Total ACB of the pool: `acb_per_unit × units`.
    ///
    /// Authority: ITA §54 ("adjusted cost base" definition).
    pub fn total_acb(&self) -> Currency<CAD> {
        Currency::new(
            self.units
                .amount()
                .multiply_money(self.acb_per_unit.amount())
                .expect("ACB total overflow"),
        )
    }

    fn add_exact_cost(&mut self, units: ExactQuantity<U>, total_cost: Currency<CAD>) {
        assert!(
            units.amount() > rust_decimal::Decimal::ZERO,
            "ACB acquisition must have positive units"
        );
        assert!(
            total_cost.amount() >= rust_decimal::Decimal::ZERO,
            "ACB acquisition cost cannot be negative"
        );
        let prior_total = self.total_acb();
        let added_total = total_cost;
        self.units = ExactQuantity::new(self.units.amount().add(&units.amount()));
        self.acb_per_unit = Currency::<CAD>::new(
            self.units
                .amount()
                .divide_money(prior_total.amount() + added_total.amount())
                .expect("ACB unit cost overflow"),
        );
    }
}

/// Per-taxpayer, per-property ACB ledger.
///
/// Generic over the unit tag `U`. Pools are keyed by `(MemberId, property_key)`.
/// The caller supplies the owner and verified property identity; a ticker alone
/// is not an attestation of identical property. Transfers between the same
/// owner's accounts do not change this ledger (no sale or new acquisition).
/// The `String` security key trades a small allocation cost for ergonomic
/// `&str` call-sites; if this shows up in profiling, switch to `SmolStr`
/// (already a workspace dep).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = ""))]
pub struct AcbProjection<U: UnitTag + Copy> {
    pools: BTreeMap<(MemberId, String), AcbPool<U>>,
}

impl<U: UnitTag + Copy> Default for AcbProjection<U> {
    fn default() -> Self {
        Self {
            pools: BTreeMap::new(),
        }
    }
}

impl<U: UnitTag + Copy> AcbProjection<U> {
    /// Construct an empty ACB projection.
    ///
    /// Authority: ITA §54 (per-taxpayer, per-property pooled cost-base ledger).
    pub fn new() -> Self {
        Self::default()
    }

    /// Pool a sourced aggregate (for example currency custody across accounts).
    /// Uses the same unit-basis accounting as single-lot acquisitions (ITA §47(1)).
    pub fn observe_exact_cost(
        &mut self,
        owner: MemberId,
        security: &str,
        units: ExactQuantity<U>,
        total_cost: Currency<CAD>,
    ) {
        assert!(
            !security.trim().is_empty(),
            "ACB property identity is missing"
        );
        // Validate before inserting a new pool, so rejected input leaves no
        // empty acquisition behind. AcbPool also protects direct callers.
        assert!(
            units.amount() > rust_decimal::Decimal::ZERO
                && total_cost.amount() >= rust_decimal::Decimal::ZERO,
            "invalid ACB acquisition"
        );
        let pool = self
            .pools
            .entry((owner, security.to_string()))
            .or_insert(AcbPool {
                units: ExactQuantity::zero(),
                acb_per_unit: Currency::zero(),
            });
        pool.add_exact_cost(units, total_cost);
    }

    /// Units currently held in the `(owner, security)` pool. Zero if no
    /// pool exists.
    ///
    /// Authority: ITA §47(1) (identical-property pool accessor).
    pub fn units(&self, owner: MemberId, security: &str) -> ExactQuantity<U> {
        self.pools
            .get(&(owner, security.to_string()))
            .map(|p| p.units.clone())
            .unwrap_or(ExactQuantity::zero())
    }

    /// Per-unit ACB for the `(owner, security)` pool. Zero if no pool
    /// exists.
    ///
    /// Authority: ITA §54 (definition of "adjusted cost base").
    pub fn acb_per_unit(&self, owner: MemberId, security: &str) -> Currency<CAD> {
        self.pools
            .get(&(owner, security.to_string()))
            .map(|pool| pool.acb_per_unit)
            .unwrap_or(Currency::zero())
    }

    /// Total ACB for the `(owner, security)` pool. Zero if no pool exists.
    ///
    /// Authority: ITA §54 — `acb_per_unit × units` for the pool.
    pub fn total_acb(&self, owner: MemberId, security: &str) -> Currency<CAD> {
        self.pools
            .get(&(owner, security.to_string()))
            .map(|p| p.total_acb())
            .unwrap_or(Currency::zero())
    }
}

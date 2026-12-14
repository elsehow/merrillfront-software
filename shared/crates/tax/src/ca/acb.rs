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
//! This is the shared exact-decimal pooling primitive. Runtime integration must
//! supply a verified tax owner and identical-property key, exclude sheltered
//! accounts, and retain custody checks separately. A household or an account
//! is not a taxpayer identity. This helper does not establish property identity,
//! beneficial ownership, superficial-loss eligibility or report completeness.

use crate::quantity::{ExactQuantity, ExactUnits, cents_as_decimal, exact_cents};
use domain::currency::{CAD, Currency};
use domain::id::MemberId;
use domain::quantity::{Quantity, UnitTag};
use std::collections::BTreeMap;

// `Quantity<U>` / `Currency<C>` derive `Copy`, but the derive macro emits a
// spurious `U: Copy` bound (the `PhantomData<U>` field is always `Copy`). The
// `UnitTag` trait does not require `Copy`, so to use `Quantity<U>` by value we
// bind `U: UnitTag + Copy` here. Every concrete tag (`Share`/`Bond`/
// `OptionContract`) derives `Copy`, so this is satisfied at all call sites.

/// Per-(taxpayer, identical-property) pooled cost-base under ITA § 47(1).
///
/// Generic over the unit tag `U` (e.g. [`domain::quantity::Share`]): all
/// source quantities are [`Quantity<U>`], totals are [`ExactQuantity<U>`],
/// and all money is [`Currency<CAD>`].
///
/// Securities retain their Decimal unit basis. A cash exchange can post an
/// authoritative aggregate basis, so the exchange's cents survive subsequent
/// reads and checkpoints.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = ""))]
pub struct AcbPool<U: UnitTag + Copy> {
    /// Units currently held in the pool.
    pub units: ExactQuantity<U>,
    /// Per-unit Adjusted Cost Base (ITA § 54).
    pub acb_per_unit: Currency<CAD>,
    #[serde(skip_serializing_if = "Option::is_none")]
    aggregate_basis: Option<Currency<CAD>>,
}

impl<U: UnitTag + Copy> AcbPool<U> {
    /// Total ACB of the pool. When the pool stores unit basis this is
    /// `acb_per_unit × units`.
    ///
    /// Authority: ITA §54 ("adjusted cost base" definition).
    pub fn total_acb(&self) -> Currency<CAD> {
        self.aggregate_basis.unwrap_or_else(|| {
            Currency::new(
                self.units
                    .amount()
                    .multiply_money(self.acb_per_unit.amount())
                    .expect("ACB total overflow"),
            )
        })
    }

    /// Pool an additional acquisition.
    ///
    /// Authority: ITA §47(1) "identical properties" — new per-unit ACB is
    /// the weighted average of (prior pool total + acquired total) over
    /// the post-buy unit count.
    pub fn add_buy(&mut self, units: Quantity<U>, unit_cost: Currency<CAD>) {
        self.add_cost(units, unit_cost * units);
    }

    /// Pool a sourced total cost without dividing and multiplying it through a
    /// different share unit. Used when native model units are normalized.
    /// Authority: ITA §47(1), total cost allocated across identical properties.
    pub fn add_cost(&mut self, units: Quantity<U>, total_cost: Currency<CAD>) {
        self.add_exact_cost(units.into(), total_cost);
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
        if self.aggregate_basis.is_some() {
            self.aggregate_basis = Some(prior_total + added_total);
        } else {
            self.acb_per_unit = Currency::<CAD>::new(
                self.units
                    .amount()
                    .divide_money(prior_total.amount() + added_total.amount())
                    .expect("ACB unit cost overflow"),
            );
        }
    }

    /// Add an already-established positive basis adjustment without acquiring
    /// shares. Eligibility and the sourced amount belong to the caller.
    /// Authority: ITA §53(1), including §53(1)(f), with §47(1) pooling.
    /// <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-53.html>
    pub fn increase_basis(&mut self, amount: Currency<CAD>) -> Result<(), &'static str> {
        use rust_decimal::Decimal;
        if self.units.amount() <= Decimal::ZERO || amount.amount() < Decimal::ZERO {
            return Err("basis adjustment requires held units and nonnegative cost");
        }
        if amount.amount().is_zero() {
            return Ok(());
        }
        if let Some(total) = &mut self.aggregate_basis {
            *total = Currency::new(
                total
                    .amount()
                    .checked_add(amount.amount())
                    .ok_or("ACB adjustment overflow")?,
            );
            return Ok(());
        }
        let prior = self
            .units
            .amount()
            .multiply_money(self.acb_per_unit.amount())
            .ok_or("ACB total overflow")?;
        prior
            .checked_add(amount.amount())
            .ok_or("ACB adjustment overflow")?;
        // The exact expression is old_unit_cost + addition / units. Round it
        // once, nearest/even, as for other monetary results. Do not round-trip
        // old basis through a rounded total or require a sub-quantum addition
        // to change the stored cost. The book retains the original nominal
        // adjustment in its audit history.
        let unit_cost = self
            .units
            .amount()
            .add_per_unit_money(self.acb_per_unit.amount(), amount.amount())
            .ok_or("ACB adjustment cannot be represented")?;
        self.acb_per_unit = Currency::new(unit_cost);
        Ok(())
    }

    fn basis_of(&self, units: &ExactUnits) -> Option<Currency<CAD>> {
        let Some(cost) = self.aggregate_basis else {
            return units
                .multiply_money(self.acb_per_unit.amount())
                .map(Currency::new);
        };
        let pool = self.units.amount();
        if let (Some(units), Some(total), Some(cost)) = (
            units.to_decimal().and_then(exact_cents),
            pool.to_decimal().and_then(exact_cents),
            exact_cents(cost.amount()),
        ) {
            return books::foreign_debit(total, cost, units)
                .map(|(_, _, removed)| Currency::new(cents_as_decimal(removed)));
        }
        units
            .proportional_money(&pool, cost.amount())
            .map(Currency::new)
    }

    /// Realize a disposition of `units` at `proceeds_per_unit`.
    ///
    /// Authority: ITA §47(1) — consumes ACB at the *pooled* per-unit rate.
    /// The per-unit ACB of the remaining pool is **unchanged**; §47(1)
    /// only re-averages on acquisition, not on disposition.
    pub fn realize_sell(
        &mut self,
        units: Quantity<U>,
        proceeds_per_unit: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        self.realize_proceeds(units, proceeds_per_unit * units)
    }

    /// Disposition with already-valued total CAD proceeds. Conversion of
    /// account currency or synthetic units belongs to the caller.
    /// Authority: ITA §40(1)(a), proceeds less ACB; ITA §47(1), pooled ACB.
    pub fn realize_proceeds(
        &mut self,
        units: Quantity<U>,
        proceeds: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        self.realize_exact_proceeds(units.into(), proceeds)
    }

    /// Same ITA §40(1)(a) / §47(1) disposition for exact aggregate custody.
    pub fn realize_exact_proceeds(
        &mut self,
        units: ExactQuantity<U>,
        proceeds: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        assert!(
            units.amount() > rust_decimal::Decimal::ZERO && self.units.amount() >= units.amount(),
            "ACB disposition exceeds held units or is nonpositive"
        );
        assert!(
            proceeds.amount() >= rust_decimal::Decimal::ZERO,
            "ACB disposition proceeds cannot be negative"
        );
        let acb_consumed = self
            .basis_of(&units.amount())
            .expect("ACB disposition cost overflow");
        if let Some(total) = &mut self.aggregate_basis {
            *total = *total - acb_consumed;
        }
        self.units = ExactQuantity::new(
            self.units
                .amount()
                .checked_sub(&units.amount())
                .expect("ACB disposition exceeds pool"),
        );
        // A per-unit record keeps its rate. An aggregate record keeps the
        // basis remaining after the single allocation above.
        RealizedAcbDisposition {
            proceeds,
            gain: proceeds - acb_consumed,
        }
    }
}

/// Result of an ACB-pool disposition: proceeds and the raw (pre-inclusion)
/// capital gain. The 50%/§ 38(a) inclusion rate is applied downstream in
/// [`super::cap_gains::taxable_capital_gain`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RealizedAcbDisposition {
    /// Gross proceeds: `proceeds_per_unit × units`.
    pub proceeds: Currency<CAD>,
    /// Raw capital gain (or loss, if negative): `proceeds − acb_consumed`.
    pub gain: Currency<CAD>,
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
    /// Exact stored units and unit costs for a custody-checked archive. Do not
    /// round-trip through total cost / units and change the Decimal basis.
    pub(super) fn checkpoint_pools(
        &self,
    ) -> Vec<(MemberId, String, ExactUnits, rust_decimal::Decimal)> {
        self.pools
            .iter()
            .map(|((owner, property), pool)| {
                (
                    *owner,
                    property.clone(),
                    pool.units.amount(),
                    pool.acb_per_unit.amount(),
                )
            })
            .collect()
    }

    pub(super) fn from_checkpoint_pools(
        rows: &[(MemberId, String, ExactUnits, rust_decimal::Decimal)],
    ) -> Result<Self, &'static str> {
        let mut pools = BTreeMap::new();
        for (owner, property, units, cost) in rows {
            if property.trim().is_empty()
                || *units < rust_decimal::Decimal::ZERO
                || *cost < rust_decimal::Decimal::ZERO
                || units.multiply_money(*cost).is_none()
                || pools
                    .insert(
                        (*owner, property.clone()),
                        AcbPool {
                            units: ExactQuantity::new(units.clone()),
                            acb_per_unit: Currency::new(*cost),
                            aggregate_basis: None,
                        },
                    )
                    .is_some()
            {
                return Err("invalid or duplicate archived ACB pool");
            }
        }
        Ok(Self { pools })
    }

    pub(super) fn set_aggregate_pool(
        &mut self,
        owner: MemberId,
        property: &str,
        units: ExactUnits,
        basis: Currency<CAD>,
    ) {
        self.pools.insert(
            (owner, property.into()),
            AcbPool {
                units: ExactQuantity::new(units),
                acb_per_unit: Currency::zero(),
                aggregate_basis: Some(basis),
            },
        );
    }

    pub(super) fn aggregate_basis(&self, owner: MemberId, property: &str) -> Option<Currency<CAD>> {
        self.pools.get(&(owner, property.into()))?.aggregate_basis
    }

    pub(super) fn basis_of(
        &self,
        owner: MemberId,
        property: &str,
        units: &ExactUnits,
    ) -> Option<Currency<CAD>> {
        self.pools.get(&(owner, property.into()))?.basis_of(units)
    }

    pub(crate) fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl serde::Serialize + 'a, &'static str> {
        let Self { pools } = self;
        pools
            .iter()
            .map(|((owner, property), pool)| Ok(((names.member(*owner)?, property), pool)))
            .collect::<Result<BTreeMap<_, _>, _>>()
    }

    /// Construct an empty ACB projection.
    ///
    /// Authority: ITA §54 (per-taxpayer, per-property pooled cost-base ledger).
    pub fn new() -> Self {
        Self::default()
    }

    /// Fold a buy observation into the pool for `(owner, security)`.
    ///
    /// Authority: ITA §47(1) — identical-property pooling on acquisition.
    pub fn observe_buy(
        &mut self,
        owner: MemberId,
        security: &str,
        units: Quantity<U>,
        unit_cost: Currency<CAD>,
    ) {
        self.observe_cost(owner, security, units, unit_cost * units);
    }

    /// Observe sourced acquisition dollars in the taxpayer's property pool.
    /// Authority: ITA §47(1), weighted identical-property cost on acquisition.
    pub fn observe_cost(
        &mut self,
        owner: MemberId,
        security: &str,
        units: Quantity<U>,
        total_cost: Currency<CAD>,
    ) {
        self.observe_exact_cost(owner, security, units.into(), total_cost);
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
                aggregate_basis: None,
            });
        pool.add_exact_cost(units, total_cost);
    }

    /// Fold a sell observation into the pool for `(owner, security)` and
    /// return the realized disposition. Panics if no prior pool exists —
    /// callers are expected to have observed at least one buy first.
    ///
    /// Authority: ITA §40(1)(a) (gain / loss on disposition) read with
    /// §47(1) (pooled per-unit ACB consumed at disposition).
    pub fn observe_sell(
        &mut self,
        owner: MemberId,
        security: &str,
        units: Quantity<U>,
        proceeds_per_unit: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        self.observe_proceeds(owner, security, units, proceeds_per_unit * units)
    }

    /// Observe a disposition valued in CAD, retaining the pool's unit cost.
    /// Authority: ITA §40(1)(a) and ITA §47(1).
    pub fn observe_proceeds(
        &mut self,
        owner: MemberId,
        security: &str,
        units: Quantity<U>,
        proceeds: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        self.observe_exact_proceeds(owner, security, units.into(), proceeds)
    }

    /// Observe exact aggregate custody disposed under ITA §40(1)(a) and §47(1).
    pub fn observe_exact_proceeds(
        &mut self,
        owner: MemberId,
        security: &str,
        units: ExactQuantity<U>,
        proceeds: Currency<CAD>,
    ) -> RealizedAcbDisposition {
        let pool = self
            .pools
            .get_mut(&(owner, security.to_string()))
            .expect("sell without prior buy");
        pool.realize_exact_proceeds(units, proceeds)
    }

    /// Apply an independently established addition to the existing pool cost.
    /// Authority: ITA §53(1) and §47(1); this never creates an acquisition.
    pub fn increase_basis(
        &mut self,
        owner: MemberId,
        security: &str,
        amount: Currency<CAD>,
    ) -> Result<(), &'static str> {
        self.pools
            .get_mut(&(owner, security.to_owned()))
            .ok_or("basis adjustment has no property pool")?
            .increase_basis(amount)
    }

    /// Carry the entire established pool cost to another taxpayer's pool.
    /// The caller must establish the applicable rollover; this operation does
    /// not determine eligibility, deemed proceeds or an income observation.
    /// Authority: ITA §70(6) cost carryover with §47(1) identical-property pooling.
    /// <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html>
    pub fn carry_pool_cost(
        &mut self,
        from: MemberId,
        to: MemberId,
        security: &str,
    ) -> Result<(), &'static str> {
        use rust_decimal::Decimal;
        if from == to {
            return Err("cost carryover requires a different owner");
        }
        let source = self
            .pools
            .get(&(from, security.to_owned()))
            .ok_or("cost carryover source pool is missing")?;
        let units = source.units.clone();
        if units.amount() <= Decimal::ZERO {
            return Err("cost carryover requires held units");
        }
        if source.aggregate_basis.is_some() || self.aggregate_basis(to, security).is_some() {
            let combined = self.units(to, security).amount().add(&units.amount());
            let cost = self
                .total_acb(to, security)
                .amount()
                .checked_add(source.total_acb().amount())
                .ok_or("cost carryover amount overflow")?;
            self.set_aggregate_pool(to, security, combined, Currency::new(cost));
            self.set_aggregate_pool(from, security, ExactUnits::default(), Currency::zero());
            return Ok(());
        }
        let cost = units
            .amount()
            .multiply_money(source.acb_per_unit.amount())
            .ok_or("cost carryover source amount overflow")?;
        let target_units = self.units(to, security).amount();
        let target_cost = target_units
            .multiply_money(self.acb_per_unit(to, security).amount())
            .ok_or("cost carryover destination amount overflow")?;
        let combined_units = target_units.add(&units.amount());
        target_cost
            .checked_add(cost)
            .ok_or("cost carryover amount overflow")?;
        let combined_unit_cost = target_units
            .weighted_unit_money(
                self.acb_per_unit(to, security).amount(),
                &units.amount(),
                source.acb_per_unit.amount(),
            )
            .ok_or("cost carryover unit cost overflow")?;
        combined_units
            .multiply_money(combined_unit_cost)
            .ok_or("cost carryover resulting amount overflow")?;
        // Pool the original units and unit costs, rounding once at the stored
        // unit cost. A rounded total need not subtract back exactly. Custody
        // remains exact and the adapter emits no purchase or income.
        self.pools.insert(
            (to, security.to_owned()),
            AcbPool {
                units: ExactQuantity::new(combined_units),
                acb_per_unit: Currency::new(combined_unit_cost),
                aggregate_basis: None,
            },
        );
        self.pools
            .get_mut(&(from, security.to_owned()))
            .unwrap()
            .units = ExactQuantity::zero();
        Ok(())
    }

    /// Deem the whole `(owner, security)` pool disposed of for `value` and
    /// reacquired at that cost. The pool realizes `value` less its cost, and
    /// `value` becomes its cost; its units are unchanged. The caller must
    /// establish that the deemed disposition applies and supply the value.
    /// Authority: ITA §70(5)(a) deemed proceeds and §70(5)(b) deemed cost,
    /// with §47(1) identical-property pooling.
    /// <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html>
    pub fn deem_pool_disposed(
        &mut self,
        owner: MemberId,
        security: &str,
        value: Currency<CAD>,
    ) -> Result<RealizedAcbDisposition, &'static str> {
        use rust_decimal::Decimal;
        let key = (owner, security.to_owned());
        let pool = self
            .pools
            .get(&key)
            .ok_or("deemed disposition has no property pool")?;
        let units = pool.units.clone();
        if units.amount() <= Decimal::ZERO || value.amount() < Decimal::ZERO {
            return Err("deemed disposition requires held units and a nonnegative value");
        }
        if let Some(cost) = pool.aggregate_basis {
            self.set_aggregate_pool(owner, security, units.amount(), value);
            return Ok(RealizedAcbDisposition {
                proceeds: value,
                gain: value - cost,
            });
        }
        units
            .amount()
            .multiply_money(pool.acb_per_unit.amount())
            .ok_or("deemed disposition cost overflow")?;
        units
            .amount()
            .divide_money(value.amount())
            .ok_or("deemed acquisition unit cost overflow")?;
        let mut deemed = pool.clone();
        let realized = deemed.realize_exact_proceeds(units.clone(), value);
        deemed.add_exact_cost(units, value);
        self.pools.insert(key, deemed);
        Ok(realized)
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
            .map(|pool| match pool.aggregate_basis {
                Some(cost) if !pool.units.amount().is_zero() => Currency::new(
                    pool.units
                        .amount()
                        .divide_money(cost.amount())
                        .expect("ACB unit cost overflow"),
                ),
                _ => pool.acb_per_unit,
            })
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

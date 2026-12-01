//! Phantom-typed currency. Mixing currencies is a compile error.
//!
//! `Currency<USD> + Currency<CAD>` does not typecheck. Cross-currency conversion
//! is explicit and rate-tagged via [`ExchangeRate`] and [`convert`].

use crate::decimal_serde::impl_decimal_newtype_serde;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::marker::PhantomData;
use std::ops::{Add, Sub};

/// Planning reference FX shared by opening-lot defaults and the tax seam.
/// One CAD in USD; calibrated reference, not an observed acquisition rate.
/// Provenance: data/tax/PROVENANCE.toml. Real acquisition/realization FX
/// overrides this reference at the respective boundaries.
pub const REFERENCE_CAD_USD: Decimal = Decimal::from_parts(73, 0, 0, false, 2);

/// Marker trait for currency tag types (e.g. [`USD`], [`CAD`]).
pub trait CurrencyTag: Send + Sync + 'static {
    /// ISO 4217 alpha-3 code.
    fn code() -> &'static str;
}

/// United States Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct USD;
impl CurrencyTag for USD {
    fn code() -> &'static str {
        "USD"
    }
}

/// Canadian Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CAD;
impl CurrencyTag for CAD {
    fn code() -> &'static str {
        "CAD"
    }
}

/// Runtime (value-level) currency tag for held instruments and cashflows.
///
/// The *data* analogue of the *type-level* [`CurrencyTag`] markers ([`USD`],
/// [`CAD`]): where `Currency<C>` fixes a currency at compile time, a
/// `CurrencyFacet` carries it as data on an event/account/flow that is converted
/// to the household numéraire at read time (ADR 0054 for cashflows, ADR 0068 for
/// held instruments). It lives in `domain` so both the cashflow ledger and the
/// portfolio/asset ledger can name it without a cross-crate back-dependency;
/// `cashflow::facet` re-exports it for source compatibility.
///
/// **Default is `Usd`** (the ledger numéraire): every existing cashflow, account,
/// and golden fixture keeps USD denomination, so adding this facet is
/// byte-identical until a plan opts a stream/account into `Cad`. A `Cad`-tagged
/// item is converted to USD at the realized CAD/USD path rate (`SYNTH_CADUSD`)
/// at the shared read boundary — NOT at the per-event fold — so the SAME item
/// re-prices per path according to that path's FX.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CurrencyFacet {
    /// U.S. dollar — the ledger numéraire. The default (parity, no
    /// conversion); keeps goldens byte-identical.
    #[default]
    Usd,
    /// Canadian dollar — converted to USD at the realized path FX rate
    /// (`SYNTH_CADUSD`) at the read boundary.
    Cad,
}

/// Amount of money in currency `C`. Exact decimal arithmetic; no floats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Currency<C: CurrencyTag>(Decimal, PhantomData<C>);

// Manual serde (not derive) — see `decimal_serde` module docs for the full
// "why" (bincode + `deserialize_any` incompatibility, v1.0.6 32.4% perf
// cost). JSON wire form unchanged (`"123.45"` string); bincode wire form
// is a 20-byte `(i128 mantissa, u32 scale)` tuple.
impl_decimal_newtype_serde!(Currency<C: CurrencyTag>);

impl<C: CurrencyTag> Currency<C> {
    pub fn new(amount: Decimal) -> Self {
        Self(amount, PhantomData)
    }

    pub fn zero() -> Self {
        Self(Decimal::ZERO, PhantomData)
    }

    pub fn amount(&self) -> Decimal {
        self.0
    }

    /// Build a money amount from an `f64`, rounding to `Decimal`'s default
    /// precision (~15 significant figures). Non-finite inputs (NaN, ±∞) map to
    /// zero. This is the lossy f64 → money boundary used by the simulator's
    /// floating-point accounting; use [`Currency::from_f64_retain`] where the
    /// f64 mantissa must survive the crossing intact.
    pub fn from_f64(x: f64) -> Self {
        use rust_decimal::prelude::FromPrimitive;
        Self::new(Decimal::from_f64(x).unwrap_or(Decimal::ZERO))
    }

    /// Build a money amount from an `f64`, retaining the full f64 mantissa (no
    /// truncation to ~15 sig figs). Non-finite inputs map to zero. Used by
    /// strategy withdrawal math, where the default lossy conversion would break
    /// byte-identity with the upstream cross-check.
    pub fn from_f64_retain(x: f64) -> Self {
        Self::new(Decimal::from_f64_retain(x).unwrap_or(Decimal::ZERO))
    }

    /// The lossy money → `f64` boundary (ADR 0006): the amount as `f64`, with
    /// a non-representable amount mapping to `0.0`. Identical ops to the
    /// inline `.to_f64_lossy()` it replaces — one named
    /// site for the Decimal→f64 crossing instead of 30+ retyped copies.
    pub fn to_f64_lossy(&self) -> f64 {
        use rust_decimal::prelude::ToPrimitive;
        self.0.to_f64().unwrap_or(0.0)
    }
}

impl<C: CurrencyTag> Add for Currency<C> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.0 + other.0)
    }
}

impl<C: CurrencyTag> Sub for Currency<C> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self::new(self.0 - other.0)
    }
}

// `unit_price * quantity = total` (canonical use case: lot accounting in
// `crates/portfolio/`). Quantity is unit-tagged and dimensionally non-currency,
// so this is a one-way op with no Currency*Currency collision.
impl<C: CurrencyTag, U: crate::quantity::UnitTag> std::ops::Mul<crate::quantity::Quantity<U>>
    for Currency<C>
{
    type Output = Self;
    fn mul(self, q: crate::quantity::Quantity<U>) -> Self {
        Self::new(self.0 * q.amount())
    }
}

/// Scale a money amount by a dimensionless `Decimal` (a tax/FX rate is not
/// money). `Currency<C> * Decimal -> Currency<C>` keeps the currency tag.
impl<C: CurrencyTag> std::ops::Mul<rust_decimal::Decimal> for Currency<C> {
    type Output = Self;
    fn mul(self, rhs: rust_decimal::Decimal) -> Self {
        Currency::new(self.amount() * rhs)
    }
}

/// A rate at which currency `From` converts to currency `To`, observed at a
/// specific time.
///
/// Intentionally does not derive `Ord`/`PartialOrd`: lex-ordering two exchange
/// rates over `(rate, observed_at, ...)` has no business meaning.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExchangeRate<From: CurrencyTag, To: CurrencyTag> {
    rate: Decimal,
    observed_at: crate::time::Timestamp,
    _from: PhantomData<From>,
    _to: PhantomData<To>,
}

// Manual serde — see `decimal_serde` module docs for the full "why" (bincode +
// `deserialize_any` incompatibility, v1.0.6 32.4% perf cost). Cannot delegate
// directly to the helper because ExchangeRate carries both a Decimal and a
// Timestamp; we apply the same `is_human_readable()` branch here. JSON wire
// form unchanged: `{"rate": "1.37", "observed_at": ...}`. Bincode wire form
// is a `(i128 mantissa, u32 scale, Timestamp)` tuple.
impl<From: CurrencyTag, To: CurrencyTag> Serialize for ExchangeRate<From, To> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            use serde::ser::SerializeStruct;
            let mut state = s.serialize_struct("ExchangeRate", 2)?;
            state.serialize_field("rate", &self.rate.to_string())?;
            state.serialize_field("observed_at", &self.observed_at)?;
            state.end()
        } else {
            (self.rate.mantissa(), self.rate.scale(), self.observed_at).serialize(s)
        }
    }
}

impl<'de, From: CurrencyTag, To: CurrencyTag> Deserialize<'de> for ExchangeRate<From, To> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if d.is_human_readable() {
            #[derive(Deserialize)]
            struct Raw {
                rate: String,
                observed_at: crate::time::Timestamp,
            }
            let raw = Raw::deserialize(d)?;
            let rate = rust_decimal::Decimal::from_str_exact(&raw.rate)
                .map_err(serde::de::Error::custom)?;
            Ok(Self {
                rate,
                observed_at: raw.observed_at,
                _from: PhantomData,
                _to: PhantomData,
            })
        } else {
            let (mantissa, scale, observed_at) =
                <(i128, u32, crate::time::Timestamp)>::deserialize(d)?;
            let rate = rust_decimal::Decimal::try_from_i128_with_scale(mantissa, scale)
                .map_err(serde::de::Error::custom)?;
            Ok(Self {
                rate,
                observed_at,
                _from: PhantomData,
                _to: PhantomData,
            })
        }
    }
}

impl<From: CurrencyTag, To: CurrencyTag> ExchangeRate<From, To> {
    pub fn new(rate: Decimal, observed_at: crate::time::Timestamp) -> Self {
        Self {
            rate,
            observed_at,
            _from: PhantomData,
            _to: PhantomData,
        }
    }

    pub fn rate(&self) -> Decimal {
        self.rate
    }

    pub fn observed_at(&self) -> crate::time::Timestamp {
        self.observed_at
    }
}

/// Convert `amount` from currency `From` to currency `To` using `rate`.
pub fn convert<From: CurrencyTag, To: CurrencyTag>(
    amount: Currency<From>,
    rate: ExchangeRate<From, To>,
) -> Currency<To> {
    Currency::new(amount.amount() * rate.rate())
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    #[test]
    fn usd_addition_preserves_tag() {
        let a = Currency::<USD>::new(Decimal::from(10));
        let b = Currency::<USD>::new(Decimal::from(20));
        let sum = a + b;
        assert_eq!(sum.amount(), Decimal::from(30));
    }

    #[test]
    fn usd_subtraction() {
        let a = Currency::<USD>::new(Decimal::from(30));
        let b = Currency::<USD>::new(Decimal::from(20));
        let diff = a - b;
        assert_eq!(diff.amount(), Decimal::from(10));
    }

    #[test]
    fn currency_times_quantity_yields_currency() {
        use crate::quantity::{Quantity, Share};
        let unit_price: Currency<USD> = Currency::new(Decimal::new(200, 0));
        let qty: Quantity<Share> = Quantity::new(Decimal::new(50, 0));
        let total = unit_price * qty;
        assert_eq!(total.amount(), Decimal::new(10_000, 0));
    }

    #[test]
    fn zero_constructors() {
        assert_eq!(Currency::<USD>::zero().amount(), Decimal::ZERO);
        assert_eq!(Currency::<CAD>::zero().amount(), Decimal::ZERO);
    }

    #[test]
    fn tag_codes() {
        assert_eq!(USD::code(), "USD");
        assert_eq!(CAD::code(), "CAD");
    }

    #[test]
    fn from_f64_matches_inlined_form() {
        use rust_decimal::prelude::FromPrimitive;
        assert_eq!(
            Currency::<USD>::from_f64(123.45).amount(),
            Decimal::from_f64(123.45).unwrap()
        );
        assert_eq!(
            Currency::<USD>::from_f64_retain(123.45).amount(),
            Decimal::from_f64_retain(123.45).unwrap()
        );
    }

    #[test]
    fn from_f64_maps_non_finite_to_zero() {
        assert_eq!(Currency::<USD>::from_f64(f64::NAN), Currency::zero());
        assert_eq!(Currency::<USD>::from_f64(f64::INFINITY), Currency::zero());
        assert_eq!(
            Currency::<USD>::from_f64_retain(f64::NEG_INFINITY),
            Currency::zero()
        );
    }

    #[test]
    fn currency_serde_roundtrip() {
        let c = Currency::<USD>::new(Decimal::new(12345, 2)); // 123.45
        let json = serde_json::to_string(&c).unwrap();
        let back: Currency<USD> = serde_json::from_str(&json).unwrap();
        assert_eq!(c, back);
    }

    #[test]
    fn currency_bincode_wire_size_is_20_bytes() {
        let c = Currency::<USD>::new(Decimal::new(12345, 2));
        let bytes = bincode::serialize(&c).unwrap();
        assert_eq!(
            bytes.len(),
            20,
            "expected (i128, u32) = 20 bytes, got {}",
            bytes.len()
        );
    }

    #[test]
    fn currency_bincode_roundtrip() {
        let c = Currency::<USD>::new(Decimal::new(-9_876_543_210_i64, 5));
        let bytes = bincode::serialize(&c).unwrap();
        let back: Currency<USD> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(c, back);
    }

    proptest! {
        #[test]
        fn currency_arithmetic_preserves_decimal_precision(
            a_cents in 0i64..1_000_000_000_000,
            b_cents in 0i64..1_000_000_000_000,
        ) {
            let a = Currency::<USD>::new(Decimal::new(a_cents, 2));
            let b = Currency::<USD>::new(Decimal::new(b_cents, 2));
            let sum = a + b;
            prop_assert_eq!(sum.amount(), Decimal::new(a_cents, 2) + Decimal::new(b_cents, 2));
        }

        #[test]
        fn currency_bincode_roundtrip_proptest(
            mantissa in (i64::MIN/2)..(i64::MAX/2),
            scale in 0u32..=28,
        ) {
            let d = Decimal::from_i128_with_scale(mantissa as i128, scale);
            let c = Currency::<USD>::new(d);
            let bytes = bincode::serialize(&c).unwrap();
            let back: Currency<USD> = bincode::deserialize(&bytes).unwrap();
            prop_assert_eq!(c, back);
        }
    }

    #[test]
    fn exchange_rate_convert_usd_to_cad() {
        use crate::time::{Date, Timestamp};

        let observed_at = Timestamp::from_date(Date::from_ymd(2026, 5, 10).unwrap());
        let rate: ExchangeRate<USD, CAD> = ExchangeRate::new(Decimal::new(137, 2), observed_at); // 1.37
        let usd = Currency::<USD>::new(Decimal::from(100));
        let cad = convert(usd, rate);
        assert_eq!(cad.amount(), Decimal::new(137, 0));
        assert_eq!(rate.observed_at(), observed_at);
    }

    #[test]
    fn exchange_rate_bincode_roundtrip() {
        use crate::time::{Date, Timestamp};
        let observed_at = Timestamp::from_date(Date::from_ymd(2026, 5, 10).unwrap());
        let rate: ExchangeRate<USD, CAD> = ExchangeRate::new(Decimal::new(137, 2), observed_at);
        let bytes = bincode::serialize(&rate).unwrap();
        let back: ExchangeRate<USD, CAD> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(rate.rate(), back.rate());
        assert_eq!(rate.observed_at(), back.observed_at());
    }

    #[test]
    fn exchange_rate_json_preserves_human_readable_shape() {
        use crate::time::{Date, Timestamp};
        let observed_at = Timestamp::from_date(Date::from_ymd(2026, 5, 10).unwrap());
        let rate: ExchangeRate<USD, CAD> = ExchangeRate::new(Decimal::new(137, 2), observed_at);
        let json = serde_json::to_string(&rate).unwrap();
        // Rate field must appear as a string ("1.37"), not a tuple.
        assert!(
            json.contains("\"1.37\""),
            "JSON should contain string form of rate, got: {}",
            json
        );
        let back: ExchangeRate<USD, CAD> = serde_json::from_str(&json).unwrap();
        assert_eq!(rate.rate(), back.rate());
        assert_eq!(rate.observed_at(), back.observed_at());
    }
}

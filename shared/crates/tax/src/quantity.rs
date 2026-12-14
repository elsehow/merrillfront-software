//! Exact nonnegative aggregate quantities. Monetary results round once to
//! Decimal (nearest/even); custody addition and subtraction never round.
use domain::currency::{Currency, CurrencyTag};
use domain::quantity::{Quantity, UnitTag};
use num_bigint::BigUint;
use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::{cmp::Ordering, fmt, marker::PhantomData, str::FromStr};

/// Exact admission to the cents books. A fractional cent stays outside.
pub(crate) fn exact_cents(amount: Decimal) -> Option<u64> {
    let normalized = amount.normalize();
    let places = 2_u32.checked_sub(normalized.scale())?;
    u64::try_from(normalized.mantissa() * 10_i128.pow(places)).ok()
}

pub(crate) fn cents_as_decimal(cents: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(cents), 2)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExactUnits {
    coefficient: BigUint,
    scale: u32,
}

impl ExactUnits {
    pub fn from_decimal(value: Decimal) -> Self {
        assert!(value >= Decimal::ZERO, "negative aggregate quantity");
        Self::normalized(BigUint::from(value.mantissa() as u128), value.scale())
    }

    fn normalized(mut coefficient: BigUint, mut scale: u32) -> Self {
        let ten = BigUint::from(10_u8);
        while scale > 0 && &coefficient % &ten == BigUint::from(0_u8) {
            coefficient /= &ten;
            scale -= 1;
        }
        Self { coefficient, scale }
    }

    fn at_scale(&self, scale: u32) -> BigUint {
        &self.coefficient * BigUint::from(10_u8).pow(scale - self.scale)
    }

    pub(crate) fn ratio(&self, whole: &Self) -> Option<(BigUint, BigUint)> {
        if whole.is_zero() || self > whole {
            return None;
        }
        let scale = self.scale.max(whole.scale);
        Some((self.at_scale(scale), whole.at_scale(scale)))
    }

    pub fn is_zero(&self) -> bool {
        self.coefficient == BigUint::from(0_u8)
    }

    pub fn add(&self, other: &Self) -> Self {
        let scale = self.scale.max(other.scale);
        Self::normalized(self.at_scale(scale) + other.at_scale(scale), scale)
    }

    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let scale = self.scale.max(other.scale);
        let (a, b) = (self.at_scale(scale), other.at_scale(scale));
        (a >= b).then(|| Self::normalized(a - b, scale))
    }

    pub fn total(values: impl IntoIterator<Item = Decimal>) -> Option<Self> {
        values.into_iter().try_fold(Self::default(), |sum, value| {
            (value >= Decimal::ZERO).then(|| sum.add(&Self::from_decimal(value)))
        })
    }

    /// Exact conversion only. Absence is not zero, overflow rounding, or dust.
    pub fn to_decimal(&self) -> Option<Decimal> {
        let coefficient = i128::try_from(&self.coefficient).ok()?;
        (coefficient <= Decimal::MAX.mantissa() && self.scale <= 28)
            .then(|| Decimal::from_i128_with_scale(coefficient, self.scale))
    }

    /// Exact unit conversion into a single Decimal receipt. Use unbounded
    /// intermediate coefficients: trailing zeros can make a product fit even
    /// when multiplying the two source coefficients would overflow i128.
    pub fn multiply_decimal_exact(&self, factor: Decimal) -> Option<Decimal> {
        self.multiply_decimal_units(factor)?.to_decimal()
    }

    /// Change quantity coordinates without imposing Decimal's receipt limit.
    /// Intermediate property units must not round before matching custody.
    pub fn multiply_decimal_units(&self, factor: Decimal) -> Option<Self> {
        if factor < Decimal::ZERO {
            return None;
        }
        Some(Self::normalized(
            &self.coefficient * BigUint::from(factor.mantissa() as u128),
            self.scale + factor.scale(),
        ))
    }

    /// Convert property coordinates back to a native Decimal receipt only if
    /// the division is exact. A repeating fraction is not disposable dust.
    pub fn divide_decimal_exact(&self, divisor: Decimal) -> Option<Decimal> {
        self.divide_decimal_units(divisor)?.to_decimal()
    }

    /// Exact finite-decimal coordinates, without imposing a single receipt's
    /// coefficient limit. Repeating fractions remain unsupported.
    pub fn divide_decimal_units(&self, divisor: Decimal) -> Option<Self> {
        if divisor <= Decimal::ZERO {
            return None;
        }
        let mut numerator = &self.coefficient * BigUint::from(10_u8).pow(divisor.scale());
        let mut denominator =
            BigUint::from(divisor.mantissa() as u128) * BigUint::from(10_u8).pow(self.scale);
        let common = gcd(numerator.clone(), denominator.clone());
        numerator /= &common;
        denominator /= common;
        let mut powers = [0, 0];
        for (index, prime) in [2_u8, 5].into_iter().enumerate() {
            let prime = BigUint::from(prime);
            while &denominator % &prime == BigUint::from(0_u8) {
                denominator /= &prime;
                powers[index] += 1;
            }
        }
        if denominator != BigUint::from(1_u8) {
            return None;
        }
        let scale = powers[0].max(powers[1]);
        Some(Self::normalized(
            numerator
                * BigUint::from(2_u8).pow(scale - powers[0])
                * BigUint::from(5_u8).pow(scale - powers[1]),
            scale,
        ))
    }

    /// Represent one exact interval as positive Decimal custody pieces. Both
    /// native and converted property quantities must fit each receipt. Nothing
    /// is rounded: their unbounded sum equals this interval exactly.
    pub fn decimal_parts(&self, factor: Decimal) -> Option<Vec<Decimal>> {
        if factor <= Decimal::ZERO || self.scale > 28 {
            return None;
        }
        if self.is_zero() {
            return Some(vec![]);
        }
        let receipt = |units: &Self| {
            units.multiply_decimal_exact(factor)?;
            units.to_decimal()
        };
        if let Some(single) = receipt(self) {
            return Some(vec![single]);
        }
        // Common native/property quantum, in 1e-28 native units. Expressing
        // the count in decimal place values gives exact, bounded-size pieces.
        let denominator = BigUint::from(10_u8).pow(factor.scale());
        let quantum = &denominator
            / gcd(
                BigUint::from(factor.mantissa() as u128),
                denominator.clone(),
            );
        let units = self.at_scale(28);
        if &units % &quantum != BigUint::from(0_u8) {
            return None;
        }
        let digits = (units / &quantum).to_str_radix(10);
        let mut parts: Vec<Decimal> = vec![];
        for (index, digit) in digits.bytes().enumerate() {
            if digit == b'0' {
                continue;
            }
            let power = u32::try_from(digits.len() - index - 1).ok()?;
            let atom = Self::normalized(&quantum * BigUint::from(10_u8).pow(power), 28);
            let value = receipt(&atom)?;
            for _ in 0..digit - b'0' {
                if let Some(last) = parts.last_mut()
                    && let Some(merged) = receipt(&Self::from_decimal(*last).add(&atom))
                {
                    *last = merged;
                } else {
                    parts.push(value);
                }
            }
        }
        Some(parts)
    }

    /// Presentation/selection coordinate only, never custody accounting.
    /// A loss of `cents` over `whole` shares, up to the end of `self` of
    /// them, rounded down to a cent: `cents × self / whole`, worked out
    /// exactly, as `portfolio::replacement::Shares::part_of` divides a loss.
    /// All of it once `self` reaches `whole`, and nothing of no shares.
    pub fn part_of_cents(&self, whole: &Self, cents: u64) -> u64 {
        if whole.is_zero() || self.is_zero() {
            return 0;
        }
        if self >= whole {
            return cents;
        }
        let (upto, whole) = self.ratio(whole).expect("checked: below the whole");
        let digits = (BigUint::from(cents) * upto / whole).to_u64_digits();
        assert!(digits.len() <= 1, "a part of a loss is below the loss");
        digits.first().copied().unwrap_or(0)
    }

    /// A loss of `money` over `whole` shares, up to the end of `self` of
    /// them, rounded down to a cent: `money × self / whole`, worked out
    /// exactly, as [`Self::part_of_cents`] divides a loss in whole cents.
    /// None if `self` passes `whole`, or the part is not representable.
    pub(crate) fn part_of_money_in_cents(&self, whole: &Self, money: Decimal) -> Option<Decimal> {
        if money < Decimal::ZERO {
            return None;
        }
        let (upto, whole) = self.ratio(whole)?;
        let cents = BigUint::from(money.mantissa().unsigned_abs()) * upto * BigUint::from(100_u8)
            / (whole * BigUint::from(10_u8).pow(money.scale()));
        Decimal::try_from_i128_with_scale(i128::try_from(cents).ok()?, 2).ok()
    }

    pub fn to_f64(&self) -> Option<f64> {
        self.to_string()
            .parse::<f64>()
            .ok()
            .filter(|v| v.is_finite())
    }

    pub fn multiply_money(&self, value: Decimal) -> Option<Decimal> {
        if let Some(units) = self.to_decimal() {
            return value.checked_mul(units);
        }
        rounded_ratio(
            &self.coefficient * BigUint::from(value.mantissa().unsigned_abs()),
            BigUint::from(10_u8).pow(self.scale + value.scale()),
            value.is_sign_negative(),
        )
    }

    pub fn divide_money(&self, value: Decimal) -> Option<Decimal> {
        if self.is_zero() {
            return None;
        }
        if let Some(units) = self.to_decimal() {
            return value.checked_div(units);
        }
        rounded_ratio(
            BigUint::from(value.mantissa().unsigned_abs()) * BigUint::from(10_u8).pow(self.scale),
            &self.coefficient * BigUint::from(10_u8).pow(value.scale()),
            value.is_sign_negative(),
        )
    }

    /// Monetary value of an exact numerator / denominator, rounded once to
    /// Decimal. Neither custody operand is converted to a rounded Decimal.
    pub fn ratio_money(&self, denominator: &Self) -> Option<Decimal> {
        rounded_ratio(
            &self.coefficient * BigUint::from(10_u8).pow(denominator.scale),
            &denominator.coefficient * BigUint::from(10_u8).pow(self.scale),
            false,
        )
    }

    /// One rounding for this fraction of a recorded monetary amount.
    pub(crate) fn proportional_money(&self, whole: &Self, cost: Decimal) -> Option<Decimal> {
        let (part, total) = self.ratio(whole)?;
        rounded_ratio(
            part * BigUint::from(cost.mantissa().unsigned_abs()),
            total * BigUint::from(10_u8).pow(cost.scale()),
            cost.is_sign_negative(),
        )
    }

    /// Combine two nonnegative per-unit monetary costs. Keep both weighted
    /// costs exact until rounding the final average to Decimal, nearest/even.
    /// In particular, neither pool total nor their sum is rounded first.
    pub(crate) fn weighted_unit_money(
        &self,
        unit_cost: Decimal,
        other: &Self,
        other_unit_cost: Decimal,
    ) -> Option<Decimal> {
        if unit_cost < Decimal::ZERO || other_unit_cost < Decimal::ZERO {
            return None;
        }
        let product = |units: &Self, cost: Decimal| {
            Self::normalized(
                &units.coefficient * BigUint::from(cost.mantissa() as u128),
                units.scale + cost.scale(),
            )
        };
        let cost = product(self, unit_cost).add(&product(other, other_unit_cost));
        let units = self.add(other);
        rounded_ratio(
            cost.coefficient * BigUint::from(10_u8).pow(units.scale),
            units.coefficient * BigUint::from(10_u8).pow(cost.scale),
            false,
        )
    }

    /// `unit_cost + added_total / units`, rounded once to nearest/even. Do not
    /// multiply the old unit cost into a rounded total and divide it back:
    /// that can move the old cost even when the adjustment is negligible.
    pub fn add_per_unit_money(&self, unit_cost: Decimal, added_total: Decimal) -> Option<Decimal> {
        if self.is_zero() || unit_cost < Decimal::ZERO || added_total < Decimal::ZERO {
            return None;
        }
        let ten = BigUint::from(10_u8);
        rounded_ratio(
            BigUint::from(unit_cost.mantissa() as u128)
                * &self.coefficient
                * ten.pow(added_total.scale())
                + BigUint::from(added_total.mantissa() as u128)
                    * ten.pow(self.scale + unit_cost.scale()),
            &self.coefficient * ten.pow(unit_cost.scale() + added_total.scale()),
            false,
        )
    }
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::from(0_u8) {
        let remainder = &a % &b;
        a = b;
        b = remainder;
    }
    a
}

fn rounded_ratio(numerator: BigUint, denominator: BigUint, negative: bool) -> Option<Decimal> {
    if denominator == BigUint::from(0_u8) {
        return None;
    }
    let max = BigUint::from(Decimal::MAX.mantissa() as u128);
    for scale in (0..=28).rev() {
        let scaled = &numerator * BigUint::from(10_u8).pow(scale);
        let mut rounded = &scaled / &denominator;
        let twice_remainder = (scaled % &denominator) * 2_u8;
        if twice_remainder > denominator || (twice_remainder == denominator && rounded.bit(0)) {
            rounded += 1_u8;
        }
        if rounded <= max {
            let coefficient = i128::try_from(rounded).ok()?;
            return Some(
                Decimal::from_i128_with_scale(
                    if negative { -coefficient } else { coefficient },
                    scale,
                )
                .normalize(),
            );
        }
    }
    None
}

/// Neighbors on every decimal grid where both native units and converted
/// property shares can be represented exactly. Ordered by exact distance,
/// lower quantity first on ties. This supplies numerical candidates only;
/// callers still enforce source custody, direction and monetary error limits.
pub fn conversion_neighbors(value: Decimal, factor: Decimal) -> Result<Vec<Decimal>, &'static str> {
    if value < Decimal::ZERO || factor <= Decimal::ZERO {
        return Err("unit conversion requires nonnegative units and a positive factor");
    }
    let factor = factor.normalize();
    let mut coefficient = factor.mantissa() as u128;
    let mut twos = 0;
    let mut fives = 0;
    while coefficient % 2 == 0 {
        coefficient /= 2;
        twos += 1;
    }
    while coefficient % 5 == 0 {
        coefficient /= 5;
        fives += 1;
    }
    // Express all quantities as integers in 1e-28 native units. Decimal
    // representations at native scale s require multiples of 10^(28-s).
    // A property scale t additionally requires n * factor_coefficient to be
    // divisible by 10^(28+factor_scale-t). Only factors 2 and 5 cancel powers
    // of ten; the least common multiple gives the exact shared grid.
    let mut grids = std::collections::BTreeSet::new();
    for native_scale in 0..=28 {
        for property_scale in 0..=28 {
            let conversion_power = 28 + factor.scale() - property_scale;
            let power2 = (28 - native_scale).max(conversion_power.saturating_sub(twos));
            let power5 = (28 - native_scale).max(conversion_power.saturating_sub(fives));
            grids.insert(BigUint::from(2_u8).pow(power2) * BigUint::from(5_u8).pow(power5));
        }
    }
    let source = ExactUnits::from_decimal(value).at_scale(28);
    let mut candidates = std::collections::BTreeMap::new();
    for grid in grids {
        let lower = (&source / &grid) * &grid;
        for units in [lower.clone(), lower + grid] {
            let exact = ExactUnits::normalized(units.clone(), 28);
            if let Some(quantity) = exact.to_decimal()
                && exact.multiply_decimal_exact(factor).is_some()
            {
                let distance = if units >= source {
                    &units - &source
                } else {
                    &source - &units
                };
                candidates.insert(quantity, distance);
            }
        }
    }
    let mut candidates: Vec<_> = candidates.into_iter().collect();
    candidates.sort_by(|(a, da), (b, db)| da.cmp(db).then_with(|| a.cmp(b)));
    Ok(candidates
        .into_iter()
        .map(|(quantity, _)| quantity)
        .collect())
}

impl Ord for ExactUnits {
    fn cmp(&self, other: &Self) -> Ordering {
        let scale = self.scale.max(other.scale);
        self.at_scale(scale).cmp(&other.at_scale(scale))
    }
}
impl PartialOrd for ExactUnits {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq<Decimal> for ExactUnits {
    fn eq(&self, other: &Decimal) -> bool {
        *other >= Decimal::ZERO && *self == Self::from_decimal(*other)
    }
}
impl PartialOrd<Decimal> for ExactUnits {
    fn partial_cmp(&self, other: &Decimal) -> Option<Ordering> {
        Some(if *other < Decimal::ZERO {
            Ordering::Greater
        } else {
            self.cmp(&Self::from_decimal(*other))
        })
    }
}
impl fmt::Display for ExactUnits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let digits = self.coefficient.to_str_radix(10);
        if self.scale == 0 {
            return f.write_str(&digits);
        }
        let padded = format!("{:0>width$}", digits, width = self.scale as usize + 1);
        let split = padded.len() - self.scale as usize;
        write!(f, "{}.{}", &padded[..split], &padded[split..])
    }
}
impl FromStr for ExactUnits {
    type Err = &'static str;
    fn from_str(value: &str) -> Result<Self, Self::Err> {
        let (whole, fraction) = value.split_once('.').unwrap_or((value, ""));
        if whole.is_empty()
            || fraction.len() > 28
            || !whole.bytes().all(|b| b.is_ascii_digit())
            || !fraction.bytes().all(|b| b.is_ascii_digit())
        {
            return Err("invalid exact nonnegative quantity");
        }
        let coefficient = BigUint::parse_bytes(format!("{whole}{fraction}").as_bytes(), 10)
            .ok_or("invalid exact quantity coefficient")?;
        Ok(Self::normalized(coefficient, fraction.len() as u32))
    }
}
impl Serialize for ExactUnits {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&self.to_string())
    }
}
impl<'de> Deserialize<'de> for ExactUnits {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        String::deserialize(d)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactQuantity<U: UnitTag>(ExactUnits, PhantomData<U>);
impl<U: UnitTag> ExactQuantity<U> {
    pub fn new(units: ExactUnits) -> Self {
        Self(units, PhantomData)
    }
    pub fn zero() -> Self {
        Self::new(ExactUnits::default())
    }
    pub fn amount(&self) -> ExactUnits {
        self.0.clone()
    }
}
impl<U: UnitTag> From<Quantity<U>> for ExactQuantity<U> {
    fn from(value: Quantity<U>) -> Self {
        Self::new(ExactUnits::from_decimal(value.amount()))
    }
}
impl<U: UnitTag> PartialEq<Quantity<U>> for ExactQuantity<U> {
    fn eq(&self, other: &Quantity<U>) -> bool {
        self.0 == other.amount()
    }
}
impl<U: UnitTag> Serialize for ExactQuantity<U> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(s)
    }
}

impl<'de, U: UnitTag> Deserialize<'de> for ExactQuantity<U> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        ExactUnits::deserialize(d).map(Self::new)
    }
}

/// Nonnegative currency custody. Aggregate nominal units remain exact even
/// when their sum cannot fit one Decimal; monetary valuations round separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactCurrency<C: CurrencyTag>(ExactUnits, PhantomData<C>);
impl<C: CurrencyTag> ExactCurrency<C> {
    pub fn new(units: ExactUnits) -> Self {
        Self(units, PhantomData)
    }
    pub fn amount(&self) -> ExactUnits {
        self.0.clone()
    }
    /// Exact conversion for a source/export format restricted to Decimal.
    pub fn to_currency(&self) -> Option<Currency<C>> {
        self.0.to_decimal().map(Currency::new)
    }
}
impl<C: CurrencyTag> PartialEq<Currency<C>> for ExactCurrency<C> {
    fn eq(&self, other: &Currency<C>) -> bool {
        self.0 == other.amount()
    }
}
impl<C: CurrencyTag> Serialize for ExactCurrency<C> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(s)
    }
}
impl<'de, C: CurrencyTag> Deserialize<'de> for ExactCurrency<C> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        ExactUnits::deserialize(d).map(Self::new)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    fn d(s: &str) -> Decimal {
        s.parse().unwrap()
    }

    #[test]
    fn exact_property_coordinates_roundtrip_without_receipt_rounding() {
        let native = ExactUnits::from_decimal(d("0.00937319880047294"));
        let scale = d("0.006181998232");
        let property = native.multiply_decimal_units(scale).unwrap();
        assert!(property.to_decimal().is_none());
        assert_eq!(property.divide_decimal_exact(scale), native.to_decimal());
        assert_eq!(
            ExactUnits::from_decimal(d("1")).divide_decimal_exact(d("3")),
            None
        );
        assert_eq!(
            ExactUnits::from_decimal(d("3")).divide_decimal_exact(d("0.3")),
            Some(d("10"))
        );
        assert_eq!(ExactUnits::default().divide_decimal_exact(d("0")), None);
        assert_eq!(native.multiply_decimal_units(d("-1")), None);
    }

    #[test]
    fn wide_custody_remainder_is_retained_as_exact_decimal_pieces() {
        let whole = ExactUnits::from_decimal(d("9213.31847492538"));
        let matched = ExactUnits::from_decimal(d("0.000000000002976623005925668"));
        let remainder = whole.checked_sub(&matched).unwrap();
        assert!(remainder.to_decimal().is_none());
        assert_eq!(
            remainder.divide_decimal_units(Decimal::ONE),
            Some(remainder.clone())
        );
        for factor in [Decimal::ONE, d("0.5"), d("100")] {
            let parts = remainder.decimal_parts(factor).unwrap();
            assert!(parts.len() > 1);
            assert!(parts.iter().all(|part| *part > Decimal::ZERO));
            assert_eq!(ExactUnits::total(parts.iter().copied()).unwrap(), remainder);
            let converted = ExactUnits::total(parts.iter().map(|part| {
                ExactUnits::from_decimal(*part)
                    .multiply_decimal_exact(factor)
                    .unwrap()
            }))
            .unwrap();
            assert_eq!(converted, remainder.multiply_decimal_units(factor).unwrap());
        }
        assert!(matched.decimal_parts(d("0.01")).is_none());
        assert!(matched.divide_decimal_units(d("0.3")).is_none());
    }

    proptest! {
        #[test]
        fn decomposition_conserves_both_unit_systems(
            a in 1_u64..u64::MAX, b in 1_u64..u64::MAX,
            a_scale in 0_u32..=28, b_scale in 0_u32..=28,
            factor in prop_oneof![Just(d("1")),Just(d("0.5")),Just(d("3.25")),Just(d("1000"))],
        ) {
            let a = ExactUnits::from_decimal(Decimal::from_i128_with_scale(a.into(),a_scale));
            let b = ExactUnits::from_decimal(Decimal::from_i128_with_scale(b.into(),b_scale));
            let (Some(ap),Some(bp)) = (a.multiply_decimal_exact(factor),b.multiply_decimal_exact(factor)) else {
                return Ok(());
            };
            let whole = a.add(&b);
            let parts = whole.decimal_parts(factor).unwrap();
            prop_assert!(parts.iter().all(|q| *q > Decimal::ZERO));
            prop_assert_eq!(ExactUnits::total(parts.iter().copied()).unwrap(),whole.clone());
            let converted = ExactUnits::total(parts.into_iter().map(|q| {
                ExactUnits::from_decimal(q).multiply_decimal_exact(factor).unwrap()
            })).unwrap();
            prop_assert_eq!(converted,ExactUnits::total([ap,bp]).unwrap());
            prop_assert_eq!(whole.multiply_decimal_units(factor).unwrap().divide_decimal_units(factor),Some(whole));
        }
    }

    #[test]
    fn converted_quantity_neighbors_include_fractional_decimal_steps() {
        let value = d("0.00937319880047294");
        let factor = d("0.006181998232");
        assert_eq!(
            ExactUnits::from_decimal(value).multiply_decimal_exact(factor),
            None
        );
        let neighbors = conversion_neighbors(value, factor).unwrap();
        assert_eq!(neighbors[0], d("0.0093731988004729375"));
        assert!(neighbors.contains(&d("0.00937319880047295")));
        for quantity in neighbors {
            assert!(
                ExactUnits::from_decimal(quantity)
                    .multiply_decimal_exact(factor)
                    .is_some()
            );
        }
        assert!(conversion_neighbors(Decimal::ONE, Decimal::ZERO).is_err());
    }

    #[test]
    fn nearest_conversion_matches_exhaustive_small_integer_search() {
        // At the 1e-28 boundary, exact property units must be whole multiples
        // of that quantum. Independently enumerate them using integer modulo;
        // this catches missing 2/5 cancellation grids and wrong tie direction.
        for (coefficient, scale) in [(1, 1), (2, 1), (5, 1), (8, 1), (125, 2), (128, 2)] {
            let factor = Decimal::new(coefficient, scale);
            for native in 1_i64..=24 {
                let value = Decimal::new(native, 28);
                let expected = (0_i64..=1000)
                    .filter(|units| units * coefficient % 10_i64.pow(scale) == 0)
                    .min_by_key(|units| ((units - native).abs(), *units))
                    .unwrap();
                assert_eq!(
                    conversion_neighbors(value, factor).unwrap()[0],
                    Decimal::new(expected, 28)
                );
            }
        }
    }

    #[test]
    fn valid_full_sale_preserves_a_remainder_beyond_decimal_precision() {
        let source = d("68.93700795598534999999999998");
        let pool = d("953.9295607012836343591920183");
        let exact = ExactUnits::from_decimal(pool);
        let remaining = exact
            .checked_sub(&ExactUnits::from_decimal(source))
            .unwrap();
        assert_eq!(remaining.to_decimal(), None);
        assert_eq!(remaining.to_string(), "884.99255274529828435919201832");
        assert_eq!(remaining.add(&ExactUnits::from_decimal(source)), exact);
        let serialized = serde_json::to_string(&remaining).unwrap();
        assert_eq!(
            serde_json::from_str::<ExactUnits>(&serialized).unwrap(),
            remaining
        );
    }

    #[test]
    fn monetary_results_round_once_to_even_with_exact_denominators() {
        let two = ExactUnits::from_decimal(d("2"));
        assert_eq!(two.divide_money(d("1e-28")), Some(Decimal::ZERO));
        assert_eq!(two.divide_money(d("3e-28")), Some(d("2e-28")));
        let units: ExactUnits = "884.99255274529828435919201832".parse().unwrap();
        assert_eq!(
            units.divide_money(d("884.9925527452982843591920183")),
            Some(d("1"))
        );
        assert_eq!(
            units.multiply_money(d("1")),
            Some(d("884.9925527452982843591920183"))
        );
        assert_eq!(ExactUnits::default().divide_money(Decimal::ONE), None);
        assert_eq!(
            ExactUnits::from_decimal(Decimal::MAX).multiply_money(d("2")),
            None
        );
    }

    #[test]
    fn per_unit_money_addition_rounds_once_at_subquantum_boundaries() {
        let two = ExactUnits::from_decimal(d("2"));
        assert_eq!(two.add_per_unit_money(d("1"), d("1e-28")), Some(d("1")));
        assert_eq!(
            two.add_per_unit_money(d("1.0000000000000000000000000001"), d("1e-28")),
            Some(d("1.0000000000000000000000000002"))
        );
        assert_eq!(
            ExactUnits::from_decimal(d("3")).add_per_unit_money(d("1"), d("1")),
            Some(d("1.3333333333333333333333333333"))
        );
        assert_eq!(two.add_per_unit_money(Decimal::MAX, d("2")), None);
        let units = ExactUnits::from_decimal(d("59426.734751158718136"));
        let basis = d("81.8856792692136217092714377");
        assert_eq!(units.add_per_unit_money(basis, d("3e-28")), Some(basis));
        assert_eq!(
            ExactUnits::default().add_per_unit_money(d("1"), d("1")),
            None
        );
    }

    #[test]
    fn weighted_unit_cost_preserves_equal_costs_and_exact_quantity_weights() {
        let a: ExactUnits = "884.99255274529828435919201832".parse().unwrap();
        let b = ExactUnits::from_decimal(d("68.93700795598534999999999998"));
        let cost = d("81.8856792692136217092714377");
        assert_eq!(a.weighted_unit_money(cost, &b, cost), Some(cost));
        assert_eq!(
            a.weighted_unit_money(cost, &ExactUnits::default(), d("0")),
            Some(cost)
        );
        let two = ExactUnits::from_decimal(d("2"));
        let three = ExactUnits::from_decimal(d("3"));
        assert_eq!(
            two.weighted_unit_money(d("10"), &three, d("20")),
            Some(d("16"))
        );
        assert_eq!(
            three.weighted_unit_money(d("20"), &two, d("10")),
            Some(d("16"))
        );
        assert_eq!(
            two.weighted_unit_money(Decimal::MAX, &three, Decimal::MAX),
            Some(Decimal::MAX)
        );
        assert_eq!(two.weighted_unit_money(d("-1"), &three, d("20")), None);
        assert_eq!(
            ExactUnits::default().weighted_unit_money(d("1"), &ExactUnits::default(), d("1")),
            None
        );
    }

    proptest! {
        #[test]
        fn addition_and_removal_conserve_every_input_digit(
            a in 0u128..=Decimal::MAX.mantissa() as u128,
            b in 0u128..=Decimal::MAX.mantissa() as u128,
            a_scale in 0u32..=28,
            b_scale in 0u32..=28,
        ) {
            let a = ExactUnits::from_decimal(Decimal::from_i128_with_scale(a as i128, a_scale));
            let b = ExactUnits::from_decimal(Decimal::from_i128_with_scale(b as i128, b_scale));
            let total = a.add(&b);
            prop_assert_eq!(&total, &b.add(&a));
            prop_assert_eq!(total.checked_sub(&a), Some(b.clone()));
            prop_assert_eq!(total.checked_sub(&b), Some(a));
            prop_assert_eq!(total.to_string().parse::<ExactUnits>().unwrap(), total);
        }
    }
}

//! The units the proved books count in, and exact conversion to and from
//! them.
//!
//! The books in `shared/spec/rust` hold money in whole cents and shares in
//! hundred-millionths of a share, each a `u64`. An amount converts only if it
//! is a whole number of those units and fits: nothing is rounded here. Values
//! that are not already whole units are rounded where they are created, with
//! [`round_cents`] and [`round_shares`].

use domain::currency::{CAD, Currency, REFERENCE_CAD_USD, USD};
use domain::time::Date;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;

/// Lean `Date.days` counts from 1 January of year zero, a leap year.
pub fn book_day(date: Date) -> u64 {
    let epoch = Date::from_ymd(0, 1, 1).expect("valid book epoch");
    u64::try_from(epoch.days_until(&date)).unwrap_or(0)
}

/// Hundred-millionths of a share in one share.
pub const SHARE_UNITS: u64 = 100_000_000;

/// `amount` in whole units of `1 / per`, if it is a whole number of them, not
/// negative, and fits in a `u64`.
fn whole(amount: Decimal, per: u64) -> Option<u64> {
    if amount.is_sign_negative() && !amount.is_zero() {
        return None;
    }
    let scaled = amount.checked_mul(Decimal::from(per))?;
    if scaled.fract().is_zero() {
        scaled.to_u64()
    } else {
        None
    }
}

/// `amount` in cents, if it is a whole number of cents, not negative, and fits.
pub fn to_cents(amount: Decimal) -> Option<u64> {
    whole(amount, 100)
}

/// `quantity` in hundred-millionths of a share, if it is a whole number of
/// them, not negative, and fits.
pub fn to_share_units(quantity: Decimal) -> Option<u64> {
    whole(quantity, SHARE_UNITS)
}

/// Cents as an amount, with no trailing zeros.
pub fn from_cents(cents: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(cents), 2).normalize()
}

/// Hundred-millionths of a share as a quantity, with no trailing zeros.
pub fn from_share_units(units: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(units), 8).normalize()
}

/// `amount` rounded to the nearest cent, ties to even.
pub fn round_cents(amount: Decimal) -> Decimal {
    round_units(amount, 2)
}

fn round_units(amount: Decimal, scale: u32) -> Decimal {
    if amount.scale() <= scale {
        return amount.normalize();
    }
    // Decimal has a 96-bit mantissa and at most 28 fractional digits.
    // The divisor is positive and the rounded magnitude fits the mantissa.
    let divisor = 10u128.pow(amount.scale() - scale);
    let units = books::rounding::nearest(amount.mantissa().unsigned_abs(), divisor)
        .expect("bounded decimal conversion") as i128;
    let signed = if amount.is_sign_negative() {
        -units
    } else {
        units
    };
    Decimal::from_i128_with_scale(signed, scale).normalize()
}

/// `quantity` rounded to the nearest hundred-millionth of a share, ties to
/// even.
pub fn round_shares(quantity: Decimal) -> Decimal {
    round_units(quantity, 8)
}

/// What one share of a synthetic sleeve (`SYNTH_STOCKS`, `SYNTH_BONDS`)
/// costs when the model first prices it: a realistic share price, so a
/// whole-cent quote rounds a share as a real fund's would, rather than a
/// dollar unit, which a cent's rounding would move by half a percent.
pub const SYNTHETIC_SHARE_PRICE: u32 = 100;

/// The Canadian cost of a US cost at the planning reference rate
/// (`REFERENCE_CAD_USD`), rounded to the nearest cent. For a lot whose
/// Canadian cost nobody has stated.
pub fn reference_cad_cost(us: Currency<USD>) -> Currency<CAD> {
    Currency::new(round_cents(us.amount() / REFERENCE_CAD_USD))
}

/// Spread `total`, a whole number of cents, over parts in proportion to
/// `weights`, as `Shares.divide` in `shared/spec/Merrillfront/Core/Shares/Spec.lean`
/// divides income: each part is the total up to the end of its weight,
/// rounded down to a cent, less the total up to its start, rounded down. So
/// the parts are whole cents, each within a cent of its exact share, and they
/// add up to exactly `total`. `None` if `total` is not whole cents, a weight
/// is negative, they are all zero, or the arithmetic does not fit.
pub fn spread_cents(total: Decimal, weights: &[Decimal]) -> Option<Vec<Decimal>> {
    let total = to_cents(total)?;
    if weights.iter().any(|w| w.is_sign_negative() && !w.is_zero()) {
        return None;
    }
    // Every weight as a whole number at one common scale.
    let scale = weights.iter().map(Decimal::scale).max().unwrap_or(0);
    let whole: Vec<u128> = weights
        .iter()
        .map(|w| {
            let mantissa = u128::try_from(w.mantissa()).ok()?;
            mantissa.checked_mul(10u128.checked_pow(scale - w.scale())?)
        })
        .collect::<Option<_>>()?;
    Some(
        books::rounding::split(total, &whole)?
            .into_iter()
            .map(from_cents)
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::RoundingStrategy;
    use std::str::FromStr;

    fn d(value: &str) -> Decimal {
        Decimal::from_str(value).unwrap()
    }

    #[test]
    fn decimal_scaling_agrees_with_the_reference_at_every_precision() {
        for scale in 0..=28 {
            for mantissa in [0, 1, 5, 15, 25, 99, 10505, 10515, (1i128 << 96) - 1] {
                for sign in [-1, 1] {
                    let x = Decimal::from_i128_with_scale(sign * mantissa, scale);
                    for (scale, actual) in [(2, round_cents(x)), (8, round_shares(x))] {
                        let reference =
                            x.round_dp_with_strategy(scale, RoundingStrategy::MidpointNearestEven);
                        assert_eq!(actual.serialize(), reference.normalize().serialize(), "{x}");
                    }
                }
            }
        }
    }

    #[test]
    fn split_preserves_wide_weights_and_fails_closed_on_overflow() {
        let w = 1u128 << 80;
        assert_eq!(
            books::rounding::split(7, &[w, 0, 2 * w]),
            Some(vec![2, 0, 5])
        );
        assert_eq!(books::rounding::split(1, &[u128::MAX, 1]), None);
        assert_eq!(books::rounding::split(2, &[u128::MAX]), None);
    }

    #[test]
    fn acquisition_days_use_the_proved_epoch() {
        for (year, month, day, expected) in [
            (0, 1, 1, 0),
            (1, 1, 1, 366),
            (1970, 1, 1, 719528),
            (2000, 2, 29, 730544),
        ] {
            assert_eq!(
                book_day(Date::from_ymd(year, month, day).unwrap()),
                expected
            );
        }
    }

    #[test]
    fn whole_cents_and_share_units_convert_exactly() {
        assert_eq!(to_cents(d("10.50")), Some(1_050));
        assert_eq!(to_cents(d("0")), Some(0));
        assert_eq!(to_cents(d("-0.00")), Some(0));
        assert_eq!(to_share_units(d("1.00000001")), Some(100_000_001));
        assert_eq!(from_cents(1_050).to_string(), "10.5");
        assert_eq!(from_share_units(100_000_000).to_string(), "1");
    }

    #[test]
    fn anything_finer_or_negative_or_too_large_is_refused() {
        assert_eq!(to_cents(d("10.505")), None);
        assert_eq!(to_cents(d("-0.01")), None);
        assert_eq!(to_cents(Decimal::MAX), None);
        assert_eq!(to_share_units(d("1.000000001")), None);
        assert_eq!(to_share_units(d("-1")), None);
    }

    #[test]
    fn a_spread_adds_up_to_the_total_and_each_part_is_within_a_cent() {
        let parts = spread_cents(d("100.00"), &[d("1"), d("1"), d("1")]).unwrap();
        assert_eq!(parts, [d("33.33"), d("33.33"), d("33.34")]);
        let parts = spread_cents(d("0.05"), &[d("2.5"), d("0.25"), d("7")]).unwrap();
        assert_eq!(parts.iter().sum::<Decimal>(), d("0.05"));
        assert_eq!(spread_cents(d("1.005"), &[d("1")]), None);
        assert_eq!(spread_cents(d("1"), &[d("0")]), None);
    }

    #[test]
    fn a_reference_cost_is_rounded_to_a_cent() {
        let us = Currency::<USD>::new(d("100"));
        assert_eq!(reference_cad_cost(us).amount(), d("136.99"));
    }

    #[test]
    fn rounding_is_to_the_nearest_with_ties_to_even() {
        assert_eq!(round_cents(d("10.505")), d("10.50"));
        assert_eq!(round_cents(d("10.515")), d("10.52"));
        assert_eq!(round_cents(d("10.5051")), d("10.51"));
        assert_eq!(round_shares(d("0.000000005")), d("0"));
        assert_eq!(round_shares(d("0.000000015")), d("0.00000002"));
    }
}

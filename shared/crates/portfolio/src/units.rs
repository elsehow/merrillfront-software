//! The units the proved books count in, and exact conversion to and from
//! them.
//!
//! The books in `shared/spec/rust` hold money in whole cents and shares in
//! hundred-millionths of a share, each a `u64`. An amount converts only if it
//! is a whole number of those units and fits: nothing is rounded here. Values
//! that are not already whole units are rounded where they are created, with
//! [`round_cents`].

use domain::time::Date;
use rust_decimal::Decimal;

/// Lean `Date.days` counts from 1 January of year zero, a leap year.
pub fn book_day(date: Date) -> u64 {
    let epoch = Date::from_ymd(0, 1, 1).expect("valid book epoch");
    u64::try_from(epoch.days_until(&date)).unwrap_or(0)
}

/// Nonnegative decimal evidence at a requested precision. A fractional
/// unit or an out-of-range magnitude is refused, never approximated.
pub fn exact_units(amount: Decimal, places: u32) -> Option<u64> {
    let magnitude = u128::try_from(amount.mantissa()).ok()?;
    books::rounding::units(magnitude, amount.scale(), places, true)?
        .try_into()
        .ok()
}

/// `amount` in cents, if it is a whole number of cents, not negative, and fits.
pub fn to_cents(amount: Decimal) -> Option<u64> {
    exact_units(amount, 2)
}

/// A value rounded to the nearest cent, in whole cents.
pub fn cents(v: Decimal) -> Result<u64, &'static str> {
    to_cents(round_cents(v)).ok_or("USD/CAD value exceeds the cent book")
}

/// A share count in book share units, exact.
pub fn shares(v: Decimal) -> Result<u64, &'static str> {
    exact_units(v, 9).ok_or("Share count exceeds the share book or its precision")
}

/// Cents as an amount, with no trailing zeros.
pub fn from_cents(cents: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(cents), 2).normalize()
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
    let units = books::rounding::units(
        amount.mantissa().unsigned_abs(),
        amount.scale(),
        scale,
        false,
    )
    .expect("bounded decimal conversion") as i128;
    let signed = if amount.is_sign_negative() {
        -units
    } else {
        units
    };
    Decimal::from_i128_with_scale(signed, scale).normalize()
}

/// Express relative marks as integers without rounding a fractional share.
/// Preserve the finest supplied scale so all weights use the same divisor.
pub fn common_weights(weights: &[Decimal]) -> Option<Vec<u128>> {
    let scale = weights.iter().map(Decimal::scale).max().unwrap_or(0);
    weights
        .iter()
        .map(|w| {
            let magnitude = u128::try_from(w.mantissa()).ok()?;
            books::rounding::units(magnitude, w.scale(), scale, true)
        })
        .collect()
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
                    let reference =
                        x.round_dp_with_strategy(2, RoundingStrategy::MidpointNearestEven);
                    assert_eq!(
                        round_cents(x).serialize(),
                        reference.normalize().serialize(),
                        "{x}"
                    );
                }
            }
        }
    }

    #[test]
    fn exact_scaling_rejects_subunits_and_out_of_range_evidence() {
        for places in [2, 8, 9] {
            let at_limit = Decimal::from_i128_with_scale(i128::from(u64::MAX), places);
            let unit = Decimal::from_i128_with_scale(1, places);
            assert_eq!(exact_units(at_limit, places), Some(u64::MAX));
            assert_eq!(exact_units(at_limit + unit, places), None);
            assert_eq!(exact_units(-unit, places), None);
            assert_eq!(exact_units(unit / Decimal::TEN, places), None);
        }
        assert_eq!(
            common_weights(&[d("1.2"), d("0.045"), d("0")]),
            Some(vec![1200, 45, 0])
        );
        assert_eq!(common_weights(&[d("-0.001")]), None);
        assert_eq!(
            common_weights(&[Decimal::MAX, Decimal::from_i128_with_scale(1, 28)]),
            None
        );
        assert_eq!(books::rounding::units(1, 0, 39, true), None);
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
    fn whole_cents_convert_exactly() {
        assert_eq!(to_cents(d("10.50")), Some(1_050));
        assert_eq!(to_cents(d("0")), Some(0));
        assert_eq!(to_cents(d("-0.00")), Some(0));
        assert_eq!(from_cents(1_050).to_string(), "10.5");
    }

    #[test]
    fn anything_finer_or_negative_or_too_large_is_refused() {
        assert_eq!(to_cents(d("10.505")), None);
        assert_eq!(to_cents(d("-0.01")), None);
        assert_eq!(to_cents(Decimal::MAX), None);
    }

    #[test]
    fn rounding_is_to_the_nearest_with_ties_to_even() {
        assert_eq!(round_cents(d("10.505")), d("10.50"));
        assert_eq!(round_cents(d("10.515")), d("10.52"));
        assert_eq!(round_cents(d("10.5051")), d("10.51"));
    }
}

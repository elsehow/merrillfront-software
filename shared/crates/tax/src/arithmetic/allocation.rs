//! Proportional monetary allocation without rounded intermediate products.
use num_bigint::BigUint;
use rust_decimal::Decimal;

/// Split `total` in the ratio `part / whole`, rounding once, nearest/even, on
/// the finest Decimal grid that can also represent the entire original total.
/// Both results use that grid, so their sum conserves the original amount
/// exactly. Intermediate integer arithmetic cannot overflow or underflow.
/// A positive mathematical part can round to zero at Decimal's boundary;
/// callers that require two positive pieces must reject that result explicitly.
#[cfg(test)]
fn proportional_split(total: Decimal, part: Decimal, whole: Decimal) -> Option<(Decimal, Decimal)> {
    if total < Decimal::ZERO || part < Decimal::ZERO || whole <= Decimal::ZERO || part > whole {
        return None;
    }
    proportional_split_exact(
        total,
        &crate::quantity::ExactUnits::from_decimal(part),
        &crate::quantity::ExactUnits::from_decimal(whole),
    )
}

pub(crate) fn proportional_split_exact(
    total: Decimal,
    part: &crate::quantity::ExactUnits,
    whole: &crate::quantity::ExactUnits,
) -> Option<(Decimal, Decimal)> {
    if total < Decimal::ZERO {
        return None;
    }
    let (part, whole) = part.ratio(whole)?;
    if part == BigUint::from(0u8) || total == Decimal::ZERO {
        return Some((Decimal::ZERO, total));
    }
    if part == whole {
        return Some((total, Decimal::ZERO));
    }
    let total = total.normalize();
    let mut coefficient = total.mantissa();
    let mut scale = total.scale();
    while scale < 28 && coefficient <= Decimal::MAX.mantissa() / 10 {
        coefficient *= 10;
        scale += 1;
    }
    let numerator = BigUint::from(coefficient as u128) * part;
    let denominator = whole;
    let mut rounded = &numerator / &denominator;
    let twice_remainder = (numerator % &denominator) * 2u8;
    if twice_remainder > denominator || (twice_remainder == denominator && rounded.bit(0)) {
        rounded += 1u8;
    }
    let allocated = i128::try_from(rounded).ok()?;
    let remaining = coefficient.checked_sub(allocated)?;
    if remaining < 0 {
        return None;
    }
    Some((
        Decimal::from_i128_with_scale(allocated, scale).normalize(),
        Decimal::from_i128_with_scale(remaining, scale).normalize(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    fn d(s: &str) -> Decimal {
        s.parse().unwrap()
    }

    #[test]
    fn preserves_large_and_tiny_allocations_without_intermediate_loss() {
        for (total, part, whole, expected) in [
            (
                Decimal::MAX,
                d("2"),
                d("3"),
                d("52818775009509558395695966890"),
            ),
            (
                d("0.00000000000000000001"),
                d("1e-20"),
                d("2e-20"),
                d("5e-21"),
            ),
            (d("6e-15"), d("1e-14"), d("2e-14"), d("3e-15")),
        ] {
            let (allocated, remaining) = proportional_split(total, part, whole).unwrap();
            assert_eq!(allocated, expected);
            assert_eq!(allocated + remaining, total);
            assert_eq!(total - remaining, allocated);
        }
    }

    #[test]
    fn rounds_once_to_even_and_keeps_the_complement_exact() {
        for (total, allocated, remaining) in [
            ("1e-28", "0", "1e-28"),
            ("3e-28", "2e-28", "1e-28"),
            ("5e-28", "2e-28", "3e-28"),
        ] {
            assert_eq!(
                proportional_split(d(total), Decimal::ONE, d("2")),
                Some((d(allocated), d(remaining)))
            );
        }
    }

    #[test]
    fn rejects_invalid_ratios_and_preserves_boundary_identities() {
        for (total, part, whole) in [(1, 1, 0), (-1, 1, 2), (1, -1, 2), (1, 3, 2)] {
            assert!(proportional_split(total.into(), part.into(), whole.into()).is_none());
        }
        assert_eq!(
            proportional_split(Decimal::MAX, Decimal::ZERO, Decimal::ONE),
            Some((Decimal::ZERO, Decimal::MAX))
        );
        assert_eq!(
            proportional_split(Decimal::MAX, Decimal::ONE, Decimal::ONE),
            Some((Decimal::MAX, Decimal::ZERO))
        );
    }

    proptest! {
        #[test]
        fn conserves_every_decimal_scale_with_at_most_half_a_grid_unit_of_error(
            coefficient in 1u128..=Decimal::MAX.mantissa() as u128,
            scale in 0u32..=28,
            numerator in 0u32..=1_000_000,
            denominator in 1u32..=1_000_000,
        ) {
            let total = Decimal::from_i128_with_scale(coefficient as i128, scale);
            let part = numerator.min(denominator);
            let (allocated, remaining) = proportional_split(total, part.into(), denominator.into()).unwrap();
            prop_assert!(allocated >= Decimal::ZERO && remaining >= Decimal::ZERO);
            prop_assert_eq!(allocated + remaining, total);
            prop_assert_eq!(total - remaining, allocated);
            // Denominating the same quantity ratio in much smaller share units
            // must not change the allocation or lose an intermediate product.
            prop_assert_eq!(
                proportional_split(total, Decimal::from_i128_with_scale(part as i128, 20), Decimal::from_i128_with_scale(denominator as i128, 20)),
                Some((allocated, remaining))
            );
            // Independently express the exact monetary error in 1e-28 units.
            // The admissible grid is defined by integer representation of the
            // entire total, not by the implementation's rescaling loop.
            let ten = BigUint::from(10u8);
            let original_units = BigUint::from(coefficient) * ten.pow(28 - scale);
            let maximum = BigUint::from(Decimal::MAX.mantissa() as u128);
            let grid_scale = (0..=28).filter(|s| {
                let grid = ten.pow(28 - s);
                &original_units % &grid == BigUint::from(0u8)
                    && &original_units / grid <= maximum
            }).max().unwrap();
            let actual = BigUint::from(allocated.mantissa() as u128)
                * ten.pow(28 - allocated.scale()) * denominator;
            let ideal = original_units * part;
            let error = if actual >= ideal { actual - ideal } else { ideal - actual };
            prop_assert!(error * 2u8 <= BigUint::from(denominator) * ten.pow(28 - grid_scale));
        }
    }
}

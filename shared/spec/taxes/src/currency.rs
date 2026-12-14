//! Currency rules in Core/Money/Spec and Law/Currency. Rates are positive
//! fractions, amounts are in the currency's hundredths.

/// A selected target-per-source quote. Conversion refuses a zero term.
#[derive(Clone, Copy)]
pub struct Quote {
    pub numerator: u32,
    pub denominator: u32,
}

/// Convert at the selected quote, rounding ties up. With 64-bit cents and
/// 32-bit quote terms even the doubled product plus denominator fits u128.
pub fn convert(cents: u64, numerator: u32, denominator: u32) -> Option<u128> {
    convert_wide(cents as u128, numerator, denominator)
}

/// The same conversion for the annual engine's wider amounts. The caller's
/// bounds must also cover the doubled product and the rounding term.
pub fn convert_wide(cents: u128, numerator: u32, denominator: u32) -> Option<u128> {
    if numerator == 0 || denominator == 0 {
        return None;
    }
    Some(convert_positive(cents, numerator, denominator))
}

/// The positive-quote calculation after a caller has validated both terms.
pub(crate) fn convert_positive(cents: u128, numerator: u32, denominator: u32) -> u128 {
    let den = denominator as u128;
    (2 * cents * numerator as u128 + den) / (2 * den)
}

/// Whole cents available to spend after an exchange. Dropping the fractional
/// cent ensures neither side of a reciprocal trade creates purchasing power.
pub fn proceeds(cents: u64, numerator: u32, denominator: u32) -> Option<u128> {
    if numerator == 0 || denominator == 0 {
        return None;
    }
    Some(cents as u128 * numerator as u128 / denominator as u128)
}

/// IRC §988(e): the exclusion is per personal disposition and is lost
/// entirely when the gain exceeds US$200. Investment results are ordinary.
pub fn us_recognized(personal: bool, gain: i128) -> i128 {
    if personal && gain <= 20_000 {
        0
    } else {
        gain
    }
}

/// ITA s. 39(1.1): apply the C$200 allowance once to a person's net
/// currency result for the year, in either direction.
pub fn canada_net(net: i128) -> i128 {
    if net > 20_000 {
        net - 20_000
    } else if net < -20_000 {
        net + 20_000
    } else {
        0
    }
}

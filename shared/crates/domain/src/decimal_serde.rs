//! A decimal written in JSON as its exact text ("123.45"), never as a JSON
//! number: `#[serde(with = "domain::decimal_serde")]`.

use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serializer, de::Error};

pub fn serialize<S: Serializer>(value: &Decimal, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_str(value)
}

pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Decimal, D::Error> {
    parse_exact(&String::deserialize(deserializer)?).map_err(D::Error::custom)
}

/// Parse an exact reported decimal, including scientific notation. Validate
/// the coefficient exactly before the library's exponent conversion, whose
/// ordinary coefficient parser can otherwise round excessive precision.
pub fn parse_exact(value: &str) -> Result<Decimal, rust_decimal::Error> {
    if let Some((coefficient, _)) = value.split_once(['e', 'E']) {
        Decimal::from_str_exact(coefficient)?;
        Decimal::from_scientific(value)
    } else {
        Decimal::from_str_exact(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scientific_reported_decimals_preserve_exact_quantities_or_reject() {
        for (text, expected) in [
            ("1.234567890123456789", "1.234567890123456789"),
            ("1.25E-8", "0.0000000125"),
            ("1.25e+3", "1250"),
        ] {
            let expected = Decimal::from_str_exact(expected).unwrap();
            assert_eq!(parse_exact(text).unwrap(), expected);
        }
        for text in [
            "1e-29",
            "1.25e-28",
            "1.23456789012345678901234567891e0",
            "NaN",
            "1e100",
        ] {
            assert!(parse_exact(text).is_err(), "{text}");
        }
    }
}

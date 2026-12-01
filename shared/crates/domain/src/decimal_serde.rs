//! Manual binary `Serialize`/`Deserialize` helpers for `rust_decimal::Decimal`.
//!
//! Manual (not derive) because:
//!   1. `rust_decimal::Decimal`'s default `Deserialize` calls
//!      `deserialize_any` (Decimal accepts string OR f64 OR i64 wire forms).
//!      Bincode is non-self-describing and explicitly rejects
//!      `deserialize_any` with `DeserializeAnyNotSupported` — broke 15 test
//!      binaries in v1.0.7's single-line `serde-str`-off attempt.
//!   2. The workspace previously enabled `serde-str` to satisfy (1), but
//!      that forced every Decimal through string conversion
//!      (`to_str_internal` + `base2_to_decimal` = 32.4% of v1.0.6 serial
//!      profile samples) on every bincode event payload — pure overhead
//!      for a binary format.
//!
//! Branching on `Serializer::is_human_readable()` keeps the JSON wire
//! shape stable (`"123.45"` string, same as before) while giving bincode
//! a 20-byte `(i128 mantissa, u32 scale)` tuple that skips string parsing
//! entirely.
//!
//! See ADR 0017 amendment (v1.0.8) and
//! `docs/plans/2026-05-15-v1.0.8-hotdecimal-design.md`.

use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Field adapter for `#[serde(with = "domain::decimal_serde")]`, sharing the
/// exact binary/JSON representation used by Currency and rate newtypes.
pub fn serialize<S: Serializer>(value: &Decimal, serializer: S) -> Result<S::Ok, S::Error> {
    serialize_decimal(*value, serializer)
}

pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Decimal, D::Error> {
    deserialize_decimal(deserializer)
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

pub(crate) fn serialize_decimal<S: Serializer>(d: Decimal, s: S) -> Result<S::Ok, S::Error> {
    if s.is_human_readable() {
        d.to_string().serialize(s)
    } else {
        (d.mantissa(), d.scale()).serialize(s)
    }
}

pub(crate) fn deserialize_decimal<'de, D: Deserializer<'de>>(d: D) -> Result<Decimal, D::Error> {
    if d.is_human_readable() {
        let s = String::deserialize(d)?;
        parse_exact(&s).map_err(serde::de::Error::custom)
    } else {
        let (mantissa, scale) = <(i128, u32)>::deserialize(d)?;
        Decimal::try_from_i128_with_scale(mantissa, scale).map_err(serde::de::Error::custom)
    }
}

/// Generate manual `serde::Serialize`/`Deserialize` for a `Decimal`-newtype,
/// routing through [`serialize_decimal`]/[`deserialize_decimal`] so every such
/// type shares one wire contract (JSON `"123.45"` string; 20-byte bincode
/// `(i128, u32)` tuple — see the module docs for the "why manual").
///
/// The type must wrap a single `Decimal` in field `.0` and expose an
/// infallible `fn new(Decimal) -> Self`. Two forms:
///
/// ```ignore
/// impl_decimal_newtype_serde!(TaxRate);                  // concrete newtype
/// impl_decimal_newtype_serde!(Currency<C: CurrencyTag>); // generic over one tag
/// ```
///
/// Validating newtypes (fallible `new`) and composite types (e.g. an
/// `ExchangeRate` carrying a `Timestamp`) don't fit this shape and keep their
/// hand-written impls.
macro_rules! impl_decimal_newtype_serde {
    ($t:ident) => {
        impl serde::Serialize for $t {
            fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                $crate::decimal_serde::serialize_decimal(self.0, s)
            }
        }
        impl<'de> serde::Deserialize<'de> for $t {
            fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                $crate::decimal_serde::deserialize_decimal(d).map(Self::new)
            }
        }
    };
    ($t:ident < $param:ident : $bound:path >) => {
        impl<$param: $bound> serde::Serialize for $t<$param> {
            fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                $crate::decimal_serde::serialize_decimal(self.0, s)
            }
        }
        impl<'de, $param: $bound> serde::Deserialize<'de> for $t<$param> {
            fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                $crate::decimal_serde::deserialize_decimal(d).map(Self::new)
            }
        }
    };
}
pub(crate) use impl_decimal_newtype_serde;

#[cfg(test)]
mod tests {
    use super::*;
    use serde::{Deserialize, Serialize};

    #[derive(Debug, PartialEq)]
    struct Wrapped(Decimal);

    impl Serialize for Wrapped {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            serialize_decimal(self.0, s)
        }
    }

    impl<'de> Deserialize<'de> for Wrapped {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            deserialize_decimal(d).map(Wrapped)
        }
    }

    #[test]
    fn bincode_wire_size_is_20_bytes() {
        let w = Wrapped(Decimal::new(12345, 2));
        let bytes = bincode::serialize(&w).unwrap();
        assert_eq!(
            bytes.len(),
            20,
            "expected (i128, u32) = 20 bytes, got {}",
            bytes.len()
        );
    }

    #[test]
    fn bincode_roundtrip() {
        let w = Wrapped(Decimal::new(-9_876_543_210_i64, 5));
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn json_roundtrip_preserves_string_form() {
        let w = Wrapped(Decimal::new(12345, 2));
        let json = serde_json::to_string(&w).unwrap();
        assert_eq!(json, "\"123.45\"");
        let back: Wrapped = serde_json::from_str(&json).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn scientific_reported_decimals_preserve_exact_quantities_or_reject() {
        for (text, expected) in [
            ("1.234567890123456789", "1.234567890123456789"),
            ("1.25E-8", "0.0000000125"),
            ("1.25e+3", "1250"),
        ] {
            let value = parse_exact(text).unwrap();
            assert_eq!(value, Decimal::from_str_exact(expected).unwrap());
            let decoded: Wrapped = serde_json::from_str(&format!("\"{text}\"")).unwrap();
            assert_eq!(decoded.0, value);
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

    #[test]
    fn corrupt_scale_rejects() {
        let bad_bytes = bincode::serialize(&(1_i128, 100_u32)).unwrap();
        let result: Result<Wrapped, _> = bincode::deserialize(&bad_bytes);
        assert!(result.is_err(), "scale=100 should be rejected (max=28)");
    }

    #[test]
    fn bincode_roundtrip_zero() {
        let w = Wrapped(Decimal::ZERO);
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn bincode_roundtrip_max() {
        let w = Wrapped(Decimal::MAX);
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn bincode_roundtrip_min() {
        let w = Wrapped(Decimal::MIN);
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn bincode_roundtrip_scale_zero() {
        let w = Wrapped(Decimal::from(42));
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn bincode_roundtrip_max_scale() {
        let w = Wrapped(Decimal::new(1, 28));
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn bincode_roundtrip_negative() {
        let w = Wrapped(Decimal::new(-9_876_543, 4));
        let bytes = bincode::serialize(&w).unwrap();
        let back: Wrapped = bincode::deserialize(&bytes).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn corrupt_mantissa_rejects() {
        // (i128::MAX, 0) overflows rust_decimal's 96-bit mantissa.
        // Must Err, not panic.
        let bad_bytes = bincode::serialize(&(i128::MAX, 0_u32)).unwrap();
        let result: Result<Wrapped, _> = bincode::deserialize(&bad_bytes);
        assert!(result.is_err(), "i128::MAX mantissa should be rejected");
    }
}

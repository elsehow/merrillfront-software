//! ISO-validated country code, US states, and Canadian provinces, plus the
//! `Country` source-country tag used by tax-engine flows.

use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

/// Source-country tag for income / dividends / withholding.
/// Determines treaty handling + FTC eligibility.
///
/// This is the small trichotomy used by `AssetReturn` + `TaxFacet`; for
/// arbitrary ISO 3166-1 alpha-2 codes (e.g. on `Person` records or
/// arbitrary-jurisdiction tagging) use `CountryCode` below.
#[allow(clippy::upper_case_acronyms)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Country {
    US,
    CA,
    /// Anything outside US/CA — withholding may apply via source-country
    /// treaty; FTC eligibility depends on jurisdiction.
    International,
}

/// ISO 3166-1 alpha-2 country code. Validated at parse time.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CountryCode(SmolStr);

impl CountryCode {
    pub const US: Self = Self(SmolStr::new_inline("US"));
    pub const CA: Self = Self(SmolStr::new_inline("CA"));

    /// Parse a 2-letter alpha-2 code. Returns `Err` for unknown codes,
    /// non-2-letter strings, etc.
    pub fn parse(code: &str) -> Result<Self, InvalidCountryCode> {
        if code.len() == 2 && ISO_3166_1_ALPHA_2.contains(&code) {
            Ok(Self(SmolStr::from(code)))
        } else {
            Err(InvalidCountryCode(code.to_string()))
        }
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, thiserror::Error)]
#[error("invalid country code: {0}")]
pub struct InvalidCountryCode(String);

/// ISO 3166-1 alpha-2 codes (249 entries as of 2026). Hand-rolled to avoid
/// external-crate freshness drift. See canonical doc for rationale.
const ISO_3166_1_ALPHA_2: &[&str] = &[
    "AD", "AE", "AF", "AG", "AI", "AL", "AM", "AO", "AQ", "AR", "AS", "AT", "AU", "AW", "AX", "AZ",
    "BA", "BB", "BD", "BE", "BF", "BG", "BH", "BI", "BJ", "BL", "BM", "BN", "BO", "BQ", "BR", "BS",
    "BT", "BV", "BW", "BY", "BZ", "CA", "CC", "CD", "CF", "CG", "CH", "CI", "CK", "CL", "CM", "CN",
    "CO", "CR", "CU", "CV", "CW", "CX", "CY", "CZ", "DE", "DJ", "DK", "DM", "DO", "DZ", "EC", "EE",
    "EG", "EH", "ER", "ES", "ET", "FI", "FJ", "FK", "FM", "FO", "FR", "GA", "GB", "GD", "GE", "GF",
    "GG", "GH", "GI", "GL", "GM", "GN", "GP", "GQ", "GR", "GS", "GT", "GU", "GW", "GY", "HK", "HM",
    "HN", "HR", "HT", "HU", "ID", "IE", "IL", "IM", "IN", "IO", "IQ", "IR", "IS", "IT", "JE", "JM",
    "JO", "JP", "KE", "KG", "KH", "KI", "KM", "KN", "KP", "KR", "KW", "KY", "KZ", "LA", "LB", "LC",
    "LI", "LK", "LR", "LS", "LT", "LU", "LV", "LY", "MA", "MC", "MD", "ME", "MF", "MG", "MH", "MK",
    "ML", "MM", "MN", "MO", "MP", "MQ", "MR", "MS", "MT", "MU", "MV", "MW", "MX", "MY", "MZ", "NA",
    "NC", "NE", "NF", "NG", "NI", "NL", "NO", "NP", "NR", "NU", "NZ", "OM", "PA", "PE", "PF", "PG",
    "PH", "PK", "PL", "PM", "PN", "PR", "PS", "PT", "PW", "PY", "QA", "RE", "RO", "RS", "RU", "RW",
    "SA", "SB", "SC", "SD", "SE", "SG", "SH", "SI", "SJ", "SK", "SL", "SM", "SN", "SO", "SR", "SS",
    "ST", "SV", "SX", "SY", "SZ", "TC", "TD", "TF", "TG", "TH", "TJ", "TK", "TL", "TM", "TN", "TO",
    "TR", "TT", "TV", "TW", "TZ", "UA", "UG", "UM", "US", "UY", "UZ", "VA", "VC", "VE", "VG", "VI",
    "VN", "VU", "WF", "WS", "YE", "YT", "ZA", "ZM", "ZW",
];

/// Define a subdivision enum whose `iso_subdivision_code()` returns
/// `"{country}-{variant}"` as a `&'static str` (compile-time concatenated).
///
/// Mirrors the pattern in `id.rs::id_newtype!` and `rate.rs::rate_newtype!`.
macro_rules! subdivision_enum {
    ($name:ident, $country:literal, $doc:literal, [$($variant:ident),* $(,)?]) => {
        #[doc = $doc]
        #[allow(clippy::upper_case_acronyms)]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub enum $name {
            $($variant,)*
        }

        impl $name {
            pub fn iso_subdivision_code(&self) -> &'static str {
                match self {
                    $($name::$variant => concat!($country, "-", stringify!($variant)),)*
                }
            }
        }
    };
}

subdivision_enum!(
    UsState,
    "US",
    "US states and the District of Columbia (51 variants total).",
    [
        AL, AK, AZ, AR, CA, CO, CT, DE, FL, GA, HI, ID, IL, IN, IA, KS, KY, LA, ME, MD, MA, MI, MN,
        MS, MO, MT, NE, NV, NH, NJ, NM, NY, NC, ND, OH, OK, OR, PA, RI, SC, SD, TN, TX, UT, VT, VA,
        WA, WV, WI, WY, DC,
    ]
);

subdivision_enum!(
    CaProvince,
    "CA",
    "Canadian provinces and territories (13 variants total).",
    [AB, BC, MB, NB, NL, NS, NT, NU, ON, PE, QC, SK, YT]
);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn country_serde_roundtrip() {
        for c in [Country::US, Country::CA, Country::International] {
            let json = serde_json::to_string(&c).unwrap();
            assert_eq!(c, serde_json::from_str(&json).unwrap());
        }
    }

    #[test]
    fn country_variants_distinct() {
        assert_ne!(Country::US, Country::CA);
        assert_ne!(Country::CA, Country::International);
        assert_ne!(Country::US, Country::International);
    }

    #[test]
    fn country_code_constants() {
        assert_eq!(CountryCode::US.as_str(), "US");
        assert_eq!(CountryCode::CA.as_str(), "CA");
    }

    #[test]
    fn country_code_parse_valid() {
        let us = CountryCode::parse("US").unwrap();
        assert_eq!(us.as_str(), "US");
        let ca = CountryCode::parse("CA").unwrap();
        assert_eq!(ca.as_str(), "CA");
        // sample additional codes
        assert!(CountryCode::parse("GB").is_ok());
        assert!(CountryCode::parse("JP").is_ok());
        assert!(CountryCode::parse("ZW").is_ok());
    }

    #[test]
    fn country_code_parse_invalid() {
        assert!(CountryCode::parse("ZZ").is_err());
        assert!(CountryCode::parse("XYZ").is_err());
        assert!(CountryCode::parse("").is_err());
        assert!(CountryCode::parse("U").is_err());
        assert!(CountryCode::parse("us").is_err()); // case-sensitive
    }

    #[test]
    fn iso_list_count() {
        // 249 codes in ISO 3166-1 alpha-2 as of 2026
        assert_eq!(ISO_3166_1_ALPHA_2.len(), 249);
    }

    #[test]
    fn country_code_serde_roundtrip() {
        let c = CountryCode::parse("FR").unwrap();
        let json = serde_json::to_string(&c).unwrap();
        let back: CountryCode = serde_json::from_str(&json).unwrap();
        assert_eq!(c, back);
    }

    #[test]
    fn us_state_iso_subdivision_code() {
        assert_eq!(UsState::CA.iso_subdivision_code(), "US-CA");
        assert_eq!(UsState::NY.iso_subdivision_code(), "US-NY");
        assert_eq!(UsState::DC.iso_subdivision_code(), "US-DC");
        assert_eq!(UsState::TX.iso_subdivision_code(), "US-TX");
    }

    #[test]
    fn ca_province_iso_subdivision_code() {
        assert_eq!(CaProvince::BC.iso_subdivision_code(), "CA-BC");
        assert_eq!(CaProvince::ON.iso_subdivision_code(), "CA-ON");
        assert_eq!(CaProvince::QC.iso_subdivision_code(), "CA-QC");
    }

    #[test]
    fn states_and_provinces_roundtrip() {
        for state in &[UsState::CA, UsState::NY, UsState::TX, UsState::DC] {
            let json = serde_json::to_string(state).unwrap();
            let back: UsState = serde_json::from_str(&json).unwrap();
            assert_eq!(*state, back);
        }
        for prov in &[CaProvince::BC, CaProvince::ON, CaProvince::QC] {
            let json = serde_json::to_string(prov).unwrap();
            let back: CaProvince = serde_json::from_str(&json).unwrap();
            assert_eq!(*prov, back);
        }
    }
}

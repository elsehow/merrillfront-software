//! Tax jurisdictions. Composed enum referring to [`UsState`] / [`CaProvince`]
//! and federal levels.

use crate::country::{CaProvince, UsState};
use serde::{Deserialize, Serialize};

/// A tax jurisdiction — federal (US or CA) or a specific state/province.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Jurisdiction {
    UsFederal,
    CaFederal,
    UsState(UsState),
    CaProvince(CaProvince),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jurisdiction_equality() {
        assert_eq!(Jurisdiction::UsFederal, Jurisdiction::UsFederal);
        assert_ne!(Jurisdiction::UsFederal, Jurisdiction::CaFederal);
        assert_eq!(
            Jurisdiction::CaProvince(CaProvince::BC),
            Jurisdiction::CaProvince(CaProvince::BC)
        );
        assert_ne!(
            Jurisdiction::CaProvince(CaProvince::BC),
            Jurisdiction::CaProvince(CaProvince::ON)
        );
    }

    #[test]
    fn jurisdiction_serde_roundtrip() {
        for j in &[
            Jurisdiction::UsFederal,
            Jurisdiction::CaFederal,
            Jurisdiction::CaProvince(CaProvince::BC),
            Jurisdiction::UsState(UsState::CA),
        ] {
            let json = serde_json::to_string(j).unwrap();
            let back: Jurisdiction = serde_json::from_str(&json).unwrap();
            assert_eq!(*j, back);
        }
    }
}

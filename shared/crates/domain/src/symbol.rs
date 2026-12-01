//! Lightweight canonical-symbol identifier.

use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

/// Canonical internal symbol identifier.
///
/// Brokerage-specific representations (e.g. "VTI" at Schwab vs "VTI.US" at
/// IBKR) are mapped at the brokerage boundary in `portfolio/` (Phase 7
/// decision). Canonical form preference: ticker-with-exchange-suffix (e.g.
/// "VTI.US", "XIC.TO"). See canonical doc's SymbolMetadata + facet pattern
/// section.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Symbol(SmolStr);

impl Symbol {
    pub fn new(s: impl Into<SmolStr>) -> Self {
        Self(s.into())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbol_construction_and_accessor() {
        let s = Symbol::new("VTI");
        assert_eq!(s.as_str(), "VTI");
    }

    #[test]
    fn symbol_roundtrip() {
        let s = Symbol::new("VTI");
        let json = serde_json::to_string(&s).unwrap();
        let back: Symbol = serde_json::from_str(&json).unwrap();
        assert_eq!(s, back);
    }

    #[test]
    fn symbol_equality_and_order() {
        let a = Symbol::new("AAPL");
        let b = Symbol::new("VTI");
        assert!(a < b);
        assert_ne!(a, b);
        assert_eq!(Symbol::new("VTI"), Symbol::new("VTI"));
    }

    #[test]
    fn symbol_accepts_exchange_suffix() {
        let s = Symbol::new("XIC.TO");
        assert_eq!(s.as_str(), "XIC.TO");
    }
}

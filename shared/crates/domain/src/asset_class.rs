//! `AssetClass` — fundamental classification for tax-character resolution.
//! Bonds yield interest (ordinary); REITs distribute mostly-ordinary
//! (Sec 856); equities distribute dividends (qualified for US-source).

use crate::symbol::Symbol;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AssetClass {
    Equity,
    Bond,
    Reit,
    Cash,
}

/// The bond funds known by symbol. A broker lists them as stock, so this list
/// is what tells them apart: a bond fund missing here is counted as equity.
const BOND_ETF_SYMBOLS: &[&str] = &[
    "BND",  // Vanguard Total Bond
    "BSV",  // Vanguard Short-Term Bond
    "VGSH", // Vanguard Short-Term Treasury (1-3yr)
    "SCHO", // Schwab Short-Term US Treasury
    "SHY",  // iShares 1-3 Year Treasury
    "BNDX", // Vanguard Total International Bond
    "AGG",  // iShares Core US Aggregate Bond
    "LQD",  // iShares Investment Grade Corporate
    "SCHZ", // Schwab US Aggregate Bond
    "VTIP", // Vanguard Short-Term Inflation-Protected
    "SCHP", // Schwab TIPS
    "TIP",  // iShares TIPS
    "CMF",  // iShares California Muni
    "MUB",  // iShares National Muni
    "VTEB", // Vanguard Tax-Exempt Bond
    "PWZ",  // Invesco California AMT-Free Muni
];

impl AssetClass {
    /// [`AssetClass::Bond`] for a listed bond fund and for the invented bond
    /// units, [`AssetClass::Equity`] for every other symbol, unknown ones
    /// included. An exchange suffix (`BSV.US`) is not read.
    pub fn classify_symbol(symbol: &Symbol) -> AssetClass {
        let root = symbol.as_str().split('.').next().unwrap_or_default();
        if ["SYNTH_BONDS", "SYNTH_CASH_BONDS"].contains(&root) || BOND_ETF_SYMBOLS.contains(&root) {
            AssetClass::Bond
        } else {
            AssetClass::Equity
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bond_funds_are_bonds_and_everything_else_is_equity() {
        let classify = |symbol: &str| AssetClass::classify_symbol(&Symbol::new(symbol));
        for bond in [
            "VGSH",
            "BND",
            "VTEB",
            "BSV.US",
            "SYNTH_BONDS",
            "SYNTH_CASH_BONDS",
        ] {
            assert_eq!(classify(bond), AssetClass::Bond, "{bond}");
        }
        for equity in ["VTI", "VTI.US", "SYNTH_STOCKS", "ZZZZ_UNKNOWN", ""] {
            assert_eq!(classify(equity), AssetClass::Equity, "{equity}");
        }
    }
}

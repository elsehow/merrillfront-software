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

/// Fixed-income ETF tickers whose lots ride the **safe (bond) sleeve**, ported
/// from the `ibkr-transition` `config/symbol_mapping.yaml` `Bonds` set (ADR
/// 0107). IBKR classes these as `STK`, so the CSV `AssetClass` column can't
/// distinguish them — this ticker set is the source of truth. Recognized bond
/// ETFs are matched here; everything unmapped (broad equity ETFs, single names) defaults
/// to `Equity`, matching the Python `_default_stock` sentinel. Keep this set in
/// sync with that YAML — a bond ticker missing here is silently counted as
/// equity in both the sim's sleeves and the viewer's allocation.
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

/// The synthetic units of an account whose units keep a constant price (a
/// cash account, a life-insurance cash value), named apart from the market
/// sleeves' units (`SYNTH_STOCKS`, `SYNTH_BONDS`), whose price grows: one
/// security, one price.
pub const CASH_STOCKS: &str = "SYNTH_CASH_STOCKS";
pub const CASH_BONDS: &str = "SYNTH_CASH_BONDS";

impl AssetClass {
    /// Coarse equity-vs-bond classification of a holding by its symbol (ADR
    /// 0107), for routing lots to the sim's two growth sleeves and for the
    /// read-model's allocation breakdown — a single source of truth so the
    /// simulator and the viewer never disagree.
    ///
    /// `SYNTH_BONDS`, [`CASH_BONDS`] and the [`BOND_ETF_SYMBOLS`] set →
    /// [`AssetClass::Bond`];
    /// everything else (`SYNTH_STOCKS`, broad equity ETFs, single names,
    /// unmapped tickers) → [`AssetClass::Equity`]. An exchange suffix (`BSV.US`)
    /// is stripped before matching. This is intentionally two-valued: `Cash` is
    /// tracked at the account level (cash-type accounts + broker `EndingCash`),
    /// not inferred from a security symbol; `Reit` folds into `Equity` per ADR
    /// 0043 §1.
    pub fn classify_symbol(symbol: &Symbol) -> AssetClass {
        let s = symbol.as_str();
        // Canonical form may carry an exchange suffix ("BSV.US"); match the root.
        let root = s.split('.').next().unwrap_or(s);
        if root == "SYNTH_BONDS" || root == CASH_BONDS || BOND_ETF_SYMBOLS.contains(&root) {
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
    fn asset_class_serde_roundtrip() {
        for c in [
            AssetClass::Equity,
            AssetClass::Bond,
            AssetClass::Reit,
            AssetClass::Cash,
        ] {
            let json = serde_json::to_string(&c).unwrap();
            assert_eq!(c, serde_json::from_str(&json).unwrap());
        }
    }

    fn classify(sym: &str) -> AssetClass {
        AssetClass::classify_symbol(&Symbol::new(sym))
    }

    #[test]
    fn bond_etfs_classify_as_bond() {
        // Treasury, aggregate, and municipal examples from the supported set.
        for sym in ["VGSH", "BSV", "SCHO", "SHY", "BND", "AGG", "MUB", "VTEB"] {
            assert_eq!(classify(sym), AssetClass::Bond, "{sym} should be Bond");
        }
    }

    #[test]
    fn synth_legs_classify_by_leg() {
        assert_eq!(classify("SYNTH_BONDS"), AssetClass::Bond);
        assert_eq!(classify("SYNTH_STOCKS"), AssetClass::Equity);
        assert_eq!(classify(CASH_BONDS), AssetClass::Bond);
        assert_eq!(classify(CASH_STOCKS), AssetClass::Equity);
    }

    #[test]
    fn equity_etfs_and_single_names_and_unknowns_are_equity() {
        for sym in ["VTI", "VWO", "SCHF", "VT", "NVDA", "AAPL", "ZZZZ_UNKNOWN"] {
            assert_eq!(classify(sym), AssetClass::Equity, "{sym} should be Equity");
        }
    }

    #[test]
    fn exchange_suffix_is_stripped_before_matching() {
        assert_eq!(classify("BSV.US"), AssetClass::Bond);
        assert_eq!(classify("VTI.US"), AssetClass::Equity);
    }
}

//! SPIA product variants (n7b, ADR 0057).
//!
//! Two life-only, no-refund, J&S-100 (for couples) single-premium immediate
//! annuities, per the locked design (`docs/plans/2026-05-20-annuity-design-partial.md`):
//!
//! - [`SpiaProduct::Nominal`] — constant nominal monthly payout (0% escalator).
//! - [`SpiaProduct::Graded`] — 3% annual nominal escalator.
//!
//! NOT inflation-indexed (extinct retail product). The sim scores in real
//! dollars; the nominal→real deflation happens at registration time in the
//! runner (ADR 0057), deflating by the bootstrap-mean expected inflation.

use serde::{Deserialize, Serialize};

/// A single-premium immediate annuity product. Life-only, no refund, J&S-100
/// for couples (degenerate single-life for a one-member household).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpiaProduct {
    /// Constant nominal monthly payout for life (0% escalator).
    Nominal,
    /// 3% annual nominal escalator (the payout grows 3%/yr in nominal terms).
    Graded,
}

impl SpiaProduct {
    /// The annual nominal escalator: `0.0` for [`SpiaProduct::Nominal`],
    /// `0.03` for [`SpiaProduct::Graded`].
    pub fn escalator_annual(self) -> f64 {
        match self {
            SpiaProduct::Nominal => 0.0,
            SpiaProduct::Graded => 0.03,
        }
    }

    /// Stable kebab-case label used in composition / registry names and the
    /// synthesized payout category.
    pub fn label(self) -> &'static str {
        match self {
            SpiaProduct::Nominal => "nom",
            SpiaProduct::Graded => "graded",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escalators_match_locked_design() {
        assert_eq!(SpiaProduct::Nominal.escalator_annual(), 0.0);
        assert_eq!(SpiaProduct::Graded.escalator_annual(), 0.03);
    }

    #[test]
    fn labels_are_stable() {
        assert_eq!(SpiaProduct::Nominal.label(), "nom");
        assert_eq!(SpiaProduct::Graded.label(), "graded");
    }
}

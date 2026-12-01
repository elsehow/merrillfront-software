//! Life-insurance product variants (zrxu, ADR 0058).
//!
//! - [`LifeProduct::Term`] — level-premium term: cheap, temporary, the
//!   working-years / kids window. Premiums are paid and the benefit pays only
//!   if the insured dies within `years` of the policy start; after the term it
//!   lapses (pays nothing).
//! - [`LifeProduct::Permanent`] — whole life: lifelong coverage, hedges the
//!   deemed-disposition tax (ADR 0046) that fires at the LAST death. Premiums
//!   are paid for life; the benefit is certain (death is certain), which is why
//!   permanent costs ~20–25× term.
//!
//! Cash-value accumulation is DEFERRED (model `{level premium out, death benefit
//! in}`); the deferred exempt-policy cash value is absorbed into the permanent
//! factor (a documented simplification — see `Calibration::permanent_life_factor`).

use serde::{Deserialize, Serialize};

/// A life-insurance product. `Term` carries its level-premium duration in years;
/// `Permanent` is lifelong.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum LifeProduct {
    /// Level-premium term life for `years` years from the policy start. Pays the
    /// death benefit only on death within the term; lapses (no payout) after.
    Term { years: u32 },
    /// Whole life — lifelong coverage and level premiums for life.
    ///
    /// `cash_value` toggles the 7iky measurement-spike cash-value model: when
    /// `true`, the overlay splits each premium into a cost-of-insurance drag +
    /// a savings deposit accruing at the credited rate into a CV account, and
    /// drains the CV at death (absorbed, NOT added to the face). When `false`
    /// (the existing cash-only permanent), the overlay is the pure
    /// `{premium out, face in}` model — byte-identical to pre-7iky behavior.
    Permanent { cash_value: bool },
}

impl LifeProduct {
    /// The covered horizon in months from the policy start: `years · 12` for
    /// Term, the whole remaining lifetime (capped by the sim horizon at the
    /// pricing site) for Permanent. For Permanent this returns `None` — the
    /// caller substitutes the remaining-horizon cap.
    pub fn term_months(self) -> Option<u32> {
        match self {
            LifeProduct::Term { years } => Some(years * 12),
            LifeProduct::Permanent { .. } => None,
        }
    }

    /// Stable kebab-case label used in composition / registry names.
    pub fn label(self) -> &'static str {
        match self {
            LifeProduct::Term { .. } => "term",
            LifeProduct::Permanent { cash_value: false } => "perm",
            LifeProduct::Permanent { cash_value: true } => "perm-cv",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn term_months_from_years() {
        assert_eq!(LifeProduct::Term { years: 20 }.term_months(), Some(240));
        assert_eq!(LifeProduct::Term { years: 30 }.term_months(), Some(360));
        assert_eq!(
            LifeProduct::Permanent { cash_value: false }.term_months(),
            None
        );
        assert_eq!(
            LifeProduct::Permanent { cash_value: true }.term_months(),
            None
        );
    }

    #[test]
    fn labels_are_stable() {
        assert_eq!(LifeProduct::Term { years: 20 }.label(), "term");
        assert_eq!(LifeProduct::Permanent { cash_value: false }.label(), "perm");
        assert_eq!(
            LifeProduct::Permanent { cash_value: true }.label(),
            "perm-cv"
        );
    }
}

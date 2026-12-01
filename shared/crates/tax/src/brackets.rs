//! Progressive bracket table. Piecewise-linear function over income;
//! every bracket has a lower threshold (inclusive) and a marginal rate.
//! Total tax for income I is computed as the sum over brackets where
//! `I > bracket.threshold` of `min(I, next.threshold) - bracket.threshold` * rate.
//!
//! CPI indexation: brackets defined in some base-year YAML; runtime
//! computation scales thresholds by CPI ratio (base → tax_year).

use domain::currency::{Currency, CurrencyTag};
use domain::rate::TaxRate;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use serde::{Deserialize, Serialize};

// `#[serde(bound = "")]` drops the spurious `C: Serialize + Deserialize` bound
// the derive would otherwise add: `C` appears only as the phantom tag inside
// `Currency<C>` (which carries its own manual serde) and is never serialized
// directly.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(bound = "")]
pub struct Bracket<C: CurrencyTag> {
    pub threshold: Currency<C>,
    pub marginal_rate: TaxRate,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(bound = "")]
pub struct BracketTable<C: CurrencyTag> {
    pub base_year: i32,
    pub brackets: Vec<Bracket<C>>,
}

impl<C: CurrencyTag> BracketTable<C> {
    /// Compute total tax for `income` using these brackets.
    /// Monotone non-decreasing in income (property test enforced).
    pub fn tax_owed(&self, income: Currency<C>) -> Currency<C> {
        Currency::new(crate::income::progressive(
            income.amount(),
            &self
                .brackets
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect::<Vec<_>>(),
        ))
    }

    /// Apply CPI scaling to thresholds. Returns a new BracketTable
    /// with thresholds scaled by `cpi_ratio = cpi(year) / cpi(base_year)`.
    ///
    /// `cpi_ratio` is a dimensionless ratio (not money or a rate), so it stays
    /// a naked `Decimal`; thresholds scale via `Currency<C> * Decimal`.
    pub fn indexed(&self, cpi_ratio: Decimal) -> Self {
        Self {
            base_year: self.base_year,
            brackets: self
                .brackets
                .iter()
                .map(|b| Bracket {
                    // `Currency<C> * Decimal` consumes the lhs; the threshold
                    // sits behind a shared ref and `Currency<C>` is `Copy` only
                    // when `C: Copy`, so reconstruct from the amount.
                    threshold: Currency::<C>::new(b.threshold.amount() * cpi_ratio),
                    marginal_rate: b.marginal_rate,
                })
                .collect(),
        }
    }
}

/// A malformed-bracket-YAML parse failure carrying a human-readable message.
///
/// Jurisdiction error enums (`UsTaxError`, `CaTaxError`) wrap this message in
/// their own `Malformed(String)` variant, so the shared parser stays free of
/// any per-jurisdiction error type while preserving the exact diagnostic text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BracketParseError(pub String);

/// Parse a `brackets:` YAML sequence into a [`BracketTable<C>`].
///
/// Shared by every jurisdiction's bracket loader (US federal, CA federal, BC
/// provincial): each `brackets` entry must carry an integer `threshold` and a
/// float `marginal_rate`, which become a `Currency<C>` threshold and a
/// [`TaxRate`] respectively. `base_year` is recorded verbatim on the table.
///
/// Callers pass the currency tag `C` so each jurisdiction produces its own
/// typed table; the per-entry parsing is otherwise identical across sites.
pub fn parse_bracket_sequence<C: CurrencyTag>(
    doc: &serde_yaml::Value,
    base_year: i32,
) -> Result<BracketTable<C>, BracketParseError> {
    let seq = doc["brackets"]
        .as_sequence()
        .ok_or_else(|| BracketParseError("`brackets` is not a sequence".into()))?;
    let mut brackets = Vec::with_capacity(seq.len());
    for b in seq {
        let threshold_i64 = b["threshold"]
            .as_i64()
            .ok_or_else(|| BracketParseError("bracket threshold not i64".into()))?;
        let rate_f64 = b["marginal_rate"]
            .as_f64()
            .ok_or_else(|| BracketParseError("bracket marginal_rate not f64".into()))?;
        let threshold = Decimal::from_i64(threshold_i64)
            .ok_or_else(|| BracketParseError("threshold out of Decimal range".into()))?;
        let marginal_rate = Decimal::from_f64(rate_f64)
            .ok_or_else(|| BracketParseError("marginal_rate not representable".into()))?;
        brackets.push(Bracket {
            threshold: Currency::new(threshold),
            marginal_rate: TaxRate::new(marginal_rate),
        });
    }
    Ok(BracketTable {
        base_year,
        brackets,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::USD;
    use proptest::prelude::*;
    use std::str::FromStr;

    fn us_2026_fed_brackets_mfj() -> BracketTable<USD> {
        // 2026 US federal MFJ brackets (placeholder; actual data lands
        // in vendored YAML in Task 14).
        BracketTable {
            base_year: 2026,
            brackets: vec![
                Bracket {
                    threshold: Currency::<USD>::zero(),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.10").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(23200, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.12").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(94300, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.22").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(201050, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.24").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(383900, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.32").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(487450, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.35").unwrap()),
                },
                Bracket {
                    threshold: Currency::<USD>::new(Decimal::new(731200, 0)),
                    marginal_rate: TaxRate::new(Decimal::from_str("0.37").unwrap()),
                },
            ],
        }
    }

    #[test]
    fn zero_income_zero_tax() {
        assert_eq!(
            us_2026_fed_brackets_mfj().tax_owed(Currency::<USD>::zero()),
            Currency::<USD>::zero()
        );
    }

    #[test]
    fn first_bracket_full() {
        // $23,200 at 10% = $2,320
        let t = us_2026_fed_brackets_mfj();
        assert_eq!(
            t.tax_owed(Currency::<USD>::new(Decimal::new(23200, 0))),
            Currency::<USD>::new(Decimal::new(2320, 0))
        );
    }

    #[test]
    fn parse_bracket_sequence_builds_typed_table() {
        let doc: serde_yaml::Value = serde_yaml::from_str(
            "brackets:\n  - threshold: 0\n    marginal_rate: 0.10\n  - threshold: 23200\n    marginal_rate: 0.12\n",
        )
        .unwrap();
        let table = parse_bracket_sequence::<USD>(&doc, 2026).unwrap();
        assert_eq!(table.base_year, 2026);
        assert_eq!(table.brackets.len(), 2);
        assert_eq!(table.brackets[0].threshold, Currency::<USD>::zero());
        assert_eq!(
            table.brackets[0].marginal_rate.value(),
            Decimal::from_str("0.1").unwrap()
        );
        assert_eq!(
            table.brackets[1].threshold,
            Currency::<USD>::new(Decimal::new(23200, 0))
        );
    }

    #[test]
    fn parse_bracket_sequence_rejects_non_sequence() {
        let doc: serde_yaml::Value = serde_yaml::from_str("brackets: 7\n").unwrap();
        let err = parse_bracket_sequence::<USD>(&doc, 2026).unwrap_err();
        assert_eq!(
            err,
            BracketParseError("`brackets` is not a sequence".into())
        );
    }

    #[test]
    fn parse_bracket_sequence_rejects_non_i64_threshold() {
        let doc: serde_yaml::Value =
            serde_yaml::from_str("brackets:\n  - threshold: 1.5\n    marginal_rate: 0.10\n")
                .unwrap();
        let err = parse_bracket_sequence::<USD>(&doc, 2026).unwrap_err();
        assert_eq!(err, BracketParseError("bracket threshold not i64".into()));
    }

    proptest! {
        #[test]
        fn brackets_monotone(income_a in 0u64..1_000_000, income_b in 0u64..1_000_000) {
            let t = us_2026_fed_brackets_mfj();
            let a = Currency::<USD>::new(Decimal::new(income_a as i64, 0));
            let b = Currency::<USD>::new(Decimal::new(income_b as i64, 0));
            let tax_a = t.tax_owed(a);
            let tax_b = t.tax_owed(b);
            if a <= b {
                prop_assert!(tax_a <= tax_b, "tax({:?}) = {:?} > tax({:?}) = {:?}", a, tax_a, b, tax_b);
            }
        }

        #[test]
        fn brackets_continuous_at_thresholds(epsilon in 0u64..1000) {
            // tax(threshold - ε) ≤ tax(threshold) ≤ tax(threshold + ε) within tolerance
            let t = us_2026_fed_brackets_mfj();
            let eps = Currency::<USD>::new(Decimal::new(epsilon as i64, 0));
            for b in &t.brackets {
                if b.threshold <= eps { continue; }
                let below = t.tax_owed(b.threshold - eps);
                let at = t.tax_owed(b.threshold);
                let above = t.tax_owed(b.threshold + eps);
                prop_assert!(below <= at, "below {:?} > at {:?} at threshold {:?}", below, at, b.threshold);
                prop_assert!(at <= above, "at {:?} > above {:?} at threshold {:?}", at, above, b.threshold);
            }
        }
    }
}

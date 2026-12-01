//! US-Canada Treaty Article XXIV — Elimination of Double Taxation (FTC).
//! Authority:
//!   - US-Canada Income Tax Treaty Article XXIV(4) (US-resident's CA-FTC)
//!   - US-Canada Income Tax Treaty Article XXIV(5) (CA-resident's US-FTC)
//!   - US IRC §901 (US-side FTC); §904 (limitation formula)
//!   - ITA §126(1) (CA-side FTC + limitation)

use domain::currency::{Currency, USD};

/// FTC is the lesser of (a) source-jurisdiction tax actually paid on the
/// same income, and (b) residence-jurisdiction tax on the same income.
///
/// This is the limitation formula common to both jurisdictions (IRC §904
/// US-side; ITA §126(1) CA-side; Treaty Article XXIV provides the
/// bilateral right to apply it).
///
/// Both arms are in USD (the reference currency). The seam (`settle_year`,
/// ADR 0045 §2) converts the CAD arm to USD before calling this.
pub fn compute_ftc(
    source_tax_usd: Currency<USD>,
    residence_tax_usd: Currency<USD>,
) -> Currency<USD> {
    Currency::new(source_tax_usd.amount().min(residence_tax_usd.amount()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn ftc_is_usd_reference_currency() {
        // Both arms normalized to USD before min().
        let ftc = compute_ftc(
            Currency::<USD>::new(Decimal::new(100, 0)),
            Currency::<USD>::new(Decimal::new(150, 0)),
        );
        assert_eq!(ftc.amount(), Decimal::new(100, 0));
    }
}

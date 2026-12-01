//! CA dividend taxation: eligible-dividend gross-up + federal DTC.
//!
//! Authority:
//!   - ITA § 82(1)(b)(ii) — eligible dividend gross-up (currently 38%);
//!     taxable amount = actual dividend × (1 + gross-up).
//!   - ITA § 121(2)       — federal dividend tax credit for eligible
//!     dividends; set by regulation at 6/11 of the gross-up = 15.0198% of
//!     the *grossed-up* amount (equivalently 20.7273% of the actual
//!     dividend).
//!
//! Both values are statutorily set, but loaded from the vendored
//! `data/tax/ca/brackets_{year}.yaml` rather than hard-coded so that
//! year-aware callers (matching the `compute_*_tax(_, tax_year)` signatures
//! elsewhere in this crate) keep working if Parliament revisits these
//! constants in a future budget cycle.
//!
//! Integration target: combined federal + provincial DTC offsets the
//! corporate-level tax already paid on eligible-dividend earnings, so the
//! grossed-up-then-credited mechanic approximates pass-through taxation at
//! the recipient's marginal rate. Provincial DTC layers in a separate
//! sub-module (sub-epic C, later task).

use super::CaTaxError;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;

/// Grossed-up taxable amount for an eligible dividend. ITA § 82(1)(b)(ii).
///
/// `actual_dividend × (1 + gross_up_rate)`. For 2026 the gross-up is 38%,
/// so $1,000 cash dividend → $1,380 included in taxable income.
pub fn eligible_dividend_grossed_up(
    actual_dividend: Decimal,
    tax_year: i32,
) -> Result<Decimal, CaTaxError> {
    let gross_up = load_rate(tax_year, "eligible_dividend_gross_up")?;
    Ok(actual_dividend * (Decimal::ONE + gross_up))
}

/// Federal dividend tax credit on an already-grossed-up eligible dividend.
/// ITA § 121(2). For 2026 the rate is 15.0198% of the grossed-up amount.
///
/// Callers feed this the output of [`eligible_dividend_grossed_up`]; the
/// DTC then offsets federal tax computed on the grossed-up amount.
pub fn eligible_dividend_tax_credit(
    grossed_up: Decimal,
    tax_year: i32,
) -> Result<Decimal, CaTaxError> {
    let dtc_rate = load_rate(tax_year, "federal_dividend_tax_credit_eligible")?;
    Ok(grossed_up * dtc_rate)
}

/// Grossed-up taxable amount for a non-eligible ("other than eligible")
/// dividend. ITA § 82(1)(b)(i).
///
/// `actual_dividend × (1 + gross_up_rate)`. For 2026 the gross-up is 15%,
/// so $1,000 cash dividend → $1,150 included in taxable income.
pub fn non_eligible_dividend_grossed_up(
    actual_dividend: Decimal,
    tax_year: i32,
) -> Result<Decimal, CaTaxError> {
    let gross_up = load_rate(tax_year, "non_eligible_dividend_gross_up")?;
    Ok(actual_dividend * (Decimal::ONE + gross_up))
}

/// Federal dividend tax credit on an already-grossed-up non-eligible dividend.
/// ITA § 121(1). For 2026 the rate is 9.0301% of the grossed-up amount.
///
/// Callers feed this the output of [`non_eligible_dividend_grossed_up`]; the
/// DTC then offsets federal tax computed on the grossed-up amount.
pub fn non_eligible_dividend_tax_credit(
    grossed_up: Decimal,
    tax_year: i32,
) -> Result<Decimal, CaTaxError> {
    let dtc_rate = load_rate(tax_year, "federal_dividend_tax_credit_non_eligible")?;
    Ok(grossed_up * dtc_rate)
}

fn load_rate(tax_year: i32, key: &str) -> Result<Decimal, CaTaxError> {
    if tax_year != 2026 {
        return Err(CaTaxError::NoBracketData(tax_year));
    }
    let rate_f64 = super::brackets_doc_2026()[key]
        .as_f64()
        .ok_or_else(|| CaTaxError::Malformed(format!("`{key}` missing or not f64")))?;
    Decimal::from_f64(rate_f64)
        .ok_or_else(|| CaTaxError::Malformed(format!("`{key}` not representable as Decimal")))
}

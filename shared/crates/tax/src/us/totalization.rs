//! Self-Employment tax + US-Canada Totalization Agreement.
//!
//! Authority:
//! - IRC §1401(a) — 12.4% OASDI to the SSA wage base.
//! - IRC §1401(b)(1) — 2.9% Medicare (uncapped).
//! - IRC §1401(b)(2) — 0.9% additional Medicare surtax above statutory
//!   thresholds ($200K Single / $250K MFJ; not indexed). Not modeled here;
//!   surtax wiring lands in a later sub-epic C task once filing status flows
//!   into the SE-tax call site.
//! - IRC §1402(a)(12) — 7.65% deduction on net SE income (so "net earnings
//!   from self-employment" = net_se_income × 0.9235). The 7.65% is the
//!   employer-half FICA rate (6.2% OASDI + 1.45% Medicare) and is fixed
//!   by statute, not indexed.
//! - US-Canada Totalization Agreement (1984), Article V — a US citizen who
//!   is a Canadian tax resident and earns self-employment income elects
//!   CPP-only coverage with a Canada Certificate of Coverage on file; SE
//!   tax is zero in that case.
//!
//! The OASDI wage base IS indexed annually (SSA COLA announcement, October
//! of the prior year). The 2026 value is sourced from SSA's October 2025
//! COLA announcement; see [`WAGE_BASE_2026`].

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use std::str::FromStr;

/// 2026 OASDI contribution and benefit base ("Social Security wage base").
///
/// Source: SSA 2026 COLA fact sheet,
/// <https://www.ssa.gov/news/en/cola/factsheets/2026.html>
/// (announced 2025-10-24; reported across IRS, Mercer, DLA Piper, Kiplinger).
/// Prior year: $176,100 (2025); year-over-year increase 4.8%.
const WAGE_BASE_2026: i64 = 184_500;

/// Coverage election under a totalization agreement.
///
/// `Canada` indicates the taxpayer has a Canada Certificate of Coverage on
/// file (Form CPT56A from CRA) — i.e. CPP-only coverage per Article V of
/// the 1984 US-Canada Totalization Agreement. `UnitedStates` is the
/// US-coverage default; under the agreement no certificate is needed for
/// a US-coverage US-resident self-employed earner, but the variant is
/// here for explicit downstream typing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertificateOfCoverage {
    /// CPP-only via Canada Certificate of Coverage; Article V election.
    Canada,
    /// US-side coverage; pays US SE tax.
    UnitedStates,
}

/// US Self-Employment tax. Returns ZERO if the taxpayer has a Canada
/// Certificate of Coverage (CPP-only treatment per Totalization Article V).
///
/// `net_se_income` is the taxpayer's net earnings from the self-employment
/// trade or business *before* the IRC §1402(a)(12) 7.65% adjustment (the
/// adjustment is applied internally).
///
/// `tax_year` selects the OASDI wage base. Today only 2026 is wired up;
/// other years return `NoBracketData(year)` until their wage-base value
/// is vendored. (`UsTaxError::NoBracketData` is reused as the catch-all
/// "year not supported" variant — narrowly correct, but the variant name
/// should evolve as the year-supported space grows beyond brackets.)
///
/// The 0.9% Additional Medicare surtax (IRC §1401(b)(2)) is NOT applied
/// here; it requires filing-status context and wages-plus-SE combined
/// income, which lands in the higher-level orchestration task.
pub fn compute_se_tax(
    net_se_income: Currency<USD>,
    certificate: Option<CertificateOfCoverage>,
    tax_year: i32,
) -> Result<Currency<USD>, super::federal::UsTaxError> {
    // Totalization Article V — CPP-only election. Wage-base / year checks
    // intentionally skipped because the agreement is in effect for all
    // current years and the answer is unconditionally zero.
    if matches!(certificate, Some(CertificateOfCoverage::Canada)) {
        return Ok(Currency::new(Decimal::ZERO));
    }
    let wage_base = match tax_year {
        2026 => Decimal::new(WAGE_BASE_2026, 0),
        other => return Err(super::federal::UsTaxError::NoBracketData(other)),
    };
    let oasdi_rate = Decimal::from_str("0.124").expect("compile-time decimal literal");
    let medicare_rate = Decimal::from_str("0.029").expect("compile-time decimal literal");
    let se_adjustment = Decimal::from_str("0.9235").expect("compile-time decimal literal"); // IRC §1402(a)(12)

    let net_earnings = net_se_income.amount() * se_adjustment;
    let oasdi_taxable = std::cmp::min(net_earnings, wage_base);
    let oasdi = oasdi_taxable * oasdi_rate;
    let medicare = net_earnings * medicare_rate;
    Ok(Currency::new(oasdi + medicare))
}

//! CPP / CPP2 contribution + EI premium computation (tax year 2026), driven
//! by `data/tax/ca/cpp_ei_2026.yaml`.
//!
//! Computes the social-insurance burden for the household (merrillfront-9zk.61)
//! and the CRA income-tax treatment split:
//!
//!   - the **base** (original 4.95%-equivalent) portion of CPP → a federal
//!     non-refundable **credit** (ITA § 118.7), valued at the lowest federal
//!     marginal rate (~14% for 2026);
//!   - the **enhanced** (first-additional, 1.0%) portion + **CPP2**
//!     (second-additional) → a **deduction** from income (ITA § 60(e),
//!     § 60(e.1));
//!   - EI premiums are entirely a **credit** base (ITA § 118.7), no deduction.
//!
//! Statutory authority for the contribution math:
//!   CPP § 20(2) (basic exemption / YBE), § 17 (YMPE), § 17.1 (YAMPE),
//!   § 8(1)/§ 9(1) (base rates), § 8(1.1)/§ 9(1.1) (first-additional /
//!   enhanced), § 8(1.2)/§ 9(1.2) (second-additional / CPP2);
//!   Employment Insurance Act § 67, § 82, § 4 (MIE).
//!
//! ## Credit / deduction split — simplification note
//!
//! The 2026 data file carries a single combined base rate (employee 5.95%,
//! self-employed 11.90%) and does NOT separate the original-base portion
//! (4.95% / 9.90%) from the first-additional "enhanced" portion (1.00% /
//! 2.00%). The CRA treatment, however, splits them: the original base yields
//! the § 118.7 credit, while the enhanced portion is deductible under
//! § 60(e). We therefore derive the split from the statutory enhanced rates
//! ([`ENHANCED_RATE_EMPLOYEE`] / [`ENHANCED_RATE_SELF_EMPLOYED`]), which are
//! fixed by the CPP enhancement legislation and not year-indexed for 2026.
//! This is the most defensible split given the combined rate in the data.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use std::sync::LazyLock;

use super::CaTaxError;

/// First-additional ("enhanced") CPP contribution rate, employee side.
/// CPP § 8(1.1). Fixed at 1.00% by the CPP enhancement legislation; the
/// remaining 4.95% of the 5.95% combined base rate is the original base.
/// Used to split the base contribution into its creditable (original) and
/// deductible (enhanced) portions for the income-tax treatment.
const ENHANCED_RATE_EMPLOYEE: (i64, u32) = (10, 3); // 0.010

/// First-additional ("enhanced") CPP contribution rate, self-employed side.
/// CPP § 9(1.1). Fixed at 2.00% (twice the employee rate).
const ENHANCED_RATE_SELF_EMPLOYED: (i64, u32) = (20, 3); // 0.020

/// The CRA income-tax treatment of a CPP/EI contribution: the total
/// `contribution` (added to the member's liability), split into a
/// `credit_base` (valued at the lowest federal marginal rate — ~14% for
/// 2026 — as a federal non-refundable credit, ITA § 118.7) and a
/// `deduction` (subtracted from taxable income before
/// the bracket computation, ITA § 60(e)/§ 60(e.1)).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppEiResult {
    pub contribution: Currency<CAD>,
    pub credit_base: Currency<CAD>,
    pub deduction: Currency<CAD>,
}

/// Parsed CPP/EI parameters for a tax year (from the YAML data file).
struct CppEiParams {
    basic_exemption: Decimal,
    ympe: Decimal,
    yampe: Decimal,
    cpp_rate_employee: Decimal,
    cpp_rate_self_employed: Decimal,
    cpp2_rate_employee: Decimal,
    cpp2_rate_self_employed: Decimal,
    ei_mie: Decimal,
    ei_rate_employee: Decimal,
}

/// Parsed `data/tax/ca/cpp_ei_2026.yaml`, embedded at compile time via
/// `include_str!` and parsed exactly once. Keeps `crates/tax` pure (no
/// runtime filesystem reads) and deployable outside its build tree
/// (merrillfront-9zk.72). Panics on first access if the YAML is malformed.
fn params_doc_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/ca/cpp_ei_2026.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/ca/cpp_ei_2026.yaml is malformed")
    });
    &DOC
}

fn dec_from_f64(v: &serde_yaml::Value) -> Result<Decimal, CaTaxError> {
    v.as_f64()
        .and_then(Decimal::from_f64)
        .ok_or_else(|| CaTaxError::Malformed("CPP/EI rate not representable as Decimal".into()))
}

fn dec_from_i64(v: &serde_yaml::Value) -> Result<Decimal, CaTaxError> {
    v.as_i64().and_then(Decimal::from_i64).ok_or_else(|| {
        CaTaxError::Malformed("CPP/EI threshold not representable as Decimal".into())
    })
}

fn load_params(year: i32) -> Result<CppEiParams, CaTaxError> {
    if year != 2026 {
        return Err(CaTaxError::NoBracketData(year));
    }
    let y = params_doc_2026();
    let cpp = &y["cpp"];
    let ei = &y["ei"];
    Ok(CppEiParams {
        basic_exemption: dec_from_i64(&cpp["basic_exemption"])?,
        ympe: dec_from_i64(&cpp["ympe"])?,
        yampe: dec_from_i64(&cpp["yampe"])?,
        cpp_rate_employee: dec_from_f64(&cpp["rate_employee"])?,
        cpp_rate_self_employed: dec_from_f64(&cpp["rate_self_employed"])?,
        cpp2_rate_employee: dec_from_f64(&cpp["cpp2_rate_employee"])?,
        cpp2_rate_self_employed: dec_from_f64(&cpp["cpp2_rate_self_employed"])?,
        ei_mie: dec_from_i64(&ei["maximum_insurable_earnings"])?,
        ei_rate_employee: dec_from_f64(&ei["rate_employee"])?,
    })
}

/// Base CPP contribution on (min(earnings, YMPE) − basic exemption), clamped
/// at zero. CPP § 8(1)/§ 9(1) + § 8(1.1)/§ 9(1.1) (the combined base +
/// first-additional tier).
fn base_contribution(earnings: Decimal, rate: Decimal, p: &CppEiParams) -> Decimal {
    let pensionable = earnings.min(p.ympe) - p.basic_exemption;
    rate * pensionable.max(Decimal::ZERO)
}

/// Second-additional (CPP2) contribution on earnings between YMPE and YAMPE,
/// clamped at zero. CPP § 8(1.2)/§ 9(1.2).
fn cpp2_contribution(earnings: Decimal, rate: Decimal, p: &CppEiParams) -> Decimal {
    let band = earnings.min(p.yampe) - p.ympe;
    rate * band.max(Decimal::ZERO)
}

/// Self-employed CPP (both halves: employee + employer), tax year `year`.
/// CPP § 9(1) (base + first-additional, twice the employee rate) + § 9(1.2)
/// (CPP2). The self-employed are exempt from EI.
///
/// Income-tax split: the original-base portion is a non-refundable credit
/// (ITA § 118.7); the first-additional (enhanced) portion + CPP2 are a
/// deduction (ITA § 60(e), § 60(e.1)). The enhanced fraction is derived from
/// [`ENHANCED_RATE_SELF_EMPLOYED`] since the data file carries only the
/// combined base rate.
pub fn cpp_self_employed(earnings: Currency<CAD>, year: i32) -> Result<CppEiResult, CaTaxError> {
    cpp_self_employed_at_index(earnings, year, crate::numeraire::PriceLevel::BASE)
}

/// Indexed-table-unit earnings. Only the fixed nominal basic exemption is
/// deflated here; the caller supplies the index assumed for YMPE/YAMPE.
/// Authority: CPP § 20(2) (fixed exemption); ITA § 118.7 and § 60(e)/(e.1)
/// (credit/deduction split). https://laws-lois.justice.gc.ca/eng/acts/C-8/section-20.html
pub fn cpp_self_employed_at_index(
    earnings: Currency<CAD>,
    year: i32,
    index: crate::numeraire::PriceLevel,
) -> Result<CppEiResult, CaTaxError> {
    let mut p = load_params(year)?;
    p.basic_exemption /= index.value();
    let e = earnings.amount();
    let base = base_contribution(e, p.cpp_rate_self_employed, &p);
    let cpp2 = cpp2_contribution(e, p.cpp2_rate_self_employed, &p);
    let enhanced_rate = Decimal::new(ENHANCED_RATE_SELF_EMPLOYED.0, ENHANCED_RATE_SELF_EMPLOYED.1);
    let enhanced = base * (enhanced_rate / p.cpp_rate_self_employed);
    let credit_base = base - enhanced;
    Ok(CppEiResult {
        contribution: Currency::new(base + cpp2),
        credit_base: Currency::new(credit_base),
        deduction: Currency::new(enhanced + cpp2),
    })
}

/// Employee CPP (employee half only), tax year `year`. CPP § 8(1) (base +
/// first-additional) + § 8(1.2) (CPP2).
///
/// Income-tax split: the original-base portion is a non-refundable credit
/// (ITA § 118.7); the first-additional (enhanced) portion + CPP2 are a
/// deduction (ITA § 60(e), § 60(e.1)). Enhanced fraction derived from
/// [`ENHANCED_RATE_EMPLOYEE`].
pub fn cpp_employee(earnings: Currency<CAD>, year: i32) -> Result<CppEiResult, CaTaxError> {
    cpp_employee_at_index(earnings, year, crate::numeraire::PriceLevel::BASE)
}

/// Indexed-table-unit earnings. Only the fixed nominal basic exemption is
/// deflated here; the caller supplies the index assumed for YMPE/YAMPE.
/// Authority: CPP § 20(2) (fixed exemption); ITA § 118.7 and § 60(e)/(e.1)
/// (credit/deduction split). https://laws-lois.justice.gc.ca/eng/acts/C-8/section-20.html
pub fn cpp_employee_at_index(
    earnings: Currency<CAD>,
    year: i32,
    index: crate::numeraire::PriceLevel,
) -> Result<CppEiResult, CaTaxError> {
    let mut p = load_params(year)?;
    p.basic_exemption /= index.value();
    let e = earnings.amount();
    let base = base_contribution(e, p.cpp_rate_employee, &p);
    let cpp2 = cpp2_contribution(e, p.cpp2_rate_employee, &p);
    let enhanced_rate = Decimal::new(ENHANCED_RATE_EMPLOYEE.0, ENHANCED_RATE_EMPLOYEE.1);
    let enhanced = base * (enhanced_rate / p.cpp_rate_employee);
    let credit_base = base - enhanced;
    Ok(CppEiResult {
        contribution: Currency::new(base + cpp2),
        credit_base: Currency::new(credit_base),
        deduction: Currency::new(enhanced + cpp2),
    })
}

/// Employee EI premium on min(earnings, MIE), tax year `year`. Employment
/// Insurance Act § 67 + § 4 (MIE). Employees only — the self-employed are
/// exempt from regular EI premiums, so this fn is never called for them.
///
/// EI premiums are entirely a non-refundable credit base (ITA § 118.7), with
/// no deductible portion.
pub fn ei_employee(earnings: Currency<CAD>, year: i32) -> Result<CppEiResult, CaTaxError> {
    let p = load_params(year)?;
    let insurable = earnings.amount().min(p.ei_mie);
    let premium = p.ei_rate_employee * insurable;
    Ok(CppEiResult {
        contribution: Currency::new(premium),
        credit_base: Currency::new(premium),
        deduction: Currency::new(Decimal::ZERO),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use test_support::cad;

    #[test]
    fn cpp_self_employed_above_yampe_caps_both_tiers() {
        // earnings 135_000 > YAMPE 85_000.
        // base = 0.1190 * (min(135k, 74_600) - 3_500) = 0.1190 * 71_100 = 8460.90
        // cpp2 = 0.08 * (85_000 - 74_600) = 0.08 * 10_400 = 832.00
        // contribution = 9292.90
        let r = cpp_self_employed(cad(135_000), 2026).unwrap();
        let base = Decimal::new(846090, 2);
        let cpp2 = Decimal::new(83200, 2);
        assert_eq!(r.contribution.amount(), base + cpp2);

        // Credit base = original (4.95%/5.95% of base) = base * (0.0990/0.1190).
        // Deduction = enhanced (0.0200/0.1190 of base) + cpp2.
        let enhanced = base * (Decimal::new(20, 3) / Decimal::new(1190, 4));
        let credit = base - enhanced;
        assert_eq!(r.credit_base.amount(), credit);
        assert_eq!(r.deduction.amount(), enhanced + cpp2);
        // Split must reconstruct the contribution.
        assert_eq!(
            r.credit_base.amount() + r.deduction.amount(),
            r.contribution.amount()
        );
    }

    #[test]
    fn cpp_employee_below_ympe_no_cpp2() {
        // earnings 50_000 < YMPE 74_600, < YAMPE → no CPP2.
        // base = 0.0595 * (50_000 - 3_500) = 0.0595 * 46_500 = 2766.75
        let r = cpp_employee(cad(50_000), 2026).unwrap();
        let base = Decimal::new(595, 4) * Decimal::from(46_500);
        assert_eq!(r.contribution.amount(), base);

        let enhanced = base * (Decimal::new(10, 3) / Decimal::new(595, 4));
        let credit = base - enhanced;
        assert_eq!(r.credit_base.amount(), credit);
        assert_eq!(r.deduction.amount(), enhanced);
        assert_eq!(
            r.credit_base.amount() + r.deduction.amount(),
            r.contribution.amount()
        );
    }

    #[test]
    fn ei_employee_below_mie() {
        // earnings 50_000 < MIE 68_900 → premium = 0.0163 * 50_000 = 815.00
        let r = ei_employee(cad(50_000), 2026).unwrap();
        let prem = Decimal::new(163, 4) * Decimal::from(50_000);
        assert_eq!(r.contribution.amount(), prem);
        // EI is entirely a credit base, no deduction.
        assert_eq!(r.credit_base.amount(), prem);
        assert_eq!(r.deduction.amount(), Decimal::ZERO);
    }

    #[test]
    fn ei_employee_caps_at_mie() {
        // earnings above MIE 68_900 → premium = 0.0163 * 68_900 = 1123.07
        let r = ei_employee(cad(90_000), 2026).unwrap();
        assert_eq!(r.contribution.amount(), Decimal::new(112307, 2));
    }

    #[test]
    fn cpp_below_basic_exemption_is_zero() {
        // earnings below YBE 3_500 → no CPP.
        let r = cpp_employee(cad(2_000), 2026).unwrap();
        assert_eq!(r.contribution.amount(), Decimal::ZERO);
        assert_eq!(r.credit_base.amount(), Decimal::ZERO);
        assert_eq!(r.deduction.amount(), Decimal::ZERO);
    }

    #[test]
    fn cpp_self_employed_caps_at_statutory_max() {
        // Far above YAMPE → exactly the YAML's max_contribution_self_employed.
        let r = cpp_self_employed(cad(500_000), 2026).unwrap();
        assert_eq!(r.contribution.amount(), Decimal::new(929290, 2));
    }

    #[test]
    fn rejects_unknown_year() {
        let err = cpp_employee(cad(50_000), 2099).unwrap_err();
        assert_eq!(err, CaTaxError::NoBracketData(2099));
    }
}

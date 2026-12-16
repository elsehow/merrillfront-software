//! CPP / CPP2 contribution + EI premium computation, driven
//! by `data/tax/ca/cpp_ei_2026.yaml`.
//!
//! CPP ss. 8 and 10 and Schedules 1 and 2 give the employee and
//! self-employed rates. The data combines the original and first additional
//! rates. Both additional contributions are deductible. Employees count the
//! original base toward the non-refundable credit. A self-employed person
//! deducts half the original base and counts the remainder toward the credit
//! (ITA ss. 60(e), 60(e.1), 118.7(b) and (c)). Employee EI premiums also
//! enter the credit base. These helpers handle each earnings type alone.
//!
//! The Decimal helpers keep sub-cent amounts in indexed table units.
//! See `Canada/SelfEmployed.lean` for the whole-cent calculation.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;

use super::CaTaxError;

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
    enhanced_rate: Decimal,
    cpp_rate_self_employed: Decimal,
    cpp2_rate_employee: Decimal,
    cpp2_rate_self_employed: Decimal,
    ei_mie: Decimal,
    ei_rate_employee: Decimal,
}

/// An exact-year request requires a dated entry. Only the return
/// projection continues the last known row into future years.
fn load_params(year: i32) -> Result<CppEiParams, CaTaxError> {
    let p = super::payroll::projected(year);
    if p.year != year {
        return Err(CaTaxError::NoBracketData(year));
    }
    let rate = |ppm: u32| Decimal::new(i64::from(ppm), 6);
    Ok(CppEiParams {
        basic_exemption: p.exemption.into(),
        ympe: p.ympe.into(),
        yampe: p.yampe.into(),
        cpp_rate_employee: rate(p.cpp_ppm),
        enhanced_rate: rate(p.first_ppm),
        cpp_rate_self_employed: rate(p.cpp_ppm) * Decimal::TWO,
        cpp2_rate_employee: rate(p.cpp2_ppm),
        cpp2_rate_self_employed: rate(p.cpp2_ppm) * Decimal::TWO,
        ei_mie: p.insurable.into(),
        ei_rate_employee: rate(p.ei_ppm),
    })
}

/// Base CPP contribution on (min(earnings, YMPE) − basic exemption), clamped
/// at zero. CPP § 8(1)/§ 10(1) + § 8(1.1)/§ 10(1.1) (the combined base +
/// first-additional tier).
fn base_contribution(earnings: Decimal, rate: Decimal, p: &CppEiParams) -> Decimal {
    let pensionable = earnings.min(p.ympe) - p.basic_exemption;
    rate * pensionable.max(Decimal::ZERO)
}

/// Second-additional (CPP2) contribution on earnings between YMPE and YAMPE,
/// clamped at zero. CPP § 8(1.2)/§ 10(1.2).
fn cpp2_contribution(earnings: Decimal, rate: Decimal, p: &CppEiParams) -> Decimal {
    let band = earnings.min(p.yampe) - p.ympe;
    rate * band.max(Decimal::ZERO)
}

/// Self-employed CPP on contributory earnings without employment wages.
/// ITA § 60(e) deducts both enhancements and half the original contribution.
/// ITA § 118.7(c) uses the balance for the credit. Assumes no voluntary EI.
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
    let enhanced_rate = p.enhanced_rate * Decimal::TWO;
    let original = base_contribution(e, p.cpp_rate_self_employed - enhanced_rate, &p);
    let credit_base = original / Decimal::TWO;
    Ok(CppEiResult {
        contribution: Currency::new(base + cpp2),
        credit_base: Currency::new(credit_base),
        deduction: Currency::new(base + cpp2 - credit_base),
    })
}

/// Employee CPP (employee half only), tax year `year`. CPP § 8(1) (base +
/// first-additional) + § 8(1.2) (CPP2).
///
/// Income-tax split: the original-base portion is a non-refundable credit
/// (ITA § 118.7); the first-additional (enhanced) portion + CPP2 are a
/// deduction (ITA § 60(e), § 60(e.1)). Apply each rate directly to the pensionable
/// earnings to avoid rounding a repeating ratio of rates.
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
    let enhanced = base_contribution(e, p.enhanced_rate, &p);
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

        // CPP s. 10(1) yields $7,038.90. ITA s. 60(e) deducts half
        // plus all $1,422 of first-additional and $832 of CPP2.
        assert_eq!(r.credit_base.amount(), Decimal::new(351945, 2));
        assert_eq!(r.deduction.amount(), Decimal::new(577345, 2));
        // Split must reconstruct the contribution.
        assert_eq!(
            r.credit_base.amount() + r.deduction.amount(),
            r.contribution.amount()
        );
    }

    #[test]
    fn self_employed_cpp_deducts_half_the_original_base_below_ympe() {
        let r = cpp_self_employed(cad(50_000), 2026).unwrap();
        assert_eq!(r.contribution.amount(), Decimal::new(553350, 2));
        assert_eq!(r.credit_base.amount(), Decimal::new(230175, 2));
        assert_eq!(r.deduction.amount(), Decimal::new(323175, 2));
    }

    #[test]
    fn cpp_employee_below_ympe_no_cpp2() {
        // earnings 50_000 < YMPE 74_600, < YAMPE → no CPP2.
        // base = 0.0595 * (50_000 - 3_500) = 0.0595 * 46_500 = 2766.75
        let r = cpp_employee(cad(50_000), 2026).unwrap();
        let base = Decimal::new(595, 4) * Decimal::from(46_500);
        assert_eq!(r.contribution.amount(), base);

        // 1% enhancement and 4.95% original rate on $46,500.
        let enhanced = Decimal::from(465);
        let credit = Decimal::new(230175, 2);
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

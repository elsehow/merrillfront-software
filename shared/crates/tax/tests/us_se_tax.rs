//! Self-Employment tax tests.
//!
//! Authority: IRC §1401 (SE tax); IRC §1402(a)(12) (7.65% adjustment);
//! US-Canada Totalization Agreement, Article V (CA-resident US citizens
//! with a Canada Certificate of Coverage owe CPP, not US SE tax).
//!
//! 2026 OASDI wage base: $184,500. Source: SSA 2026 COLA fact sheet,
//! <https://www.ssa.gov/news/en/cola/factsheets/2026.html> (announced
//! 2025-10-24; up 4.8% from 2025 $176,100).

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use std::str::FromStr;
use tax::us::totalization::{CertificateOfCoverage, compute_se_tax};

#[test]
fn se_tax_zero_for_canada_resident_with_certificate() {
    // Per the US-Canada Totalization Agreement (Article V), a US citizen
    // who is a Canadian tax resident and earns self-employment income
    // pays CPP (Canada) instead of SE tax (US), with a Certificate of
    // Coverage on file. SE tax is unconditionally zero.
    let net_se_income = Currency::<USD>::new(Decimal::new(135_000, 0));
    let cert = CertificateOfCoverage::Canada;
    let se_tax = compute_se_tax(net_se_income, Some(cert), 2026)
        .unwrap()
        .amount();
    assert_eq!(se_tax, Decimal::ZERO);
}

#[test]
fn se_tax_normal_us_resident_2026() {
    // No certificate: standard SE tax applies.
    //
    // net_se_income = $100,000
    // net earnings  = 100,000 × 0.9235  =  92,350.00   (IRC §1402(a)(12))
    // OASDI         = min(92,350, 184,500) × 0.124 = 92,350 × 0.124 = 11,451.40
    // Medicare      = 92,350 × 0.029 = 2,678.15
    // Total         = 14,129.55
    //
    // The 2026 wage base ($184,500) doesn't bind for $100K SE income, so
    // this expected value is independent of the wage base.
    let net = Currency::<USD>::new(Decimal::new(100_000, 0));
    let se = compute_se_tax(net, None, 2026).unwrap().amount();
    let expected = Decimal::new(1_412_955, 2);
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (se - expected).abs() < tol,
        "got {} expected ~{}",
        se,
        expected
    );
}

#[test]
fn se_tax_above_wage_base_2026() {
    // Income well above the OASDI wage base — OASDI portion is capped at
    // wage_base × 0.124, Medicare portion is uncapped.
    //
    // net_se_income = $300,000
    // net earnings  = 300,000 × 0.9235  =  277,050.00
    // OASDI         = 184,500 × 0.124   =   22,878.00   (capped)
    // Medicare      = 277,050 × 0.029   =    8,034.45   (uncapped)
    // Total                              =   30,912.45
    let net_se_income = Currency::<USD>::new(Decimal::new(300_000, 0));
    let se = compute_se_tax(net_se_income, None, 2026).unwrap().amount();

    let wage_base = Decimal::new(184_500, 0);
    let oasdi_rate = Decimal::from_str("0.124").unwrap();
    let medicare = Decimal::from_str("8034.45").unwrap();
    let expected = wage_base * oasdi_rate + medicare;
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (se - expected).abs() < tol,
        "got {} expected ~{}",
        se,
        expected
    );
}

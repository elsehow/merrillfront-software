//! The Canadian net capital loss balance, carried by the proved functions in
//! whole cents. Each row is invented. The last column is what the retired
//! expression path (`bridge`, exact decimals, half cents kept) gave; it
//! differs only where an odd cent is halved: the proved `taxable_capital_gain`
//! rounds down, so a half cent of a loss is not added to the balance and a
//! half cent of a gain is not deducted from it.
use rust_decimal::Decimal as D;
use std::str::FromStr;
use tax::ca::loss_bank::carried_out;

fn d(s: &str) -> D {
    D::from_str(s).unwrap()
}

#[test]
fn balances_after_invented_years() {
    // (opening, years oldest first, balance after, retired path's balance)
    let cases: &[(&str, &[&str], &str, &str)] = &[
        ("0", &["1000"], "0.00", "0"),
        ("0", &["-1000"], "500.00", "500.0"),
        ("0", &["0"], "0.00", "0"),
        ("1000", &["2000"], "0.00", "0.0"),
        ("1000", &["1000"], "500.00", "500.0"),
        ("1000", &["4000"], "0.00", "0"),
        ("1000", &["1000", "-20000"], "10500.00", "10500.0"),
        ("100000", &["10000"], "95000.00", "95000.0"),
        (
            "100000",
            &["6000", "10000", "-3000", "800", "-0.50"],
            "93100.25",
            "93100.250",
        ),
        ("0", &["0.01"], "0.00", "0"),
        ("0", &["-0.01"], "0.00", "0.005"),
        ("0", &["0.03"], "0.00", "0"),
        ("0", &["-0.03"], "0.01", "0.015"),
        ("10.25", &["0.01"], "10.25", "10.245"),
        ("10.25", &["-0.03"], "10.26", "10.265"),
        ("10.25", &["10.50"], "5.00", "5.000"),
        ("10.25", &["20.51"], "0.00", "0"),
        ("0", &["-0.01", "-0.01", "-0.01", "-0.01"], "0.00", "0.020"),
        ("0.01", &["0.01"], "0.01", "0.005"),
        ("0.01", &["0.02"], "0.00", "0.000"),
        ("5", &["-1.01", "3.33", "-7.77", "0.99"], "7.23", "7.230"),
        ("100", &[], "100.00", "100"),
    ];
    for (opening, years, now, _retired) in cases {
        let years: Vec<D> = years.iter().map(|y| d(y)).collect();
        let out = carried_out(d(opening), &years).unwrap();
        assert_eq!(out.to_string(), *now, "opening {opening}, years {years:?}");
    }
}

#[test]
fn refuses_what_it_cannot_carry_exactly() {
    assert!(carried_out(d("0.001"), &[]).is_err());
    assert!(carried_out(d("1"), &[d("1.005")]).is_err());
    assert!(carried_out(d("-1"), &[]).is_err());
    assert!(carried_out(D::MAX, &[]).is_err());
    assert!(carried_out(d("1"), &[D::MIN]).is_err());
}

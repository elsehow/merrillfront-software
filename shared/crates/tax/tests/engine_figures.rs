//! Canada's figures at a year's exchange rate.

use rust_decimal::Decimal;
use tax::engine::figures::enacted;

/// Every Canadian amount is converted at the quote, a reciprocal's held to 18
/// digits; no rate is. What is not a positive quote is refused.
#[test]
fn canadian_amounts_move_with_the_quote() {
    let at = |quote| enacted(2026, quote).map(|(_, canada)| canada);
    let cad = at(Decimal::ONE).unwrap();
    let half = at(Decimal::new(5, 1)).unwrap();
    assert_eq!(half.federal.basic * 2, cad.federal.basic);
    assert_eq!(half.payroll.exemption * 2, cad.payroll.exemption);
    assert_eq!(half.federal.schedule.top, cad.federal.schedule.top);
    let usd = at(Decimal::ONE / Decimal::new(137, 2)).unwrap();
    let insurable = cad.payroll.insurable;
    assert_eq!(usd.payroll.insurable, (insurable * 100 + 68) / 137);
    for refused in [Decimal::ZERO, Decimal::NEGATIVE_ONE] {
        assert!(at(refused).is_err());
    }
}

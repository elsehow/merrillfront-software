//! Authority: IRC §1(h)(11) — qualified dividends taxed at LTCG rates.

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::us::cap_gains::compute_qualified_dividend_tax;

#[test]
fn qualified_dividend_uses_ltcg_brackets_2026() {
    // 2026 MFJ: 0% LTCG bracket tops at $98,900 (per data/tax/us/brackets_2026.yaml).
    // Couple with $80K ordinary + $30K qualified dividend.
    // QD stacks above ordinary: 0% on first ($98,900 - $80K) = $18,900;
    // 15% on remaining $11,100 = $1,665.
    let tax = compute_qualified_dividend_tax(
        Currency::<USD>::new(Decimal::new(80_000, 0)),
        Currency::<USD>::new(Decimal::new(30_000, 0)),
        2026,
    )
    .unwrap()
    .amount();
    assert_eq!(tax, Decimal::new(1_665, 0));
}

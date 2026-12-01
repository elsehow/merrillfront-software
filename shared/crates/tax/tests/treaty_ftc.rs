//! Authority: US-Canada Treaty Article XXIV; IRC §901/§904 (US);
//! ITA §126(1) (CA).

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::treaty::article_xxiv::compute_ftc;

#[test]
fn ftc_bounded_by_source_tax() {
    // Source tax less than residence tax on same income → FTC = source tax.
    let ftc = compute_ftc(
        Currency::<USD>::new(Decimal::new(1_000, 0)),
        Currency::<USD>::new(Decimal::new(1_500, 0)),
    );
    assert_eq!(ftc.amount(), Decimal::new(1_000, 0));
}

#[test]
fn ftc_capped_at_residence_tax() {
    // Source tax exceeds residence tax → FTC capped at residence tax.
    // Excess source tax is generally not refundable; some jurisdictions
    // allow carry-forward (US: 10 yrs / 1 yr carry-back per IRC §904(c)).
    let ftc = compute_ftc(
        Currency::<USD>::new(Decimal::new(2_000, 0)),
        Currency::<USD>::new(Decimal::new(1_500, 0)),
    );
    assert_eq!(ftc.amount(), Decimal::new(1_500, 0));
}

#[test]
fn ftc_zero_source_tax_zero_credit() {
    let ftc = compute_ftc(
        Currency::<USD>::new(Decimal::ZERO),
        Currency::<USD>::new(Decimal::new(1_500, 0)),
    );
    assert_eq!(ftc.amount(), Decimal::ZERO);
}

#[test]
fn ftc_zero_residence_tax_zero_credit() {
    let ftc = compute_ftc(
        Currency::<USD>::new(Decimal::new(1_000, 0)),
        Currency::<USD>::new(Decimal::ZERO),
    );
    assert_eq!(ftc.amount(), Decimal::ZERO);
}

//! US capital gains: spec tests for LTCG bracket stacking + IRC §1222
//! holding-period classification.
//!
//! Authority:
//! - IRC § 1(h) — preferential LTCG rates (0% / 15% / 20%).
//! - IRC § 1(j)(5)(B) — 2026 breakpoints; MFJ values are $98,900 (0%
//!   top) and $613,700 (15% top), vendored in
//!   `data/tax/us/brackets_2026.yaml`.
//! - IRC § 1222(3) — long-term character requires holding "more than
//!   one year"; exactly one year is short-term.

use chrono::NaiveDate;
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::us::cap_gains::{GainCharacter, classify_holding_period, compute_ltcg_tax};

#[test]
fn ltcg_zero_bracket_mfj_2026() {
    // $50K ordinary + $20K LTCG = $70K stack-top, below the 2026
    // $98,900 0%-top → all LTCG taxed at 0%.
    let ordinary = Currency::<USD>::new(Decimal::new(50_000, 0));
    let ltcg = Currency::<USD>::new(Decimal::new(20_000, 0));
    let tax = compute_ltcg_tax(ordinary, ltcg, 2026)
        .expect("2026 LTCG")
        .amount();
    assert_eq!(tax, Decimal::ZERO);
}

#[test]
fn ltcg_15pct_bracket_mfj_2026() {
    // Ordinary $100K already above the $98,900 0%-top, so the entire
    // $50K LTCG slice ($100K → $150K) lands at 15% = $7,500.
    let ordinary = Currency::<USD>::new(Decimal::new(100_000, 0));
    let ltcg = Currency::<USD>::new(Decimal::new(50_000, 0));
    let tax = compute_ltcg_tax(ordinary, ltcg, 2026)
        .expect("2026 LTCG")
        .amount();
    assert_eq!(tax, Decimal::new(7_500, 0));
}

#[test]
fn holding_period_long_term() {
    let acquired = NaiveDate::from_ymd_opt(2024, 5, 22).unwrap();
    let disposed = NaiveDate::from_ymd_opt(2025, 5, 23).unwrap();
    assert_eq!(
        classify_holding_period(acquired, disposed),
        GainCharacter::LongTerm
    );
}

#[test]
fn holding_period_short_term_boundary_one_year() {
    // IRC §1222(3) — "more than one year". Exactly the anniversary
    // is still short-term; the day after flips to long-term.
    let acquired = NaiveDate::from_ymd_opt(2024, 5, 22).unwrap();
    let exactly_anniversary = NaiveDate::from_ymd_opt(2025, 5, 22).unwrap();
    assert_eq!(
        classify_holding_period(acquired, exactly_anniversary),
        GainCharacter::ShortTerm
    );
    let day_after = NaiveDate::from_ymd_opt(2025, 5, 23).unwrap();
    assert_eq!(
        classify_holding_period(acquired, day_after),
        GainCharacter::LongTerm
    );
}

#[test]
fn holding_period_leap_year_boundary() {
    // Acquired Feb 29, 2024 (leap day). Next year has no Feb 29, so
    // IRS practice rolls the anniversary back to Feb 28, 2025 —
    // long-term character begins Mar 1, 2025.
    let acquired = NaiveDate::from_ymd_opt(2024, 2, 29).unwrap();
    let anniversary = NaiveDate::from_ymd_opt(2025, 2, 28).unwrap();
    assert_eq!(
        classify_holding_period(acquired, anniversary),
        GainCharacter::ShortTerm
    );
    let day_after = NaiveDate::from_ymd_opt(2025, 3, 1).unwrap();
    assert_eq!(
        classify_holding_period(acquired, day_after),
        GainCharacter::LongTerm
    );

    // And a leap-year-crossing non-Feb-29 acquisition: a naive `days
    // > 365` check would mis-classify Feb 28, 2024 → Feb 28, 2025
    // (366 days due to the intervening leap day) as long-term, but
    // it must be short-term: exactly the calendar anniversary.
    let acquired = NaiveDate::from_ymd_opt(2024, 2, 28).unwrap();
    let anniversary = NaiveDate::from_ymd_opt(2025, 2, 28).unwrap();
    assert_eq!(
        classify_holding_period(acquired, anniversary),
        GainCharacter::ShortTerm
    );
    let day_after = NaiveDate::from_ymd_opt(2025, 3, 1).unwrap();
    assert_eq!(
        classify_holding_period(acquired, day_after),
        GainCharacter::LongTerm
    );
}

#[test]
fn ltcg_continuity_at_bracket_boundary() {
    // 2026 0%-top = $98,900. With $50K ordinary, the LTCG amount that
    // lands the stack-top exactly at the boundary is $48,900.
    let ord = Currency::<USD>::new(Decimal::new(50_000, 0));
    let ltcg_just_below = Currency::<USD>::new(Decimal::new(48_899, 0));
    let ltcg_at = Currency::<USD>::new(Decimal::new(48_900, 0));
    let ltcg_just_above = Currency::<USD>::new(Decimal::new(48_901, 0));
    let tax_below = compute_ltcg_tax(ord, ltcg_just_below, 2026)
        .expect("2026 LTCG")
        .amount();
    let tax_at = compute_ltcg_tax(ord, ltcg_at, 2026)
        .expect("2026 LTCG")
        .amount();
    let tax_above = compute_ltcg_tax(ord, ltcg_just_above, 2026)
        .expect("2026 LTCG")
        .amount();
    assert!(
        tax_below <= tax_at,
        "tax_below {tax_below} > tax_at {tax_at}"
    );
    assert!(
        tax_at <= tax_above,
        "tax_at {tax_at} > tax_above {tax_above}"
    );
    let jump = tax_above - tax_below;
    assert!(
        jump < Decimal::new(1, 0),
        "discontinuous jump of {jump} at boundary"
    );
}

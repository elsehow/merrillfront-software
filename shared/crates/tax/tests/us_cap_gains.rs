//! US capital gains: IRC §1222 holding-period classification.
//!
//! Authority:
//! - IRC § 1222(3) — long-term character requires holding "more than
//!   one year"; exactly one year is short-term.

use chrono::NaiveDate;
use tax::us::cap_gains::{GainCharacter, classify_holding_period};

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

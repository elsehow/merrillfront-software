//! Date literal for tests.

use domain::time::Date;

/// Date literal: `ymd(2026, 3, 15)`. Panics on an invalid date (test literal).
pub fn ymd(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

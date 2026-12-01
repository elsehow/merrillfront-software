//! Date / timestamp literals and month-grain turn schedules.

use domain::time::{Date, Timestamp};

/// Date literal: `ymd(2026, 3, 15)`. Panics on an invalid date (test literal).
pub fn ymd(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

/// Month-grain timestamp literal (day 1): `ts(2026, 3)`.
pub fn ts(y: i32, m: u32) -> Timestamp {
    Timestamp::from_date(ymd(y, m, 1))
}

/// `n` consecutive first-of-month turn timestamps starting at `start`
/// (year, month). The canonical turn schedule for through-the-runner tests.
pub fn monthly_turns(start: (i32, u32), n: usize) -> Vec<Timestamp> {
    (0..n)
        .map(|i| {
            let total = start.1 as i32 + i as i32 - 1;
            let dy = total / 12;
            let m = (total % 12) + 1;
            let y = start.0 + dy;
            ts(y, m as u32)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn monthly_turns_wraps_year_boundaries() {
        let turns = monthly_turns((2026, 11), 4);
        assert_eq!(
            turns,
            vec![ts(2026, 11), ts(2026, 12), ts(2027, 1), ts(2027, 2)]
        );
    }

    #[test]
    fn monthly_turns_empty_for_zero_n() {
        assert!(monthly_turns((2026, 1), 0).is_empty());
    }
}

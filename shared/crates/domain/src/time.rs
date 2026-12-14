//! Time types. Distinct, total-ordered, serde-friendly.
//!
//! - [`Date`] — calendar date (no time-of-day).
//! - [`Timestamp`] — UTC instant.
//! - [`TimeRange`] — half-open monthly horizon (Phase 3 task 5.5).

use chrono::{DateTime, Datelike, NaiveDate, NaiveTime, Utc};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Calendar date (validated at construction; cannot represent invalid dates).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Date(NaiveDate);

impl Date {
    /// Construct from year, month, day. Returns `Err` for invalid dates
    /// (e.g. Feb 31, month 13).
    pub fn from_ymd(y: i32, m: u32, d: u32) -> Result<Self, InvalidDate> {
        NaiveDate::from_ymd_opt(y, m, d)
            .map(Self)
            .ok_or(InvalidDate)
    }

    pub fn year(&self) -> i32 {
        self.0.year()
    }

    pub fn month(&self) -> u32 {
        self.0.month()
    }

    pub fn day(&self) -> u32 {
        self.0.day()
    }

    pub(crate) fn naive(&self) -> NaiveDate {
        self.0
    }

    pub fn checked_add_days(self, days: i64) -> Option<Self> {
        self.0
            .checked_add_signed(chrono::TimeDelta::try_days(days)?)
            .map(Self)
    }

    /// Signed whole-day difference `other − self` (positive when `other` is
    /// later). Used by the superficial-loss / wash-sale window check
    /// (merrillfront-gvf): a repurchase within ±30 days of a loss sale denies
    /// the loss. Calendar-day count via `chrono`'s `NaiveDate` subtraction (no
    /// clock, pure function of the two dates).
    pub fn days_until(&self, other: &Date) -> i64 {
        other.0.signed_duration_since(self.0).num_days()
    }
}

#[derive(Debug, thiserror::Error)]
#[error("invalid date")]
pub struct InvalidDate;

/// UTC instant with cached calendar parts.
///
/// v1.0.6: `(year, month)` are decomposed once at construction and cached
/// alongside the `DateTime<Utc>`. This avoids hitting `chrono::NaiveDateTime::
/// overflowing_add_offset` on every `Timestamp::year()` / `Timestamp::month()` /
/// `Timestamp::months_since()` access. The v1.0.5 profile showed that
/// `overflowing_add_offset` accounted for 21.5% of serial sample time, almost
/// entirely from hot-path callers of `months_since` (mortality, block-bootstrap,
/// scoring, view, strategy mfn lookups).
///
/// The cache is invisible to callers: `Eq`/`Ord`/`Hash` derive over all
/// fields, but `(year, month)` are functionally determined by `inner`, so
/// behavior is unchanged. Serde is implemented manually to keep the wire
/// format identical to v1.0.5 (just the `DateTime<Utc>` value); cached
/// fields are recomputed on deserialization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Timestamp {
    inner: DateTime<Utc>,
    /// Cached calendar year (derived from `inner.date_naive().year()`).
    year: i32,
    /// Cached calendar month (1..=12; derived from `inner.date_naive().month()`).
    month: u32,
}

impl Timestamp {
    /// Internal constructor: decompose `(year, month)` from `inner` once.
    fn new(inner: DateTime<Utc>) -> Self {
        let nd = inner.date_naive();
        Self {
            inner,
            year: nd.year(),
            month: nd.month(),
        }
    }

    pub fn now() -> Self {
        Self::new(Utc::now())
    }

    /// Construct a timestamp from a [`Date`] at midnight UTC.
    pub fn from_date(date: Date) -> Self {
        Self::new(date.naive().and_time(NaiveTime::MIN).and_utc())
    }

    /// Cached year (no chrono overhead).
    pub fn year(&self) -> i32 {
        self.year
    }

    /// Cached month (1..=12; no chrono overhead).
    pub fn month(&self) -> u32 {
        self.month
    }

    /// Calendar-day projection of this instant (UTC). Use to recover a
    /// day-granular fact from an envelope's `occurred_at` / `recorded_at`
    /// without inventing a time-of-day component for downstream code.
    ///
    /// Cold-path: callers use this once per path or per init (not per turn).
    /// Day-of-month is intentionally NOT cached on `Timestamp`.
    pub fn date(&self) -> Date {
        Date(self.inner.date_naive())
    }

    /// Whole-month count from `anchor` to `self`, **floored** at zero if
    /// `self < anchor`. Computed from the cached `(year, month)` of both
    /// timestamps; pure integer arithmetic, no chrono calls.
    ///
    /// Used by `BlockBootstrapSampler` to map a turn `Timestamp` to a
    /// zero-based turn index given a sampler-construction anchor.
    pub fn months_since(&self, anchor: Timestamp) -> u32 {
        let dy = self.year - anchor.year;
        let dm = self.month as i32 - anchor.month as i32;
        let total = dy * 12 + dm;
        total.max(0) as u32
    }

    pub fn into_inner(self) -> DateTime<Utc> {
        self.inner
    }
}

// Serde: serialize/deserialize as just the `DateTime<Utc>` to keep the wire
// format identical to v1.0.5 (cache fields are recomputed on construction).
impl Serialize for Timestamp {
    fn serialize<S: Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        self.inner.serialize(ser)
    }
}

impl<'de> Deserialize<'de> for Timestamp {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        let inner = DateTime::<Utc>::deserialize(de)?;
        Ok(Self::new(inner))
    }
}

/// Half-open monthly horizon: `[start_at, start_at + len_months · 1mo)`.
///
/// Exposed by `SimView::horizon()` for samplers and scorers that need to
/// know how many months forward to walk. Constructed by the runner from
/// its `turns: Vec<Timestamp>` (Phase 3 task 5.5; see arch doc § 'View
/// layer' and ADR 0004 D7 amendment).
///
/// Monthly granularity is a Phase 1–3 invariant — the runner's `turns`
/// vector is one timestamp per month. If a later phase relaxes that,
/// `TimeRange` grows a `step` field; for now monthly is implicit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct TimeRange {
    pub start_at: Timestamp,
    pub len_months: u32,
}

impl TimeRange {
    pub fn new(start_at: Timestamp, len_months: u32) -> Self {
        Self {
            start_at,
            len_months,
        }
    }

    /// Length in months (alias of the field, kept for the
    /// `horizon().len_months()` reading idiom used by callers).
    pub fn len_months(&self) -> u32 {
        self.len_months
    }

    /// First instant of the range.
    pub fn start(&self) -> Timestamp {
        self.start_at
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn date_total_order() {
        let a = Date::from_ymd(2026, 1, 1).unwrap();
        let b = Date::from_ymd(2026, 6, 15).unwrap();
        assert!(a < b);
        assert!(b > a);
    }

    #[test]
    fn date_rejects_invalid() {
        assert!(Date::from_ymd(2026, 2, 31).is_err());
        assert!(Date::from_ymd(2026, 13, 1).is_err());
        assert!(Date::from_ymd(2026, 0, 1).is_err());
    }

    #[test]
    fn date_accessors() {
        let d = Date::from_ymd(2026, 5, 10).unwrap();
        assert_eq!(d.year(), 2026);
        assert_eq!(d.month(), 5);
        assert_eq!(d.day(), 10);
    }

    #[test]
    fn date_serde_roundtrip() {
        let d = Date::from_ymd(2026, 5, 10).unwrap();
        let json = serde_json::to_string(&d).unwrap();
        let back: Date = serde_json::from_str(&json).unwrap();
        assert_eq!(d, back);
    }

    #[test]
    fn timestamp_serde_roundtrip() {
        let t = Timestamp::now();
        let json = serde_json::to_string(&t).unwrap();
        let back: Timestamp = serde_json::from_str(&json).unwrap();
        assert_eq!(t, back);
    }

    #[test]
    fn months_since_same_date_is_zero() {
        let a = Timestamp::from_date(Date::from_ymd(2026, 5, 11).unwrap());
        assert_eq!(a.months_since(a), 0);
    }

    #[test]
    fn months_since_one_month_apart() {
        let a = Timestamp::from_date(Date::from_ymd(2026, 5, 1).unwrap());
        let b = Timestamp::from_date(Date::from_ymd(2026, 6, 1).unwrap());
        assert_eq!(b.months_since(a), 1);
    }

    #[test]
    fn months_since_across_year() {
        let a = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let b = Timestamp::from_date(Date::from_ymd(2027, 1, 1).unwrap());
        assert_eq!(b.months_since(a), 12);
    }

    #[test]
    fn months_since_multiple_years() {
        let a = Timestamp::from_date(Date::from_ymd(2026, 3, 1).unwrap());
        let b = Timestamp::from_date(Date::from_ymd(2030, 9, 1).unwrap());
        // 4 years + 6 months = 54 months
        assert_eq!(b.months_since(a), 54);
    }

    #[test]
    fn months_since_anchor_in_future_is_zero() {
        // If `t` is earlier than the anchor, we saturate at 0 (per the
        // signature returning `u32`). Callers that need a signed delta can
        // compute it from `into_inner()`.
        let a = Timestamp::from_date(Date::from_ymd(2026, 6, 1).unwrap());
        let b = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        assert_eq!(b.months_since(a), 0);
    }

    #[test]
    fn timestamp_from_date_is_midnight_utc() {
        let d = Date::from_ymd(2026, 5, 10).unwrap();
        let t = Timestamp::from_date(d);
        let dt = t.into_inner();
        assert_eq!(dt.year(), 2026);
        assert_eq!(dt.month(), 5);
        assert_eq!(dt.day(), 10);
        assert_eq!(dt.time().to_string(), "00:00:00");
    }
}

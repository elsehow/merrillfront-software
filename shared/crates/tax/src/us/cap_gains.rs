//! US capital gains tax: long-term/short-term classification + LTCG rate.
//!
//! Authority:
//! - IRC § 1(h) — preferential rates on net capital gain (0% / 15% / 20%).
//! - IRC § 1(j)(5)(B) — inflation-adjusted breakpoints between the rate
//!   tiers (post-TCJA structure made permanent by OBBBA § 70101).
//! - IRC § 1222(3) — "long-term capital gain" = gain on a capital asset
//!   held for *more than 1 year*. Exactly one year is short-term; the
//!   long-term character begins on the day after the one-year anniversary.
//!
//! The 2026 MFJ LTCG breakpoints ($98,900 / $613,700) are loaded from the
//! vendored `data/tax/us/brackets_2026.yaml` `ltcg_brackets` section
//! (sourced from IRS Rev. Proc. 2025-32, § 4.03) — not hardcoded here.
//!
//! NIIT (IRC § 1411; 3.8% on net investment income above the $250K MFJ
//! threshold) is *not* applied here; it lives in the surtax module.

use super::federal::UsTaxError;
use chrono::{Datelike, NaiveDate};
use domain::currency::USD;
use rust_decimal::Decimal;

/// Character of a realized capital gain, per IRC § 1222.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GainCharacter {
    /// Held more than one year (IRC § 1222(3)).
    LongTerm,
    /// Held one year or less (IRC § 1222(1)).
    ShortTerm,
}

/// The proved calendar's date for a chrono date, nothing before year 0.
fn proved_date(date: NaiveDate) -> Option<taxes::Date> {
    Some(taxes::Date {
        year: u128::try_from(date.year()).ok()?,
        month: u128::from(date.month()),
        day: u128::from(date.day()),
    })
}

/// The chrono date of a proved date, nothing outside chrono's calendar.
fn native_date(date: &taxes::Date) -> Option<NaiveDate> {
    NaiveDate::from_ymd_opt(
        i32::try_from(date.year).ok()?,
        u32::try_from(date.month).ok()?,
        u32::try_from(date.day).ok()?,
    )
}

/// Classify a capital gain by holding period per IRC § 1222(3).
///
/// "More than one year" is calendar-based, not day-counted: the long-term
/// character begins on the day after the one-year anniversary of the
/// acquisition date, regardless of leap years. The proved
/// `taxes::holding::long_term` decides it. A date before year 0 has no
/// holding period.
pub fn classify_holding_period(acquired: NaiveDate, disposed: NaiveDate) -> GainCharacter {
    let (acquired, disposed) = (proved_date(acquired), proved_date(disposed));
    let (Some(acquired), Some(disposed)) = (acquired, disposed) else {
        panic!("a holding period is dated in year 0 or later");
    };
    if taxes::holding::long_term(&acquired, &disposed) {
        GainCharacter::LongTerm
    } else {
        GainCharacter::ShortTerm
    }
}

/// Last short-term day under IRC §1222(3), including the leap-day boundary:
/// the proved `taxes::holding::holding_anniversary`. A date whose anniversary
/// is outside chrono's calendar is its own.
pub fn long_term_anniversary(acquired: NaiveDate) -> NaiveDate {
    proved_date(acquired)
        .and_then(|date| native_date(&taxes::holding::holding_anniversary(&date)))
        .unwrap_or(acquired)
}

pub(crate) fn ltcg_brackets_from_doc(
    doc: &serde_yaml::Value,
    year: i32,
) -> Result<Vec<(Decimal, Decimal)>, UsTaxError> {
    let table = crate::brackets::parse_brackets_at::<USD>(doc, "ltcg_brackets", year)
        .map_err(|e| UsTaxError::Malformed(e.0))?;
    Ok(table
        .brackets()
        .iter()
        .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
        .collect())
}

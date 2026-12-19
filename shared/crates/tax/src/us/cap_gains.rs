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
#[cfg(test)]
use rust_decimal::prelude::FromPrimitive;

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

/// Equivalent long-term holding coordinate for property whose inherited basis
/// is established under IRC §1014, from the proved
/// `taxes::holding::inherited_holding_start`. IRC §1223(9) treats an eligible
/// disposition within the first year as held for more than one year. This
/// coordinate also keeps later dispositions long-term through the ordinary
/// classifier. It is NOT an actual purchase date or a determination of §1014
/// eligibility.
/// <https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1223>
pub fn inherited_holding_start(death: NaiveDate) -> Result<NaiveDate, &'static str> {
    proved_date(death)
        .and_then(|date| taxes::holding::inherited_holding_start(&date))
        .and_then(|start| native_date(&start))
        .ok_or("inherited holding coordinate exceeds calendar range")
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

/// Load the (0%-top, 15%-top) LTCG breakpoints from the vendored
/// `ltcg_brackets` array in `brackets_{year}.yaml`. The 0%-top is the
/// threshold at which the marginal rate becomes 15%; the 15%-top is the
/// threshold at which it becomes 20%.
#[cfg(test)]
fn load_ltcg_breakpoints(year: i32) -> Result<(Decimal, Decimal), UsTaxError> {
    if year != 2026 {
        return Err(UsTaxError::NoBracketData(year));
    }
    let doc = super::brackets_doc_2026();
    let seq = doc["ltcg_brackets"]
        .as_sequence()
        .ok_or_else(|| UsTaxError::Malformed("`ltcg_brackets` is not a sequence".into()))?;

    let mut zero_pct_top: Option<Decimal> = None;
    let mut fifteen_pct_top: Option<Decimal> = None;

    for entry in seq {
        let threshold_i64 = entry["threshold"]
            .as_i64()
            .ok_or_else(|| UsTaxError::Malformed("ltcg threshold not i64".into()))?;
        let rate_f64 = entry["marginal_rate"]
            .as_f64()
            .ok_or_else(|| UsTaxError::Malformed("ltcg marginal_rate not f64".into()))?;
        let threshold = Decimal::from_i64(threshold_i64)
            .ok_or_else(|| UsTaxError::Malformed("ltcg threshold out of Decimal range".into()))?;

        // Match by f64 with a small tolerance — the YAML floats are exact
        // decimal literals (0.15, 0.20), but be defensive.
        if (rate_f64 - 0.15).abs() < 1e-9 {
            zero_pct_top = Some(threshold);
        } else if (rate_f64 - 0.20).abs() < 1e-9 {
            fifteen_pct_top = Some(threshold);
        }
    }

    let zero_pct_top = zero_pct_top
        .ok_or_else(|| UsTaxError::Malformed("ltcg_brackets missing 15% threshold".into()))?;
    let fifteen_pct_top = fifteen_pct_top
        .ok_or_else(|| UsTaxError::Malformed("ltcg_brackets missing 20% threshold".into()))?;
    Ok((zero_pct_top, fifteen_pct_top))
}

#[cfg(test)]
mod tests {
    #[test]
    fn inherited_holding_coordinate_is_long_term_immediately_and_after_a_year() {
        use super::*;
        for death in [(2023, 3, 1), (2024, 2, 29), (2025, 2, 28), (2026, 1, 1)] {
            let death = NaiveDate::from_ymd_opt(death.0, death.1, death.2).unwrap();
            let start = inherited_holding_start(death).unwrap();
            for days in [0, 1, 365, 366, 730] {
                let sold = death + chrono::Duration::days(days);
                assert_eq!(
                    classify_holding_period(start, sold),
                    GainCharacter::LongTerm
                );
            }
        }
        assert!(inherited_holding_start(NaiveDate::MIN).is_err());
    }

    use super::*;

    #[test]
    fn breakpoints_loaded_from_yaml_2026() {
        let (zero_top, fifteen_top) = load_ltcg_breakpoints(2026).expect("2026 LTCG");
        assert_eq!(zero_top, Decimal::new(98_900, 0));
        assert_eq!(fifteen_top, Decimal::new(613_700, 0));
    }
}

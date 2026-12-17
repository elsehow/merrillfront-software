//! Offline readers for brokerage reports and public security reference files.

pub mod activity_statement;
pub mod composition_source;
pub mod flex;
pub mod fund_history;
pub mod ishares_evidence;
pub mod market;
mod market_history;
pub mod portfolio;
pub mod position_evidence;
pub mod reference;
mod sealed_json;
pub mod valuation;
pub mod vanguard_evidence;
mod xml;

use anyhow::{Context, Result};
use chrono::NaiveDate;
use rust_decimal::Decimal;
use sha2::{Digest, Sha256};

fn report_day(value: &str) -> Result<NaiveDate> {
    let day = value.split(';').next().unwrap_or_default();
    NaiveDate::parse_from_str(day, "%Y%m%d").with_context(|| format!("invalid broker date {day:?}"))
}

fn decimal(value: &str) -> Result<Decimal> {
    let value = value.trim();
    Decimal::from_str_exact(value)
        .or_else(|error| {
            if value.contains(['e', 'E']) {
                Decimal::from_scientific(value)
            } else {
                Err(error)
            }
        })
        .with_context(|| format!("invalid or out-of-range decimal {value:?}"))
}

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

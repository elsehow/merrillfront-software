//! Exact decimals and displayed dollar amounts as a Vanguard holdings file states them.

use std::sync::LazyLock;

use anyhow::{Context, Result, ensure};
use num_bigint::BigInt;
use regex::Regex;
use serde::Serialize;

static DOLLARS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^\$(?:0|[1-9][0-9]*|[1-9][0-9]{0,2}(?:,[0-9]{3})+)(?:\.[0-9]{1,6})?$").unwrap()
});

pub(crate) struct DisplayDecimal {
    pub(crate) coefficient: BigInt,
    pub(crate) exponent: i32,
    pub(crate) negative_zero: bool,
}

impl DisplayDecimal {
    pub(crate) fn parse(source: &str) -> Result<Self> {
        ensure!(source.len() <= 256, "oversized source decimal");
        let source = source.replace('_', "");
        let source = source.trim();
        let negative = source.starts_with('-');
        let source = source.strip_prefix(['-', '+']).unwrap_or(source);
        let (mantissa, exponent) = match source.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => (mantissa, exponent.parse::<i32>()?),
            None => (source, 0),
        };
        let (whole, fractional) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let digits = format!("{whole}{fractional}");
        ensure!(
            !digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit()),
            "invalid source decimal"
        );
        let exponent = exponent
            .checked_sub(i32::try_from(fractional.len())?)
            .context("oversized source decimal exponent")?;
        ensure!(
            exponent.abs_diff(0) <= 1024,
            "oversized source decimal exponent"
        );
        let magnitude = digits.parse::<BigInt>()?;
        let negative_zero = negative && magnitude == BigInt::ZERO;
        let coefficient = if negative { -magnitude } else { magnitude };
        Ok(Self {
            coefficient,
            exponent,
            negative_zero,
        })
    }

    pub(crate) fn receipt_text(&self) -> String {
        let digits = self.coefficient.magnitude().to_string();
        let sign = if self.negative_zero || self.coefficient < BigInt::ZERO {
            "-"
        } else {
            ""
        };
        let point = digits.len() as i32 + self.exponent;
        // Match the existing receipt's Decimal formatting, including its
        // retained scale and the threshold for scientific notation.
        if self.exponent > 0 || point <= -6 {
            let adjusted = point - 1;
            let (leading, fractional) = digits.split_at(1);
            let dot = if fractional.is_empty() { "" } else { "." };
            format!("{sign}{leading}{dot}{fractional}E{adjusted:+}")
        } else if point <= 0 {
            format!(
                "{sign}0.{}{digits}",
                "0".repeat(point.unsigned_abs() as usize)
            )
        } else if self.exponent < 0 {
            let (whole, fractional) = digits.split_at(point as usize);
            format!("{sign}{whole}.{fractional}")
        } else {
            format!("{sign}{digits}")
        }
    }

    fn quantum(&self) -> String {
        Self {
            coefficient: BigInt::from(1),
            exponent: self.exponent,
            negative_zero: false,
        }
        .receipt_text()
    }
}

#[derive(Serialize)]
pub(crate) struct ReportedDollars {
    pub(crate) value: String,
    pub(crate) display_quantum: String,
    pub(crate) source_text: String,
}

pub(crate) fn displayed_dollars(source: &str) -> Result<(DisplayDecimal, ReportedDollars)> {
    ensure!(
        DOLLARS.is_match(source),
        "unsupported displayed dollar value"
    );
    let value = DisplayDecimal::parse(&source[1..].replace(',', ""))?;
    let ceiling = BigInt::from(10_u8).pow(15 + value.exponent.unsigned_abs());
    ensure!(
        value.coefficient <= ceiling,
        "reported dollar value exceeds bounds"
    );
    let receipt = ReportedDollars {
        value: value.receipt_text(),
        display_quantum: value.quantum(),
        source_text: source.to_owned(),
    };
    Ok((value, receipt))
}

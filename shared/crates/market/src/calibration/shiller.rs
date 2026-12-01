//! Shiller real-earnings scraper.
//!
//! Parses Shiller's `ie_data.xls` (downloaded from
//! `econ.yale.edu/~shiller/data/ie_data.xls`) and returns the trailing
//! 120-month mean of the `"Real Earnings"` column — the same semantic as
//! upstream's `AVERAGE_ANNUAL_REAL_EARNINGS_FOR_SP500_FOR_10_YEARS` vendored
//! const, except live from the xls.
//!
//! Only callable when the `refresh-bin` feature is active; the recommender
//! does not depend on this module (calamine + sha2 stay out of the default
//! compile graph).
//!
//! ## Schema notes
//!
//! The "Data" sheet has a multi-row spilled header (rows 0–6 in the
//! 2024-12-30 snapshot; column titles split across 2–4 cells stacked
//! vertically) followed by monthly data starting at row 7. We rebuild a
//! per-column header signature by joining all non-empty string cells in
//! rows 0..DATA_START with a space, then look up columns by signature
//! match (e.g. `"Real Earnings"`). This is robust to column reordering
//! and ignores Shiller's footnote rows. If the lookup misses, the
//! refresh binary panics with the full header dump.

use anyhow::{Context, Result, anyhow, bail};
use calamine::{Data, DataType, Range, Reader, Xls, open_workbook_from_rs};
use domain::YearMonth;
use sha2::{Digest, Sha256};
use std::io::Cursor;

/// Row index where the first month of data begins. Rows 0..DATA_START are
/// the spilled header (title prose + stacked column titles).
const DATA_START: usize = 7;

/// Row index where the stacked column titles begin. Rows 0..HEADER_START
/// are the workbook's title prose (e.g. "Stock Market Data Used in \"Irrational
/// Exuberance\"..."), which spills into column 0 and would otherwise pollute
/// its header signature.
const HEADER_START: usize = 3;

#[derive(Debug, Clone)]
pub struct ShillerRealEarnings {
    pub value_usd: f64,
    pub window_start: YearMonth,
    pub window_end: YearMonth,
    pub xls_sha256_hex: String,
}

fn header_signature(sheet: &Range<Data>, col: usize) -> String {
    let mut parts = Vec::new();
    for row in HEADER_START..DATA_START {
        if let Some(Data::String(s)) = sheet.get((row, col)) {
            let trimmed = s.trim();
            if !trimmed.is_empty() {
                parts.push(trimmed.to_string());
            }
        }
    }
    parts.join(" ")
}

fn find_col(sheet: &Range<Data>, target: &str) -> Result<usize> {
    let (_, n_cols) = sheet.get_size();
    let mut signatures = Vec::with_capacity(n_cols);
    for c in 0..n_cols {
        signatures.push(header_signature(sheet, c));
    }
    signatures.iter().position(|s| s == target).ok_or_else(|| {
        anyhow!(
            "Shiller xls 'Data' sheet has no column with header signature {:?}. \
                 Found signatures: {:#?}",
            target,
            signatures
        )
    })
}

fn decode_year_month(raw: &Data) -> Option<YearMonth> {
    // Shiller encodes dates as a float: year + month/100 (e.g. 1871.01 = Jan 1871,
    // 2023.10 = Oct 2023, 2023.12 = Dec 2023). Float roundoff is handled by .round().
    let f = match raw {
        Data::Float(v) => *v,
        Data::Int(v) => *v as f64,
        _ => return None,
    };
    let year = f.trunc() as i32;
    let month_hundredths = ((f - f.trunc()) * 100.0).round() as i64;
    if !(1..=12).contains(&month_hundredths) {
        return None;
    }
    // Month range checked above; `new` only fails on an invalid month.
    YearMonth::new(year, month_hundredths as u32).ok()
}

struct Row {
    date: YearMonth,
    real_earnings: f64,
}

fn collect_populated_rows(sheet: &Range<Data>, date_col: usize, re_col: usize) -> Result<Vec<Row>> {
    let (n_rows, _) = sheet.get_size();
    let mut out = Vec::new();
    for row_idx in DATA_START..n_rows {
        let date_cell = sheet
            .get((row_idx, date_col))
            .ok_or_else(|| anyhow!("missing cell at row {}, col {}", row_idx, date_col))?;
        let re_cell = sheet
            .get((row_idx, re_col))
            .ok_or_else(|| anyhow!("missing cell at row {}, col {}", row_idx, re_col))?;
        let (Some(date), Some(re)) = (decode_year_month(date_cell), re_cell.get_float()) else {
            // Trailing-row footnote, blank, or month where Shiller hasn't
            // computed real earnings yet — skip.
            continue;
        };
        out.push(Row {
            date,
            real_earnings: re,
        });
    }
    Ok(out)
}

pub fn process_shiller_real_earnings(xls_bytes: &[u8]) -> Result<ShillerRealEarnings> {
    let mut wb: Xls<_> = open_workbook_from_rs(Cursor::new(xls_bytes))
        .context("failed to open xls bytes as Shiller workbook")?;
    let sheet = wb
        .worksheet_range("Data")
        .context("Shiller xls is missing the 'Data' sheet")?;

    let date_col = find_col(&sheet, "Date")?;
    let re_col = find_col(&sheet, "Real Earnings")?;

    let rows = collect_populated_rows(&sheet, date_col, re_col)?;
    if rows.len() < 120 {
        bail!(
            "Shiller xls has {} populated real-earnings rows; need >= 120",
            rows.len()
        );
    }
    let last_120 = &rows[rows.len() - 120..];
    let mean = last_120.iter().map(|r| r.real_earnings).sum::<f64>() / 120.0;

    let mut hasher = Sha256::new();
    hasher.update(xls_bytes);
    let xls_sha256_hex = format!("{:x}", hasher.finalize());

    Ok(ShillerRealEarnings {
        value_usd: mean,
        window_start: last_120.first().unwrap().date,
        window_end: last_120.last().unwrap().date,
        xls_sha256_hex,
    })
}

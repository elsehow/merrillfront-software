//! Offline readers for the provider holdings formats used by the reference tools.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::sync::LazyLock;

use anyhow::{Context, Result, bail, ensure};
use chrono::{Datelike, NaiveDate};
use regex::Regex;
use serde::Serialize;
use serde_json::value::RawValue;

use crate::{sha256, xml};

static XML_DECLARATION: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?i)<!\s*(?:DOCTYPE|ENTITY)\b").unwrap());
static HOLDINGS_SHEET: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?s)<ss:Worksheet\b[^>]*\bss:Name=["']Holdings["'][^>]*>.*?</ss:Worksheet\s*>"#)
        .unwrap()
});
static DATE_PREFIX: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^\d{4}-").unwrap());
static SHEET_NUMBER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$").unwrap()
});
pub const MAX_BYTES: usize = 32 * 1024 * 1024;
const MAX_ROWS: usize = 50_000;

#[derive(Clone, Debug, Serialize)]
#[serde(untagged)]
pub enum Cell {
    Text(String),
    Numeric { decimal: String },
}

impl Cell {
    pub(crate) fn text(&self) -> Option<&str> {
        match self {
            Self::Text(text) => Some(text),
            Self::Numeric { .. } => None,
        }
    }

    fn empty() -> Self {
        Self::Text(String::new())
    }

    fn blank(&self) -> bool {
        self.text().is_some_and(|text| text.trim().is_empty())
    }
}

type Records = Vec<BTreeMap<String, Cell>>;

#[derive(Debug, Serialize)]
pub struct HoldingsTable {
    pub as_of: NaiveDate,
    pub source_sha256: String,
    pub fund_name: Option<String>,
    pub records: Records,
}

pub(crate) fn decode(raw: &[u8]) -> Result<&str> {
    ensure!(
        raw.len() <= MAX_BYTES,
        "provider holdings file exceeds 32 MiB"
    );
    Ok(std::str::from_utf8(raw)?.trim_start_matches('\u{feff}'))
}

/// Read two retained sources framed by the big-endian size of the first file.
pub fn read_pair(mut input: impl Read) -> Result<(Vec<u8>, Vec<u8>)> {
    let mut prefix = [0; 4];
    input.read_exact(&mut prefix)?;
    let first_size = usize::try_from(u32::from_be_bytes(prefix))?;
    ensure!(
        first_size <= MAX_BYTES,
        "first provider file exceeds 32 MiB"
    );
    let mut first = vec![0; first_size];
    input.read_exact(&mut first)?;
    let mut second = Vec::new();
    input.take(MAX_BYTES as u64 + 1).read_to_end(&mut second)?;
    ensure!(
        second.len() <= MAX_BYTES,
        "second provider file exceeds 32 MiB"
    );
    Ok((first, second))
}

fn csv_rows(raw: &str) -> Result<Vec<Vec<Cell>>> {
    let mut reader = csv::ReaderBuilder::new()
        .has_headers(false)
        .flexible(true)
        .from_reader(raw.as_bytes());
    let mut rows = Vec::new();
    let mut record = csv::StringRecord::new();
    while reader.read_record(&mut record)? {
        let position = record.position().context("missing provider row position")?;
        let start = usize::try_from(position.byte())?;
        // CSV skips empty records, which providers use to mark footer boundaries.
        // The recorded offset may still point to the LF of the prior CRLF.
        let bytes = raw.as_bytes();
        let mut separators = bytes[start..].iter().copied().peekable();
        if start > 0 && bytes[start - 1] == b'\r' {
            separators.next_if_eq(&b'\n');
        }
        let mut skipped = 0;
        while let Some(b'\r' | b'\n') = separators.peek() {
            if separators.next() == Some(b'\r') {
                separators.next_if_eq(&b'\n');
            }
            skipped += 1;
        }
        ensure!(
            rows.len() + skipped < MAX_ROWS,
            "too many provider holdings rows"
        );
        rows.extend((0..skipped).map(|_| Vec::new()));
        rows.push(
            record
                .iter()
                .map(|field| Cell::Text(field.to_owned()))
                .collect(),
        );
    }
    Ok(rows)
}

fn spreadsheet_rows(text: &str) -> Result<Vec<Vec<Cell>>> {
    ensure!(
        !XML_DECLARATION.is_match(text),
        "unsupported iShares XML entity declaration"
    );
    let mut sheets = HOLDINGS_SHEET.find_iter(text);
    let sheet = sheets
        .next()
        .context("expected exactly one iShares Holdings worksheet")?;
    ensure!(
        sheets.next().is_none(),
        "expected exactly one iShares Holdings worksheet"
    );
    let isolated = format!(
        "<ss:Workbook xmlns:ss=\"urn:schemas-microsoft-com:office:spreadsheet\">{}</ss:Workbook>",
        sheet.as_str()
    );
    let workbook =
        xml::parse(isolated.as_bytes()).context("malformed iShares Holdings worksheet")?;
    let table = workbook.one("ss:Worksheet")?.one("ss:Table")?;
    let mut rows = Vec::new();
    for row in table.named("ss:Row") {
        ensure!(rows.len() < MAX_ROWS, "too many iShares holdings rows");
        let mut values = Vec::new();
        for cell in row.named("ss:Cell") {
            ensure!(
                !cell.attributes.contains_key("ss:Formula"),
                "formulas are unsupported in iShares holdings"
            );
            let index = cell
                .attributes
                .get("ss:Index")
                .map(|index| index.parse::<usize>())
                .transpose()?
                .unwrap_or(values.len() + 1);
            let merged = cell
                .attributes
                .get("ss:MergeAcross")
                .map(|width| width.parse::<usize>())
                .transpose()?
                .unwrap_or(0);
            ensure!(
                values.len() < index && index <= 64 && merged <= 64 - index,
                "invalid iShares cell index or merge"
            );
            values.resize_with(index - 1, Cell::empty);
            let mut data = cell.named("ss:Data");
            let value = if let Some(data) = data.next() {
                let mut value = String::new();
                data.inner_text(&mut value);
                let value = value.trim().to_owned();
                match data.get("ss:Type") {
                    "String" => Cell::Text(value),
                    "Number" => {
                        ensure!(
                            SHEET_NUMBER.is_match(&value),
                            "invalid iShares numeric cell"
                        );
                        Cell::Numeric { decimal: value }
                    }
                    _ => bail!("unsupported iShares cell type"),
                }
            } else {
                Cell::empty()
            };
            ensure!(data.next().is_none(), "multiple values in an iShares cell");
            values.push(value);
            values.resize_with(index + merged, Cell::empty);
        }
        rows.push(values);
    }
    Ok(rows)
}

fn header(row: &[Cell], required: &[&str], provider: &str) -> Result<Vec<String>> {
    let names = row
        .iter()
        .map(|cell| {
            cell.text()
                .map(str::to_owned)
                .context("numeric provider column name")
        })
        .collect::<Result<Vec<_>>>()?;
    let columns: BTreeSet<_> = names.iter().map(String::as_str).collect();
    ensure!(
        columns.len() == names.len() && required.iter().all(|field| columns.contains(field)),
        "invalid {provider} holdings columns"
    );
    Ok(names)
}

/// iShares CSV and SpreadsheetML layouts, with date and column validation.
pub fn ishares(raw: &[u8]) -> Result<HoldingsTable> {
    let text = decode(raw)?;
    let mut rows = if text.trim_start().starts_with('<') {
        spreadsheet_rows(text)?
    } else {
        csv_rows(text)?
    };
    for row in &mut rows {
        if row.first().and_then(Cell::text) == Some("Issuer Ticker")
            && row.get(1).and_then(Cell::text) == Some("Name")
        {
            row[0] = Cell::Text("Ticker".to_owned());
            for cell in &mut row[1..] {
                if cell.text() == Some("Nominal") {
                    *cell = Cell::Text("Quantity".to_owned());
                }
            }
        }
    }
    let headers: Vec<_> = rows
        .iter()
        .enumerate()
        .filter(|(_, row)| {
            row.first().and_then(Cell::text) == Some("Ticker")
                && row.get(1).and_then(Cell::text) == Some("Name")
        })
        .map(|(index, _)| index)
        .collect();
    ensure!(
        headers.len() == 1,
        "expected exactly one iShares holdings header"
    );
    let start = headers[0];
    let mut dates = rows[..start]
        .iter()
        .filter(|row| row.len() == 2 && row[0].text() == Some("Fund Holdings as of"));
    let date = dates
        .next()
        .and_then(|row| row[1].text())
        .context("expected exactly one iShares source date")?;
    ensure!(
        dates.next().is_none(),
        "expected exactly one iShares source date"
    );
    let as_of = source_date(date, "%b %d, %Y")
        .or_else(|_| source_date(date, "%d-%b-%Y"))
        .with_context(|| format!("unrecognized iShares source date: {date}"))?;
    let names = header(
        &rows[start],
        &["Ticker", "Name", "Asset Class", "Weight (%)", "Location"],
        "iShares",
    )?;
    let fund_names: Vec<_> = rows
        .iter()
        .take(8)
        .filter(|row| row.len() == 1)
        .filter_map(|row| row[0].text())
        .filter(|name| name.starts_with("iShares "))
        .collect();
    let fund_name = match fund_names.as_slice() {
        [name] => Some((*name).to_owned()),
        _ => None,
    };
    let mut records = Vec::new();
    let mut ended = false;
    for row in rows.into_iter().skip(start + 1) {
        if row.iter().all(Cell::blank) {
            ended = true;
            continue;
        }
        if ended {
            ensure!(
                row.iter().filter(|cell| !cell.blank()).count() <= 1,
                "iShares holdings rows continue after the table ended"
            );
            continue;
        }
        ensure!(row.len() == names.len(), "incomplete iShares holdings row");
        let record: BTreeMap<_, _> = names.iter().cloned().zip(row).collect();
        ensure!(
            record["Asset Class"]
                .text()
                .is_some_and(|value| !value.is_empty()),
            "missing iShares asset class"
        );
        records.push(record);
    }
    Ok(HoldingsTable {
        as_of,
        source_sha256: sha256(raw),
        fund_name,
        records,
    })
}

/// Schwab holdings CSV, including official exports with a disclaimer footer.
pub fn schwab(raw: &[u8]) -> Result<HoldingsTable> {
    let rows = csv_rows(decode(raw)?)?;
    let mut rows = rows.into_iter();
    let names = header(
        &rows.next().unwrap_or_default(),
        &[
            "As-Of-Date",
            "Symbol",
            "Name",
            "Percent of Assets",
            "Country",
            "Sector",
        ],
        "Schwab",
    )?;
    let mut dates = BTreeSet::new();
    let mut records = Vec::new();
    let mut separated = false;
    let mut footer = false;
    for row in rows {
        if row.iter().all(Cell::blank) {
            separated = true;
            continue;
        }
        if separated
            && row.len() == 1
            && row[0]
                .text()
                .is_some_and(|text| !DATE_PREFIX.is_match(text))
        {
            footer = true;
            continue;
        }
        ensure!(
            !footer && row.len() == names.len(),
            "malformed Schwab holdings row or footer boundary"
        );
        let record: BTreeMap<_, _> = names.iter().cloned().zip(row).collect();
        dates.insert(source_date(
            record["As-Of-Date"]
                .text()
                .context("missing Schwab holdings date")?,
            "%Y-%m-%d",
        )?);
        records.push(record);
        separated = false;
    }
    ensure!(
        dates.len() == 1,
        "Schwab holdings must have exactly one source date"
    );
    Ok(HoldingsTable {
        as_of: dates.pop_first().context("missing Schwab source date")?,
        source_sha256: sha256(raw),
        fund_name: None,
        records,
    })
}

// Borrowing raw field values retains provider decimal lexemes without changing
// the shared JSON feature set or rounding any number through binary floats.
pub(crate) type Object<'a> = BTreeMap<String, &'a RawValue>;

pub(crate) fn field<'a>(object: &Object<'a>, name: &str) -> Result<&'a RawValue> {
    object
        .get(name)
        .copied()
        .with_context(|| format!("missing Vanguard {name}"))
}

pub(crate) fn text(object: &Object<'_>, name: &str) -> Result<String> {
    serde_json::from_str(field(object, name)?.get())
        .with_context(|| format!("invalid Vanguard {name}"))
}

pub(crate) fn objects<'a>(object: &Object<'a>, name: &str) -> Result<Vec<Object<'a>>> {
    serde_json::from_str(field(object, name)?.get())
        .with_context(|| format!("invalid Vanguard {name}"))
}

fn fields(record: Object<'_>) -> Result<BTreeMap<String, Cell>> {
    const USED: &[&str] = &[
        "securityLongDescription",
        "longName",
        "holdingName",
        "ticker",
        "cusip",
        "sedol",
        "country",
        "figi",
        "isin",
        "exchange",
        "currency",
        "marketValue",
        "marketValueBaseCurrency",
        "marketValuePercentage",
        "percentWeight",
        "percentOfFunds",
    ];
    record
        .into_iter()
        .filter(|(name, _)| USED.contains(&name.as_str()))
        .map(|(name, raw)| {
            let value = raw.get();
            let cell = match value.as_bytes().first() {
                Some(b'"') => Cell::Text(serde_json::from_str(value)?),
                Some(b'-' | b'0'..=b'9') => Cell::Numeric {
                    decimal: value.to_owned(),
                },
                _ if value == "null" => Cell::empty(),
                _ if matches!(name.as_str(), "marketValue" | "marketValueBaseCurrency") => {
                    bail!("invalid reported equity market value")
                }
                _ => bail!("invalid Vanguard constituent metadata: {name} must be text or null"),
            };
            Ok((name, cell))
        })
        .collect()
}

#[derive(Debug, Serialize)]
pub struct VanguardHoldings {
    pub as_of: NaiveDate,
    pub source_sha256: String,
    pub layout: &'static str,
    pub equity: Records,
    pub categories: BTreeMap<&'static str, Records>,
}

/// Vanguard's holdings API documents and complete single-date stock pages.
pub fn vanguard(raw: &[u8]) -> Result<VanguardHoldings> {
    let input: Object<'_> = serde_json::from_str(decode(raw)?)?;
    let (as_of, layout, equity, supplemental) = if let Some(details) = input.get("holdingDetails") {
        let details = serde_json::from_str::<Object<'_>>(details.get())?;
        let as_of = source_date(&text(&details, "asOfDate")?, "%m/%d/%Y")?;
        let equity = objects(&details, "equityHoldings")?;
        (
            as_of,
            "holdingDetails",
            equity,
            Some((
                details,
                &[
                    ("shortTermReservesHoldings", "short_term_reserves"),
                    ("derivativeHoldings", "derivatives"),
                ][..],
            )),
        )
    } else if let Some(fund) = input
        .get("fund")
        .and_then(|fund| serde_json::from_str::<Object<'_>>(fund.get()).ok())
        .filter(|fund| fund.contains_key("entity"))
    {
        let equity = objects(&fund, "entity")?;
        let size: usize = serde_json::from_str(field(&input, "size")?.get())?;
        ensure!(size == equity.len(), "Vanguard holdings page is incomplete");
        let date = text(&input, "asOfDate")?;
        for row in &equity {
            ensure!(
                text(row, "asOfDate")? == date,
                "Vanguard holdings page must have exactly one source date"
            );
            ensure!(
                text(row, "type")? == "portfolioHolding",
                "unsupported Vanguard holdings entity"
            );
        }
        let prefix = date.get(..10).context("invalid Vanguard asOfDate")?;
        (source_date(prefix, "%Y-%m-%d")?, "stockPage", equity, None)
    } else {
        let date = text(&input, "latestEffectiveDate")?;
        let holdings = serde_json::from_str::<Object<'_>>(field(&input, &date)?.get())?;
        let equity = objects(&holdings, "equity")?;
        (
            source_date(&date, "%Y-%m-%d")?,
            "effectiveDate",
            equity,
            Some((
                holdings,
                &[
                    ("fixedIncome", "fixed_income"),
                    ("shortTermReserves", "short_term_reserves"),
                    ("derivatives", "derivatives"),
                ][..],
            )),
        )
    };
    ensure!(equity.len() <= MAX_ROWS, "too many Vanguard holdings rows");
    let equity = equity.into_iter().map(fields).collect::<Result<_>>()?;
    let mut categories = BTreeMap::new();
    if let Some((details, names)) = supplemental {
        for &(name, category) in names {
            if details.contains_key(name) {
                let records = objects(&details, name)?;
                ensure!(records.len() <= MAX_ROWS, "too many Vanguard category rows");
                categories.insert(
                    category,
                    records.into_iter().map(fields).collect::<Result<_>>()?,
                );
            }
        }
    }
    Ok(VanguardHoldings {
        as_of,
        source_sha256: sha256(raw),
        layout,
        equity,
        categories,
    })
}

/// A source's calendar date. The four-digit years 0001 to 9999 are the ones
/// its ISO text can carry to every reader.
fn source_date(text: &str, format: &str) -> Result<NaiveDate> {
    let date = NaiveDate::parse_from_str(text, format)?;
    ensure!(
        (1..=9999).contains(&date.year()),
        "source date outside years 1 to 9999: {text}"
    );
    Ok(date)
}

#[cfg(test)]
mod source_date_tests {
    use super::source_date;

    #[test]
    fn a_source_date_keeps_a_four_digit_year() {
        assert_eq!(
            source_date("Oct 02, 2026", "%b %d, %Y")
                .unwrap()
                .to_string(),
            "2026-10-02"
        );
        assert!(source_date("Oct 02,0", "%b %d, %Y").is_err());
        assert!(source_date("0000-10-02", "%Y-%m-%d").is_err());
        assert!(source_date("10/02/12026", "%m/%d/%Y").is_err());
    }
}

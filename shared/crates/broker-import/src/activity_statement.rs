//! Replay schema 1 evidence from a detailed IBKR activity CSV and prior positions.

mod bundle;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use chrono::{Datelike, NaiveDate};
use csv::StringRecord;
use num_bigint::BigUint;
use rust_decimal::Decimal;
use serde_json::{Value, json};

use crate::flex::{
    CASH_HEADER, META, NormalizedReport, POSITION_HEADER, Rows, TRADE_HEADER, add, money,
    source_amount, sub, sum, tax_character,
};

pub use bundle::{verify_bundle, write_bundle};

const PERIOD: &str = "Statement";
const CASH: &str = "Cash Report";
const OPEN: &str = "Open Positions";
const TRADES: &str = "Trades";
const SUMMARY: &str = "Realized & Unrealized Performance Summary";
const TOLERANCE: Decimal = Decimal::from_parts(1, 0, 0, false, 4);
const CENT: Decimal = Decimal::from_parts(1, 0, 0, false, 2);
const HALF_CENT: Decimal = Decimal::from_parts(5, 0, 0, false, 3);

fn broker_records(text: &str) -> csv::StringRecordsIntoIter<&[u8]> {
    csv::ReaderBuilder::new()
        .flexible(true)
        .has_headers(false)
        .from_reader(text.as_bytes())
        .into_records()
}

fn statement_text(raw: &[u8]) -> Result<String> {
    let source = std::str::from_utf8(raw)?;
    Ok(source
        .strip_prefix('\u{feff}')
        .unwrap_or(source)
        .replace("\r\n", "\n")
        .replace('\r', "\n"))
}

fn prefix(row: &StringRecord, fields: &[&str]) -> bool {
    fields
        .iter()
        .enumerate()
        .all(|(i, s)| row.get(i) == Some(s))
}

fn data<'a>(
    rows: &'a [(usize, StringRecord)],
    section: &'a str,
) -> impl Iterator<Item = (usize, &'a StringRecord)> {
    rows.iter()
        .filter(move |(_, row)| prefix(row, &[section, "Data"]))
        .map(|(line, row)| (*line, row))
}

fn cell(row: &StringRecord, index: usize) -> Result<&str> {
    row.get(index).with_context(|| {
        format!(
            "truncated statement row in {} at field {}",
            &row[0],
            index + 1
        )
    })
}

fn number(text: &str) -> Result<Decimal> {
    if text.is_empty() {
        return Ok(Decimal::ZERO);
    }
    source_amount(&text.replace(',', ""))
}

fn amount(row: &StringRecord, index: usize) -> Result<Decimal> {
    number(cell(row, index)?)
}

fn iso_day(text: &str) -> Result<NaiveDate> {
    let format = match text.len() {
        8 => "%Y%m%d",
        _ => "%Y-%m-%d",
    };
    let date = NaiveDate::parse_from_str(text, format)?;
    ensure!(
        date.format(format).to_string() == text,
        "invalid broker date {text}"
    );
    Ok(date)
}

fn leading_day(text: &str) -> Result<NaiveDate> {
    iso_day(text.get(..10).unwrap_or(text))
}

fn stamp(day: NaiveDate) -> String {
    day.format("%Y%m%d").to_string()
}

fn statement_period(rows: &[(usize, StringRecord)]) -> Result<(NaiveDate, NaiveDate)> {
    const REQUIRED_HEADERS: &[(&str, &[&str])] = &[
        (
            OPEN,
            &[
                "DataDiscriminator",
                "Asset Category",
                "Currency",
                "Symbol",
                "Open",
                "Quantity",
                "Mult",
                "Cost Price",
                "Cost Basis",
                "Close Price",
                "Value",
                "Unrealized P/L",
                "Code",
            ],
        ),
        (
            TRADES,
            &[
                "DataDiscriminator",
                "Asset Category",
                "Currency",
                "Symbol",
                "Date/Time",
                "Exchange",
                "Quantity",
                "T. Price",
            ],
        ),
        (
            SUMMARY,
            &[
                "Asset Category",
                "Symbol",
                "Cost Adj.",
                "Realized S/T Profit",
                "Realized S/T Loss",
                "Realized L/T Profit",
                "Realized L/T Loss",
                "Realized Total",
            ],
        ),
    ];
    for &(section, expected) in REQUIRED_HEADERS {
        let mut headers = rows
            .iter()
            .filter(|(_, row)| prefix(row, &[section, "Header"]))
            .peekable();
        ensure!(
            headers.peek().is_some()
                && headers.all(|(_, row)| {
                    row.iter()
                        .skip(2)
                        .take(expected.len())
                        .eq(expected.iter().copied())
                }),
            "Missing/changed {section} header"
        );
    }

    let mut currency = None;
    for (_, row) in data(rows, "Account Information") {
        let key = cell(row, 2)?;
        let value = cell(row, 3)?;
        if key == "Base Currency" {
            currency = Some(value);
        }
    }
    ensure!(
        currency == Some("USD"),
        "Statement must explicitly report USD base currency"
    );
    let periods: Vec<_> = data(rows, PERIOD)
        .filter(|(_, row)| row.get(2) == Some("Period"))
        .collect();
    let [(_, row)] = periods.as_slice() else {
        bail!("Expected one statement period");
    };
    let (start, end) = cell(row, 3)?
        .split_once(" - ")
        .context("invalid statement period")?;
    let parse = |text: &str| NaiveDate::parse_from_str(text.trim(), "%B %d, %Y");
    let (start, end) = (parse(start)?, parse(end)?);
    ensure!(
        start.year() == end.year() && start.ordinal() == 1,
        "Expected January 1 through report date (YTD)"
    );
    Ok((start, end))
}

type CashReport<'a> = BTreeMap<&'a str, BTreeMap<&'a str, Decimal>>;

fn cash_report(rows: &[(usize, StringRecord)]) -> Result<CashReport<'_>> {
    let mut cash = CashReport::new();
    for (_, row) in data(rows, CASH) {
        let currency = match cell(row, 3)? {
            "Base Currency Summary" => "BASE_SUMMARY",
            currency => currency,
        };
        let values = cash.entry(currency).or_default();
        ensure!(
            values.insert(cell(row, 2)?, amount(row, 4)?).is_none(),
            "Duplicate cash report row"
        );
    }
    ensure!(
        cash.keys().copied().eq(["BASE_SUMMARY", "CAD", "USD"])
            && cash["CAD"]
                .get("Ending Cash")
                .is_some_and(|amount| !amount.is_zero()),
        "FX bridge requires exactly USD and nonzero CAD cash"
    );
    Ok(cash)
}

fn cash_amount(cash: &CashReport<'_>, currency: &str, key: &str) -> Result<Decimal> {
    cash[currency]
        .get(key)
        .copied()
        .with_context(|| format!("missing {currency} {key}"))
}

fn cash_fx(cash: &CashReport<'_>) -> Result<Decimal> {
    let numerator = sub(
        cash_amount(cash, "BASE_SUMMARY", "Ending Cash")?,
        cash_amount(cash, "USD", "Ending Cash")?,
    )?;
    let denominator = cash_amount(cash, "CAD", "Ending Cash")?;
    ensure!(
        !numerator.is_zero() && numerator.is_sign_negative() == denominator.is_sign_negative(),
        "Implausible implied CAD/USD cash-report rate"
    );
    let ten = BigUint::from(10_u8);
    let dividend =
        BigUint::from(numerator.mantissa().unsigned_abs()) * ten.pow(denominator.scale());
    let divisor = BigUint::from(denominator.mantissa().unsigned_abs()) * ten.pow(numerator.scale());
    // Version 1 receipts used 28 significant digits, rounded half to even.
    let mut scale = if dividend < divisor { 28 } else { 27 };
    let scaled = dividend * ten.pow(scale);
    let mut quotient = &scaled / &divisor;
    let remainder = &scaled % &divisor;
    if remainder == BigUint::ZERO {
        let preferred_scale = numerator.scale().saturating_sub(denominator.scale());
        while scale > preferred_scale && &quotient % 10_u8 == BigUint::ZERO {
            quotient /= 10_u8;
            scale -= 1;
        }
    } else {
        let twice = remainder * 2_u8;
        if twice > divisor || (twice == divisor && &quotient % 2_u8 != BigUint::ZERO) {
            quotient += 1_u8;
        }
    }
    // A very small ratio can round to zero, and an excessive ratio can exceed
    // the Decimal representation. Both are rejected as unsupported evidence.
    let fx = i128::try_from(quotient)
        .ok()
        .and_then(|value| Decimal::try_from_i128_with_scale(value, scale).ok())
        .context("Implausible implied CAD/USD cash-report rate")?;
    ensure!(
        Decimal::new(5, 1) < fx && fx < Decimal::new(11, 1),
        "Implausible implied CAD/USD cash-report rate"
    );
    Ok(fx)
}

/// Read positive stock lots from a Flex-shaped positions export in source order.
pub fn previous_lots(raw: &[u8]) -> Result<Vec<BTreeMap<String, String>>> {
    let source = statement_text(raw)?;
    let mut header = StringRecord::new();
    let mut lots = Vec::new();
    for row in broker_records(&source) {
        let row = row?;
        if matches!(row.get(0), Some("Symbol" | "CurrencyPrimary" | "Date/Time")) {
            header = row;
            continue;
        }
        let fields: BTreeMap<_, _> = header.iter().zip(row.iter()).collect();
        if fields.get("AssetClass") == Some(&"STK")
            && number(
                fields
                    .get("Quantity")
                    .context("missing prior lot quantity")?,
            )? > Decimal::ZERO
        {
            lots.push(
                fields
                    .into_iter()
                    .map(|(key, value)| (key.to_owned(), value.to_owned()))
                    .collect(),
            );
        }
    }
    Ok(lots)
}

fn write_positions(
    rows: &[(usize, StringRecord)],
    prior: &[u8],
    end: NaiveDate,
    cash: &CashReport<'_>,
    fx: Decimal,
    meta: &[&str],
) -> Result<Vec<u8>> {
    let mut output = Rows::new();
    output.record(CASH_HEADER)?;
    for currency in ["BASE_SUMMARY", "CAD", "USD"] {
        let ending = money(cash_amount(cash, currency, "Ending Cash")?);
        let settled = money(cash_amount(cash, currency, "Ending Settled Cash")?);
        output.record([currency, &ending, "", "", "USD", meta[2], &settled])?;
    }
    output.with_meta(POSITION_HEADER, META, &["BrokerTaxCharacter"])?;

    let priors = previous_lots(prior)?;
    let current: Vec<_> = data(rows, OPEN)
        .filter_map(|(_, row)| (row.get(2) == Some("Lot")).then_some(row))
        .collect();
    ensure!(
        priors.len() == current.len() && !current.is_empty(),
        "Changed lot inventory: reconcile holding dates and CAD basis before importing"
    );
    for (i, (row, old)) in current.iter().zip(&priors).enumerate() {
        ensure!(
            row.get(3) == Some("Stocks") && row.get(4) == Some("USD"),
            "Unsupported non-USD-stock position"
        );
        let prior_field = |field: &str| {
            old.get(field)
                .map(String::as_str)
                .with_context(|| format!("missing {field} at prior lot {i}"))
        };
        let opened = prior_field("OpenDateTime")?;
        ensure!(
            cell(row, 5)? == prior_field("Symbol")?
                && amount(row, 7)? == number(prior_field("Quantity")?)?
                && amount(row, 10)? == number(prior_field("CostBasisMoney")?)?
                && stamp(leading_day(cell(row, 6)?)?) == opened.get(..8).unwrap_or(opened),
            "Changed lot identity at row {i}: reconcile holding dates and CAD basis"
        );
        let holding = prior_field("HoldingPeriodDateTime")?;
        ensure!(
            !holding.is_empty(),
            "Missing adjusted holding date at prior lot {i}"
        );
        let date = iso_day(holding.get(..8).unwrap_or(holding))?;
        let year = date.year() + 1;
        let anniversary = date
            .with_year(year)
            .or_else(|| NaiveDate::from_ymd_opt(year, 2, 28))
            .context("invalid carried holding date")?;
        let character = tax_character(cell(row, 14)?)?;
        ensure!(
            (if end > anniversary { "LT" } else { "ST" }) == character,
            "Broker character conflicts with carried holding date at lot {i}"
        );
        output.with_meta(
            &[
                cell(row, 5)?,
                cell(row, 7)?,
                cell(row, 11)?,
                cell(row, 12)?,
                cell(row, 10)?,
                cell(row, 13)?,
                opened,
                "STK",
                holding,
            ],
            meta,
            &[character],
        )?;
    }

    for (_, summary) in data(rows, OPEN).filter(|(_, row)| row.get(2) == Some("Summary")) {
        let symbol = cell(summary, 5)?;
        let children: Vec<_> = current
            .iter()
            .filter(|row| row.get(5) == Some(symbol))
            .collect();
        ensure!(
            !children.is_empty(),
            "Open position summary has no corresponding lots"
        );
        for index in [7, 10, 12] {
            let total = children
                .iter()
                .try_fold(Decimal::ZERO, |total, row| add(total, amount(row, index)?))?;
            ensure!(
                sub(total, amount(summary, index)?)?.abs() <= CENT,
                "Open lot quantities/costs/values disagree with position summary"
            );
        }
    }

    output.record(["Date/Time", "FromCurrency", "ToCurrency", "Rate"])?;
    output.record([meta[2], "CAD", "USD", &money(fx)])?;
    output.finish()
}

type Gains<'a> = BTreeMap<&'a str, [Decimal; 2]>;

struct Summary<'a> {
    stocks: Gains<'a>,
    reported: [Decimal; 2],
    forex: Decimal,
}

fn summary(rows: &[(usize, StringRecord)]) -> Result<Summary<'_>> {
    let mut stocks = Gains::new();
    let mut reported = None;
    let mut forex = Decimal::ZERO;
    let mut asset = "";
    for (line, row) in data(rows, SUMMARY) {
        let category = cell(row, 2)?;
        match category {
            "Total" if asset == "Stocks" => {
                reported = Some([
                    add(amount(row, 5)?, amount(row, 6)?)?,
                    add(amount(row, 7)?, amount(row, 8)?)?,
                ]);
            }
            "Total" | "Total (All Assets)" => {}
            "Stocks" | "Forex" => {
                asset = category;
                let symbol = cell(row, 3)?;
                if category == "Stocks" {
                    let st = add(amount(row, 5)?, amount(row, 6)?)?;
                    let lt = add(amount(row, 7)?, amount(row, 8)?)?;
                    ensure!(
                        sub(add(st, lt)?, amount(row, 9)?)?.abs() <= TOLERANCE,
                        "Summary components disagree at row {line}"
                    );
                    if symbol.starts_with("Total") {
                        reported = Some([st, lt]);
                    } else {
                        ensure!(
                            stocks.insert(symbol, [st, lt]).is_none(),
                            "Duplicate summary symbol"
                        );
                    }
                } else if !symbol.starts_with("Total") {
                    forex = add(forex, amount(row, 9)?)?;
                }
            }
            _ => bail!("Unsupported realized asset category"),
        }
    }
    let reported = reported.context("Missing stock realized summary")?;
    ensure!(!stocks.is_empty(), "Missing stock realized summary");
    for (i, reported) in reported.into_iter().enumerate() {
        ensure!(
            sub(sum(stocks.values().map(|amounts| amounts[i]))?, reported)?.abs() <= TOLERANCE,
            "Stock summary total disagrees with symbol rows"
        );
    }
    Ok(Summary {
        stocks,
        reported,
        forex,
    })
}

struct Execution<'a> {
    line: usize,
    symbol: &'a str,
    date: NaiveDate,
    direction: &'static str,
    quantity: Decimal,
    pnl: Decimal,
    lots: Vec<(Decimal, Decimal)>,
    wash: Vec<Decimal>,
}

fn execution<'a>(
    line: usize,
    row: &'a StringRecord,
    start: NaiveDate,
    end: NaiveDate,
) -> Result<Execution<'a>> {
    let mut codes = cell(row, 16)?.split(';');
    let date = leading_day(cell(row, 6)?)?;
    let direction = match (
        codes.clone().any(|code| code == "O"),
        codes.any(|code| code == "C"),
    ) {
        (true, false) if (start..=end).contains(&date) => "O",
        (false, true) if (start..=end).contains(&date) => "C",
        _ => bail!("Unsupported trade direction/date at row {line}"),
    };
    Ok(Execution {
        line,
        symbol: cell(row, 5)?,
        date,
        direction,
        quantity: amount(row, 8)?.abs(),
        pnl: amount(row, 14)?,
        lots: Vec::new(),
        wash: Vec::new(),
    })
}

fn trade_rows<'a>(
    rows: &'a [(usize, StringRecord)],
    start: NaiveDate,
    end: NaiveDate,
    output: &mut Rows,
    meta: &[&str],
) -> Result<(Vec<Execution<'a>>, Gains<'a>)> {
    output.with_meta(
        TRADE_HEADER,
        META,
        &["RecordType", "TaxCharacter", "SourceRow"],
    )?;
    let mut groups = Vec::<Execution<'_>>::new();
    let mut totals = Gains::new();
    let mut parent = false;
    for (line, row) in data(rows, TRADES) {
        let asset = cell(row, 3)?;
        if asset == "Forex" {
            parent = false;
            continue;
        }
        ensure!(
            asset == "Stocks" && cell(row, 4)? == "USD",
            "Unsupported trade asset/currency"
        );
        let kind = cell(row, 2)?;
        let symbol = cell(row, 5)?;
        let source_row = line.to_string();
        match kind {
            "Order" => parent = false,
            "Trade" => {
                let trade = execution(line, row, start, end)?;
                output.with_meta(
                    &[
                        symbol,
                        &format!("statement-row-{line}"),
                        &stamp(trade.date),
                        &money(amount(row, 8)?),
                        &money(amount(row, 9)?),
                        &money(amount(row, 11)?),
                        &money(amount(row, 12)?),
                        "USD",
                        trade.direction,
                        &money(amount(row, 13)?),
                        &money(trade.pnl),
                        "",
                    ],
                    meta,
                    &[kind, "", &source_row],
                )?;
                groups.push(trade);
                parent = true;
            }
            "ClosedLot" | "ClosedLot*" | "WashSale" => {
                let trade = groups
                    .last_mut()
                    .filter(|trade| parent && trade.symbol == symbol)
                    .with_context(|| format!("Orphan lot/adjustment at row {line}"))?;
                let character = tax_character(cell(row, 16)?)?;
                let pnl = amount(row, 14)?;
                let quantity = amount(row, 8)?;
                let total = &mut totals.entry(symbol).or_insert([Decimal::ZERO; 2])
                    [usize::from(character == "LT")];
                *total = add(*total, pnl)?;
                let (direction, basis, opened) = if kind == "WashSale" {
                    trade.wash.push(pnl);
                    ("", String::new(), String::new())
                } else {
                    ensure!(
                        trade.direction == "C",
                        "Closed lot belongs to a non-closing trade"
                    );
                    trade.lots.push((quantity.abs(), pnl));
                    (
                        "C",
                        money(amount(row, 13)?),
                        stamp(leading_day(cell(row, 6)?)?),
                    )
                };
                output.with_meta(
                    &[
                        symbol,
                        "",
                        &stamp(trade.date),
                        &money(quantity),
                        "",
                        "",
                        "",
                        "USD",
                        direction,
                        &basis,
                        &money(pnl),
                        &opened,
                    ],
                    meta,
                    &[kind, character, &source_row],
                )?;
            }
            _ => bail!("Unsupported trade discriminator {kind}"),
        }
    }
    for trade in &groups {
        if trade.direction == "C" {
            let quantity = sum(trade.lots.iter().map(|(quantity, _)| *quantity))?;
            ensure!(
                sub(quantity, trade.quantity)?.abs() <= TOLERANCE,
                "Closed-lot quantities disagree at row {}",
                trade.line
            );
        }
        let detail = add(
            sum(trade.lots.iter().map(|(_, pnl)| *pnl))?,
            sum(trade.wash.iter().copied())?,
        )?;
        ensure!(
            sub(detail, trade.pnl)?.abs() <= TOLERANCE,
            "Lots plus explicit wash adjustments disagree at row {}",
            trade.line
        );
    }
    Ok((groups, totals))
}

fn reconcile_gains(
    summary: &Gains<'_>,
    totals: &Gains<'_>,
    groups: &[Execution<'_>],
) -> Result<Vec<Value>> {
    let mut supplemental = Vec::new();
    let traded: BTreeSet<_> = groups.iter().map(|group| group.symbol).collect();
    for symbol in summary
        .keys()
        .chain(totals.keys())
        .copied()
        .collect::<BTreeSet<_>>()
    {
        let reported = summary.get(symbol).copied().unwrap_or([Decimal::ZERO; 2]);
        let detailed = totals.get(symbol).copied().unwrap_or([Decimal::ZERO; 2]);
        if sub(reported[0], detailed[0])?.abs() > TOLERANCE
            || sub(reported[1], detailed[1])?.abs() > TOLERANCE
        {
            ensure!(
                !traded.contains(symbol),
                "Summary/detail tax character mismatch for {symbol}"
            );
            supplemental.push(json!({
                "symbol": symbol, "short_term": money(reported[0]), "long_term": money(reported[1]),
            }));
        }
    }
    Ok(supplemental)
}

fn dividends(
    rows: &[(usize, StringRecord)],
    start: NaiveDate,
    end: NaiveDate,
    output: &mut Rows,
    meta: &[&str],
) -> Result<Decimal> {
    output.with_meta(
        &["Symbol", "Date/Time", "Amount", "Description", "Type"],
        META,
        &["TaxCharacter"],
    )?;
    let mut total = Decimal::ZERO;
    for (_, row) in data(rows, "Dividends") {
        let currency = cell(row, 2)?;
        if currency == "Total" {
            continue;
        }
        ensure!(currency == "USD", "Unsupported dividend currency");
        let day = iso_day(cell(row, 3)?)?;
        ensure!(
            (start..=end).contains(&day),
            "Dividend date outside report period"
        );
        let description = cell(row, 4)?;
        let symbol = description.split('(').next().unwrap_or_default().trim();
        // IBKR "Ordinary Dividend" does not establish US qualified status.
        let character = if description.contains("(Unqualified Dividend)") {
            "ordinary"
        } else {
            "unknown"
        };
        total = add(total, amount(row, 5)?)?;
        output.with_meta(
            &[symbol, &stamp(day), cell(row, 5)?, description, "Dividends"],
            meta,
            &[character],
        )?;
    }
    Ok(total)
}

/// Normalize the CSV and carry over adjusted holding dates from the prior lot inventory.
pub fn normalize(source: &[u8], previous: &[u8]) -> Result<NormalizedReport> {
    let source = statement_text(source)?;
    let mut line = 0;
    let mut rows = Vec::new();
    for row in broker_records(&source) {
        let row = row?;
        let offset = usize::try_from(
            row.position()
                .context("missing statement row position")?
                .byte(),
        )?;
        // Python's CSV reader counted blank records, but neither reader counts a
        // quoted multiline field as multiple source rows.
        line += 1 + source.as_bytes()[offset..]
            .iter()
            .take_while(|byte| **byte == b'\n')
            .count();
        rows.push((line, row));
    }

    let (start, end) = statement_period(&rows)?;
    let report_date = stamp(end);
    let meta = ["USD", "USD", &report_date, "1"];
    let cash = cash_report(&rows)?;
    let fx = cash_fx(&cash)?;
    let positions = write_positions(&rows, previous, end, &cash, fx, &meta)?;
    let summary = summary(&rows)?;
    let mut realized = Rows::new();
    let (groups, totals) = trade_rows(&rows, start, end, &mut realized, &meta)?;
    let supplemental = reconcile_gains(&summary.stocks, &totals, &groups)?;
    let dividends = dividends(&rows, start, end, &mut realized, &meta)?;
    ensure!(
        sub(dividends, cash_amount(&cash, "USD", "Dividends")?)?.abs() <= HALF_CENT,
        "Dividend payments disagree with cash report"
    );
    let rendered_cash: BTreeMap<_, _> = cash
        .into_iter()
        .map(|(currency, values)| {
            (
                currency,
                values
                    .into_iter()
                    .map(|(key, value)| (key, money(value)))
                    .collect::<BTreeMap<_, _>>(),
            )
        })
        .collect();
    let audit = json!({
        "schema_version": 1, "report_date": end, "period_start": start, "base_currency": "USD",
        "sale_count": groups.iter().filter(|group| group.direction == "C").count(),
        "closed_lot_count": groups.iter().map(|group| group.lots.len()).sum::<usize>(),
        "first_trade": groups.iter().map(|group| group.date).min(),
        "last_trade": groups.iter().map(|group| group.date).max(),
        "lot_pnl": money(sum(groups.iter().flat_map(|group| group.lots.iter().map(|(_, pnl)| *pnl)))?),
        "wash_adjustments": money(sum(groups.iter().flat_map(|group| group.wash.iter().copied()))?),
        "trade_pnl": money(sum(groups.iter().map(|group| group.pnl))?),
        "detail_short_term": money(sum(totals.values().map(|amounts| amounts[0]))?),
        "detail_long_term": money(sum(totals.values().map(|amounts| amounts[1]))?),
        "reported_short_term": money(summary.reported[0]),
        "reported_long_term": money(summary.reported[1]),
        "summary_only": supplemental,
        "forex_pnl": money(summary.forex), "dividend_cash": money(dividends),
        "cash_report": rendered_cash, "cad_usd": money(fx),
        "fx_provenance": "Derived from (USD-equivalent ending cash minus native USD cash) / native CAD cash; exactly two currencies. Not a transaction-date tax FX rate.",
    });
    Ok(NormalizedReport {
        positions,
        realized: realized.finish()?,
        audit,
    })
}

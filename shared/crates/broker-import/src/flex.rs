//! Normalize one IBKR Activity Flex XML statement and verify its dated derivatives.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::Serialize;
use serde_json::{Value, json};

use crate::xml::{self, Element};
use crate::{decimal, report_day, sha256};

const VERSION: u32 = 2;
const PNL_TOLERANCE: Decimal = Decimal::from_parts(1, 0, 0, false, 4);
const CASH_TOLERANCE: Decimal = Decimal::from_parts(1, 0, 0, false, 2);
pub(crate) const CASH_HEADER: &[&str] = &[
    "CurrencyPrimary",
    "EndingCash",
    "EndingCashSecurities",
    "EndingCashCommodities",
    "BaseCurrency",
    "ReportDate",
    "SettledCash",
];
pub(crate) const POSITION_HEADER: &[&str] = &[
    "Symbol",
    "Quantity",
    "MarkPrice",
    "PositionValue",
    "CostBasisMoney",
    "FifoPnlUnrealized",
    "OpenDateTime",
    "AssetClass",
    "HoldingPeriodDateTime",
];
pub(crate) const TRADE_HEADER: &[&str] = &[
    "Symbol",
    "TradeID",
    "TradeDate",
    "Quantity",
    "TradePrice",
    "Proceeds",
    "IBCommission",
    "IBCommissionCurrency",
    "Open/CloseIndicator",
    "CostBasis",
    "FifoPnlRealized",
    "OpenDateTime",
];
pub(crate) const META: &[&str] = &[
    "CurrencyPrimary",
    "BaseCurrency",
    "ReportDate",
    "ActivitySchemaVersion",
];
const CASH_FIELDS: &[(&str, &str)] = &[
    ("Starting Cash", "startingCash"),
    ("Ending Cash", "endingCash"),
    ("Ending Settled Cash", "endingSettledCash"),
    ("Dividends", "dividends"),
    ("Broker Interest Paid and Received", "brokerInterest"),
    ("Payment In Lieu", "paymentInLieu"),
    ("Withholding Tax", "withholdingTax"),
    ("Deposits/Withdrawals", "depositWithdrawals"),
];
const RECONCILED_PAYMENTS: &[(&str, &str)] = &[
    ("Dividends", "Dividends"),
    (
        "Broker Interest Paid and Received",
        "Broker Interest Received",
    ),
    ("Withholding Tax", "Withholding Tax"),
    ("Deposits/Withdrawals", "Deposits/Withdrawals"),
    ("Payment In Lieu", "Payment In Lieu Of Dividends"),
];

#[derive(Debug)]
pub struct NormalizedReport {
    pub positions: Vec<u8>,
    pub realized: Vec<u8>,
    pub audit: Value,
}

pub(crate) struct Rows(csv::Writer<Vec<u8>>);

impl Rows {
    pub(crate) fn new() -> Self {
        Self(
            csv::WriterBuilder::new()
                .flexible(true)
                .from_writer(Vec::new()),
        )
    }

    pub(crate) fn record(
        &mut self,
        values: impl IntoIterator<Item = impl AsRef<[u8]>>,
    ) -> Result<()> {
        self.0.write_record(values)?;
        Ok(())
    }

    pub(crate) fn with_meta(&mut self, row: &[&str], meta: &[&str], tail: &[&str]) -> Result<()> {
        self.record(row.iter().chain(meta).chain(tail))
    }

    pub(crate) fn finish(self) -> Result<Vec<u8>> {
        Ok(self.0.into_inner()?)
    }
}

pub(crate) fn add(left: Decimal, right: Decimal) -> Result<Decimal> {
    let mut total = left
        .checked_add(right)
        .context("broker decimal sum overflow")?;
    if total.is_zero() {
        total.set_scale(left.scale().max(right.scale()))?;
        total.set_sign_negative(
            left.is_zero()
                && right.is_zero()
                && left.is_sign_negative()
                && right.is_sign_negative(),
        );
    }
    Ok(total)
}

pub(crate) fn sub(left: Decimal, right: Decimal) -> Result<Decimal> {
    add(left, -right)
}

pub(crate) fn money(amount: Decimal) -> String {
    let coefficient = amount.mantissa().unsigned_abs().to_string();
    let exponent = -i64::from(amount.scale()) + coefficient.len() as i64 - 1;
    if exponent >= -6 {
        return amount.to_string();
    }
    let sign = if amount.is_sign_negative() { "-" } else { "" };
    let (leading, trailing) = coefficient.split_at(1);
    if trailing.is_empty() {
        format!("{sign}{leading}E{exponent}")
    } else {
        format!("{sign}{leading}.{trailing}E{exponent}")
    }
}

pub(crate) fn mul(left: Decimal, right: Decimal) -> Result<Decimal> {
    left.checked_mul(right)
        .context("broker decimal product overflow")
}

pub(crate) fn sum(values: impl IntoIterator<Item = Decimal>) -> Result<Decimal> {
    values.into_iter().try_fold(Decimal::ZERO, add)
}

fn amount(row: &Element, field: &str) -> Result<Decimal> {
    source_amount(row.need(field)?).with_context(|| format!("{}: invalid {field}", row.name))
}

// The retained CSVs preserve the sign and scale of source zeros. Decimal
// parsing can discard the sign, changing receipt bytes despite equal values.
pub(crate) fn source_amount(text: &str) -> Result<Decimal> {
    let mut value = decimal(text)?;
    if value.is_zero() {
        value.set_sign_negative(text.trim_start().starts_with('-'));
    }
    Ok(value)
}

#[test]
fn signed_zeros_survive_source_rendering_but_sum_normally() {
    for text in ["0", "-0", "0.00", "-0.00"] {
        let n = source_amount(text).unwrap();
        assert_eq!(money(n), text);
        assert_eq!(
            money(add(Decimal::ZERO, n).unwrap()),
            text.trim_start_matches('-')
        );
    }
}

pub(crate) fn tax_character(notes: &str) -> Result<&'static str> {
    let mut codes = notes.split(';');
    let st = codes.clone().any(|code| code == "ST");
    let lt = codes.any(|code| code == "LT");
    match (st, lt) {
        (true, false) => Ok("ST"),
        (false, true) => Ok("LT"),
        _ => bail!("lot/wash adjustment requires explicit broker ST/LT character"),
    }
}

fn statement(root: &Element) -> Result<&Element> {
    ensure!(
        root.name == "FlexQueryResponse" && root.get("type") == "AF",
        "expected an Activity Flex statement"
    );
    ensure!(
        !root.attributes.contains_key("xmlns"),
        "unsupported Flex XML namespace"
    );
    root.one("FlexStatements")?.one("FlexStatement")
}

type CashReport<'a> = BTreeMap<&'a str, BTreeMap<&'static str, Decimal>>;
type TaxTotals<'a> = BTreeMap<&'a str, [Decimal; 2]>;

fn cash_report<'a>(
    cash_rows: &'a Element,
    rates: &Element,
    start: NaiveDate,
    end: NaiveDate,
) -> Result<(CashReport<'a>, Decimal)> {
    let mut cash = BTreeMap::new();
    for row in cash_rows.children() {
        let currency = row.need("currency")?;
        ensure!(
            !cash.contains_key(currency)
                && report_day(row.need("fromDate")?)? == start
                && report_day(row.need("toDate")?)? == end,
            "duplicate or misdated cash report"
        );
        let values = CASH_FIELDS
            .iter()
            .map(|(name, attr)| Ok((*name, amount(row, attr)?)))
            .collect::<Result<BTreeMap<_, _>>>()?;
        cash.insert(currency, values);
    }
    ensure!(
        cash.contains_key("USD")
            && cash.contains_key("BASE_SUMMARY")
            && cash
                .keys()
                .all(|currency| matches!(*currency, "USD" | "CAD" | "BASE_SUMMARY")),
        "supported cash currencies are USD and CAD, with a base summary"
    );
    let mut seen_rates = BTreeSet::new();
    let mut fx = None;
    for row in rates.children() {
        let when = report_day(row.need("reportDate")?)?;
        let from = row.need("fromCurrency")?;
        let to = row.need("toCurrency")?;
        let rate = amount(row, "rate")?;
        ensure!(
            (start..=end).contains(&when)
                && rate > Decimal::ZERO
                && seen_rates.insert((when, from, to)),
            "invalid or duplicate FX rate"
        );
        if (when, from, to) == (end, "CAD", "USD") {
            fx = Some(rate);
        }
    }
    let fx = fx.context("report-end CAD/USD conversion rate is missing")?;
    let cad = cash
        .get("CAD")
        .map_or(Decimal::ZERO, |values| values["Ending Cash"]);
    let native = add(cash["USD"]["Ending Cash"], mul(cad, fx)?)?;
    ensure!(
        sub(native, cash["BASE_SUMMARY"]["Ending Cash"])?.abs() <= CASH_TOLERANCE,
        "native cash does not reconcile to base cash at report FX"
    );
    Ok((cash, fx))
}

fn positions(
    open_positions: &Element,
    end: NaiveDate,
    cash: &CashReport<'_>,
    fx: Decimal,
    stamp: &str,
    meta: &[&str],
) -> Result<(Vec<u8>, usize)> {
    let mut output = Rows::new();
    output.record(CASH_HEADER)?;
    for (&currency, values) in cash {
        output.record([
            currency,
            &money(values["Ending Cash"]),
            "",
            "",
            "USD",
            stamp,
            &money(values["Ending Settled Cash"]),
        ])?;
    }
    output.with_meta(
        POSITION_HEADER,
        META,
        &["OriginatingTransactionID", "OriginatingOrderID"],
    )?;
    let mut count = 0;
    for row in open_positions.children() {
        ensure!(
            row.name == "OpenPosition"
                && row.need("levelOfDetail")? == "LOT"
                && row.need("assetCategory")? == "STK"
                && row.need("currency")? == "USD",
            "expected USD stock/ETF positions at LOT detail"
        );
        ensure!(
            report_day(row.need("reportDate")?)? == end,
            "position report date differs from statement end"
        );
        let acquired = row.need("openDateTime")?;
        let held = row.need("holdingPeriodDateTime")?;
        ensure!(
            report_day(acquired)? <= end && report_day(held)? <= end,
            "position acquisition/holding date after report end"
        );
        let qty = amount(row, "position")?;
        let price = amount(row, "markPrice")?;
        let value = amount(row, "positionValue")?;
        let cost = amount(row, "costBasisMoney")?;
        let pnl = amount(row, "fifoPnlUnrealized")?;
        ensure!(
            qty > Decimal::ZERO
                && price > Decimal::ZERO
                && cost >= Decimal::ZERO
                && sub(mul(qty, price)?, value)?.abs() <= CASH_TOLERANCE
                && sub(sub(value, cost)?, pnl)?.abs() <= CASH_TOLERANCE,
            "invalid long-only position or quantity/value mismatch"
        );
        output.with_meta(
            &[
                row.need("symbol")?,
                &money(qty),
                &money(price),
                &money(value),
                &money(cost),
                &money(pnl),
                acquired,
                "STK",
                held,
            ],
            meta,
            &[
                row.get("originatingTransactionID"),
                row.get("originatingOrderID"),
            ],
        )?;
        count += 1;
    }
    ensure!(count > 0, "open-position lots are missing");
    output.record(["Date/Time", "FromCurrency", "ToCurrency", "Rate"])?;
    output.record([stamp, "CAD", "USD", &money(fx)])?;
    Ok((output.finish()?, count))
}

#[derive(Default)]
struct Execution<'a> {
    symbol: &'a str,
    date: &'a str,
    direction: &'a str,
    quantity: Decimal,
    pnl: Decimal,
    closed_count: usize,
    closed_quantity: Decimal,
    closed_pnl: Decimal,
    wash: Decimal,
}

fn trades<'a>(
    section: &'a Element,
    start: NaiveDate,
    end: NaiveDate,
    meta: &[&str],
    output: &mut Rows,
) -> Result<(Vec<Execution<'a>>, TaxTotals<'a>)> {
    output.with_meta(
        TRADE_HEADER,
        META,
        &[
            "RecordType",
            "TaxCharacter",
            "SourceRow",
            "HoldingPeriodDateTime",
        ],
    )?;
    let mut executions = Vec::<Execution<'_>>::new();
    let mut current = None;
    let mut identifiers = BTreeSet::new();
    let mut totals: TaxTotals<'_> = BTreeMap::new();
    for (index, row) in section.children().enumerate() {
        let source_row = index.to_string();
        match row.name.as_str() {
            "Order" => current = None,
            "Trade" => {
                current = None;
                let id = row.need("tradeID")?;
                ensure!(identifiers.insert(id), "duplicate execution tradeID");
                let date = row.need("tradeDate")?;
                ensure!(
                    (start..=end).contains(&report_day(date)?),
                    "trade outside statement period"
                );
                let currency = row.need("currency")?;
                let asset = row.need("assetCategory")?;
                if asset == "CASH" {
                    continue;
                }
                ensure!(
                    asset == "STK" && currency == "USD",
                    "unsupported security asset/currency"
                );
                let direction = row.need("openCloseIndicator")?;
                ensure!(
                    matches!(direction, "O" | "C"),
                    "unsupported trade direction"
                );
                let symbol = row.need("symbol")?;
                let quantity = amount(row, "quantity")?;
                let pnl = amount(row, "fifoPnlRealized")?;
                output.with_meta(
                    &[
                        symbol,
                        id,
                        date,
                        &money(quantity),
                        &money(amount(row, "tradePrice")?),
                        &money(amount(row, "proceeds")?),
                        &money(amount(row, "ibCommission")?),
                        row.need("ibCommissionCurrency")?,
                        direction,
                        &money(amount(row, "cost")?),
                        &money(pnl),
                        "",
                    ],
                    meta,
                    &["Trade", "", &source_row, ""],
                )?;
                current = Some(executions.len());
                executions.push(Execution {
                    symbol,
                    date,
                    direction,
                    quantity: quantity.abs(),
                    pnl,
                    ..Execution::default()
                });
            }
            "Lot" | "WashSale" => {
                let group =
                    &mut executions[current.context("orphan closed lot or wash adjustment")?];
                ensure!(
                    row.need("symbol")? == group.symbol
                        && row.need("currency")? == "USD"
                        && row.need("assetCategory")? == "STK",
                    "mismatched closed lot or wash adjustment"
                );
                let acquired = row.need("openDateTime")?;
                let held = row.need("holdingPeriodDateTime")?;
                let traded = report_day(group.date)?;
                ensure!(
                    report_day(acquired)? <= traded && report_day(held)? <= traded,
                    "invalid closed-lot holding date"
                );
                let character = tax_character(row.need("notes")?)?;
                let pnl = amount(row, "fifoPnlRealized")?;
                let quantity = amount(row, "quantity")?;
                let bucket =
                    &mut totals.entry(group.symbol).or_default()[usize::from(character == "LT")];
                *bucket = add(*bucket, pnl)?;
                let (kind, cost) = if row.name == "Lot" {
                    group.closed_count += 1;
                    group.closed_quantity = add(group.closed_quantity, quantity.abs())?;
                    group.closed_pnl = add(group.closed_pnl, pnl)?;
                    ("ClosedLot", amount(row, "cost")?)
                } else {
                    group.wash = add(group.wash, pnl)?;
                    ("WashSale", Decimal::ZERO)
                };
                output.with_meta(
                    &[
                        group.symbol,
                        "",
                        group.date,
                        &money(quantity),
                        "",
                        "",
                        "",
                        "USD",
                        group.direction,
                        &money(cost),
                        &money(pnl),
                        acquired,
                    ],
                    meta,
                    &[kind, character, &source_row, held],
                )?;
            }
            _ => bail!("unsupported Trades row: {}", row.name),
        }
    }
    for execution in &executions {
        ensure!(
            execution.direction != "C"
                || sub(execution.closed_quantity, execution.quantity)?.abs() <= PNL_TOLERANCE,
            "closed-lot quantities disagree: {}",
            execution.symbol
        );
        ensure!(
            sub(add(execution.closed_pnl, execution.wash)?, execution.pnl)?.abs() <= PNL_TOLERANCE,
            "execution and lot/wash P&L disagree: {}",
            execution.symbol
        );
    }
    Ok((executions, totals))
}

#[derive(Default)]
struct PerformanceSummary {
    reported: [Decimal; 2],
    supplemental: Vec<Value>,
    corporate_count: usize,
    corporate_pnl: Decimal,
    forex: Decimal,
}

fn performance(
    statement: &Element,
    start: NaiveDate,
    end: NaiveDate,
    detail: &TaxTotals<'_>,
) -> Result<PerformanceSummary> {
    let mut actions = BTreeMap::<&str, Decimal>::new();
    let mut result = PerformanceSummary::default();
    for row in statement.one("CorporateActions")?.children() {
        ensure!(
            (start..=end).contains(&report_day(row.need("reportDate")?)?)
                && row.need("currency")? == "USD",
            "unsupported corporate-action date/currency"
        );
        let entry = actions.entry(row.need("symbol")?).or_default();
        *entry = add(*entry, amount(row, "fifoPnlRealized")?)?;
        result.corporate_count += 1;
    }
    result.corporate_pnl = sum(actions.values().copied())?;
    for row in statement.one("Transfers")?.children() {
        row.need("currency")?;
        ensure!(
            (start..=end).contains(&report_day(row.need("reportDate")?)?),
            "transfer outside statement period"
        );
    }
    let mut summary: TaxTotals<'_> = BTreeMap::new();
    for row in statement.one("FIFOPerformanceSummaryInBase")?.children() {
        match row.get("assetCategory") {
            "" => continue,
            "CASH" => result.forex = add(result.forex, amount(row, "totalRealizedPnl")?)?,
            "STK" => {
                let st = add(
                    amount(row, "realizedSTProfit")?,
                    amount(row, "realizedSTLoss")?,
                )?;
                let lt = add(
                    amount(row, "realizedLTProfit")?,
                    amount(row, "realizedLTLoss")?,
                )?;
                ensure!(
                    summary.insert(row.need("symbol")?, [st, lt]).is_none()
                        && sub(add(st, lt)?, amount(row, "totalRealizedPnl")?)?.abs()
                            <= PNL_TOLERANCE,
                    "duplicate or inconsistent realized summary"
                );
            }
            _ => bail!("unsupported realized-summary asset class"),
        }
    }
    ensure!(!summary.is_empty(), "broker stock ST/LT summary is missing");
    result.reported = [
        sum(summary.values().map(|value| value[0]))?,
        sum(summary.values().map(|value| value[1]))?,
    ];
    let symbols: BTreeSet<_> = summary
        .keys()
        .chain(detail.keys())
        .chain(actions.keys())
        .collect();
    for &symbol in symbols {
        let reported = summary.get(symbol).copied().unwrap_or_default();
        let detailed = detail.get(symbol).copied().unwrap_or_default();
        let st = sub(reported[0], detailed[0])?;
        let lt = sub(reported[1], detailed[1])?;
        let action = actions.get(symbol).copied().unwrap_or_default();
        if st.abs() > PNL_TOLERANCE || lt.abs() > PNL_TOLERANCE {
            ensure!(
                actions.contains_key(symbol) && sub(add(st, lt)?, action)?.abs() <= PNL_TOLERANCE,
                "unreconciled broker summary for {symbol}"
            );
            result
                .supplemental
                .push(json!({"symbol": symbol, "short_term": money(st), "long_term": money(lt)}));
        } else {
            ensure!(
                action.abs() <= PNL_TOLERANCE,
                "corporate-action gain missing from summary: {symbol}"
            );
        }
    }
    Ok(result)
}

fn payments(
    section: &Element,
    start: NaiveDate,
    end: NaiveDate,
    cash: &CashReport<'_>,
    meta: &[&str],
    output: &mut Rows,
) -> Result<Decimal> {
    output.with_meta(
        &["Symbol", "Description", "Date/Time", "Amount", "Type"],
        META,
        &["TaxCharacter"],
    )?;
    let mut payments = BTreeMap::<(&str, &str), Decimal>::new();
    let mut identifiers = BTreeSet::new();
    for row in section.children() {
        let currency = row.need("currency")?;
        let kind = row.need("type")?;
        let when = row.need("dateTime")?;
        ensure!(
            identifiers.insert(row.need("transactionID")?)
                && cash.contains_key(currency)
                && (start..=end).contains(&report_day(when)?),
            "duplicate, unsupported or misdated cash transaction"
        );
        let value = amount(row, "amount")?;
        let entry = payments.entry((currency, kind)).or_default();
        *entry = add(*entry, value)?;
        if matches!(kind, "Dividends" | "Payment In Lieu Of Dividends") {
            ensure!(
                currency == "USD",
                "non-USD security distributions need native-tax FX support"
            );
            let character =
                if kind == "Dividends" && row.get("dividendType") != "Unqualified Dividend" {
                    "unknown"
                } else {
                    "ordinary"
                };
            output.with_meta(
                &[
                    row.get("symbol"),
                    row.need("description")?,
                    when,
                    &money(value),
                    kind,
                ],
                meta,
                &[character],
            )?;
        }
    }
    for (&currency, values) in cash {
        if currency == "BASE_SUMMARY" {
            continue;
        }
        for &(field, kind) in RECONCILED_PAYMENTS {
            let mut total = payments.get(&(currency, kind)).copied().unwrap_or_default();
            if kind == "Broker Interest Received" {
                total = add(
                    total,
                    payments
                        .get(&(currency, "Broker Interest Paid"))
                        .copied()
                        .unwrap_or_default(),
                )?;
            }
            ensure!(
                sub(total, values[field])?.abs() <= CASH_TOLERANCE,
                "cash payments disagree with {currency} {field}"
            );
        }
    }
    Ok(payments
        .get(&("USD", "Dividends"))
        .copied()
        .unwrap_or_default())
}

/// Validate a single USD-base YTD report and reproduce its two dated CSVs.
pub fn normalize(bytes: &[u8]) -> Result<NormalizedReport> {
    let root = xml::parse(bytes)?;
    let statement = statement(&root)?;
    let account = statement.need("accountId")?;
    let start = report_day(statement.need("fromDate")?)?;
    let end = report_day(statement.need("toDate")?)?;
    ensure!(
        start == NaiveDate::from_ymd_opt(end.year(), 1, 1).context("invalid report year")?
            && start <= end,
        "expected January 1 through report end date (YTD)"
    );
    let info = statement.one("AccountInformation")?;
    ensure!(
        info.need("currency")? == "USD" && info.need("accountId")? == account,
        "expected one explicitly USD-base account"
    );
    for row in statement.children().flat_map(Element::children) {
        ensure!(
            row.name == "ConversionRate" || row.need("accountId")? == account,
            "mixed account identities in report"
        );
    }
    let stamp = end.format("%Y%m%d").to_string();
    let version = VERSION.to_string();
    let meta = ["USD", "USD", &stamp, &version];
    let (cash, fx) = cash_report(
        statement.one("CashReport")?,
        statement.one("ConversionRates")?,
        start,
        end,
    )?;
    let (positions, open_lot_count) = positions(
        statement.one("OpenPositions")?,
        end,
        &cash,
        fx,
        &stamp,
        &meta,
    )?;
    let mut realized = Rows::new();
    let (executions, detail) = trades(statement.one("Trades")?, start, end, &meta, &mut realized)?;
    let summary = performance(statement, start, end, &detail)?;
    let dividend = payments(
        statement.one("CashTransactions")?,
        start,
        end,
        &cash,
        &meta,
        &mut realized,
    )?;
    let dates = executions
        .iter()
        .map(|execution| report_day(execution.date))
        .collect::<Result<Vec<_>>>()?;
    let rendered_cash = cash
        .iter()
        .map(|(currency, values)| {
            (
                currency,
                values
                    .iter()
                    .map(|(field, amount)| (field, money(*amount)))
                    .collect::<BTreeMap<_, _>>(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let audit = json!({
        "schema_version": VERSION, "source_format": "ibkr-flex-xml", "account_id": account,
        "report_date": end, "period_start": start, "base_currency": "USD",
        "open_lot_count": open_lot_count,
        "sale_count": executions.iter().filter(|execution| execution.direction == "C").count(),
        "closed_lot_count": executions.iter().map(|execution| execution.closed_count).sum::<usize>(),
        "first_trade": dates.iter().min(), "last_trade": dates.iter().max(),
        "lot_pnl": money(sum(executions.iter().map(|execution| execution.closed_pnl))?),
        "wash_adjustments": money(sum(executions.iter().map(|execution| execution.wash))?),
        "trade_pnl": money(sum(executions.iter().map(|execution| execution.pnl))?),
        "detail_short_term": money(sum(detail.values().map(|totals| totals[0]))?),
        "detail_long_term": money(sum(detail.values().map(|totals| totals[1]))?),
        "reported_short_term": money(summary.reported[0]), "reported_long_term": money(summary.reported[1]),
        "summary_only": summary.supplemental,
        "corporate_action_count": summary.corporate_count, "corporate_action_pnl": money(summary.corporate_pnl),
        "forex_pnl": money(summary.forex), "dividend_cash": money(dividend),
        "cash_report": rendered_cash, "cad_usd": money(fx),
        "fx_provenance": "Report-end CAD/USD from XML ConversionRates. Native payment currencies retained in the source.",
    });
    Ok(NormalizedReport {
        positions,
        realized: realized.finish()?,
        audit,
    })
}

/// Write an immutable bundle in a new directory. Its manifest is written last.
pub fn write_bundle(source: &Path, output: &Path) -> Result<PathBuf> {
    let bytes = fs::read(source).with_context(|| format!("reading {}", source.display()))?;
    let mut report = normalize(&bytes)?;
    let day = report.audit["report_date"]
        .as_str()
        .context("missing normalized report date")?
        .to_owned();
    let files = [
        ("statement", "Household_Snapshot.xml".to_owned(), bytes),
        (
            "positions",
            format!("{day}.positions.csv"),
            report.positions,
        ),
        (
            "realized",
            format!("{day}.realized_ytd.csv"),
            report.realized,
        ),
    ];
    let mut directory = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        directory.mode(0o700);
    }
    directory
        .create(output)
        .with_context(|| format!("creating new bundle {}", output.display()))?;
    let manifest = output.join(format!("{day}.activity.json"));
    let result = (|| -> Result<PathBuf> {
        let mut entries = BTreeMap::new();
        for (role, name, bytes) in &files {
            fs::write(output.join(name), bytes)?;
            entries.insert(*role, json!({"path": name, "sha256": sha256(bytes)}));
        }
        report.audit["files"] = json!(entries);
        let serialized = serde_json::to_string_pretty(&report.audit)?;
        let pending = output.join(".activity.json.pending");
        fs::write(&pending, serialized + "\n")?;
        fs::rename(pending, &manifest)?;
        Ok(manifest.clone())
    })();
    if result.is_err() {
        for (_, name, _) in &files {
            let _ = fs::remove_file(output.join(name));
        }
        let _ = fs::remove_file(output.join(".activity.json.pending"));
        let _ = fs::remove_dir(output);
    }
    result
}

struct VerifiedBundle {
    source: Vec<u8>,
    positions: Vec<u8>,
    realized: Vec<u8>,
    paths: BTreeMap<&'static str, PathBuf>,
    audit: Value,
}

fn verified_bundle(manifest: &Path) -> Result<VerifiedBundle> {
    let audit: Value = serde_json::from_slice(
        &fs::read(manifest).with_context(|| format!("reading {}", manifest.display()))?,
    )?;
    let files = audit["files"]
        .as_object()
        .context("missing Flex bundle sources")?;
    ensure!(
        audit["schema_version"] == VERSION && files.len() == 3,
        "unsupported Flex bundle schema/files"
    );
    let day = audit["report_date"]
        .as_str()
        .context("missing report date")?;
    ensure!(
        manifest.file_name().and_then(|name| name.to_str())
            == Some(&format!("{day}.activity.json")),
        "misdated Flex manifest"
    );
    let directory = manifest
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .canonicalize()?;
    let mut inputs = BTreeMap::new();
    let mut paths = BTreeMap::new();
    for role in ["statement", "positions", "realized"] {
        let entry = files
            .get(role)
            .with_context(|| format!("missing Flex source: {role}"))?;
        let relative = entry["path"].as_str().context("invalid Flex source path")?;
        let path = directory
            .join(relative)
            .canonicalize()
            .with_context(|| format!("reading bundle source {role}"))?;
        ensure!(
            path.parent() == Some(directory.as_path()),
            "Flex source escaped bundle: {role}"
        );
        let bytes = fs::read(&path)?;
        ensure!(
            entry["sha256"] == sha256(&bytes),
            "Flex source/derivative changed: {role}"
        );
        paths.insert(role, path);
        inputs.insert(role, bytes);
    }
    ensure!(
        paths["positions"]
            .file_name()
            .and_then(|name| name.to_str())
            == Some(&format!("{day}.positions.csv"))
            && paths["realized"].file_name().and_then(|name| name.to_str())
                == Some(&format!("{day}.realized_ytd.csv")),
        "misnamed Flex derivatives"
    );
    let source = inputs
        .remove("statement")
        .context("missing statement bytes")?;
    let report = normalize(&source)?;
    let mut expected = report.audit;
    expected["files"] = audit["files"].clone();
    ensure!(
        inputs["positions"] == report.positions
            && inputs["realized"] == report.realized
            && expected == audit,
        "Flex derivatives/audit differ from the source XML"
    );
    Ok(VerifiedBundle {
        source,
        positions: report.positions,
        realized: report.realized,
        paths,
        audit,
    })
}

/// Verify the source hash, derivative hashes, and an independent normalization replay.
pub fn verify_bundle(manifest: &Path) -> Result<Value> {
    Ok(verified_bundle(manifest)?.audit)
}

pub(crate) fn read_portfolio_bundle(
    manifest: &Path,
    positions: Option<&Path>,
    realized: &Path,
) -> Result<NormalizedReport> {
    let bundle = verified_bundle(manifest)?;
    let matching_realized = bundle.paths["realized"] == realized.canonicalize()?;
    if let Some(positions) = positions {
        ensure!(
            matching_realized && bundle.paths["positions"] == positions.canonicalize()?,
            "activity positions and realized sources must be the same report bundle"
        );
    } else {
        ensure!(
            matching_realized,
            "Shared report does not refer to these realized trades"
        );
    }
    Ok(NormalizedReport {
        positions: bundle.positions,
        realized: bundle.realized,
        audit: bundle.audit,
    })
}

#[derive(Debug, Serialize)]
pub struct SecurityPosition {
    #[serde(flatten)]
    pub metadata: BTreeMap<String, String>,
    pub value_usd: Decimal,
}

/// Aggregate open-position values by broker contract ID using the same verified XML bytes.
pub fn security_positions(manifest: &Path) -> Result<(Value, Vec<SecurityPosition>)> {
    let bundle = verified_bundle(manifest)?;
    let root = xml::parse(&bundle.source)?;
    let mut index = BTreeMap::<&str, usize>::new();
    let mut positions = Vec::<SecurityPosition>::new();
    for row in statement(&root)?.one("OpenPositions")?.children() {
        let conid = row.need("conid")?;
        for field in ["description", "subCategory", "listingExchange"] {
            row.need(field)?;
        }
        let metadata = [
            "symbol",
            "description",
            "cusip",
            "isin",
            "conid",
            "subCategory",
            "listingExchange",
            "issuerCountryCode",
        ]
        .into_iter()
        .map(|field| (field.to_owned(), row.get(field).to_owned()))
        .collect();
        let amount = amount(row, "positionValue")?;
        let next = positions.len();
        let entry = *index.entry(conid).or_insert(next);
        if entry == next {
            positions.push(SecurityPosition {
                metadata,
                value_usd: amount,
            });
        } else {
            let position = &mut positions[entry];
            ensure!(
                position.metadata == metadata,
                "inconsistent security metadata across lots"
            );
            position.value_usd = add(position.value_usd, amount)?;
        }
    }
    Ok((bundle.audit, positions))
}

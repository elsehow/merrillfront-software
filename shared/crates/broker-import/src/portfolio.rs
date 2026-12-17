//! Read IBKR Flex CSV portfolios and their activity evidence.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use anyhow::{Context, Result, ensure};
use chrono::NaiveDate;
use regex::Regex;
use rust_decimal::Decimal;
use serde::Serialize;
use serde_json::Value;
use tax::us::cap_gains::{GainCharacter, classify_holding_period};

use crate::flex::{self, add, sub, sum};
use crate::{decimal, position_evidence, report_day, sha256};

static PER_SHARE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?i)USD\s+([0-9.]+)\s+PER SHARE").unwrap());
static DATE_PREFIX: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^\d{4}-\d{2}-\d{2}").unwrap());

#[derive(Debug, Serialize)]
pub struct TaxLot {
    pub symbol: String,
    pub quantity: Decimal,
    pub cost_basis: Decimal,
    pub open_date: NaiveDate,
    pub market_price: Decimal,
    pub holding_period_date: NaiveDate,
    pub lot_id: Option<String>,
    pub originating_reference: bool,
}

#[derive(Debug, Serialize)]
pub struct Cash {
    pub currency: &'static str,
    pub amount: Decimal,
    pub balances: Vec<(String, Decimal)>,
    pub settled_balances: Vec<(String, Decimal)>,
}

#[derive(Debug, Serialize)]
pub struct RealizedTrade {
    pub symbol: String,
    pub trade_date: NaiveDate,
    pub quantity: Decimal,
    pub realized_pnl: Decimal,
    pub cost_basis: Decimal,
    pub open_date: NaiveDate,
    pub holding_period_date: Option<NaiveDate>,
    pub broker_tax_character: Option<String>,
}

impl RealizedTrade {
    fn long_term(&self) -> bool {
        self.broker_tax_character.as_deref().map_or_else(
            || {
                classify_holding_period(
                    self.holding_period_date.unwrap_or(self.open_date),
                    self.trade_date,
                ) == GainCharacter::LongTerm
            },
            |character| character == "LT",
        )
    }
}

#[derive(Debug, Serialize)]
pub struct DividendPayment {
    pub symbol: String,
    pub date: NaiveDate,
    pub amount: Decimal,
    pub per_share: Decimal,
    pub tax_character: String,
}

#[derive(Debug, Serialize)]
pub struct WashAdjustment {
    pub symbol: String,
    pub date: NaiveDate,
    pub amount: Decimal,
    pub long_term: bool,
}

#[derive(Debug, Serialize)]
pub struct Portfolio {
    pub lots: Vec<TaxLot>,
    pub cash: Cash,
    pub realized_trades: Vec<RealizedTrade>,
    pub dividends: Vec<DividendPayment>,
    pub export_date: Option<NaiveDate>,
    pub data_warnings: Vec<String>,
    pub price_as_of: Option<NaiveDate>,
    pub wash_adjustments: Vec<WashAdjustment>,
    pub reported_stock_ytd: Option<[Decimal; 2]>,
    pub broker_interest_ytd: Decimal,
}

fn csv_reader(bytes: &[u8]) -> csv::Reader<&[u8]> {
    csv::ReaderBuilder::new()
        .has_headers(false)
        .flexible(true)
        .from_reader(bytes)
}

fn csv(bytes: &[u8]) -> Result<Vec<csv::StringRecord>> {
    Ok(csv_reader(bytes)
        .records()
        .collect::<std::result::Result<_, _>>()?)
}

fn numeric_field(value: &str) -> bool {
    let value = value.trim().replace('_', "");
    let unsigned = value.strip_prefix(['+', '-']).unwrap_or(&value);
    value.parse::<f64>().is_ok() || unsigned.eq_ignore_ascii_case("snan") || decimal(&value).is_ok()
}

struct Row<'a> {
    header: &'a csv::StringRecord,
    cells: &'a csv::StringRecord,
}

impl Row<'_> {
    fn field(&self, field: &str) -> Option<&str> {
        self.header
            .iter()
            .enumerate()
            .filter_map(|(index, name)| (name == field).then_some(index))
            .last()
            .and_then(|index| self.cells.get(index))
    }

    fn get(&self, field: &str) -> &str {
        self.field(field).unwrap_or_default()
    }

    fn need(&self, field: &str) -> Result<&str> {
        self.field(field)
            .with_context(|| format!("incomplete broker row: {field}"))
    }

    fn amount(&self, field: &str) -> Result<Decimal> {
        decimal(self.need(field)?)
            .with_context(|| format!("invalid broker {field} for {}", self.get("Symbol")))
    }

    fn require_usd(&self, fields: &[&str]) -> Result<()> {
        for field in fields {
            let currency = self.get(field);
            ensure!(
                matches!(currency, "" | "USD" | "BASE_SUMMARY"),
                "Unsupported {field}={currency}: export USD securities in a USD-base account; foreign security tax basis requires dated FX conversion"
            );
        }
        Ok(())
    }
}

const BASE_FIELDS: &[&str] = &["BaseCurrency", "AccountBaseCurrency"];
const CURRENCY_FIELDS: &[&str] = &[
    "Currency",
    "CurrencyPrimary",
    "BaseCurrency",
    "AccountBaseCurrency",
];

fn validate_columns(header: &csv::StringRecord, columns: &[&str], section: &str) -> Result<()> {
    let missing: Vec<_> = columns
        .iter()
        .copied()
        .filter(|column| !header.iter().any(|field| field == *column))
        .collect();
    ensure!(
        missing.is_empty(),
        "Missing columns in {section} section: {}",
        missing.join(", ")
    );
    Ok(())
}

fn metadata(path: &Path, rows: &[csv::StringRecord]) -> Result<(Option<NaiveDate>, Vec<String>)> {
    let empty = csv::StringRecord::new();
    let mut header = &empty;
    let mut dates = Vec::new();
    let mut base_verified = false;
    let mut currency_missing = false;
    let mut adjusted_missing = false;
    for cells in rows {
        match cells.get(0) {
            Some("Symbol" | "CurrencyPrimary" | "AccountId" | "AccountID" | "Date/Time") => {
                header = cells;
                if cells.get(0) == Some("Symbol") {
                    let fields: BTreeSet<_> = cells.iter().collect();
                    currency_missing |=
                        !(fields.contains("Currency") || fields.contains("CurrencyPrimary"));
                    adjusted_missing |= fields.contains("OpenDateTime")
                        && !fields.contains("HoldingPeriodDateTime")
                        && !(fields.contains("RecordType") && fields.contains("TaxCharacter"));
                }
                continue;
            }
            None => continue,
            _ => {}
        }
        let row = Row { header, cells };
        if header.get(0) == Some("Symbol")
            && (!row.get("Symbol").is_empty() || !row.get("Type").is_empty())
            && row.get("Currency").is_empty()
            && row.get("CurrencyPrimary").is_empty()
        {
            currency_missing = true;
        }
        if BASE_FIELDS.iter().any(|field| !row.get(field).is_empty()) {
            row.require_usd(BASE_FIELDS)?;
            base_verified = true;
        }
        let date = row.get("ReportDate");
        if !date.is_empty() {
            dates.push(report_day(date)?);
        }
    }
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let date = dates.into_iter().min().map_or_else(
        || {
            DATE_PREFIX
                .find(&name)
                .map(|prefix| NaiveDate::parse_from_str(prefix.as_str(), "%Y-%m-%d"))
                .transpose()
        },
        |day| Ok(Some(day)),
    )?;
    let mut warnings = Vec::new();
    if !base_verified {
        warnings.push(format!(
            "{name}: USD account base currency is unverified; include BaseCurrency."
        ));
    }
    if currency_missing {
        warnings.push(format!(
            "{name}: security/payment currency is unverified; include CurrencyPrimary."
        ));
    }
    if adjusted_missing {
        warnings.push(format!("{name}: adjusted holding dates are missing; reconcile closed lots with IBKR and include HoldingPeriodDateTime."));
    }
    if date.is_none() {
        warnings.push(format!(
            "{name}: report date unavailable; include ReportDate or a YYYY-MM-DD filename."
        ));
    }
    Ok((date, warnings))
}

fn positions(rows: &[csv::StringRecord]) -> Result<(Cash, Vec<TaxLot>)> {
    let empty = csv::StringRecord::new();
    let mut header = &empty;
    let mut cash_section = false;
    let mut balances = BTreeMap::new();
    let mut settled = BTreeMap::new();
    let mut lots = Vec::new();
    for cells in rows {
        match cells.get(0) {
            Some("Symbol" | "CurrencyPrimary" | "AccountId" | "AccountID") => {
                header = cells;
                cash_section = cells.get(0) == Some("CurrencyPrimary");
                if cells.get(0) == Some("Symbol") {
                    validate_columns(
                        header,
                        &[
                            "Symbol",
                            "Quantity",
                            "CostBasisMoney",
                            "MarkPrice",
                            "OpenDateTime",
                            "HoldingPeriodDateTime",
                        ],
                        "positions",
                    )?;
                }
                continue;
            }
            None => continue,
            _ => {}
        }
        let row = Row { header, cells };
        row.require_usd(BASE_FIELDS)?;
        if cash_section {
            let code = row.get("CurrencyPrimary");
            if !code.is_empty() && numeric_field(row.get("EndingCash")) {
                let amount = row
                    .amount("EndingCash")
                    .context("cash balances must be finite")?;
                balances.insert(code.to_owned(), amount);
                if header.iter().any(|field| field == "SettledCash") {
                    settled.insert(
                        code.to_owned(),
                        row.amount("SettledCash")
                            .context("missing/invalid settled cash in statement derivative")?,
                    );
                }
            }
            continue;
        }
        let symbol = row.get("Symbol");
        if symbol.is_empty() {
            continue;
        }
        row.require_usd(CURRENCY_FIELDS)?;
        if !matches!(row.get("AssetClass"), "" | "STK") {
            continue;
        }
        let quantity = row.get("Quantity");
        if !numeric_field(quantity) {
            break;
        }
        let quantity = row.amount("Quantity")?;
        let cost_basis = row.amount("CostBasisMoney")?;
        let market_price = row.amount("MarkPrice")?;
        ensure!(
            quantity > Decimal::ZERO && market_price > Decimal::ZERO && cost_basis >= Decimal::ZERO,
            "Invalid or unsupported long-only position: {symbol}"
        );
        let open_date = report_day(row.need("OpenDateTime")?)?;
        let adjusted = row.need("HoldingPeriodDateTime")?;
        let holding_period_date = if adjusted.is_empty() {
            open_date
        } else {
            report_day(adjusted)?
        };
        let lot_id = ["LotID", "OriginatingTransactionID", "OriginatingOrderID"]
            .into_iter()
            .map(|field| row.get(field))
            .find(|id| !id.is_empty())
            .map(str::to_owned);
        let originating_reference = row.get("LotID").is_empty() && lot_id.is_some();
        lots.push(TaxLot {
            symbol: symbol.to_owned(),
            quantity,
            cost_basis,
            open_date,
            market_price,
            holding_period_date,
            lot_id,
            originating_reference,
        });
    }
    let amount = balances
        .remove("BASE_SUMMARY")
        .or_else(|| balances.get("USD").copied())
        .context("No cash balance found in positions CSV")?;
    settled.remove("BASE_SUMMARY");
    Ok((
        Cash {
            currency: "USD",
            amount,
            balances: balances.into_iter().collect(),
            settled_balances: settled.into_iter().collect(),
        },
        lots,
    ))
}

fn realized(
    rows: &[csv::StringRecord],
) -> Result<(
    Vec<RealizedTrade>,
    Vec<DividendPayment>,
    Vec<WashAdjustment>,
)> {
    let empty = csv::StringRecord::new();
    let mut header = &empty;
    let mut dividend_section = false;
    let mut trades = Vec::<RealizedTrade>::new();
    let mut dividends = Vec::new();
    let mut wash = Vec::new();
    let mut implicit_wash = Vec::new();
    for cells in rows {
        match cells.get(0) {
            Some("Symbol" | "AccountId" | "AccountID") => {
                header = cells;
                dividend_section = cells.get(0) == Some("Symbol") && cells.get(4) == Some("Type");
                if cells.get(0) == Some("Symbol") && !dividend_section {
                    validate_columns(
                        header,
                        &[
                            "Symbol",
                            "TradeDate",
                            "Quantity",
                            "FifoPnlRealized",
                            "CostBasis",
                            "OpenDateTime",
                        ],
                        "realized trades",
                    )?;
                }
                continue;
            }
            None => continue,
            _ => {}
        }
        let row = Row { header, cells };
        row.require_usd(CURRENCY_FIELDS)?;
        if header.get(0) != Some("Symbol") {
            continue;
        }
        if dividend_section {
            let kind = row.get("Type");
            if !matches!(
                kind,
                "Dividends" | "Payment In Lieu Of Dividends" | "Broker Interest Received"
            ) {
                continue;
            }
            let per_share = PER_SHARE
                .captures(row.get("Description"))
                .map(|capture| decimal(&capture[1]))
                .transpose()?
                .unwrap_or_default();
            let character = if kind == "Dividends" {
                row.field("TaxCharacter").unwrap_or("unknown")
            } else {
                "ordinary"
            };
            dividends.push(DividendPayment {
                symbol: row.need("Symbol")?.to_owned(),
                date: report_day(row.need("Date/Time")?)?,
                amount: row.amount("Amount")?,
                per_share,
                tax_character: character.to_owned(),
            });
            continue;
        }
        let symbol = row.get("Symbol");
        if symbol.is_empty() {
            continue;
        }
        let kind = row.get("RecordType");
        ensure!(
            matches!(kind, "" | "Trade" | "ClosedLot" | "ClosedLot*" | "WashSale"),
            "Unsupported statement row type: {kind}"
        );
        let character = if matches!(kind, "ClosedLot" | "ClosedLot*" | "WashSale") {
            let character = row.get("TaxCharacter");
            ensure!(
                matches!(character, "ST" | "LT"),
                "Statement detail needs explicit broker ST/LT character"
            );
            Some(character)
        } else {
            None
        };
        if kind == "WashSale" {
            wash.push(WashAdjustment {
                symbol: symbol.to_owned(),
                date: report_day(row.need("TradeDate")?)?,
                amount: row.amount("FifoPnlRealized")?,
                long_term: character == Some("LT"),
            });
            continue;
        }
        if !row.get("TradeID").is_empty() {
            if kind != "Trade"
                && row.get("Open/CloseIndicator") == "O"
                && !row.get("FifoPnlRealized").is_empty()
            {
                let amount = row.amount("FifoPnlRealized")?;
                if !amount.is_zero() {
                    implicit_wash.push((
                        symbol.to_owned(),
                        report_day(row.need("TradeDate")?)?,
                        amount,
                    ));
                }
            }
            continue;
        }
        if row.get("OpenDateTime").is_empty() {
            continue;
        }
        let adjusted = row.get("HoldingPeriodDateTime");
        trades.push(RealizedTrade {
            symbol: symbol.to_owned(),
            trade_date: report_day(row.need("TradeDate")?)?,
            quantity: row.amount("Quantity")?,
            realized_pnl: row.amount("FifoPnlRealized")?,
            cost_basis: row.amount("CostBasis")?,
            open_date: report_day(row.need("OpenDateTime")?)?,
            holding_period_date: (!adjusted.is_empty())
                .then(|| report_day(adjusted))
                .transpose()?,
            broker_tax_character: character.map(str::to_owned),
        });
    }
    for (symbol, date, amount) in implicit_wash {
        let long_term = trades
            .iter()
            .filter(|trade| {
                trade.symbol == symbol
                    && trade.realized_pnl < Decimal::ZERO
                    && (trade.trade_date - date).num_days().abs() <= 30
            })
            .min_by_key(|trade| trade.realized_pnl)
            .is_some_and(RealizedTrade::long_term);
        wash.push(WashAdjustment {
            symbol,
            date,
            amount,
            long_term,
        });
    }
    Ok((trades, dividends, wash))
}

fn activity_manifest(realized: &Path) -> PathBuf {
    let name = realized.file_name().unwrap_or_default().to_string_lossy();
    let prefix = name.strip_suffix(".realized_ytd.csv").map_or_else(
        || realized.file_stem().unwrap_or_default().to_string_lossy(),
        |stem| stem.into(),
    );
    realized.with_file_name(format!("{prefix}.activity.json"))
}

fn audit_amount(audit: &Value, key: &str) -> Result<Decimal> {
    decimal(
        audit[key]
            .as_str()
            .with_context(|| format!("missing activity amount {key}"))?,
    )
}

fn legacy_activity(
    manifest: &Path,
    audit: &Value,
    positions: Option<&Path>,
    realized: &Path,
    realized_bytes: &[u8],
) -> Result<Vec<u8>> {
    let day = audit["report_date"]
        .as_str()
        .context("missing activity report date")?;
    ensure!(
        audit["schema_version"] == 1
            && manifest.file_name().and_then(|name| name.to_str())
                == Some(&format!("{day}.activity.json")),
        "unsupported or misdated activity evidence"
    );
    let files = audit["files"]
        .as_object()
        .context("missing activity evidence files")?;
    ensure!(
        audit["base_currency"] == "USD" && files.len() == 4,
        "activity evidence must identify USD base and all four source files"
    );
    let bundle = manifest
        .parent()
        .context("activity bundle has no directory")?;
    let enclosing = bundle.parent().unwrap_or(bundle);
    let config = enclosing.parent().unwrap_or(enclosing);
    let config = if config.as_os_str().is_empty() {
        Path::new(".")
    } else {
        config
    }
    .canonicalize()?;
    let mut positions_bytes = None;
    for role in ["statement", "holding_dates", "positions", "realized"] {
        let entry = files
            .get(role)
            .with_context(|| format!("missing activity source {role}"))?;
        let path = bundle
            .join(
                entry["path"]
                    .as_str()
                    .context("invalid activity evidence path")?,
            )
            .canonicalize()?;
        ensure!(
            path.starts_with(&config),
            "activity evidence must stay inside the shared config directory"
        );
        let bytes = if role == "realized" {
            ensure!(
                path == realized.canonicalize()?,
                "activity manifest does not refer to these realized trades"
            );
            realized_bytes.to_vec()
        } else {
            fs::read(&path)?
        };
        ensure!(
            entry["sha256"] == sha256(&bytes),
            "Activity evidence has changed: {}; regenerate in merrillfront",
            path.display()
        );
        if role == "positions" {
            ensure!(
                path == realized
                    .with_file_name(format!("{day}.positions.csv"))
                    .canonicalize()?,
                "activity manifest does not refer to the paired positions"
            );
            if let Some(positions) = positions {
                ensure!(
                    path == positions.canonicalize()?,
                    "activity manifest does not refer to the paired positions"
                );
            }
            positions_bytes = Some(bytes);
        }
    }
    let summary = audit["summary_only"]
        .as_array()
        .context("missing activity summary-only bridge")?;
    let mut extra = [Decimal::ZERO; 2];
    for row in summary {
        extra[0] = add(extra[0], audit_amount(row, "short_term")?)?;
        extra[1] = add(extra[1], audit_amount(row, "long_term")?)?;
    }
    let trade = audit_amount(audit, "trade_pnl")?;
    let st = audit_amount(audit, "detail_short_term")?;
    let lt = audit_amount(audit, "detail_long_term")?;
    audit_amount(audit, "forex_pnl")?;
    audit_amount(audit, "dividend_cash")?;
    let differences = [
        sub(
            sum([
                audit_amount(audit, "lot_pnl")?,
                audit_amount(audit, "wash_adjustments")?,
            ])?,
            trade,
        )?,
        sub(add(st, lt)?, trade)?,
        sub(
            add(st, extra[0])?,
            audit_amount(audit, "reported_short_term")?,
        )?,
        sub(
            add(lt, extra[1])?,
            audit_amount(audit, "reported_long_term")?,
        )?,
    ];
    ensure!(
        differences
            .iter()
            .all(|amount| amount.abs() <= Decimal::new(1, 4)),
        "activity summary and detail reconciliation disagree"
    );
    positions_bytes.context("missing verified positions")
}

struct ActivitySources {
    positions: Option<Vec<u8>>,
    realized: Vec<u8>,
    audit: Option<Value>,
}

fn activity_sources(
    manifest: &Path,
    positions: Option<&Path>,
    realized: &Path,
) -> Result<ActivitySources> {
    let read_realized =
        || fs::read(realized).with_context(|| format!("reading {}", realized.display()));
    let audit: Value = match fs::read(manifest) {
        Ok(bytes) => serde_json::from_slice(&bytes)?,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            let realized_bytes = read_realized()?;
            let derived = csv_reader(&realized_bytes)
                .records()
                .next()
                .transpose()?
                .is_some_and(|row| row.iter().any(|field| field == "ActivitySchemaVersion"));
            ensure!(
                !derived
                    && !realized
                        .components()
                        .any(|part| part.as_os_str() == "broker_reports"),
                "Derived statement exports require their activity evidence manifest"
            );
            return Ok(ActivitySources {
                positions: None,
                realized: realized_bytes,
                audit: None,
            });
        }
        Err(error) => return Err(error).with_context(|| format!("reading {}", manifest.display())),
    };
    if audit["schema_version"] == 2 {
        let bundle = flex::read_portfolio_bundle(manifest, positions, realized)?;
        return Ok(ActivitySources {
            positions: Some(bundle.positions),
            realized: bundle.realized,
            audit: Some(bundle.audit),
        });
    }
    let realized_bytes = read_realized()?;
    let positions_bytes = legacy_activity(manifest, &audit, positions, realized, &realized_bytes)?;
    Ok(ActivitySources {
        positions: Some(positions_bytes),
        realized: realized_bytes,
        audit: Some(audit),
    })
}

#[derive(Serialize)]
pub struct ActivityEvidence {
    pub manifest: PathBuf,
    pub audit: Value,
}

/// Resolve and verify the evidence used by a realized-export reader.
pub fn verify_activity(realized: &Path) -> Result<Option<ActivityEvidence>> {
    let manifest = activity_manifest(realized);
    let sources = activity_sources(&manifest, None, realized)?;
    Ok(sources
        .audit
        .map(|audit| ActivityEvidence { manifest, audit }))
}

/// Load legacy export pairs or activity bundles with verified source evidence.
pub fn load(positions_path: &Path, realized_path: &Path) -> Result<Portfolio> {
    load_with_evidence(positions_path, realized_path, None)
}

/// Check optional currency evidence against the same position bytes used to load lots.
pub fn load_with_evidence(
    positions_path: &Path,
    realized_path: &Path,
    evidence: Option<&Path>,
) -> Result<Portfolio> {
    let manifest = activity_manifest(realized_path);
    let sources = activity_sources(&manifest, Some(positions_path), realized_path)?;
    let positions_bytes = match sources.positions {
        Some(bytes) => bytes,
        None => fs::read(positions_path)
            .with_context(|| format!("reading {}", positions_path.display()))?,
    };
    let realized_rows = csv(&sources.realized)?;
    let position_rows = csv(&positions_bytes)?;
    let (cash, lots) = positions(&position_rows)?;
    let (realized_trades, dividends, wash_adjustments) = realized(&realized_rows)?;
    let (positions_date, mut data_warnings) = metadata(positions_path, &position_rows)?;
    let (realized_date, realized_warnings) = metadata(realized_path, &realized_rows)?;
    data_warnings.extend(realized_warnings);
    if let (Some(left), Some(right)) = (positions_date, realized_date)
        && left != right
    {
        data_warnings.push("Positions and realized-trade report dates do not match.".to_owned());
    }
    let (reported_stock_ytd, broker_interest_ytd) = if let Some(audit) = sources.audit {
        (
            Some([
                audit_amount(&audit, "reported_short_term")?,
                audit_amount(&audit, "reported_long_term")?,
            ]),
            audit_amount(
                &audit["cash_report"]["BASE_SUMMARY"],
                "Broker Interest Paid and Received",
            )?,
        )
    } else {
        (None, Decimal::ZERO)
    };
    let export_date = positions_date
        .zip(realized_date)
        .map(|(left, right)| left.min(right));
    if let Some(evidence) = evidence {
        position_evidence::apply(
            evidence,
            positions_path,
            &positions_bytes,
            export_date,
            lots.iter()
                .map(|lot| (lot.symbol.as_str(), lot.quantity, lot.cost_basis)),
            &mut data_warnings,
        )?;
    }
    Ok(Portfolio {
        lots,
        cash,
        realized_trades,
        dividends,
        export_date,
        data_warnings,
        price_as_of: positions_date,
        wash_adjustments,
        reported_stock_ytd,
        broker_interest_ytd,
    })
}

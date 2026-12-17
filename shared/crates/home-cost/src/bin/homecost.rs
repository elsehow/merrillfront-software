//! `homecost` — CLI front-end for the [`home_cost`] estimator.
//!
//! Translate a home spec into a `(price, rent)` pair for the plan config:
//!
//! ```text
//! homecost estimate --neighbourhood riley_park --type detached --bedrooms 4 --percentile 90
//! homecost list                                      # available strata
//! ```
//!
//! Output is CAD. Prices and rents are empirical percentiles of the committed
//! vendor stratum snapshot (ADR 0116). Refresh the external snapshot with
//! `tools/housing_snapshot/capture.sh --live --output /absolute/new-dataset` when the staleness banner fires.

use anyhow::{Context, Result};
use chrono::Datelike;
use clap::{Parser, Subcommand};
use home_cost::{AnchorTable, Cad, Estimate, HomeCostError, Percentile, PropertyType, Vintage};
use std::path::PathBuf;

#[derive(Parser)]
#[command(
    name = "homecost",
    about = "Translate a home spec into a (price, rent) estimate for the plan config"
)]
struct Cli {
    /// Explicit valuation snapshot; defaults to the build-selected embedded data.
    #[arg(long, global = true)]
    snapshot: Option<PathBuf>,

    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Estimate the price and rent for a home spec.
    Estimate(EstimateArgs),
    /// List the strata available in the snapshot.
    List,
}

#[derive(Parser)]
struct EstimateArgs {
    /// Neighbourhood key (e.g. riley_park).
    #[arg(long)]
    neighbourhood: String,
    /// Property type: detached | townhouse | condo.
    #[arg(long = "type")]
    property_type: String,
    /// Bedrooms — selects the stratum (exact match).
    #[arg(long)]
    bedrooms: u8,
    /// Quality percentile (1..=99) — the data-anchored "niceness" dial.
    #[arg(long, default_value_t = 50)]
    percentile: u16,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    anyhow::ensure!(
        !home_cost::SYNTHETIC_DATA || domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Synthetic housing executable requires MERRILLFRONT_MODE=demo"
    );
    let table = match cli.snapshot {
        Some(path) => AnchorTable::load(&path)
            .with_context(|| format!("loading valuation snapshot from {}", path.display()))?,
        None => AnchorTable::embedded().context("loading build-selected housing data")?,
    };

    match cli.cmd {
        Cmd::List => list(&table),
        Cmd::Estimate(args) => estimate(&table, &args)?,
    }
    Ok(())
}

fn estimate(table: &AnchorTable, args: &EstimateArgs) -> Result<()> {
    let pt: PropertyType = args
        .property_type
        .parse()
        .map_err(|e: String| anyhow::anyhow!(e))?;
    let pct = Percentile::new(args.percentile).map_err(|e| anyhow::anyhow!(e.to_string()))?;

    print_data_status(table);
    println!(
        "spec: {} {} {}br p{}\n",
        args.neighbourhood, pt, args.bedrooms, args.percentile
    );

    let price = table.price(&args.neighbourhood, pt, args.bedrooms, pct)?;
    println!(
        "PRICE (CAD)  low {:>14}  mid {:>14}  high {:>14}",
        money(price.low),
        money(price.mid),
        money(price.high),
    );

    // Typed rent — what THIS spec rents for (detached is World-B by design:
    // the vendor's House rent is per-unit, not a whole-house lease).
    match table.rent(&args.neighbourhood, pt, args.bedrooms, pct) {
        Ok(r) => print_rent("RENT  typed  ", &r),
        Err(e @ HomeCostError::NoRentAnchor(..)) => {
            println!("RENT  typed   — World-B: {e}");
        }
        Err(e) => return Err(e.into()),
    }

    // Spec rent — the rental counterfactual of OWNING this spec: the
    // (neighbourhood x bedrooms) stratum pooled across dwelling types.
    match table.spec_rent(&args.neighbourhood, args.bedrooms, pct) {
        Ok(r) => print_rent("RENT  spec   ", &r),
        Err(e @ HomeCostError::NoRentAnchor(..)) => {
            println!("RENT  spec    — World-B: {e}");
        }
        Err(e) => return Err(e.into()),
    }

    // Whole-house lease band (ADR 0117) — the listings-derived band; the low/
    // mid/high ARE the committed band (no niceness resolution). Shown for all
    // types (it prices the whole-house rung + the owned house-form dividend).
    match table.whole_house_rent(&args.neighbourhood, args.bedrooms) {
        Ok(r) => print_rent("RENT  whole  ", &r),
        Err(HomeCostError::NoRentAnchor(..)) => {
            println!("RENT  whole   — no whole-house listings band for this spec");
        }
        Err(e) => return Err(e.into()),
    }

    println!(
        "\nsource: {} ({})\nvintage: price {} | rent {}",
        table.meta.source, table.meta.source_url, table.meta.price_vintage, table.meta.rent_vintage,
    );
    Ok(())
}

fn print_rent(label: &str, r: &Estimate) {
    println!(
        "{label}(CAD/mo) low {:>9}  mid {:>9}  high {:>9}   ({}/yr mid)",
        money(r.low),
        money(r.mid),
        money(r.high),
        money(yearly(r.mid)),
    );
}

fn list(table: &AnchorTable) {
    print_data_status(table);
    println!();
    println!("PRICE strata (neighbourhood / type / bedrooms, n, median):");
    for s in &table.price {
        println!(
            "  {:<16} {:<10} {}br  n={:<6} median {:>12}",
            s.neighbourhood,
            s.property_type,
            s.bedrooms,
            s.n,
            median_of(&s.quantiles),
        );
    }
    println!("\nRENT strata (typed; detached omitted by design — World-B):");
    for s in &table.rent {
        let flag = if s.thin_market {
            "  THIN/absent (World-B)"
        } else {
            ""
        };
        println!(
            "  {:<16} {:<10} {}br  n={:<6} median {:>10}{}",
            s.neighbourhood,
            s.property_type,
            s.bedrooms,
            s.n,
            median_of(&s.quantiles),
            flag,
        );
    }
    println!("\nSPEC-RENT strata (pooled dwelling types — owned-home counterfactual):");
    for s in &table.spec_rent {
        println!(
            "  {:<16} {}br  n={:<6} median {:>10}",
            s.neighbourhood,
            s.bedrooms,
            s.n,
            median_of(&s.quantiles),
        );
    }
    println!("\nWHOLE-HOUSE bands (listings-derived; ADR 0117 — bracket verdicts low..high):");
    for s in &table.whole_house {
        println!(
            "  {:<16} {}+br n={:<6} low {:>8}  mid {:>8}  high {:>8}",
            s.neighbourhood,
            s.beds_min,
            s.n,
            money(Cad::new(
                rust_decimal::Decimal::from_f64_retain(s.low).unwrap_or_default()
            )),
            money(Cad::new(
                rust_decimal::Decimal::from_f64_retain(s.mid).unwrap_or_default()
            )),
            money(Cad::new(
                rust_decimal::Decimal::from_f64_retain(s.high).unwrap_or_default()
            )),
        );
    }
}

fn median_of(q: &[home_cost::QuantilePoint]) -> String {
    q.iter()
        .find(|c| c.p == 50)
        .map(|c| {
            money(Cad::new(
                rust_decimal::Decimal::from_f64_retain(c.cad).unwrap_or_default(),
            ))
        })
        .unwrap_or_else(|| "?".to_owned())
}

/// The current calendar month as a [`Vintage`], for staleness checks.
fn now_vintage() -> Vintage {
    let now = chrono::Utc::now();
    Vintage::new(now.year(), now.month()).expect("chrono month is 1..=12")
}

/// Emit per-source data vintage + age on every run, loudly flagging STALE data
/// (older than the snapshot's `max_age_months`) or an unknown vintage.
fn print_data_status(table: &AnchorTable) {
    for s in table.staleness(now_vintage()) {
        let line = match (s.vintage, s.age_months) {
            (Some(v), Some(age)) if s.stale => format!(
                "!! STALE {} data: vintage {:04}-{:02} is {} mo old (> {} mo) — \
                 re-run tools/housing_snapshot/capture.sh --live --output /absolute/new-dataset !!",
                s.source, v.year, v.month, age, table.meta.max_age_months
            ),
            (Some(v), Some(age)) => format!(
                "{} data vintage {:04}-{:02} ({} mo old)",
                s.source, v.year, v.month, age
            ),
            _ => format!("!! {} data vintage UNKNOWN — do not trust !!", s.source),
        };
        println!("{line}");
    }
    if let (Some(v), Some(val), Some(ym)) = (
        table.meta.rent_cpi_vector,
        table.meta.rent_cpi_baseline_value,
        table.meta.rent_cpi_baseline_ym.as_deref(),
    ) {
        println!(
            "rent-CPI drift baseline {ym}={val} (StatCan v{v}) — run scripts/rent_drift.sh for live drift"
        );
    }
}

fn yearly(monthly: Cad) -> Cad {
    Cad::new(monthly.amount() * rust_decimal::Decimal::from(12))
}

/// Right-justified dollar string with `$` and thousands separators.
fn money(c: Cad) -> String {
    format!("${}", group_thousands(&plain(c)))
}

/// Plain integer dollar string (no `$`, no separators).
fn plain(c: Cad) -> String {
    c.amount().round_dp(0).to_string()
}

fn group_thousands(digits: &str) -> String {
    let (sign, body) = digits.strip_prefix('-').map_or(("", digits), |b| ("-", b));
    let bytes = body.as_bytes();
    let mut out = String::with_capacity(body.len() + body.len() / 3);
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 && (bytes.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(*b as char);
    }
    format!("{sign}{out}")
}

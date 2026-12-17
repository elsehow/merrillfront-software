//! Capture a licensed housing calibration for an explicitly selected external directory.

mod output;
mod transport;

use std::env;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use chrono::Local;
use clap::Parser;

use output::{external_directory, write_snapshot};
use transport::{Houski, rent_cpi};

const MIN_N: f64 = 30.0;
const QUANTILES: [(u8, &str); 5] = [
    (10, "quantile-10"),
    (25, "quantile-25"),
    (50, "median"),
    (75, "quantile-75"),
    (90, "quantile-90"),
];
const POOL: &str = "House,Townhouse,Apartment,Duplex";

#[derive(Parser)]
#[command(about = "Quote or capture the Houski housing snapshot (ADR 0116)")]
struct Args {
    /// Spend the quoted amount and write an external dataset.
    #[arg(long)]
    live: bool,
    /// New absolute directory outside the software checkout.
    #[arg(long)]
    output: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Price,
    Rent,
    SpecRent,
}

impl Kind {
    fn table(self) -> &'static str {
        match self {
            Self::Price => "price",
            Self::Rent => "rent",
            Self::SpecRent => "spec_rent",
        }
    }

    fn field(self) -> &'static str {
        match self {
            Self::Price => "estimate_sale_price",
            Self::Rent | Self::SpecRent => "estimate_rent_monthly",
        }
    }
}

#[derive(Clone, Copy)]
struct Geography {
    key: &'static str,
    city: &'static str,
    community: Option<&'static str>,
}

const GEOGRAPHIES: [Geography; 3] = [
    Geography {
        key: "riley_park",
        city: "vancouver",
        community: Some("Riley Park"),
    },
    Geography {
        key: "mount_pleasant",
        city: "vancouver",
        community: Some("Mount Pleasant"),
    },
    Geography {
        key: "burnaby",
        city: "burnaby",
        community: None,
    },
];

#[derive(Clone, Copy)]
struct Property {
    key: &'static str,
    vendor: &'static str,
}

const PROPERTIES: [Property; 3] = [
    Property {
        key: "detached",
        vendor: "House",
    },
    Property {
        key: "townhouse",
        vendor: "Townhouse",
    },
    Property {
        key: "condo",
        vendor: "Apartment",
    },
];

#[derive(Clone, Copy)]
struct Stratum {
    kind: Kind,
    geography: Geography,
    property: Option<Property>,
    bedrooms: u8,
}

struct Row {
    stratum: Stratum,
    count: u64,
    quantiles: [f64; QUANTILES.len()],
}

const CHECKS: [(Kind, &str, &str, u8, u32, u32); 3] = [
    (
        Kind::Price,
        "riley_park",
        "detached",
        4,
        1_600_000,
        3_000_000,
    ),
    (Kind::Price, "burnaby", "condo", 2, 550_000, 1_000_000),
    (Kind::Rent, "riley_park", "condo", 2, 2_300, 3_600),
];

fn strata() -> Vec<Stratum> {
    let mut strata = Vec::new();
    for geography in GEOGRAPHIES {
        for property in PROPERTIES {
            for (kind, beds) in [(Kind::Price, 1..=5), (Kind::Rent, 0..=5)] {
                // Vendor House rent measures one unit. Whole-house leases use a separate source.
                if kind == Kind::Rent && property.key == "detached" {
                    continue;
                }
                strata.extend(beds.map(|bedrooms| Stratum {
                    kind,
                    geography,
                    property: Some(property),
                    bedrooms,
                }));
            }
        }
        // A single unit of a house can supply the counterfactual bedroom spec.
        strata.extend((1..=5).map(|bedrooms| Stratum {
            kind: Kind::SpecRent,
            geography,
            property: None,
            bedrooms,
        }));
    }
    strata
}

fn capture(
    live: bool,
    mut query: impl FnMut(Stratum, &'static str) -> Result<Option<f64>>,
) -> Result<Vec<Row>> {
    let mut rows = Vec::new();
    for stratum in strata() {
        let count = query(stratum, "count")?;
        if !live {
            continue;
        }
        let Some(count) = count.filter(|count| *count >= MIN_N) else {
            continue;
        };
        let mut quantiles = [0.0; QUANTILES.len()];
        let mut complete = true;
        for ((_, aggregation), quantile) in QUANTILES.into_iter().zip(&mut quantiles) {
            match query(stratum, aggregation)? {
                Some(value) => *quantile = value,
                None => complete = false,
            }
        }
        if complete {
            rows.push(Row {
                stratum,
                count: count as u64,
                quantiles,
            });
        }
    }
    Ok(rows)
}

fn check_sanity(rows: &[Row]) -> Result<()> {
    let mut failures = 0;
    for (kind, geography, property, beds, low, high) in CHECKS {
        let value = rows
            .iter()
            .find(|row| {
                row.stratum.kind == kind
                    && row.stratum.geography.key == geography
                    && row.stratum.property.is_some_and(|p| p.key == property)
                    && row.stratum.bedrooms == beds
            })
            .map(|row| row.quantiles[2]);
        if !value.is_some_and(|value| (f64::from(low)..=f64::from(high)).contains(&value)) {
            let value = value.map_or_else(|| "missing".to_owned(), |value| value.to_string());
            eprintln!(
                "SANITY FAIL: {} {geography}/{property}/{beds}BR = {value} outside [{low}, {high}]",
                kind.table()
            );
            failures += 1;
        }
    }
    if failures > 0 {
        bail!("{failures} sanity-band violations. Snapshot was not written");
    }
    Ok(())
}

fn run(args: Args) -> Result<()> {
    let shared = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let checkout = shared
        .parent()
        .filter(|parent| parent.join(".git").exists())
        .unwrap_or(&shared);
    // This must happen before the first billable request.
    let destination = if args.live {
        Some(external_directory(args.output.as_deref(), checkout)?)
    } else {
        None
    };
    let key = env::var("HOUSKI_API_KEY")
        .ok()
        .filter(|key| !key.is_empty());
    let Some(key) = key else {
        bail!("set HOUSKI_API_KEY (or set -a && source .env && set +a)")
    };
    let mut client = Houski::new(key, args.live);
    let rows = capture(args.live, |stratum, aggregation| {
        client.query(stratum, aggregation)
    })?;
    let Some(destination) = destination else {
        let estimate = client.calls as f64 * 2.5;
        println!(
            "quote: {} count-calls probed; full live capture ≈ {estimate:.0} calls ≈ ${:.2}. Rerun with --live.",
            client.calls,
            estimate / 100.0,
        );
        return Ok(());
    };

    check_sanity(&rows)?;
    let date = Local::now().date_naive();
    let cpi = rent_cpi();
    let counts = write_snapshot(&destination, checkout, &rows, date, cpi.as_ref(), &client)?;
    println!(
        "wrote {} price + {} rent + {} spec_rent rows to {}\nspent: {} calls, ${:.2} USD",
        counts[0],
        counts[1],
        counts[2],
        destination.display(),
        client.calls,
        client.cost_cents / 100.0
    );
    Ok(())
}

fn main() -> Result<()> {
    run(Args::parse())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quote_only_probes_the_same_96_count_strata() {
        let mut count = 0;
        let rows = capture(false, |stratum, aggregation| {
            assert_eq!(aggregation, "count");
            assert!(stratum.kind != Kind::Rent || stratum.property.unwrap().key != "detached");
            assert_eq!(stratum.property.is_none(), stratum.kind == Kind::SpecRent);
            count += 1;
            Ok(None)
        })
        .unwrap();
        assert_eq!(count, 96);
        assert!(rows.is_empty());
    }

    #[test]
    fn live_omits_thin_and_incomplete_strata_but_checks_all_five_quantiles() {
        let mut quantile_calls = 0;
        let mut counts = 0;
        let rows = capture(true, |stratum, aggregation| {
            if aggregation == "count" {
                counts += 1;
                return Ok(Some(
                    if stratum.geography.key == "burnaby" && stratum.bedrooms == 2 {
                        30.0
                    } else {
                        29.0
                    },
                ));
            }
            quantile_calls += 1;
            Ok((stratum.kind != Kind::SpecRent || aggregation != "quantile-90").then_some(10.0))
        })
        .unwrap();
        assert_eq!(counts, 96);
        assert_eq!(quantile_calls, 30);
        assert_eq!(rows.len(), 5);
        assert!(
            rows.iter()
                .all(|row| row.count == 30 && row.stratum.kind != Kind::SpecRent)
        );
        assert!(check_sanity(&rows).is_err());
    }
}

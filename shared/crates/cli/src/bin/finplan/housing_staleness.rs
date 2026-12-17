//! `finplan housing-staleness` — the pipeline's data-freshness gate.
//!
//! Loads the embedded housing snapshot + whole-house listings band and checks
//! every source's vintage against its declared `max_age_months` (the
//! [`AnchorTable::staleness`] read the viewer's banner uses). Exit 0 = fresh;
//! exit 1 = at least one source is stale or has an unknown vintage — an
//! expensive box run should REFUSE to compute on it (override deliberately,
//! per-invocation, with the wrapping script's `SKIP_STALENESS=1`).
//!
//! Unknown vintages fail the gate: "do not trust" is not "fresh".

use anyhow::Result;
use clap::Args;

#[derive(Args)]
pub struct HousingStalenessArgs {
    /// Override "now" as `YYYY-MM` (tests / reproducing an old gate verdict).
    #[arg(long = "now")]
    pub now: Option<String>,
}

pub fn run(args: HousingStalenessArgs) -> Result<()> {
    let now = match &args.now {
        Some(s) => home_cost::Vintage::parse(s)
            .ok_or_else(|| anyhow::anyhow!("--now must be YYYY-MM, got {s:?}"))?,
        None => {
            let today = chrono::Local::now().date_naive();
            use chrono::Datelike;
            home_cost::Vintage::new(today.year(), today.month())
                .expect("chrono month is always 1..=12")
        }
    };
    let table = home_cost::AnchorTable::embedded()?;
    let mut any_bad = false;
    for s in table.staleness(now) {
        let (mark, verdict) = match (&s.vintage, s.stale) {
            (None, _) => ("✗", "UNKNOWN VINTAGE (do not trust)".to_string()),
            (Some(_), true) => ("✗", format!("STALE ({} mo old)", s.age_months.unwrap_or(0))),
            (Some(_), false) => ("✓", format!("fresh ({} mo old)", s.age_months.unwrap_or(0))),
        };
        if mark == "✗" {
            any_bad = true;
        }
        let vin = s
            .vintage
            .map(|v| format!("{:04}-{:02}", v.year, v.month))
            .unwrap_or_else(|| "?".to_string());
        println!("{mark} {:18} vintage {vin}  {verdict}", s.source);
    }
    if any_bad {
        anyhow::bail!(
            "housing data is stale — refresh the external snapshot with \
             tools/housing_snapshot/capture.sh --live --output /absolute/new-dataset \
             and/or refresh the whole-house listings sweep. Select the refreshed \
             external dataset, rebuild, and re-run"
        );
    }
    println!("housing data fresh — gate open");
    Ok(())
}

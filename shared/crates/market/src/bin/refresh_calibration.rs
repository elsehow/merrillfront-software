//! Refresh `data/calibration/snapshot.toml` by fetching live FRED + Treasury
//! + Shiller inputs and running the vendored upstream processor.
//!
//! Usage:
//!     FRED_API_KEY=... cargo run -p market --features refresh-bin --bin refresh_calibration
//!
//! See README.md → "Refreshing calibration" for cadence guidance.

use std::path::PathBuf;

use chrono::Datelike;
use market::calibration::fetch::{fetch_fred_sp500, fetch_shiller_xls, fetch_treasury_20yr_tips};
use market::calibration::process::{
    ProcessorInputs, process_regression_prediction_20yr_tips_yield,
};
use market::calibration::shiller::{ShillerRealEarnings, process_shiller_real_earnings};
use market::calibration::snapshot::{Inputs, Outputs, Provenance, SnapshotToml};

const SNAPSHOT_PATH: &str = "data/calibration/snapshot.toml";

#[tokio::main]
async fn main() {
    let fred_api_key = std::env::var("FRED_API_KEY").expect(
        "FRED_API_KEY env var is required. Copy .env.example to .env and fill in \
         your key (free at https://fred.stlouisfed.org/docs/api/api_key.html); \
         see README.md → Refreshing calibration.",
    );

    let now_year = chrono::Utc::now().date_naive().year();
    eprintln!("[refresh] fetching SP500 (FRED), 20yr TIPS (Treasury), Shiller xls in parallel...");
    let (sp500_res, tips_res, shiller_res) = futures::join!(
        fetch_fred_sp500(&fred_api_key, /* lookback_days */ 30),
        fetch_treasury_20yr_tips(now_year),
        fetch_shiller_xls(),
    );
    let (sp500_value, sp500_ts) = sp500_res.expect("FRED SP500 fetch failed");
    let (tips_value, tips_ts) = tips_res.expect("Treasury TIPS fetch failed");
    let (shiller_url, shiller_bytes) = shiller_res.expect("Shiller xls fetch failed");
    let earnings: ShillerRealEarnings = process_shiller_real_earnings(&shiller_bytes)
        .expect("Shiller xls parse failed — eyeball ie_data.xls schema and regenerate the fixture");

    // v1.0.3 validation layer 2: runtime range check on parsed real-earnings.
    let v = earnings.value_usd;
    assert!(
        (50.0..=500.0).contains(&v),
        "Shiller real_earnings_10yr = {} is outside plausible USD/share range [50.0, 500.0]. \
         Column lookup likely broken; inspect ie_data.xls and regenerate the fixture.",
        v
    );

    eprintln!(
        "[refresh] SP500 = {:.2}    TIPS_20yr = {:.4}    real_earnings_10yr = {:.2} \
         (window {} .. {})",
        sp500_value,
        tips_value,
        earnings.value_usd,
        earnings.window_start.as_string(),
        earnings.window_end.as_string(),
    );

    let inputs = ProcessorInputs {
        sp500_closing_value: sp500_value,
        real_earnings_10yr: earnings.value_usd,
        tips_yield_20yr: tips_value,
    };

    // Reject a degenerate fetch LOUDLY before it can be processed and written
    // into the snapshot. The processor itself does not validate inputs; a
    // zero/negative/non-finite price or an implausible TIPS yield would
    // otherwise produce non-finite calibration constants that silently poison
    // every Monte-Carlo path.
    inputs.validate().unwrap_or_else(|e| {
        panic!(
            "[refresh] ABORTING: live calibration inputs failed validation: {e}\n\
             Refusing to write {SNAPSHOT_PATH}. Inspect the FRED/Treasury/Shiller \
             fetch above; do not commit a poisoned snapshot."
        )
    });

    let derived = process_regression_prediction_20yr_tips_yield(inputs);

    let now_ms = chrono::Utc::now().timestamp_millis();
    let now_date = chrono::Utc::now()
        .date_naive()
        .format("%Y-%m-%d")
        .to_string();

    let snapshot = SnapshotToml {
        provenance: Provenance {
            snapshot_date: now_date,
            upstream_repo: std::env::var("UPSTREAM_TPAW_PATH")
                .unwrap_or_else(|_| "~/Projects/tpaw".into()),
            upstream_git_sha: git_rev_parse_upstream(),
            historical_returns_version: "v7".into(),
            sp500_source: "FRED SP500".into(),
            real_earnings_source: format!(
                "Shiller ie_data.xls (live); window {} .. {}",
                earnings.window_start.as_string(),
                earnings.window_end.as_string(),
            ),
            tips_yield_source: "Treasury.gov daily-real-yield-curve CSV, 20yr column".into(),
            shiller_url: Some(shiller_url),
            shiller_last_row_date: Some(earnings.window_end.as_string()),
            shiller_xls_sha256: Some(earnings.xls_sha256_hex.clone()),
        },
        inputs: Inputs {
            sp500_closing_value: sp500_value,
            real_earnings_10yr: earnings.value_usd,
            tips_yield_20yr: tips_value,
            snapshot_date_ms: now_ms,
            sp500_closing_time_ms: Some(sp500_ts),
            tips_closing_time_ms: Some(tips_ts),
            real_earnings_window_start: Some(earnings.window_start.as_string()),
            real_earnings_window_end: Some(earnings.window_end.as_string()),
        },
        outputs: Outputs {
            expected_annual_stocks: derived.expected_annual_stocks,
            expected_annual_bonds: derived.expected_annual_bonds,
            expected_monthly_stocks: derived.expected_monthly_stocks,
            expected_monthly_bonds: derived.expected_monthly_bonds,
            annual_empirical_log_variance_stocks: derived.annual_empirical_log_variance_stocks,
            // λ is a GLOBAL swappable constant, NOT market-fetched (n7b / ADR
            // 0057): write the documented default (0.06, Boyer 2019). Hand-edit
            // the snapshot to run a λ sensitivity.
            annuity_loading_lambda: 0.06,
            // Life-insurance factors are GLOBAL swappable constants, NOT
            // market-fetched (zrxu / ADR 0058): write the npq0-calibrated
            // defaults (term 0.4168, permanent 1.3871 — bare multipliers, the
            // term < 1 population→select-insured discount). Hand-edit for a
            // sensitivity.
            term_life_factor: 0.4168,
            permanent_life_factor: 1.3871,
            // (IDI is a CONFIGURED household product now, not a calibration
            // factor — ADR 0070 removed `di_premium_factor`.)
        },
    };

    let text = toml::to_string_pretty(&snapshot).expect("serialize snapshot");
    let path = PathBuf::from(SNAPSHOT_PATH);
    print_diff_if_any(&path, &text);
    std::fs::write(&path, text).expect("write snapshot.toml");
    eprintln!("[refresh] wrote {SNAPSHOT_PATH}");
}

fn git_rev_parse_upstream() -> String {
    let upstream = std::env::var("UPSTREAM_TPAW_PATH").unwrap_or_else(|_| {
        format!(
            "{}/Projects/tpaw",
            std::env::var("HOME").unwrap_or_default(),
        )
    });
    match std::process::Command::new("git")
        .args(["-C", &upstream, "rev-parse", "HEAD"])
        .output()
    {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        _ => "unknown (set UPSTREAM_TPAW_PATH if upstream tpaw is checked out elsewhere)".into(),
    }
}

fn print_diff_if_any(path: &std::path::Path, new_text: &str) {
    let Ok(old) = std::fs::read_to_string(path) else {
        eprintln!(
            "[refresh] no prior snapshot at {} — writing fresh",
            path.display()
        );
        return;
    };
    let diffs: Vec<_> = old
        .lines()
        .zip(new_text.lines())
        .filter(|(a, b)| a != b)
        .take(20)
        .collect();
    if !diffs.is_empty() {
        eprintln!("[refresh] changes vs prior snapshot (first 20 differing lines):");
        for (a, b) in diffs {
            eprintln!("    - {a}");
            eprintln!("    + {b}");
        }
    } else {
        eprintln!("[refresh] no line-level changes vs prior snapshot");
    }
}

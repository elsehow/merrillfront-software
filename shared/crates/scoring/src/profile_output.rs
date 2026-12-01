//! Output shaping for the `--emit_monthly_profile` / per-path CSV diagnostics
//! (merrillfront-zyvj, merrillfront-c5e4): fold per-path [`MonthlyProfile`]s
//! into cohort rows / flat per-path rows and write them as CSV. Library-side
//! twin of the `finplan score` emit flags so the shaping is unit-testable and
//! reusable outside the bin.

use std::path::Path;

use anyhow::Context;
use domain::time::Timestamp;

use crate::score::MonthlyProfile;
use crate::stats::median_of;

/// One per-month row of the `--emit_monthly_profile` cohort profile
/// (merrillfront-zyvj). Aggregates the per-path [`MonthlyProfile`]s
/// across paths ALIVE at that month (`n_alive`), so late-life months are
/// averaged over the survivors — the survival weighting that matters for a
/// longevity intervention. Means are over alive paths; medians are robust
/// central tendency (matching the `lifestyle_surplus_med` axis statistic).
#[derive(serde::Serialize)]
pub struct MonthlyProfileRow {
    pub month_index: u32,
    pub year: i32,
    pub month: u32,
    /// Whether `month_index` is in the fixed 2036–2046 `lifestyle_surplus`
    /// window — the whole point of the diagnostic: surplus lift OUT of window is
    /// invisible to the scored axis.
    pub in_window: bool,
    pub n_alive: usize,
    pub mean_planned_flex: f64,
    pub mean_realized_flex_plus_disc: f64,
    pub mean_surplus: f64,
    pub median_surplus: f64,
    pub mean_flex_shortfall: f64,
    pub median_flex_shortfall: f64,
}

/// Calendar `(year, month)` of month-index `idx` (0 = horizon start). Mirrors
/// `monthly_turns`' arithmetic.
pub(crate) fn year_month_of_index(start: Timestamp, idx: u32) -> (i32, u32) {
    let d0 = start.date();
    let total = d0.month() as i32 - 1 + idx as i32;
    let y = d0.year() + total.div_euclid(12);
    let m = total.rem_euclid(12) + 1;
    (y, m as u32)
}

/// Fold per-path [`MonthlyProfile`]s into one cohort row per month over
/// the longest lived horizon, averaging/medianing over the paths alive at each
/// month. The single source of truth for both the JSON `monthly_profile` array
/// and the optional CSV.
pub fn aggregate_monthly_profiles(
    profiles: &[MonthlyProfile],
    horizon_start: Timestamp,
) -> Vec<MonthlyProfileRow> {
    let max_cap = profiles.iter().map(|p| p.cap).max().unwrap_or(0);
    let window = profiles.first().map(|p| p.window.clone()).unwrap_or(0..0);
    let mut rows = Vec::with_capacity(max_cap as usize);
    for m in 0..max_cap {
        let mi = m as usize;
        let mut surplus = Vec::new();
        let mut shortfall = Vec::new();
        let (mut planned, mut realized) = (0.0_f64, 0.0_f64);
        for p in profiles {
            if m < p.cap {
                planned += p.planned_flex[mi];
                realized += p.realized_flex_plus_disc[mi];
                surplus.push(p.surplus_pos[mi]);
                shortfall.push(p.flex_shortfall_pos[mi]);
            }
        }
        let n = surplus.len();
        let denom = n.max(1) as f64;
        let (year, month) = year_month_of_index(horizon_start, m);
        rows.push(MonthlyProfileRow {
            month_index: m,
            year,
            month,
            in_window: window.contains(&m),
            n_alive: n,
            mean_planned_flex: planned / denom,
            mean_realized_flex_plus_disc: realized / denom,
            mean_surplus: surplus.iter().sum::<f64>() / denom,
            median_surplus: median_of(&surplus),
            mean_flex_shortfall: shortfall.iter().sum::<f64>() / denom,
            median_flex_shortfall: median_of(&shortfall),
        });
    }
    rows
}

/// Write the cohort monthly profile as CSV (one row per month) for plotting.
pub fn write_monthly_profile_csv(path: &Path, rows: &[MonthlyProfileRow]) -> anyhow::Result<()> {
    use std::io::Write;
    let mut f = std::fs::File::create(path)
        .with_context(|| format!("creating monthly-profile CSV {}", path.display()))?;
    writeln!(
        f,
        "month_index,year,month,in_window,n_alive,mean_planned_flex,\
         mean_realized_flex_plus_disc,mean_surplus,median_surplus,mean_flex_shortfall,\
         median_flex_shortfall"
    )?;
    for r in rows {
        writeln!(
            f,
            "{},{},{},{},{},{},{},{},{},{},{}",
            r.month_index,
            r.year,
            r.month,
            r.in_window,
            r.n_alive,
            r.mean_planned_flex,
            r.mean_realized_flex_plus_disc,
            r.mean_surplus,
            r.median_surplus,
            r.mean_flex_shortfall,
            r.median_flex_shortfall
        )?;
    }
    Ok(())
}

/// One calendar-year row of the spending-adherence null (ADR 0104 §4): the
/// across-path distribution of annualized realized flex+disc spend for that
/// year. The observed TTM run-rate's position in `annual_flex` is the "%ile
/// world"; its two-sided tail probability is the Monte-Carlo p-value.
#[derive(serde::Serialize)]
pub struct SpendingNullYear {
    pub year: i32,
    /// Horizon months belonging to this calendar year (12 for interior years;
    /// fewer for the partial boundary years where the horizon starts/ends
    /// mid-year). Annualization scales the lived sum by `12 / ym_count`.
    pub ym_count: u32,
    /// Paths that lived the whole of this calendar year's horizon months
    /// (survivor-consistent; falls as paths die — a mid-year death drops the
    /// path from this year rather than scaling a stub up).
    pub n: usize,
    /// 101-point P0..P100 quantiles of annualized realized flex+disc spend
    /// across covering paths (real USD). Same shape + quantile convention as
    /// `wealth.json`'s `nw[101]`, so the web viewer's `pctile` reads it directly.
    pub annual_flex: Vec<f64>,
    /// Median annualized plan flex *target* across covering paths — the
    /// reference line for the effect-size reading ("≈$X / Y% above plan").
    pub planned_p50: f64,
}

/// 101-point P0..P100 quantiles of a sample, linear-interpolated on the SORTED
/// values at index `(k/100)·(n−1)` — the exact rule the web viewer's `pctile`
/// uses, so the artifact and the frontend agree. Empty sample ⇒ all-zero.
pub(crate) fn quantiles_101(sorted: &[f64]) -> Vec<f64> {
    if sorted.is_empty() {
        return vec![0.0; 101];
    }
    let n = sorted.len();
    (0..=100)
        .map(|k| {
            let pos = (k as f64 / 100.0) * (n as f64 - 1.0);
            let lo = pos.floor() as usize;
            let hi = pos.ceil() as usize;
            sorted[lo] + (sorted[hi] - sorted[lo]) * (pos - lo as f64)
        })
        .collect()
}

/// Reduce per-path [`MonthlyProfile`]s into the per-calendar-year spending null
/// (ADR 0104 §4): for each year, the across-path distribution of annualized
/// realized flex+disc spend over paths that fully covered that year's horizon
/// months. Partial *boundary* years (horizon start/end mid-year) are annualized
/// by `12 / ym_count`; a mid-year death drops the path from that year
/// (survivor-consistent), never scaled up. The flex bucket only — essentials
/// are a degenerate null handled on effect size against the authored schedule.
pub fn aggregate_spending_null(
    profiles: &[MonthlyProfile],
    horizon_start: Timestamp,
) -> Vec<SpendingNullYear> {
    let max_cap = profiles.iter().map(|p| p.cap).max().unwrap_or(0);
    // Group horizon month-indices by calendar year (BTreeMap ⇒ ascending year).
    let mut idx_by_year: std::collections::BTreeMap<i32, Vec<u32>> = Default::default();
    for m in 0..max_cap {
        let (y, _) = year_month_of_index(horizon_start, m);
        idx_by_year.entry(y).or_default().push(m);
    }
    let mut rows = Vec::with_capacity(idx_by_year.len());
    for (year, months) in idx_by_year {
        let ym_count = months.len() as u32;
        let scale = 12.0 / ym_count as f64;
        let mut realized: Vec<f64> = Vec::new();
        let mut planned: Vec<f64> = Vec::new();
        for p in profiles {
            // Path must have lived ALL of this year's horizon months.
            if months.iter().all(|&m| m < p.cap) {
                let r: f64 = months
                    .iter()
                    .map(|&m| p.realized_flex_plus_disc[m as usize])
                    .sum();
                let pl: f64 = months.iter().map(|&m| p.planned_flex[m as usize]).sum();
                realized.push(r * scale);
                planned.push(pl * scale);
            }
        }
        realized.sort_by(|a, b| a.partial_cmp(b).expect("flex spend is finite"));
        rows.push(SpendingNullYear {
            year,
            ym_count,
            n: realized.len(),
            annual_flex: quantiles_101(&realized),
            planned_p50: median_of(&planned),
        });
    }
    rows
}

/// One per-path, per-month row of the `--monthly_profile_per_path_csv` dump
/// (merrillfront-c5e4). Unlike the cohort `MonthlyProfileRow`, this keeps full
/// per-path resolution so the upside-metric bake-off can apply arbitrary
/// over-time AND cross-path aggregators (time-percentiles, ICU-on-surplus(γ),
/// concave p-norms) + bootstrap-over-paths noise offline — none of which are
/// recoverable from cohort means/medians.
///
/// `planned_flex` + `realized_flex_plus_disc` are the un-clamped spend *levels*
/// (real USD, CAD-valued at the path rate). They carry the raw material for the
/// spending-adherence null (ADR 0104 §4): `surplus_pos` / `flex_shortfall_pos`
/// are one-sided clamps of the gap, so a *two-sided* "is our run-rate typical of
/// the plan?" test needs the realized level itself. Appended after the clamped
/// columns so positional readers of the original five are unaffected.
pub struct PerPathProfileRow {
    pub seed: u64,
    pub month_index: u32,
    pub in_window: bool,
    pub surplus_pos: f64,
    pub flex_shortfall_pos: f64,
    /// Plan flex target this month (the reference line for effect size).
    pub planned_flex: f64,
    /// Realized flexible + discretionary spend this month — the flex bucket's
    /// level, quantiled across paths per calendar year to form the empirical
    /// adherence null (ADR 0104).
    pub realized_flex_plus_disc: f64,
}

/// Flatten per-path [`MonthlyProfile`]s into one row per (path, lived
/// month). `seeds[i]` labels `profiles[i]` (both are in `trial.seeds` order —
/// `run_experiment_with_rewriter` preserves it). Pure + unit-tested; the file
/// writer is a thin loop over this.
pub fn per_path_profile_rows(seeds: &[u64], profiles: &[MonthlyProfile]) -> Vec<PerPathProfileRow> {
    let mut rows = Vec::new();
    for (seed, p) in seeds.iter().zip(profiles.iter()) {
        for m in 0..p.cap {
            let mi = m as usize;
            rows.push(PerPathProfileRow {
                seed: *seed,
                month_index: m,
                in_window: p.window.contains(&m),
                surplus_pos: p.surplus_pos[mi],
                flex_shortfall_pos: p.flex_shortfall_pos[mi],
                planned_flex: p.planned_flex[mi],
                realized_flex_plus_disc: p.realized_flex_plus_disc[mi],
            });
        }
    }
    rows
}

/// Write the per-path monthly surplus/shortfall as CSV — one row per (path,
/// lived month). ~`n_paths × lived_months` rows (≈1.6 MB at 512 paths); the raw
/// the bake-off consumes offline.
pub fn write_per_path_monthly_csv(
    path: &Path,
    seeds: &[u64],
    profiles: &[MonthlyProfile],
) -> anyhow::Result<()> {
    use std::io::Write;
    let mut f = std::fs::File::create(path)
        .with_context(|| format!("creating per-path monthly-profile CSV {}", path.display()))?;
    writeln!(
        f,
        "seed,month_index,in_window,surplus_pos,flex_shortfall_pos,planned_flex,realized_flex_plus_disc"
    )?;
    for r in per_path_profile_rows(seeds, profiles) {
        writeln!(
            f,
            "{},{},{},{},{},{},{}",
            r.seed,
            r.month_index,
            r.in_window,
            r.surplus_pos,
            r.flex_shortfall_pos,
            r.planned_flex,
            r.realized_flex_plus_disc
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn per_path_profile_rows_flatten_lived_months_with_seed_and_window() {
        // Two paths with different lived caps; rows = one per (path, lived
        // month), labeled with the path's seed and tagged in/out of window.
        let p0 = MonthlyProfile {
            cap: 3,
            window: 1..3, // months 1,2 in-window
            planned_flex: vec![100.0, 110.0, 120.0],
            realized_flex: vec![0.0; 3],
            realized_flex_plus_disc: vec![100.0, 130.0, 90.0],
            surplus_pos: vec![10.0, 20.0, 30.0],
            flex_shortfall_pos: vec![0.0, 5.0, 0.0],
        };
        let p1 = MonthlyProfile {
            cap: 2, // shorter lifespan
            window: 1..3,
            planned_flex: vec![100.0, 110.0],
            realized_flex: vec![0.0; 2],
            realized_flex_plus_disc: vec![80.0, 200.0],
            surplus_pos: vec![1.0, 2.0],
            flex_shortfall_pos: vec![7.0, 0.0],
        };
        let rows = per_path_profile_rows(&[42, 99], &[p0, p1]);
        // 3 lived months for seed 42 + 2 for seed 99.
        assert_eq!(rows.len(), 5);
        // First row: seed 42, month 0, out of window, surplus 10, shortfall 0.
        assert_eq!(rows[0].seed, 42);
        assert_eq!(rows[0].month_index, 0);
        assert!(!rows[0].in_window);
        assert_eq!(rows[0].surplus_pos, 10.0);
        // The appended un-clamped levels (ADR 0104): plan target + realized
        // flex+disc, carried straight from the profile.
        assert_eq!(rows[0].planned_flex, 100.0);
        assert_eq!(rows[0].realized_flex_plus_disc, 100.0);
        // Month 1 of seed 42 is in-window.
        assert_eq!(rows[1].month_index, 1);
        assert!(rows[1].in_window);
        assert_eq!(rows[1].flex_shortfall_pos, 5.0);
        assert_eq!(rows[1].realized_flex_plus_disc, 130.0);
        // Seed 99 starts at row 3 and only contributes its 2 lived months.
        assert_eq!(rows[3].seed, 99);
        assert_eq!(rows[3].surplus_pos, 1.0);
        // Realized below plan (80 < 100) on the seed-99 month-0 row.
        assert_eq!(rows[3].planned_flex, 100.0);
        assert_eq!(rows[3].realized_flex_plus_disc, 80.0);
        assert_eq!(rows[4].month_index, 1);
        assert_eq!(rows[4].realized_flex_plus_disc, 200.0);
        assert!(rows.iter().filter(|r| r.seed == 99).count() == 2);
    }

    #[test]
    fn per_path_csv_appends_level_columns_after_clamped() {
        // The CSV header + a data row carry the appended planned_flex /
        // realized_flex_plus_disc columns AFTER the original five (positional
        // readers of the first five are unaffected — ADR 0104 §4).
        let p = MonthlyProfile {
            cap: 1,
            window: 0..0,
            planned_flex: vec![100.0],
            realized_flex: vec![0.0],
            realized_flex_plus_disc: vec![130.0],
            surplus_pos: vec![30.0],
            flex_shortfall_pos: vec![0.0],
        };
        let dir = std::env::temp_dir().join(format!("per_path_csv_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("per_path.csv");
        write_per_path_monthly_csv(&path, &[7], std::slice::from_ref(&p)).unwrap();
        let csv = std::fs::read_to_string(&path).unwrap();
        let mut lines = csv.lines();
        assert_eq!(
            lines.next().unwrap(),
            "seed,month_index,in_window,surplus_pos,flex_shortfall_pos,planned_flex,realized_flex_plus_disc"
        );
        // seed,month,in_window,surplus,shortfall,planned,realized
        assert_eq!(lines.next().unwrap(), "7,0,false,30,0,100,130");
        std::fs::remove_dir_all(&dir).ok();
    }

    fn flat_profile(cap: u32, planned: f64, realized: f64) -> MonthlyProfile {
        let n = cap as usize;
        MonthlyProfile {
            cap,
            window: 0..0,
            planned_flex: vec![planned; n],
            realized_flex: vec![0.0; n],
            realized_flex_plus_disc: vec![realized; n],
            surplus_pos: vec![0.0; n],
            flex_shortfall_pos: vec![0.0; n],
        }
    }

    #[test]
    fn spending_null_quantiles_annual_flex_per_full_year() {
        use domain::time::{Date, Timestamp};
        // Horizon starts in January ⇒ 2026 is a full 12-month calendar year.
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        // Three paths spending 1000/2000/3000 per month ⇒ annual 12k/24k/36k.
        let profiles = vec![
            flat_profile(12, 1000.0, 1000.0),
            flat_profile(12, 1000.0, 2000.0),
            flat_profile(12, 1000.0, 3000.0),
        ];
        let rows = aggregate_spending_null(&profiles, start);
        assert_eq!(rows.len(), 1);
        let y = &rows[0];
        assert_eq!(y.year, 2026);
        assert_eq!(y.ym_count, 12);
        assert_eq!(y.n, 3);
        assert_eq!(y.annual_flex.len(), 101);
        assert_eq!(y.annual_flex[0], 12_000.0); // P0
        assert_eq!(y.annual_flex[50], 24_000.0); // P50
        assert_eq!(y.annual_flex[100], 36_000.0); // P100
        assert_eq!(y.planned_p50, 12_000.0); // 12 × 1000
    }

    #[test]
    fn spending_null_annualizes_boundary_year_and_drops_mid_year_deaths() {
        use domain::time::{Date, Timestamp};
        // Horizon starts in July ⇒ 2026 has only 6 horizon months (Jul–Dec),
        // 2027 begins at month index 6.
        let start = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap());
        let p_full = flat_profile(12, 500.0, 1000.0); // lives the whole window
        let p_dies = flat_profile(3, 500.0, 1000.0); // dies after 3 months
        let rows = aggregate_spending_null(&[p_full, p_dies], start);
        assert_eq!(rows.len(), 2);

        let y26 = &rows[0];
        assert_eq!(y26.year, 2026);
        assert_eq!(y26.ym_count, 6);
        // Only the full path covers all 6 of 2026's months; the mid-year death
        // (cap 3) is dropped, not scaled up.
        assert_eq!(y26.n, 1);
        // Annualized: 6 × 1000 = 6000, × (12/6) = 12000.
        assert_eq!(y26.annual_flex[50], 12_000.0);
        assert_eq!(y26.planned_p50, 6_000.0); // 6 × 500 × 2

        let y27 = &rows[1];
        assert_eq!(y27.year, 2027);
        assert_eq!(y27.ym_count, 6);
        assert_eq!(y27.n, 1); // only the full path reaches 2027
    }
}

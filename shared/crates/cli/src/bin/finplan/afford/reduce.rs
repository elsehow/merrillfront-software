//! `finplan afford reduce` — one swept cell → one `grid_afford.json` cell block.
//!
//! Reads the two artifacts a single `score` pass emits for a cell (since
//! 2026-08-02 they come from ONE simulation — the combined arm in `score/run.rs`)
//! and folds them into the block `web/src/schemas.ts::AffordCellSchema` defines:
//!
//! ```text
//! { pairs, reserve_ess, reserve_goals, tw, goals, ess, n }
//! ```
//!
//! Everything monetary is emitted in **$M real** — the unit the viewer renders
//! (`fmtM` multiplies by 1e6) — and every percentage as an integer 0..100.
//!
//! ## What the reduction is
//!
//! **`pairs`** — `[W2057, terminal_wealth]` per future, in CRN order (index `i`
//! is the same future in both legs, which is what lets the viewer turn the
//! reserve knob and watch gift and estate move together). `W2057` is the
//! portfolio balance at the gift instant — January 2057, the eldest child's
//! 30th birthday — located by calendar date against the trace's own horizon
//! rather than by a fixed month index. An omitted future must have a complete
//! trace ending before that month, reconciled against its scored lifespan.
//! Missing live observations, truncated traces, and unknown seeds are errors.
//!
//! **`reserve_ess` / `reserve_goals`** — the survival-weighted present value, at
//! a constant real rate (`--reserve-real-rate`, default 2%), of the spending the
//! household still has to fund from 2057 to death: essentials only, and
//! essentials + goals. Survival weighting is EMPIRICAL — a future contributes to
//! month `k` only if it is still alive there — so summing each month's target
//! across all futures and dividing by the number alive at 2057 gives
//! `E[spend at k] = S(k) · E[spend | alive]` directly, with no mortality table
//! needed. That keeps this reducer pure over the CSVs.
//!
//! **ADR 0126 §2 replaces this** with a path-priced SPIA (`strategy::annuity::pricing::solve_premium`:
//! the path's `cad_long_rate` at the purchase month, the load λ, J&S-100 joint
//! survival) — which cannot be computed from a CSV, because the path's rate and
//! the mortality curve live inside the simulation. That swap therefore belongs
//! in the score fold, not here; it is tracked separately. What this constant-rate
//! reserve CANNOT show is the inflation risk of a nominal annuity — it is
//! deterministic by construction — and the seam is `reserve_pv` below.
//!
//! **`goals` / `ess`** — per-goal attainment (`s`) and its spread across futures
//! (`d`, `c`) in ten buckets. The buckets are futures ordered **worst→best by
//! terminal wealth**: one common ordering for every goal, so a row reads as "how
//! does this goal fare in bad worlds versus good ones" and rows are comparable
//! down the ledger. (Ordering each goal by its own score would make every strip
//! monotone by construction and say nothing.)

use anyhow::{Context, Result, bail};
use clap::Args;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::path::PathBuf;

/// The `PathScore` scalar columns `score/output.rs::path_score_columns` appends
/// after the goal columns. Anything in the header that is not one of these and
/// not `seed` is a goal id — the same self-syncing rule
/// `tools/plan-viewer/_pv_common.py::_NON_GOAL_COLS` uses, so a new `PathScore`
/// field shows up as a new column in both places or neither.
const NON_GOAL_COLS: [&str; 5] = [
    "seed",
    "essential_shortfall",
    "lifespan_months",
    "terminal_wealth",
    "prescribed_equity_pct",
];

/// The gift instant: January 2057, the eldest child's 30th birthday. Named as a
/// DATE rather than as a month index, because an index is only January 2057 for
/// one particular horizon start — move the plan's `evaluation_date` by a month
/// and a hardcoded index silently reads the wrong date, with nothing in the
/// artifact to show for it.
const DEFAULT_W_YEAR: i32 = 2057;
const DEFAULT_W_MONTH_OF_YEAR: u32 = 1;

/// Buckets in the `d` / `c` spread strips. The viewer renders exactly ten cells.
const DECILES: usize = 10;

/// A goal is "fully funded" on a future when its `[0,1]` native score reaches
/// 1.0. Compared with a tolerance because several units divide counts by counts.
const FULLY_FUNDED: f64 = 1.0 - 1e-9;

#[derive(Args)]
pub struct ReduceArgs {
    /// Directory holding one cell's sweep output (`scores.csv`, `trace.csv`).
    #[arg(long)]
    pub dir: PathBuf,
    /// Cell key this directory was swept for, e.g. `k2_cus_hrent_r47`.
    #[arg(long)]
    pub key: String,
    /// Where to write the reduced cell JSON (`{key, cell}`).
    #[arg(long)]
    pub out: PathBuf,
    /// Calendar year of the gift instant (net worth read there becomes `W2057`).
    #[arg(long, default_value_t = DEFAULT_W_YEAR)]
    pub w_year: i32,
    /// Calendar month (1-12) of the gift instant.
    #[arg(long, default_value_t = DEFAULT_W_MONTH_OF_YEAR)]
    pub w_month: u32,
    /// Real discount rate for the reserve PV. The seam ADR 0126 §2 replaces with
    /// the path's own `cad_long_rate` at the purchase month.
    #[arg(long, default_value_t = 0.02)]
    pub reserve_real_rate: f64,
}

pub fn run(args: ReduceArgs) -> Result<()> {
    crate::score_provenance::check_trace(
        &args.dir.join("scores.csv"),
        &args.dir.join("trace.csv"),
    )?;
    let scores = Scores::read(&args.dir.join("scores.csv"))?;
    let trace = TraceReduction::read(
        &args.dir.join("trace.csv"),
        args.w_year,
        args.w_month,
        &scores,
    )?;
    let cell = reduce_cell(&scores, &trace, args.reserve_real_rate)?;
    let doc = json!({ "key": args.key, "cell": cell, "cohort": {"scored": scores.rows.len(), "priced": trace.alive_at_w, "ended_before_gift": scores.rows.len() - trace.alive_at_w, "missing_snapshots": 0} });
    let f = std::fs::File::create(&args.out)
        .with_context(|| format!("creating {}", args.out.display()))?;
    serde_json::to_writer(std::io::BufWriter::new(f), &doc)?;
    eprintln!(
        "afford reduce: {} — {} future(s) priced of {} scored",
        args.key,
        cell["n"].as_u64().unwrap_or(0),
        scores.rows.len()
    );
    Ok(())
}

// ---- inputs -----------------------------------------------------------------

/// One future's row of `scores.csv`.
struct ScoreRow {
    seed: u64,
    goals: Vec<f64>,
    essential_shortfall: f64,
    terminal_wealth: f64,
    lifespan_months: Option<u32>,
}

/// `scores.csv` — per-path native goal scores plus the `PathScore` scalars, in
/// the trial's seed order (which IS the CRN order `pairs` must preserve).
struct Scores {
    goal_ids: Vec<String>,
    rows: Vec<ScoreRow>,
}

impl Scores {
    fn read(path: &std::path::Path) -> Result<Self> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("reading per-path scores {}", path.display()))?;
        Self::parse(&text).with_context(|| format!("parsing scores {}", path.display()))
    }

    fn parse(text: &str) -> Result<Self> {
        let mut lines = text.lines();
        let header: Vec<&str> = lines
            .next()
            .context("scores CSV is empty")?
            .split(',')
            .map(str::trim)
            .collect();
        crate::score_csv::validate_columns(&header)?;

        let col = |name: &str| header.iter().position(|h| *h == name);
        let seed_at = col("seed").context("scores.csv has no `seed` column")?;
        let ess_at =
            col("essential_shortfall").context("scores.csv has no `essential_shortfall` column")?;
        let tw_at = col("terminal_wealth").context("scores.csv has no `terminal_wealth` column")?;
        let lifespan_at = col("lifespan_months");
        let goal_cols: Vec<(usize, String)> = header
            .iter()
            .enumerate()
            .filter(|(_, h)| !NON_GOAL_COLS.contains(*h))
            .map(|(i, h)| (i, (*h).to_string()))
            .collect();

        let mut rows = Vec::new();
        let mut seeds = std::collections::HashSet::new();
        for (n, line) in lines.enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let f: Vec<&str> = line.split(',').collect();
            let field = |i: usize| -> Result<&str> {
                f.get(i)
                    .copied()
                    .with_context(|| format!("row {} is short", n + 2))
            };
            let get = |i| crate::score_csv::finite_number(field(i)?);
            let seed = crate::score_csv::parse_seed(field(seed_at)?)?;
            if !seeds.insert(seed) {
                bail!("duplicate seed {seed} at row {}", n + 2);
            }
            rows.push(ScoreRow {
                seed,
                goals: goal_cols
                    .iter()
                    .map(|(i, _)| crate::score_csv::goal_score(field(*i)?))
                    .collect::<Result<Vec<f64>>>()?,
                essential_shortfall: get(ess_at)?,
                terminal_wealth: get(tw_at)?,
                lifespan_months: lifespan_at
                    .map(|i| -> Result<u32> {
                        Ok(u32::try_from(crate::score_csv::parse_seed(field(i)?)?)?)
                    })
                    .transpose()?,
            });
        }
        if rows.is_empty() {
            bail!("scores CSV carries no scored paths");
        }
        Ok(Self {
            goal_ids: goal_cols.into_iter().map(|(_, id)| id).collect(),
            rows,
        })
    }
}

/// `trace.csv` reduced in one streaming pass: net worth at the gift instant per
/// future, and the post-2057 spending stream summed across futures.
struct TraceReduction {
    /// Net worth at `w_month`, by seed. Read-time reconciliation proves that
    /// an absent future ended before the gift instant; missing live snapshots fail.
    w_at: HashMap<u64, f64>,
    /// Futures alive at `w_month` — the denominator of the survival weight.
    alive_at_w: usize,
    /// `essential_target` summed over ALL futures, indexed by months past
    /// `w_month`. Dividing by `alive_at_w` yields the survival-weighted expected
    /// spend at that month.
    ess_sum: Vec<f64>,
    /// Same, for `essential_target + flex_target`.
    goals_sum: Vec<f64>,
}

impl TraceReduction {
    /// Stream the trace once. The gift instant is located by CALENDAR DATE: the
    /// horizon origin is recovered from the first row (`year`/`month` minus its
    /// own `month_index`), and the target index derived from it. A trace that
    /// never reaches the gift year is fatal rather than an empty grid — that is
    /// a mis-specified sweep, not a household with no futures.
    fn read(
        path: &std::path::Path,
        w_year: i32,
        w_month_of_year: u32,
        scores: &Scores,
    ) -> Result<Self> {
        let f = std::fs::File::open(path)
            .with_context(|| format!("reading trace {}", path.display()))?;
        Self::from_reader(std::io::BufReader::new(f), w_year, w_month_of_year, scores)
            .with_context(|| format!("validating trace {}", path.display()))
    }

    fn from_reader(
        reader: impl std::io::BufRead,
        w_year: i32,
        w_month_of_year: u32,
        scores: &Scores,
    ) -> Result<Self> {
        anyhow::ensure!(
            (1..=12).contains(&w_month_of_year),
            "gift month must be in 1..12"
        );
        let lifespans: HashMap<u64, u32> = scores.rows.iter().map(|r| {
            Ok((r.seed, r.lifespan_months.context("scores.csv needs lifespan_months to distinguish ended paths from missing trace rows")?))
        }).collect::<Result<_>>()?;
        let mut counts: HashMap<u64, u32> = HashMap::new();
        let mut lines = reader.lines();
        let header = lines.next().context("trace is empty")??;
        let header: Vec<&str> = header.split(',').map(str::trim).collect();
        crate::score_csv::validate_columns(&header)?;
        let col = |name: &str| -> Result<usize> {
            header
                .iter()
                .position(|h| *h == name)
                .with_context(|| format!("trace.csv has no `{name}` column"))
        };
        let (seed_at, month_at, year_col, moy_col, bal_at, ess_at, flex_at) = (
            col("seed")?,
            col("month_index")?,
            col("year")?,
            col("month")?,
            col("portfolio_balance")?,
            col("essential_target")?,
            col("flex_target")?,
        );
        let mut origin: Option<i64> = None;
        let mut w_at = HashMap::new();
        let mut ess_sum: Vec<f64> = Vec::new();
        let mut goals_sum: Vec<f64> = Vec::new();
        for (line_number, line) in lines.enumerate() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            let fields: Vec<&str> = line.split(',').collect();
            anyhow::ensure!(
                fields.len() == header.len(),
                "trace row {} has wrong column count",
                line_number + 2
            );
            let field = |i: usize| fields[i].trim();
            let seed = crate::score_csv::parse_seed(field(seed_at))?;
            let life = lifespans
                .get(&seed)
                .with_context(|| format!("trace contains unscored seed {seed}"))?;
            let month = u32::try_from(crate::score_csv::parse_seed(field(month_at))?)?;
            let count = counts.entry(seed).or_default();
            anyhow::ensure!(
                month == *count && month < *life,
                "seed {seed}: duplicate, missing, out-of-order, or post-lifespan trace month {month}; expected {count}, lifespan {life}"
            );
            *count += 1;
            let year: i32 = field(year_col).parse().context("invalid trace year")?;
            let moy: u32 = field(moy_col).parse().context("invalid trace month")?;
            anyhow::ensure!((1..=12).contains(&moy), "invalid trace month {moy}");
            let row_origin = i64::from(year) * 12 + i64::from(moy) - 1 - i64::from(month);
            anyhow::ensure!(
                origin.is_none_or(|o| o == row_origin),
                "inconsistent trace calendar origin"
            );
            origin = Some(row_origin);
            let target = i64::from(w_year) * 12 + i64::from(w_month_of_year) - 1 - row_origin;
            anyhow::ensure!(target >= 0, "gift instant precedes horizon start");
            let balance = if field(bal_at).is_empty() {
                None
            } else {
                Some(crate::score_csv::finite_number(field(bal_at))?)
            };
            let ess = crate::score_csv::finite_number(field(ess_at))?;
            let flex = crate::score_csv::finite_number(field(flex_at))?;
            anyhow::ensure!(ess >= 0.0 && flex >= 0.0, "negative trace spending target");
            if i64::from(month) < target {
                continue;
            }
            if i64::from(month) == target {
                w_at.insert(seed, balance.with_context(|| format!("seed {seed} is alive at the gift instant but its wealth snapshot is missing"))?);
            }
            let k = usize::try_from(i64::from(month) - target)?;
            if ess_sum.len() <= k {
                ess_sum.resize(k + 1, 0.0);
                goals_sum.resize(k + 1, 0.0);
            }
            ess_sum[k] += ess;
            goals_sum[k] += ess + flex;
        }
        for (seed, life) in lifespans {
            let actual = counts.get(&seed).copied().unwrap_or(0);
            anyhow::ensure!(
                actual == life,
                "seed {seed}: trace has {actual} months but score records {life}; truncated or missing path"
            );
        }
        anyhow::ensure!(
            !ess_sum.is_empty(),
            "no complete future reaches the gift instant; cannot establish the reserve"
        );
        let alive_at_w = w_at.len();
        Ok(Self {
            w_at,
            alive_at_w,
            ess_sum,
            goals_sum,
        })
    }
}

// ---- the reduction ----------------------------------------------------------

/// Survival-weighted PV of a stream already summed across futures: divide by the
/// futures alive at the purchase instant (that ratio IS the survival weight) and
/// discount at a constant real rate. `k = 0` is the purchase month itself, paid
/// undiscounted.
fn reserve_pv(stream_sum: &[f64], alive_at_w: usize, real_rate: f64) -> f64 {
    if alive_at_w == 0 {
        return 0.0;
    }
    stream_sum
        .iter()
        .enumerate()
        .map(|(k, sum)| sum / alive_at_w as f64 / (1.0 + real_rate).powf(k as f64 / 12.0))
        .sum()
}

/// Nearest-rank quantile over an ascending-sorted slice — the same convention
/// the viewer's `q()` uses, so the emitted `tw` band and the bands the viewer
/// computes live off `pairs` agree.
fn quantile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let i = ((p * (sorted.len() - 1) as f64).round() as usize).min(sorted.len() - 1);
    sorted[i]
}

/// Split `n` futures into ten contiguous buckets. Returns each bucket's
/// `[start, end)` over the ORDERING index, sized as evenly as `n` allows.
fn decile_bounds(n: usize) -> Vec<(usize, usize)> {
    (0..DECILES)
        .map(|i| (i * n / DECILES, (i + 1) * n / DECILES))
        .collect()
}

fn round2(x: f64) -> f64 {
    (x * 100.0).round() / 100.0
}
fn round1(x: f64) -> f64 {
    (x * 10.0).round() / 10.0
}
/// A `[0,1]` fraction as the integer percent the viewer renders.
fn pct(x: f64) -> i64 {
    (x * 100.0).round() as i64
}

const MILLION: f64 = 1e6;

fn reduce_cell(scores: &Scores, trace: &TraceReduction, real_rate: f64) -> Result<Value> {
    anyhow::ensure!(
        real_rate.is_finite() && real_rate > -1.0,
        "reserve real rate must be finite and greater than -1"
    );
    // Futures ordered worst→best by terminal wealth: the ONE ordering every
    // spread strip is bucketed by (see the module doc).
    let mut order: Vec<usize> = (0..scores.rows.len()).collect();
    order.sort_by(|a, b| {
        scores.rows[*a]
            .terminal_wealth
            .total_cmp(&scores.rows[*b].terminal_wealth)
    });
    let buckets = decile_bounds(order.len());

    // `d` = mean attainment in the bucket; `c` = share of the bucket that funds
    // the goal completely. Both over the shared worst→best ordering.
    let spread = |value_of: &dyn Fn(usize) -> f64| -> (Vec<i64>, Vec<i64>) {
        buckets
            .iter()
            .map(|(lo, hi)| {
                let idx = &order[*lo..*hi];
                if idx.is_empty() {
                    return (0, 0);
                }
                let n = idx.len() as f64;
                let mean = idx.iter().map(|i| value_of(*i)).sum::<f64>() / n;
                let full = idx.iter().filter(|i| value_of(**i) >= FULLY_FUNDED).count() as f64;
                (pct(mean), pct(full / n))
            })
            .unzip()
    };

    // pairs: CRN order (the trial's seed order), one entry per future that
    // reached the gift instant.
    let pairs: Vec<Value> = scores
        .rows
        .iter()
        .filter_map(|r| {
            trace
                .w_at
                .get(&r.seed)
                .map(|w| json!([round2(w / MILLION), round2(r.terminal_wealth / MILLION)]))
        })
        .collect();

    let mut tws: Vec<f64> = scores
        .rows
        .iter()
        .map(|r| r.terminal_wealth / MILLION)
        .collect();
    tws.sort_by(f64::total_cmp);

    let goals: serde_json::Map<String, Value> = scores
        .goal_ids
        .iter()
        .enumerate()
        .map(|(g, id)| {
            let score_of = |i: usize| scores.rows[i].goals[g];
            let (d, c) = spread(&score_of);
            let s =
                pct(scores.rows.iter().map(|r| r.goals[g]).sum::<f64>() / scores.rows.len() as f64);
            (id.clone(), json!({ "d": d, "c": c, "s": s }))
        })
        .collect();

    // Essentials are a floor, not a goal: a future funds them iff it never ran
    // an essential shortfall.
    let ess_ok = |i: usize| f64::from(scores.rows[i].essential_shortfall <= 0.0);
    let (_, ess_c) = spread(&ess_ok);
    let ess_s = pct((0..scores.rows.len()).map(ess_ok).sum::<f64>() / scores.rows.len() as f64);
    let mut ess = json!({ "s": ess_s, "c": ess_c });
    if let Some(mean) = home_grade_mean(scores) {
        ess["home_grade_mean"] = json!(round1(mean));
    }

    Ok(json!({
        "pairs": pairs,
        "reserve_ess": round2(reserve_pv(&trace.ess_sum, trace.alive_at_w, real_rate) / MILLION),
        "reserve_goals": round2(reserve_pv(&trace.goals_sum, trace.alive_at_w, real_rate) / MILLION),
        "tw": {
            "p5": round1(quantile(&tws, 0.05)),
            "p50": round1(quantile(&tws, 0.50)),
            "p95": round1(quantile(&tws, 0.95)),
        },
        "goals": goals,
        "ess": ess,
        "n": trace.w_at.len(),
    }))
}

/// Mean achieved family-home grade: per future, the highest rung `family_grade_rN`
/// it funds completely (0 when it funds none), averaged. `None` when the plan
/// declares no rung ladder — the field is optional in the viewer's schema and a
/// bought cell without rungs would otherwise report a misleading 0.
fn home_grade_mean(scores: &Scores) -> Option<f64> {
    let rungs: Vec<(usize, u32)> = scores
        .goal_ids
        .iter()
        .enumerate()
        .filter_map(|(i, id)| {
            id.strip_prefix("family_grade_r")
                .and_then(|n| n.parse::<u32>().ok())
                .map(|n| (i, n))
        })
        .collect();
    if rungs.is_empty() {
        return None;
    }
    let total: f64 = scores
        .rows
        .iter()
        .map(|r| {
            rungs
                .iter()
                .filter(|(i, _)| r.goals[*i] >= FULLY_FUNDED)
                .map(|(_, n)| *n)
                .max()
                .unwrap_or(0) as f64
        })
        .sum();
    Some(total / scores.rows.len() as f64)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scores_of(rows: Vec<(u64, Vec<f64>, f64, f64)>, ids: &[&str]) -> Scores {
        Scores {
            goal_ids: ids.iter().map(|s| s.to_string()).collect(),
            rows: rows
                .into_iter()
                .map(
                    |(seed, goals, essential_shortfall, terminal_wealth)| ScoreRow {
                        seed,
                        goals,
                        essential_shortfall,
                        terminal_wealth,
                        lifespan_months: None,
                    },
                )
                .collect(),
        }
    }

    /// A flat $1,000/month essentials stream for exactly 12 months, every future
    /// alive throughout, discounted at 0% — the PV is the undiscounted sum, so a
    /// units error (annual vs monthly) or a lost survival divisor shows up here.
    #[test]
    fn trace_reconciliation_distinguishes_death_from_missing_observations() {
        let scores = Scores::parse("seed,lifespan_months,essential_shortfall,terminal_wealth,travel\n1,1,0,10,1\n2,3,0,20,1\n").unwrap();
        let header = "seed,month_index,year,month,portfolio_balance,essential_target,flex_target\n";
        let rows = "1,0,2056,12,,1,2\n2,0,2056,12,,1,2\n2,1,2057,1,100,1,2\n2,2,2057,2,,1,2\n";
        let read = |rows: &str| {
            TraceReduction::from_reader(
                std::io::Cursor::new(format!("{header}{rows}")),
                2057,
                1,
                &scores,
            )
        };
        let trace = read(rows).unwrap();
        assert_eq!(trace.w_at, HashMap::from([(2, 100.0)]));
        assert_eq!(trace.alive_at_w, 1);
        assert_eq!(trace.ess_sum, vec![1.0, 1.0]);
        for bad in [
            rows.replace("1,100,1,2", "1,,1,2"),
            rows.replace("1,100,1,2", "1,NaN,1,2"),
            rows.replace("1,100,1,2", "1,100,oops,2"),
            rows.replace("2,2,2057,2,,1,2\n", ""),
            rows.replace("2,2,2057,2", "2,1,2057,1"),
            rows.replace("2,2,2057,2", "2,2,2057,3"),
            rows.replace("2,0,2056", "99,0,2056"),
        ] {
            assert!(read(&bad).is_err(), "accepted {bad}");
        }
    }

    #[test]
    fn scores_keep_large_seed_ids_exact_for_the_trace_join() {
        let header = "seed,essential_shortfall,terminal_wealth,travel\n";
        let scores = Scores::parse(&format!(
            "{header}9007199254740992,0,10,0.2\n9007199254740993,0,20,0.8\n"
        ))
        .unwrap();
        assert_eq!(scores.rows[0].seed, 9_007_199_254_740_992);
        assert_eq!(scores.rows[1].seed, 9_007_199_254_740_993);
        for rows in [
            "1,0,10,0.2\n1.0,0,20,0.8\n",
            "1,0,10,NaN\n",
            "1,0,inf,0.2\n",
        ] {
            assert!(Scores::parse(&format!("{header}{rows}")).is_err());
        }
    }

    #[test]
    fn reserve_pv_at_zero_rate_is_the_mean_stream_total() {
        let alive = 4;
        let stream: Vec<f64> = vec![1_000.0 * alive as f64; 12];
        assert!((reserve_pv(&stream, alive, 0.0) - 12_000.0).abs() < 1e-9);
    }

    #[test]
    fn reserve_pv_discounts_later_months_more() {
        // One dollar per future in month 0 and one 12 months later: the second is
        // worth 1/(1.02) at a 2% real rate. Pinned against the closed form rather
        // than a re-derivation.
        let alive = 2;
        let mut stream = vec![0.0; 13];
        stream[0] = 2.0;
        stream[12] = 2.0;
        let pv = reserve_pv(&stream, alive, 0.02);
        assert!((pv - (1.0 + 1.0 / 1.02)).abs() < 1e-12, "pv={pv}");
    }

    /// The survival weight is the whole reason the sums are divided by the count
    /// alive at 2057 rather than by the count alive in each month: futures that
    /// die stop contributing, which is what makes the reserve an expectation.
    #[test]
    fn dying_futures_lower_the_reserve() {
        let alive = 4;
        let full: Vec<f64> = vec![4_000.0; 24]; // all four alive throughout
        let mut half = full.clone();
        for m in half.iter_mut().skip(12) {
            *m = 2_000.0; // two of the four die at month 12
        }
        assert!(reserve_pv(&half, alive, 0.02) < reserve_pv(&full, alive, 0.02));
    }

    #[test]
    fn reserve_pv_with_nobody_alive_is_zero() {
        assert_eq!(reserve_pv(&[1.0, 2.0], 0, 0.02), 0.0);
    }

    #[test]
    fn deciles_partition_every_future_exactly_once() {
        for n in [0usize, 7, 10, 99, 508, 512, 2000] {
            let b = decile_bounds(n);
            assert_eq!(b.len(), DECILES);
            assert_eq!(b[0].0, 0);
            assert_eq!(b[DECILES - 1].1, n);
            for w in b.windows(2) {
                assert_eq!(w[0].1, w[1].0, "n={n}: buckets must be contiguous");
            }
            assert_eq!(b.iter().map(|(lo, hi)| hi - lo).sum::<usize>(), n);
        }
    }

    #[test]
    fn quantile_is_nearest_rank() {
        let v = [1.0, 2.0, 3.0, 4.0, 5.0];
        assert_eq!(quantile(&v, 0.0), 1.0);
        assert_eq!(quantile(&v, 0.5), 3.0);
        assert_eq!(quantile(&v, 1.0), 5.0);
        assert_eq!(quantile(&[], 0.5), 0.0);
    }

    /// A future that dies before the gift instant carries no `W2057`, so it is
    /// absent from `pairs` while still counting in `tw` and every goal spread.
    /// The gap between the trial's seed count and `n` is mortality, not loss.
    #[test]
    fn futures_that_die_before_the_gift_instant_are_not_priced() {
        let scores = scores_of(
            vec![
                (1, vec![1.0], 0.0, 10.0 * MILLION),
                (2, vec![0.0], 0.0, 20.0 * MILLION),
                (3, vec![1.0], 0.0, 30.0 * MILLION),
            ],
            &["travel"],
        );
        let trace = TraceReduction {
            w_at: HashMap::from([(1, 5.0 * MILLION), (3, 7.0 * MILLION)]),
            alive_at_w: 2,
            ess_sum: vec![],
            goals_sum: vec![],
        };
        let cell = reduce_cell(&scores, &trace, 0.02).unwrap();
        assert_eq!(cell["n"], 2);
        assert_eq!(cell["pairs"], json!([[5.0, 10.0], [7.0, 30.0]]));
        // tw spans all three futures, not just the priced two.
        assert_eq!(cell["tw"]["p50"], 20.0);
    }

    /// `pairs` must stay in the trial's seed order: the viewer calibrates γ by
    /// pairing index `i` of the W2057 leg with index `i` of the estate leg, so a
    /// sort here would silently decorrelate gift from bequest.
    #[test]
    fn pairs_keep_crn_order_not_sorted_order() {
        let scores = scores_of(
            vec![
                (1, vec![1.0], 0.0, 30.0 * MILLION),
                (2, vec![1.0], 0.0, 10.0 * MILLION),
                (3, vec![1.0], 0.0, 20.0 * MILLION),
            ],
            &["travel"],
        );
        let trace = TraceReduction {
            w_at: HashMap::from([(1, 9.0 * MILLION), (2, 1.0 * MILLION), (3, 5.0 * MILLION)]),
            alive_at_w: 3,
            ess_sum: vec![],
            goals_sum: vec![],
        };
        let cell = reduce_cell(&scores, &trace, 0.02).unwrap();
        assert_eq!(
            cell["pairs"],
            json!([[9.0, 30.0], [1.0, 10.0], [5.0, 20.0]])
        );
    }

    /// Every spread strip is bucketed by the SAME worst→best terminal-wealth
    /// ordering, so a goal that only the good worlds fund reads as a ramp and a
    /// goal that only the poor worlds fund reads as its mirror. Ordering each
    /// goal by its own score would make both monotone-increasing.
    #[test]
    fn spreads_share_one_worst_to_best_ordering() {
        let rows = (0..10u64)
            .map(|i| {
                let rich = i >= 5;
                (
                    i + 1,
                    vec![f64::from(rich), f64::from(!rich)],
                    0.0,
                    (i as f64 + 1.0) * MILLION,
                )
            })
            .collect();
        let scores = scores_of(rows, &["only_when_rich", "only_when_poor"]);
        let trace = TraceReduction {
            w_at: HashMap::new(),
            alive_at_w: 0,
            ess_sum: vec![],
            goals_sum: vec![],
        };
        let cell = reduce_cell(&scores, &trace, 0.02).unwrap();
        assert_eq!(
            cell["goals"]["only_when_rich"]["d"],
            json!([0, 0, 0, 0, 0, 100, 100, 100, 100, 100])
        );
        assert_eq!(
            cell["goals"]["only_when_poor"]["d"],
            json!([100, 100, 100, 100, 100, 0, 0, 0, 0, 0])
        );
        assert_eq!(cell["goals"]["only_when_rich"]["s"], 50);
    }

    #[test]
    fn home_grade_is_the_highest_rung_each_future_funds() {
        // Three futures funding up to r1, r3 and nothing: mean grade (1+3+0)/3.
        let scores = scores_of(
            vec![
                (1, vec![1.0, 0.0, 0.0], 0.0, MILLION),
                (2, vec![1.0, 1.0, 1.0], 0.0, MILLION),
                (3, vec![0.0, 0.0, 0.0], 0.0, MILLION),
            ],
            &["family_grade_r1", "family_grade_r2", "family_grade_r3"],
        );
        assert!((home_grade_mean(&scores).unwrap() - 4.0 / 3.0).abs() < 1e-12);
    }

    #[test]
    fn a_plan_without_a_rung_ladder_reports_no_home_grade() {
        let scores = scores_of(vec![(1, vec![1.0], 0.0, MILLION)], &["travel"]);
        assert_eq!(home_grade_mean(&scores), None);
        let trace = TraceReduction {
            w_at: HashMap::new(),
            alive_at_w: 0,
            ess_sum: vec![],
            goals_sum: vec![],
        };
        let cell = reduce_cell(&scores, &trace, 0.02).unwrap();
        assert!(cell["ess"].get("home_grade_mean").is_none());
    }

    /// The essentials floor is read off `essential_shortfall`, not off a goal
    /// column — a future breaches iff it ever ran short.
    #[test]
    fn essentials_attainment_counts_futures_that_never_ran_short() {
        let scores = scores_of(
            vec![
                (1, vec![1.0], 0.0, MILLION),
                (2, vec![1.0], 5_000.0, 2.0 * MILLION),
            ],
            &["travel"],
        );
        let trace = TraceReduction {
            w_at: HashMap::new(),
            alive_at_w: 0,
            ess_sum: vec![],
            goals_sum: vec![],
        };
        let cell = reduce_cell(&scores, &trace, 0.02).unwrap();
        assert_eq!(cell["ess"]["s"], 50);
    }
}

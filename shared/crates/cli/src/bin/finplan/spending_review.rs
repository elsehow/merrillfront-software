//! Decision diagnostics over verified retained evidence; never selects a policy.
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::BufRead;
use std::path::{Path, PathBuf};

#[derive(Args)]
pub struct SpendingReviewArgs {
    #[arg(long)]
    pub plan: PathBuf,
    /// NAME=DIRECTORY containing scores.csv and trace.csv. First is incumbent.
    #[arg(long, required = true)]
    pub candidate: Vec<String>,
    #[arg(long)]
    pub allow_plan_differences: bool,
    /// Optional household limit, in [0,1]. Absent means safety is unassessed.
    #[arg(long)]
    pub max_essential_failure_probability: Option<f64>,
    /// Numerical dust cutoff per month, in real USD; not a household risk limit.
    #[arg(long, default_value_t = 0.01)]
    pub cut_dust_usd: f64,
    /// Saved /api/spending response. Only aggregate fields enter this report.
    #[arg(long)]
    pub observed: Option<PathBuf>,
}

#[derive(Default, Debug)]
struct Cuts {
    total_usd: f64,
    months: u32,
    run: u32,
    longest: u32,
    worst_usd: f64,
    worst_fraction: f64,
    first_mfn: Option<u32>,
}
impl Cuts {
    fn observe(&mut self, target: f64, paid: f64, mfn: u32, dust: f64) {
        let gap = (target - paid).max(0.0);
        self.total_usd += gap;
        if gap > dust {
            self.months += 1;
            self.run += 1;
            self.longest = self.longest.max(self.run);
            self.worst_usd = self.worst_usd.max(gap);
            self.worst_fraction = self.worst_fraction.max(gap / target);
            self.first_mfn.get_or_insert(mfn);
        } else {
            self.run = 0;
        }
    }
}
#[derive(Default, Debug)]
struct Future {
    life: u32,
    seen: u32,
    scored_essential_gap: f64,
    terminal_wealth: f64,
    essentials: Cuts,
    flexible: Cuts,
}

fn column(header: &[&str], name: &str) -> Result<usize> {
    header
        .iter()
        .position(|h| *h == name)
        .with_context(|| format!("missing column {name}"))
}
fn nonnegative(text: &str) -> Result<f64> {
    let v = crate::score_csv::finite_number(text)?;
    ensure!(v >= 0.0, "negative spending amount");
    Ok(v)
}
fn read_scores(text: &str) -> Result<BTreeMap<u64, Future>> {
    let mut lines = text.lines();
    let header: Vec<_> = lines.next().context("empty scores")?.split(',').collect();
    crate::score_csv::validate_columns(&header)?;
    let seed_col = column(&header, "seed")?;
    let life_col = column(&header, "lifespan_months")?;
    let gap_col = column(&header, "essential_shortfall")?;
    let wealth_col = column(&header, "terminal_wealth")?;
    let mut futures = BTreeMap::new();
    for line in lines.filter(|l| !l.trim().is_empty()) {
        let row: Vec<_> = line.split(',').map(str::trim).collect();
        ensure!(row.len() == header.len(), "wrong score column count");
        let seed = crate::score_csv::parse_seed(row[seed_col])?;
        // Validate every retained numeric column, including goal grades.
        for (i, name) in header.iter().enumerate() {
            if i == seed_col || i == life_col {
                continue;
            }
            if [
                "essential_shortfall",
                "terminal_wealth",
                "prescribed_equity_pct",
            ]
            .contains(name)
            {
                crate::score_csv::finite_number(row[i])?;
            } else {
                crate::score_csv::goal_score(row[i])?;
            }
        }
        let future = Future {
            life: u32::try_from(crate::score_csv::parse_seed(row[life_col])?)?,
            scored_essential_gap: nonnegative(row[gap_col])?,
            terminal_wealth: crate::score_csv::finite_number(row[wealth_col])?,
            ..Default::default()
        };
        ensure!(
            futures.insert(seed, future).is_none(),
            "duplicate scored seed {seed}"
        );
    }
    crate::score_csv::require_paired_paths(futures.len())?;
    Ok(futures)
}
fn read_trace(reader: impl BufRead, futures: &mut BTreeMap<u64, Future>, dust: f64) -> Result<i64> {
    let mut lines = reader.lines();
    let header_line = lines.next().context("empty trace")??;
    let header: Vec<_> = header_line.split(',').collect();
    crate::score_csv::validate_columns(&header)?;
    let cols = [
        "seed",
        "month_index",
        "year",
        "month",
        "essential_target",
        "essential_withdrawn",
        "flex_target",
        "flex_withdrawn",
    ]
    .map(|name| column(&header, name));
    let [seed_col, mfn_col, year_col, month_col, et, ep, ft, fp] =
        cols.map(|r| r.unwrap_or(usize::MAX));
    ensure!(
        ![seed_col, mfn_col, year_col, month_col, et, ep, ft, fp].contains(&usize::MAX),
        "required trace column missing"
    );
    let mut origin = None;
    for line in lines {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        let row: Vec<_> = line.split(',').map(str::trim).collect();
        ensure!(row.len() == header.len(), "wrong trace column count");
        let seed = crate::score_csv::parse_seed(row[seed_col])?;
        let mfn = u32::try_from(crate::score_csv::parse_seed(row[mfn_col])?)?;
        let future = futures
            .get_mut(&seed)
            .context("trace contains an unscored seed")?;
        ensure!(
            mfn == future.seen && mfn < future.life,
            "seed {seed}: duplicate, missing, unordered or post-lifespan month {mfn}"
        );
        let year: i32 = row[year_col].parse()?;
        let month: u32 = row[month_col].parse()?;
        ensure!((1..=12).contains(&month), "invalid calendar month");
        let start = i64::from(year) * 12 + i64::from(month) - 1 - i64::from(mfn);
        ensure!(
            origin.is_none_or(|o| o == start),
            "inconsistent trace calendar origin"
        );
        origin = Some(start);
        for (i, value) in row.iter().enumerate() {
            if i == seed_col || i == mfn_col {
                continue;
            }
            if value.is_empty() && ["portfolio_balance", "equity_fraction"].contains(&header[i]) {
                continue;
            }
            crate::score_csv::finite_number(value)?;
        }
        future
            .essentials
            .observe(nonnegative(row[et])?, nonnegative(row[ep])?, mfn, dust);
        future
            .flexible
            .observe(nonnegative(row[ft])?, nonnegative(row[fp])?, mfn, dust);
        future.seen += 1;
    }
    for (&seed, future) in futures.iter() {
        ensure!(
            future.life == future.seen,
            "seed {seed}: truncated trace ({} of {} months)",
            future.seen,
            future.life
        );
        let tolerance = 0.0001 + 1e-9 * future.scored_essential_gap;
        ensure!(
            (future.scored_essential_gap - future.essentials.total_usd).abs() <= tolerance,
            "seed {seed}: trace essential shortfall does not reconcile with score"
        );
    }
    origin.context("no lived trace months")
}

fn quantiles(mut values: Vec<f64>) -> Value {
    if values.is_empty() {
        return Value::Null;
    }
    values.sort_by(f64::total_cmp);
    let q = |p: f64| {
        let x = p * (values.len() - 1) as f64;
        let lo = x.floor() as usize;
        let hi = x.ceil() as usize;
        values[lo] + (values[hi] - values[lo]) * (x - lo as f64)
    };
    json!({"p05":q(0.05),"p50":q(0.5),"p95":q(0.95),"max":values.last()})
}
/// Wilson score interval. It remains nonzero above zero observed failures.
fn probability(k: usize, n: usize) -> Value {
    let p = k as f64 / n as f64;
    let z2 = 1.96_f64.powi(2);
    let denominator = 1.0 + z2 / n as f64;
    let center = (p + z2 / (2.0 * n as f64)) / denominator;
    let half =
        1.96 * (p * (1.0 - p) / n as f64 + z2 / (4.0 * (n as f64).powi(2))).sqrt() / denominator;
    json!({"events":k,"paths":n,"estimate":p,"wilson_95_low":(center-half).max(0.0),"wilson_95_high":(center+half).min(1.0)})
}

/// Capacity studies reuse the exact retained-path validation and cut accounting
/// of spending-review. The combined event protects the whole staged plan, not
/// merely its essential floor. It is deliberately not a portfolio-survival test.
pub(super) fn capacity_paths(
    scores: &Path,
    trace: &Path,
    dust: f64,
    protected_goals: &[String],
) -> Result<(Vec<u64>, Value)> {
    crate::score_provenance::check_trace(scores, trace)?;
    let mut futures = read_scores(&std::fs::read_to_string(scores)?)?;
    read_trace(
        std::io::BufReader::new(std::fs::File::open(trace)?),
        &mut futures,
        dust,
    )?;
    let cuts = futures
        .values()
        .filter(|f| f.essentials.months > 0 || f.flexible.months > 0)
        .count();
    let text = std::fs::read_to_string(scores)?;
    let misses = protected_goal_misses(&text, protected_goals)?;
    let commitment_misses = futures
        .iter()
        .filter(|(seed, f)| {
            f.essentials.months > 0 || f.flexible.months > 0 || misses.contains(seed)
        })
        .count();
    Ok((
        futures.keys().copied().collect(),
        json!({
            "any_planned_cut": probability(cuts, futures.len()),
            "any_commitment_missed": probability(commitment_misses, futures.len()),
            "protected_goal_missed": probability(misses.len(), futures.len()),
            "essentials": cut_summary(futures.values().map(|f| &f.essentials).collect()),
            "flexible": cut_summary(futures.values().map(|f| &f.flexible).collect()),
        }),
    ))
}

// Ownership is state-scored: a paid rent budget cannot substitute for the
// promised home. A numerical grade epsilon permits only floating-point dust.
fn protected_goal_misses(text: &str, goals: &[String]) -> Result<std::collections::BTreeSet<u64>> {
    let mut lines = text.lines();
    let header: Vec<_> = lines.next().context("empty scores")?.split(',').collect();
    let seed = column(&header, "seed")?;
    let columns = goals
        .iter()
        .map(|g| column(&header, g))
        .collect::<Result<Vec<_>>>()?;
    let mut misses = std::collections::BTreeSet::new();
    for line in lines.filter(|l| !l.trim().is_empty()) {
        let row: Vec<_> = line.split(',').map(str::trim).collect();
        ensure!(row.len() == header.len(), "wrong score column count");
        for &col in &columns {
            if crate::score_csv::goal_score(row[col])? < 1.0 - 1e-9 {
                misses.insert(crate::score_csv::parse_seed(row[seed])?);
            }
        }
    }
    Ok(misses)
}
fn cut_summary(cuts: Vec<&Cuts>) -> Value {
    let values = |f: fn(&Cuts) -> f64| cuts.iter().map(|c| f(c)).collect();
    let affected: Vec<_> = cuts.iter().copied().filter(|c| c.months > 0).collect();
    json!({
        "conditional_on_any_cut": {
            "paths": affected.len(),
            "lifetime_gap_usd": quantiles(affected.iter().map(|c| c.total_usd).collect()),
            "longest_consecutive_cut_months": quantiles(affected.iter().map(|c| c.longest as f64).collect()),
            "worst_month_gap_fraction": quantiles(affected.iter().map(|c| c.worst_fraction).collect()),
        },
        "any_cut_probability":probability(cuts.iter().filter(|c| c.months>0).count(),cuts.len()),
        "lifetime_gap_usd":quantiles(values(|c| c.total_usd)),
        "months_with_cuts":quantiles(values(|c| c.months as f64)),
        "longest_consecutive_cut_months":quantiles(values(|c| c.longest as f64)),
        "worst_month_gap_usd":quantiles(values(|c| c.worst_usd)),
        "worst_month_gap_fraction":quantiles(values(|c| c.worst_fraction)),
        "quantile_cohort":"all scored futures, including zeros",
    })
}
fn paired(values: Vec<f64>) -> Value {
    let n = values.len() as f64;
    let mean = values.iter().sum::<f64>() / n;
    let se = (values.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / (n - 1.0) / n).sqrt();
    json!({"candidate_minus_incumbent_mean":mean,"paired_standard_error":se,"paths":values.len()})
}
fn safety(prob: &Value, limit: Option<f64>) -> Value {
    let status = match limit {
        None => "unassessed_no_household_limit",
        Some(l) if prob["wilson_95_high"].as_f64().unwrap() <= l => {
            "within_declared_limit_under_model"
        }
        Some(l) if prob["wilson_95_low"].as_f64().unwrap() > l => {
            "exceeds_declared_limit_under_model"
        }
        Some(_) => "unresolved_sampling_uncertainty",
    };
    json!({"status":status,"max_probability":limit,"event":"any monthly essential cut exceeding the disclosed numerical dust cutoff"})
}
fn observed(path: &Path) -> Result<Value> {
    let source: Value = serde_json::from_slice(&std::fs::read(path)?)?;
    let mut result = serde_json::Map::new();
    for key in [
        "window_start",
        "window_end",
        "fetched_at",
        "essential_usd",
        "authored_essential_usd",
        "goals",
        "unmodeled_usd",
        "excluded_usd",
        "notes",
    ] {
        result.insert(
            key.into(),
            source
                .get(key)
                .cloned()
                .with_context(|| format!("observed response missing {key}"))?,
        );
    }
    result.insert(
        "source_sha256".into(),
        json!(crate::score_provenance::hash_file(path)?),
    );
    result.insert("interpretation".into(),json!("Observed annualized spending, including the stated manual estimates. Review one-offs and category mapping before projecting it; this measurement alone is not a sustainability verdict."));
    Ok(Value::Object(result))
}

pub fn run(args: SpendingReviewArgs) -> Result<()> {
    ensure!(
        args.cut_dust_usd.is_finite() && args.cut_dust_usd >= 0.0,
        "invalid numerical dust cutoff"
    );
    ensure!(
        args.max_essential_failure_probability
            .is_none_or(|v| v.is_finite() && (0.0..=1.0).contains(&v)),
        "risk limit must be in [0,1]"
    );
    let loaded = plan_loader::load_for_scoring(&args.plan, args.plan.parent(), None, 0, None)?;
    let mut candidates = Vec::new();
    let mut names = std::collections::HashSet::new();
    for candidate in args.candidate {
        let (name, dir) = candidate
            .split_once('=')
            .context("candidate must be NAME=DIRECTORY")?;
        ensure!(
            !name.trim().is_empty() && names.insert(name.to_owned()),
            "empty or duplicate candidate name"
        );
        candidates.push((name.to_owned(), PathBuf::from(dir)));
    }
    let score_paths: Vec<_> = candidates
        .iter()
        .map(|(_, p)| p.join("scores.csv"))
        .collect();
    let evidence = crate::score_provenance::check(
        &score_paths.iter().map(PathBuf::as_path).collect::<Vec<_>>(),
        &loaded.compiled.goals,
        &crate::score_provenance::ComparisonOptions {
            allow_unverified: false,
            allow_plan_differences: args.allow_plan_differences,
        },
    )?;
    let mut all = Vec::new();
    let mut origin = None;
    for ((_, dir), scores) in candidates.iter().zip(&score_paths) {
        let trace = dir.join("trace.csv");
        crate::score_provenance::check_trace(scores, &trace)?;
        let mut futures = read_scores(&std::fs::read_to_string(scores)?)?;
        let start = read_trace(
            std::io::BufReader::new(std::fs::File::open(trace)?),
            &mut futures,
            args.cut_dust_usd,
        )?;
        ensure!(
            origin.is_none_or(|o| o == start),
            "candidate calendars differ"
        );
        origin = Some(start);
        if let Some(first) = all.first() {
            let first: &BTreeMap<u64, Future> = first;
            ensure!(
                first.keys().eq(futures.keys()),
                "candidate seed cohorts differ; no paths are silently dropped"
            );
        }
        all.push(futures);
    }
    ensure!(!all.is_empty(), "at least one candidate is required");
    let baseline = &all[0];
    let mut reports = Vec::new();
    for ((name, _), futures) in candidates.iter().zip(&all) {
        let essentials = cut_summary(futures.values().map(|f| &f.essentials).collect());
        let flexible = cut_summary(futures.values().map(|f| &f.flexible).collect());
        let delta = |f: fn(&Future) -> f64| {
            paired(
                futures
                    .iter()
                    .map(|(seed, p)| f(p) - f(&baseline[seed]))
                    .collect(),
            )
        };
        let calendar = |mfn: u32| {
            let month = origin.unwrap() + i64::from(mfn);
            format!(
                "{:04}-{:02}",
                month.div_euclid(12),
                month.rem_euclid(12) + 1
            )
        };
        let timing: Vec<_>=futures.iter().filter(|(_,f)|f.essentials.months>0 || f.flexible.months>0)
            .map(|(seed,f)|json!({"seed":seed,"first_essential_cut_mfn":f.essentials.first_mfn,"first_flexible_cut_mfn":f.flexible.first_mfn,"first_essential_cut_calendar":f.essentials.first_mfn.map(calendar),"first_flexible_cut_calendar":f.flexible.first_mfn.map(calendar)})).collect();
        reports.push(json!({"candidate":name,"paths":futures.len(),"zero_lived_month_paths":futures.values().filter(|f|f.life==0).count(),
            "safety":safety(&essentials["any_cut_probability"],args.max_essential_failure_probability),
            "essentials":essentials,"flexible":flexible,
            "terminal_net_worth_usd":quantiles(futures.values().map(|f|f.terminal_wealth).collect()),
            "cut_timing_by_seed":timing,
            "paired":{"essential_failure_probability":delta(|f|f64::from(f.essentials.months>0)),
                "flexible_failure_probability":delta(|f|f64::from(f.flexible.months>0)),
                "lifetime_essential_gap_usd":delta(|f|f.essentials.total_usd),
                "lifetime_flexible_gap_usd":delta(|f|f.flexible.total_usd),
                "terminal_net_worth_usd":delta(|f|f.terminal_wealth)}}));
    }
    let start = origin.unwrap();
    let report = json!({"schema_version":1,"incumbent":candidates[0].0,"provenance":evidence.summary,
        "calendar_origin":format!("{:04}-{:02}",start.div_euclid(12),start.rem_euclid(12)+1),
        "cut_dust_usd":args.cut_dust_usd,"currency":"real USD in the simulation numeraire",
        "observed":args.observed.as_deref().map(observed).transpose()?,"candidates":reports,
        "decision":"Diagnostics only; no policy selected. Passing the essential limit does not establish that the flexible planned life is funded.",
        "limits":["Sampling intervals condition on the recorded model; they do not bound model error.",
            "Terminal net worth is not accessible after-tax optionality or child receipts.",
            "Recurring headroom and a lump-sum opportunity budget require counterfactual spending tests with protected commitments; do not add them together."]});
    serde_json::to_writer_pretty(std::io::stdout().lock(), &report)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn paid_rent_does_not_satisfy_a_protected_ownership_goal() {
        let scores = "seed,family_own\n1,1\n2,0\n3,0.99\n";
        assert_eq!(
            protected_goal_misses(scores, &["family_own".into()]).unwrap(),
            [2, 3].into_iter().collect()
        );
        assert!(protected_goal_misses(scores, &["missing".into()]).is_err());
        assert!(protected_goal_misses(scores, &[]).unwrap().is_empty());
    }
    #[test]
    fn cut_duration_resets_and_large_recovery_does_not_erase_past_shortfalls() {
        let mut c = Cuts::default();
        for (m, paid) in [80.0, 50.0, 120.0, 90.0].into_iter().enumerate() {
            c.observe(100.0, paid, m as u32, 0.01);
        }
        assert_eq!(c.total_usd, 80.0);
        assert_eq!(c.months, 3);
        assert_eq!(c.longest, 2);
        assert_eq!(c.worst_fraction, 0.5);
        assert_eq!(c.first_mfn, Some(0));
    }
    #[test]
    fn zero_observed_failures_are_not_zero_risk_and_no_limit_is_not_a_pass() {
        let p = probability(0, 20);
        assert!(p["wilson_95_high"].as_f64().unwrap() > 0.1);
        assert_eq!(safety(&p, None)["status"], "unassessed_no_household_limit");
        assert_eq!(
            safety(&p, Some(0.01))["status"],
            "unresolved_sampling_uncertainty"
        );
        let p = probability(20, 20);
        assert_eq!(
            safety(&p, Some(0.1))["status"],
            "exceeds_declared_limit_under_model"
        );
    }
    #[test]
    fn incomplete_trace_cannot_improve_the_apparent_plan() {
        let scores = "seed,lifespan_months,essential_shortfall,terminal_wealth\n9007199254740992,2,50,100\n9007199254740993,1,0,100\n";
        let trace = "seed,month_index,year,month,essential_target,essential_withdrawn,flex_target,flex_withdrawn\n9007199254740992,0,2026,1,100,50,0,0\n9007199254740992,1,2026,2,100,100,0,0\n9007199254740993,0,2026,1,100,100,0,0\n";
        let mut f = read_scores(scores).unwrap();
        read_trace(trace.as_bytes(), &mut f, 0.01).unwrap();
        assert_eq!(f[&9007199254740992].essentials.months, 1);
        for broken in [
            trace.replace("9007199254740992,1,2026,2,100,100,0,0\n", ""),
            trace.replace(",1,2026,2,", ",0,2026,1,"),
            trace.replace(",100,50,", ",100,100,"),
        ] {
            assert!(
                read_trace(broken.as_bytes(), &mut read_scores(scores).unwrap(), 0.01).is_err()
            );
        }
    }
}

//! Check the full Cartesian grid before relying on its tail estimates.
use super::{
    grid::{BEQ_BINS, GIFT_BINS},
    reduce::DECILES,
};
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde_json::Value;
use std::{collections::BTreeSet, path::PathBuf};

#[derive(Args)]
pub struct VerifyArgs {
    grid: PathBuf,
    /// Waive only the minimum number of simulated futures per cell.
    #[arg(long)]
    allow_smoke: bool,
}

fn axes(key: &str) -> Result<[&str; 4]> {
    let fields: Vec<_> = key.split('_').collect();
    let [kids, country, home, retire] = fields.as_slice() else {
        anyhow::bail!("expected four axes")
    };
    let digits = |s: &str, n: usize| s.len() == n && s.bytes().all(|b| b.is_ascii_digit());
    ensure!(
        kids.strip_prefix('k').is_some_and(|s| digits(s, 1))
            && country
                .strip_prefix('c')
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase()))
            && (*home == "hrent" || home.strip_prefix("hr").is_some_and(|s| digits(s, 1)))
            && retire.strip_prefix('r').is_some_and(|s| digits(s, 2)),
        "invalid cell key"
    );
    Ok([kids, country, home, retire])
}

fn percentage(v: &Value) -> bool {
    v.as_f64().is_some_and(|x| (0.0..=100.0).contains(&x))
}

fn cell(c: &Value, seeds: u64) -> Result<()> {
    let pairs = c["pairs"].as_array().context("missing wealth pairs")?;
    ensure!(
        !pairs.is_empty()
            && c["n"].as_u64() == Some(pairs.len() as u64)
            && pairs.len() as u64 <= seeds,
        "incorrect priced count"
    );
    ensure!(
        pairs.iter().all(|pair| pair
            .as_array()
            .is_some_and(|a| a.len() == 2 && a.iter().all(Value::is_number))),
        "invalid wealth pair"
    );
    let ess = c["reserve_ess"]
        .as_f64()
        .context("missing essential reserve")?;
    let plan = c["reserve_plan"].as_f64().context("missing plan reserve")?;
    ensure!(ess > 0.0 && plan >= ess, "invalid reserves");
    let tw = &c["tw"];
    let [lo, mid, hi] = ["p5", "p50", "p95"].map(|p| tw[p].as_f64());
    ensure!(
        lo.is_some() && lo <= mid && mid <= hi,
        "missing or unordered terminal wealth percentiles"
    );
    for (group, buckets) in [("flex", &["c", "d"][..]), ("ess", &["c"][..])] {
        ensure!(percentage(&c[group]["s"]), "invalid {group} percentage");
        for &name in buckets {
            ensure!(
                c[group][name]
                    .as_array()
                    .is_some_and(|v| v.len() == DECILES && v.iter().all(percentage)),
                "invalid {group}.{name} buckets"
            );
        }
    }
    Ok(())
}

fn verify(grid: &Value, smoke: bool) -> Result<usize> {
    for (name, (lo, hi, n)) in [("gift_bins", GIFT_BINS), ("beq_bins", BEQ_BINS)] {
        let bins = &grid[name];
        ensure!(
            bins["lo"].as_f64() == Some(lo) && bins["hi"].as_f64() == Some(hi) && bins["n"] == n,
            "invalid {name}"
        );
    }
    let meta = &grid["meta"];
    for field in ["engine", "generated_at", "git_rev"] {
        ensure!(
            meta[field].as_str().is_some_and(|s| !s.trim().is_empty()),
            "missing {field}"
        );
    }
    let revision = meta["git_rev"]
        .as_str()
        .unwrap()
        .trim()
        .to_ascii_lowercase();
    ensure!(
        !matches!(revision.as_str(), "head" | "unknown" | "none"),
        "missing engine revision"
    );
    let hash = meta["plan_hash"]
        .as_str()
        .and_then(|s| s.strip_prefix("sha256:"))
        .context("missing plan hash")?;
    ensure!(
        hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid plan hash"
    );
    let seeds = meta["seeds"]
        .as_u64()
        .context("missing number of futures")?;
    ensure!(
        seeds > 0 && (smoke || seeds >= 2000),
        "need 2000 futures per cell for a tail estimate"
    );
    let cells = grid["cells"].as_object().context("missing cells")?;
    ensure!(!cells.is_empty(), "empty grid");
    if let Some(count) = meta.get("cells") {
        ensure!(
            count.as_u64() == Some(cells.len() as u64),
            "cell count differs from metadata"
        );
    }
    let mut spans: [BTreeSet<&str>; 4] = Default::default();
    for (key, value) in cells {
        for (span, axis) in spans
            .iter_mut()
            .zip(axes(key).with_context(|| key.clone())?)
        {
            span.insert(axis);
        }
        cell(value, seeds).with_context(|| key.clone())?;
    }
    let size = spans
        .iter()
        .try_fold(1usize, |n, span| n.checked_mul(span.len()));
    ensure!(
        size == Some(cells.len()),
        "incomplete sweep across observed axes"
    );
    Ok(cells.len())
}

pub fn run(args: VerifyArgs) -> Result<()> {
    let grid: Value = serde_json::from_slice(&std::fs::read(args.grid)?)?;
    let n = verify(&grid, args.allow_smoke)?;
    println!(
        "Verified {n} cells with {} futures per cell for {}",
        grid["meta"]["seeds"], grid["meta"]["plan_hash"]
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn smoke_only_waives_the_count_floor() {
        let buckets = vec![90; 10];
        let item = json!({"pairs":[[1,2]],"n":1,"reserve_ess":1,"reserve_plan":2,
            "tw":{"p5":1,"p50":2,"p95":3},"flex":{"s":22,"c":buckets,"d":buckets},"ess":{"s":99,"c":buckets}});
        let mut grid = json!({"cells":{"k1_caa_hrent_r50":item},"meta":{"seeds":10,"git_rev":"a41ac67","engine":"example","generated_at":"2030-01-01","plan_hash":format!("sha256:{}","a".repeat(64))},
                        "gift_bins":{"lo":0.3,"hi":100,"n":24},"beq_bins":{"lo":1,"hi":500,"n":24}});
        assert_eq!(verify(&grid, true).unwrap(), 1);
        assert!(verify(&grid, false).is_err());
        for path in [
            "/meta/plan_hash",
            "/meta/generated_at",
            "/gift_bins/n",
            "/cells/k1_caa_hrent_r50/ess/s",
            "/cells/k1_caa_hrent_r50/tw/p50",
            "/cells/k1_caa_hrent_r50/flex/d/0",
            "/cells/k1_caa_hrent_r50/pairs/0/1",
        ] {
            let mut bad = grid.clone();
            *bad.pointer_mut(path).unwrap() = Value::Null;
            assert!(verify(&bad, true).is_err(), "{path}");
        }
        grid["meta"]["seeds"] = json!(2000);
        grid["cells"]["k2_caa_hr1_r50"] = item.clone();
        assert!(verify(&grid, false).is_err());
        grid["cells"]["k1_caa_hr1_r50"] = item.clone();
        grid["cells"]["k2_caa_hrent_r50"] = item;
        assert_eq!(verify(&grid, false).unwrap(), 4);
        for key in [
            "k1_c_hrent_r50",
            "k10_caa_hrent_r50",
            "k1_caa_hr11_r50",
            "k1_caa_hrent_r5",
        ] {
            assert!(axes(key).is_err());
        }
    }
}

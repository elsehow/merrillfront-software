//! Signed cash-compensation bounds under the existing ordinal household goals.
//! A sampling/JND tie is not utility indifference. Never fit a scalar utility,
//! interpolate through a tie, or reinterpret terminal wealth as welfare.
use anyhow::{Context, Result, ensure};
use scoring::{Goal, PairedScores};
use serde_json::{Value, json};
use std::{cmp::Ordering, path::PathBuf};

#[derive(clap::Args)]
pub struct GoalPriceArgs {
    #[arg(long)]
    pub plan: PathBuf,
    #[arg(long)]
    pub reference: PathBuf,
    #[arg(long)]
    pub candidate: PathBuf,
    /// Retained score for the less-preferred alternative plus this cash endowment.
    #[arg(long, value_parser=parse_probe)]
    pub probe: Vec<(f64, PathBuf)>,
}
fn parse_probe(s: &str) -> std::result::Result<(f64, PathBuf), String> {
    let (amount, path) = s.split_once('=').ok_or("expected USD=path.csv")?;
    let amount: f64 = amount.parse().map_err(|_| "invalid cash amount")?;
    if !amount.is_finite() || amount <= 0.0 {
        return Err("cash top-ups must be finite and positive".into());
    }
    Ok((amount, path.into()))
}
fn reduce(
    goals: &[Goal],
    reference: &PairedScores,
    candidate: &PairedScores,
    probes: &[(f64, PairedScores)],
) -> Value {
    let decision = scoring::compare_household(goals, candidate, reference);
    let direction = decision.ordering();
    if direction == Ordering::Equal {
        return json!({"status":"unresolved","value_usd":null,"decision":decision,"reason":"Goals cannot distinguish the plans; a statistical/materiality tie is not economic indifference."});
    }
    let stronger = if direction == Ordering::Greater {
        candidate
    } else {
        reference
    };
    let sign = if direction == Ordering::Greater {
        1.0
    } else {
        -1.0
    };
    let mut lower = 0.0;
    let mut upper = None;
    let mut previous = Ordering::Less;
    let mut rows = vec![];
    for (cash, scores) in probes {
        let order = scoring::compare_household(goals, scores, stronger).ordering();
        rows.push(json!({"topup_usd":cash,"ordering":format!("{order:?}")}));
        if order < previous {
            return json!({"status":"unresolved","value_usd":null,"decision":decision,"reason":"Cash response is non-monotone under the existing goal comparator.","probes":rows});
        }
        previous = order;
        if order == Ordering::Less {
            lower = *cash;
        }
        if order == Ordering::Greater && upper.is_none() {
            upper = Some(*cash);
        }
    }
    match upper {
        Some(hi) => {
            json!({"status":"bounded","value_usd":null,"decision":decision,"lower_usd":if sign>0.0 {lower}else{-hi},"upper_usd":if sign>0.0 {hi}else{-lower},
            "definition":"Cash top-up to the less-preferred alternative; positive favors consolidation. Bounds use the existing paired goal comparator, not a cardinal utility or confidence interval.","probes":rows})
        }
        None => {
            json!({"status":"unresolved","value_usd":null,"decision":decision,"direction":sign,"reason":"No cash-compensation bracket within the tested endowments.","probes":rows})
        }
    }
}
pub fn run(args: GoalPriceArgs) -> Result<()> {
    let compiled =
        plan_loader::load_for_scoring(&args.plan, args.plan.parent(), None, 0, None)?.compiled;
    let specs = scoring::goal_plans_from_specs(&compiled.goals);
    ensure!(!specs.is_empty(), "No household goals");
    let goals: Vec<Goal> = specs.iter().map(|s| s.goal.clone()).collect();
    let ids: Vec<&str> = goals.iter().map(|g| g.id.as_str()).collect();
    let mut probes = args.probe;
    probes.sort_by(|a, b| a.0.total_cmp(&b.0));
    ensure!(
        probes.windows(2).all(|p| p[0].0 < p[1].0),
        "Duplicate cash probes"
    );
    let mut paths = vec![args.reference.as_path(), args.candidate.as_path()];
    paths.extend(probes.iter().map(|(_, p)| p.as_path()));
    let evidence = crate::score_provenance::check(&paths, &compiled.goals, &Default::default())?;
    let rows: Vec<_> = paths
        .iter()
        .map(|p| crate::goal_rank::read_scores_csv(p, &ids))
        .collect::<Result<_>>()?;
    let mut seeds: Vec<_> = rows[0].keys().copied().collect();
    seeds.sort();
    ensure!(
        seeds.len() >= 2
            && rows
                .iter()
                .all(|r| r.len() == seeds.len() && seeds.iter().all(|s| r.contains_key(s))),
        "Cash comparisons require identical seed rosters"
    );
    let scores: Vec<PairedScores> = rows
        .iter()
        .map(|r| PairedScores {
            by_goal: (0..ids.len())
                .map(|j| seeds.iter().map(|s| r[s][j]).collect())
                .collect(),
        })
        .collect();
    // Verify that every probe actually changes only the cash endowment of the
    // less-preferred alternative, using the native opening-trade receipt.
    let decision = scoring::compare_household(&goals, &scores[1], &scores[0]);
    let direction = decision.ordering();
    let weaker = usize::from(direction == Ordering::Less);
    let read = |p: &std::path::Path| -> Result<Value> {
        let path = PathBuf::from(format!("{}.provenance.json", p.display()));
        Ok(serde_json::from_slice(&std::fs::read(path)?)?)
    };
    for path in &paths[..2] {
        let receipt = read(path)?;
        ensure!(
            receipt["decision"]["opening_trade"]["candidate"]["cash_topup_usd"]
                .as_f64()
                .unwrap_or(0.0)
                == 0.0,
            "Reference and candidate must have no cash top-up"
        );
    }
    let mut source = read(paths[weaker])?["decision"]["opening_trade"]["candidate"].clone();
    ensure!(
        source.is_object(),
        "Cash pricing requires opening-trade receipts"
    );
    source.as_object_mut().unwrap().remove("id");
    source.as_object_mut().unwrap().remove("cash_topup_usd");
    for ((cash, _), path) in probes.iter().zip(paths.iter().skip(2)) {
        let mut actual = read(path)?["decision"]["opening_trade"]["candidate"].clone();
        ensure!(
            actual["cash_topup_usd"]
                .as_f64()
                .context("Missing cash endowment")?
                == *cash,
            "Cash probe amount differs from receipt"
        );
        actual
            .as_object_mut()
            .context("Missing opening candidate")?
            .remove("id");
        actual.as_object_mut().unwrap().remove("cash_topup_usd");
        ensure!(actual == source, "Cash probe changes trades or fees");
    }
    let mut result = reduce(
        &goals,
        &scores[0],
        &scores[1],
        &probes
            .iter()
            .zip(scores.iter().skip(2))
            .map(|((x, _), s)| (*x, s.clone()))
            .collect::<Vec<_>>(),
    );
    let essentials: Vec<f64> = evidence
        .ess_es
        .iter()
        .map(|v| {
            let x = v.context("Cash pricing requires verified essentials scores")?;
            ensure!(x.is_finite() && x >= 0.0, "Invalid essentials score");
            Ok(x)
        })
        .collect::<Result<_>>()?;
    let floor = essentials[0].max(0.01);
    if essentials.iter().skip(1).any(|x| *x > floor) {
        result = json!({"status":"unresolved","value_usd":null,"decision":decision,
            "reason":"Candidate or cash probe breaches the reference essentials floor; compensation cannot trade off essentials."});
    }
    result["provenance"] = serde_json::to_value(evidence.summary)?;
    result["n_common_seeds"] = json!(seeds.len());
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn goals() -> Vec<Goal> {
        vec![Goal {
            id: scoring::GoalId::new("goal"),
            priority: 1,
            jnd: 0.02,
            unit: scoring::GoalUnit::FractionOfCostFunded,
        }]
    }
    fn scores(x: f64) -> PairedScores {
        PairedScores {
            by_goal: vec![vec![x; 32]],
        }
    }
    #[test]
    fn small_supported_improvement_is_priced_by_the_shared_comparator() {
        let many = |x| PairedScores {
            by_goal: vec![vec![x; 10_000]],
        };
        let result = reduce(&goals(), &many(0.6), &many(0.605), &[]);
        assert_eq!(result["decision"]["reason"], "supported_improvement");
        assert_eq!(result["direction"], 1.0);
        assert_eq!(result["status"], "unresolved");
        assert!(result["value_usd"].is_null());
    }
    #[test]
    fn positive_negative_and_unidentified_values_use_the_same_objective() {
        let probes = vec![
            (100.0, scores(0.6)),
            (200.0, scores(0.7)),
            (400.0, scores(0.8)),
        ];
        let positive = reduce(&goals(), &scores(0.5), &scores(0.7), &probes);
        assert_eq!(positive["lower_usd"], 100.0);
        assert_eq!(positive["upper_usd"], 400.0);
        let negative = reduce(&goals(), &scores(0.7), &scores(0.5), &probes);
        assert_eq!(negative["lower_usd"], -400.0);
        assert_eq!(negative["upper_usd"], -100.0);
        let tied = reduce(&goals(), &scores(0.7), &scores(0.71), &probes);
        assert_eq!(tied["status"], "unresolved");
        assert!(tied["value_usd"].is_null());
    }
    #[test]
    fn refuses_nonmonotone_cash_response_and_unbracketed_values() {
        let a = reduce(
            &goals(),
            &scores(0.5),
            &scores(0.7),
            &[(100.0, scores(0.8)), (200.0, scores(0.6))],
        );
        assert_eq!(a["status"], "unresolved");
        let b = reduce(
            &goals(),
            &scores(0.5),
            &scores(0.7),
            &[(100.0, scores(0.6))],
        );
        assert_eq!(b["status"], "unresolved");
        assert!(b["lower_usd"].is_null());
    }
}

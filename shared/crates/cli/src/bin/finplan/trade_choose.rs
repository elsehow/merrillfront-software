//! Reduce already paired path comparisons across selected lives and risk cases.
use anyhow::{Result, ensure};
use scoring::trade_value::PathDifference;
use serde::Deserialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

const RISK_SCALES: [&str; 3] = ["0.5", "1.0", "2.0"];

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    reference: String,
    /// Read comparisons by risk scale, instead of just by life, from standard input.
    #[arg(long)]
    residual_risk: bool,
}

#[derive(Deserialize)]
struct Evidence {
    comparison: PathComparison,
    claim_eligibility: ClaimEligibility,
}

#[derive(Deserialize)]
struct PathComparison {
    supported_improvement: bool,
    differences: Vec<PathDifference>,
}

#[derive(Deserialize)]
struct ClaimEligibility {
    matched_exposure_claim: bool,
}

impl Evidence {
    fn eligible(&self) -> bool {
        self.comparison.supported_improvement && self.claim_eligibility.matched_exposure_claim
    }
}

type Candidates = BTreeMap<String, Evidence>;
type Lives = BTreeMap<String, Candidates>;

fn eligible<'a>(mut rows: impl Iterator<Item = &'a Candidates>) -> BTreeSet<&'a str> {
    let Some(first) = rows.next() else {
        return BTreeSet::new();
    };
    let mut eligible: BTreeSet<_> = first
        .iter()
        .filter(|(_, row)| row.eligible())
        .map(|(label, _)| label.as_str())
        .collect();
    for candidates in rows {
        eligible.retain(|label| candidates.get(*label).is_some_and(Evidence::eligible));
    }
    eligible
}

fn choose<'a>(
    lives: &Lives,
    reference: &'a str,
    eligible: &BTreeSet<&'a str>,
) -> Result<(&'a str, &'static str)> {
    ensure!(!lives.is_empty(), "Each selected life must be evaluated");
    let Some(&first) = eligible.first() else {
        return Ok((reference, "no_supported_challenger"));
    };
    for rows in lives.values() {
        let paths = rows[first].comparison.differences.len();
        ensure!(
            paths > 0
                && eligible
                    .iter()
                    .all(|label| rows[*label].comparison.differences.len() == paths),
            "Candidate paths must be paired"
        );
    }
    // An equal candidate is a numerical tie. Iteration in label order
    // preserves the deterministic tie-breaker used for frozen screens.
    'candidate: for &label in eligible {
        for rows in lives.values() {
            for &other in eligible {
                let a = &rows[label].comparison.differences;
                let b = &rows[other].comparison.differences;
                if !a.iter().zip(b).all(|(a, b)| a.at_least_as_good_as(b)) {
                    continue 'candidate;
                }
            }
        }
        return Ok((
            label,
            "supported_improvement_at_least_as_good_on_every_path",
        ));
    }
    Ok((reference, "supported_candidates_need_a_person_to_weigh"))
}

fn residual_risk<'a>(
    cases: &'a BTreeMap<String, Lives>,
    reference: &'a str,
) -> Result<(&'a str, &'static str, BTreeSet<&'a str>)> {
    ensure!(
        cases.keys().map(String::as_str).eq(RISK_SCALES),
        "All declared risk cases are required"
    );
    let nominal = &cases["1.0"];
    let first = nominal.values().next();
    ensure!(
        first.is_some() && cases.values().all(|lives| lives.keys().eq(nominal.keys())),
        "Every risk case must cover every selected life"
    );
    let first = first.expect("validated selected life");
    let rows = cases.values().flat_map(|lives| lives.values());
    ensure!(
        rows.clone()
            .all(|candidates| candidates.keys().eq(first.keys())),
        "Risk cases cannot omit an executable challenger"
    );
    let eligible = eligible(rows);
    // Each risk case supports the claim even though only the nominal
    // case ranks candidates. Require matching evidence across scales.
    for (life, candidates) in nominal {
        for label in &eligible {
            let paths = candidates[*label].comparison.differences.len();
            ensure!(
                cases
                    .values()
                    .all(|lives| lives[life][*label].comparison.differences.len() == paths),
                "Risk cases must compare the same number of paths"
            );
        }
    }
    let (selected, reason) = choose(nominal, reference, &eligible)?;
    Ok((selected, reason, eligible))
}

pub fn run(args: Args) -> Result<()> {
    let input = std::io::stdin().lock();
    let choice = if args.residual_risk {
        let cases = serde_json::from_reader(input)?;
        let (selected, reason, eligible) = residual_risk(&cases, &args.reference)?;
        json!({"provisional_id": selected, "reason": reason, "robust_candidates": eligible})
    } else {
        let lives: Lives = serde_json::from_reader(input)?;
        let (selected, reason) = choose(&lives, &args.reference, &eligible(lives.values()))?;
        json!({"provisional_id": selected, "reason": reason})
    };
    println!("{choice}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BETTER: &str = "supported_improvement_at_least_as_good_on_every_path";
    const CONFLICT: &str = "supported_candidates_need_a_person_to_weigh";
    const NO_CHALLENGER: &str = "no_supported_challenger";

    fn row(wealth: [f64; 2]) -> Evidence {
        Evidence {
            comparison: PathComparison {
                supported_improvement: true,
                differences: wealth
                    .map(|terminal_wealth_usd| PathDifference {
                        terminal_wealth_usd,
                        essential_shortfall_usd: 0.,
                        flexible_paid_fraction: 0.,
                    })
                    .to_vec(),
            },
            claim_eligibility: ClaimEligibility {
                matched_exposure_claim: true,
            },
        }
    }

    fn candidates(x: [f64; 2], y: [f64; 2]) -> Candidates {
        BTreeMap::from([("x".into(), row(x)), ("y".into(), row(y))])
    }

    fn row_at<'a>(lives: &'a mut Lives, life: &str, candidate: &str) -> &'a mut Evidence {
        lives.get_mut(life).unwrap().get_mut(candidate).unwrap()
    }

    fn single_case(lives: &Lives) -> Result<(&str, &'static str)> {
        choose(lives, "baseline", &eligible(lives.values()))
    }

    #[test]
    fn each_selected_life_must_support_the_same_challenger() {
        let mut lives = BTreeMap::from([
            ("a".into(), candidates([100.; 2], [50.; 2])),
            ("b".into(), candidates([70.; 2], [20.; 2])),
        ]);
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        *row_at(&mut lives, "b", "y") = row([80.; 2]);
        assert_eq!(single_case(&lives).unwrap(), ("baseline", CONFLICT));
        row_at(&mut lives, "b", "y")
            .claim_eligibility
            .matched_exposure_claim = false;
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        row_at(&mut lives, "b", "x")
            .comparison
            .supported_improvement = false;
        assert_eq!(single_case(&lives).unwrap(), ("baseline", NO_CHALLENGER));
        assert_eq!(
            single_case(&BTreeMap::from([("a".into(), Candidates::new())])).unwrap(),
            ("baseline", NO_CHALLENGER)
        );
        assert!(single_case(&Lives::new()).is_err());
    }

    #[test]
    fn empty_evidence_cannot_support_a_challenger() {
        let mut lives = BTreeMap::from([("a".into(), candidates([10.; 2], [5.; 2]))]);
        for row in lives.get_mut("a").unwrap().values_mut() {
            row.comparison.differences.clear();
        }
        assert!(single_case(&lives).is_err());
    }

    #[test]
    fn ranks_every_path_with_the_comparator_tolerances() {
        let mut lives = BTreeMap::from([("a".into(), candidates([10., 10.], [10., 5.]))]);
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        lives.insert("a".into(), candidates([10., 0.], [0., 10.]));
        assert_eq!(single_case(&lives).unwrap(), ("baseline", CONFLICT));
        lives.insert("a".into(), candidates([10.; 2], [10.; 2]));
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        let y = &mut row_at(&mut lives, "a", "y").comparison.differences[0];
        y.essential_shortfall_usd = 0.01;
        y.flexible_paid_fraction = 1e-9;
        y.terminal_wealth_usd = 10.01;
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        let y = &mut row_at(&mut lives, "a", "y").comparison.differences[0];
        y.essential_shortfall_usd = 0.02;
        y.flexible_paid_fraction = 2e-9;
        assert_eq!(single_case(&lives).unwrap(), ("baseline", CONFLICT));
        let y = &mut row_at(&mut lives, "a", "y").comparison.differences;
        y[0].flexible_paid_fraction = 0.;
        assert_eq!(single_case(&lives).unwrap(), ("x", BETTER));
        row_at(&mut lives, "a", "y").comparison.differences.pop();
        assert!(single_case(&lives).is_err());
    }

    #[test]
    fn all_risk_cases_control_eligibility_and_the_nominal_case_ranks() {
        let mut cases: BTreeMap<_, _> = RISK_SCALES
            .into_iter()
            .map(|scale| {
                (
                    scale.into(),
                    BTreeMap::from([
                        ("a".into(), candidates([100.; 2], [50.; 2])),
                        ("b".into(), candidates([80.; 2], [40.; 2])),
                    ]),
                )
            })
            .collect();
        cases
            .get_mut("0.5")
            .unwrap()
            .insert("a".into(), candidates([100.; 2], [1000.; 2]));
        cases
            .get_mut("2.0")
            .unwrap()
            .insert("b".into(), candidates([80.; 2], [1000.; 2]));
        assert_eq!(
            residual_risk(&cases, "baseline").unwrap(),
            ("x", BETTER, BTreeSet::from(["x", "y"]))
        );
        row_at(cases.get_mut("0.5").unwrap(), "a", "x")
            .comparison
            .differences
            .pop();
        assert!(residual_risk(&cases, "baseline").is_err());
        *row_at(cases.get_mut("0.5").unwrap(), "a", "x") = row([100.; 2]);
        row_at(cases.get_mut("2.0").unwrap(), "b", "x")
            .comparison
            .supported_improvement = false;
        assert_eq!(
            residual_risk(&cases, "baseline").unwrap(),
            ("y", BETTER, BTreeSet::from(["y"]))
        );
        row_at(cases.get_mut("0.5").unwrap(), "a", "y")
            .claim_eligibility
            .matched_exposure_claim = false;
        assert_eq!(
            residual_risk(&cases, "baseline").unwrap(),
            ("baseline", NO_CHALLENGER, BTreeSet::new())
        );
        cases
            .get_mut("2.0")
            .unwrap()
            .get_mut("a")
            .unwrap()
            .remove("x");
        assert!(
            residual_risk(&cases, "baseline")
                .unwrap_err()
                .to_string()
                .contains("omit")
        );
        cases.get_mut("2.0").unwrap().remove("b");
        assert!(
            residual_risk(&cases, "baseline")
                .unwrap_err()
                .to_string()
                .contains("every selected life")
        );
        cases.remove("2.0");
        assert!(
            residual_risk(&cases, "baseline")
                .unwrap_err()
                .to_string()
                .contains("risk cases")
        );
        let empty = RISK_SCALES
            .into_iter()
            .map(|scale| {
                (
                    scale.into(),
                    BTreeMap::from([("a".into(), Candidates::new())]),
                )
            })
            .collect();
        assert_eq!(
            residual_risk(&empty, "baseline").unwrap(),
            ("baseline", NO_CHALLENGER, BTreeSet::new())
        );
    }
}

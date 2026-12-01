//! The chooser gets an observed history and its declared forecast model only.
//! It never receives the sampler, outer seed, or future return tape.
use super::model::{Model, run};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Choice {
    Stay,
    Sell,
    Priced(u8),
}

#[derive(Clone, Copy)]
pub enum Mode {
    Fixed(Choice),
    Adaptive,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Candidate {
    pub choice: Choice,
    pub expected_utility: f64,
    pub failure_probability: f64,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Decision {
    pub candidates: Vec<Candidate>,
    pub chosen: Option<Choice>,
    pub continuation_runs: usize,
    pub excluded: Vec<Excluded>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Excluded {
    pub choice: Choice,
    pub reason: String,
}

pub fn select(candidates: &[Candidate]) -> Option<Choice> {
    // This finite toy support has only 0, 1/2, 1 conditional failure risk.
    // Hence passing means exactly zero, which also passes globally. This is
    // NOT a general license to reset a lifetime risk budget at each decision.
    let mut best: Option<&Candidate> = None;
    for candidate in candidates {
        assert!(candidate.expected_utility.is_finite());
        assert!((0.0..=1.0).contains(&candidate.failure_probability));
        if candidate.failure_probability <= 0.00001
            && best.is_none_or(|b| {
                candidate.expected_utility > b.expected_utility
                    || (candidate.expected_utility == b.expected_utility
                        && candidate.choice < b.choice)
            })
        {
            best = Some(candidate);
        }
    }
    best.map(|b| b.choice) // exact ties use stable identity, preferring Stay
}

pub fn decide(model: &Model, observed_returns: &[f64]) -> Decision {
    assert_eq!(observed_returns.len(), super::model::DECISION);
    let mut candidates = Vec::new();
    let mut excluded = Vec::new();
    let opening = model.observed_book(observed_returns);
    for &choice in model.choices() {
        if !model.can_enter(&opening, choice) {
            excluded.push(Excluded {
                choice,
                reason: "native upfront purchase cash not funded by this spending policy".into(),
            });
            continue;
        }
        let mut expected_utility = 0.;
        let mut failure_probability = 0.;
        for future in [-0.25, 0.25] {
            let mut returns = observed_returns.to_vec();
            returns.resize(super::model::MONTHS, 0.);
            returns[super::model::DECISION] = future;
            // Replay retains all realized achievement before t, actual loan
            // history, the original TPAW anchor, and fixed authored targets.
            let outcome = run(model, Mode::Fixed(choice), &returns);
            expected_utility += 0.5 * outcome.utility;
            failure_probability += 0.5 * f64::from(outcome.essential_failure);
        }
        candidates.push(Candidate {
            choice,
            expected_utility,
            failure_probability,
        });
    }
    let continuation_runs = 2 * candidates.len();
    Decision {
        chosen: select(&candidates),
        candidates,
        continuation_runs,
        excluded,
    }
}

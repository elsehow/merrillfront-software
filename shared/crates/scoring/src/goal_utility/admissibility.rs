//! Absolute lifetime essential-failure probability, separate from goal utility.
//! Sampling bounds are conditional on the model; they do not bound model error.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

pub const EVENT: &str = "any_lived_month_positive_shortfall_v1";

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub event: String,
    pub max_failure_probability: f64,
    /// Explicit statistical choice, not a preference or model-error probability.
    pub sampling_alpha: f64,
    pub source: String,
}
impl Policy {
    pub fn validate(&self) -> Result<()> {
        ensure!(self.event == EVENT, "unsupported essentials failure event");
        ensure!(
            self.max_failure_probability.is_finite()
                && (0.0..1.0).contains(&self.max_failure_probability),
            "invalid essentials probability tolerance"
        );
        ensure!(
            self.sampling_alpha.is_finite()
                && self.sampling_alpha > 0.0
                && self.sampling_alpha < 1.0
                && !self.source.trim().is_empty(),
            "explicit sampling alpha and tolerance source required"
        );
        Ok(())
    }

    pub fn assess(&self, failures: usize, paths: usize, family_pairs: usize) -> Result<Assessment> {
        self.validate()?;
        ensure!(
            paths > 0 && failures <= paths && family_pairs > 0,
            "invalid event counts/family"
        );
        // Union bound over both tails of both arms in every declared pair.
        let tail_alpha = self.sampling_alpha / (4.0 * family_pairs as f64);
        ensure!(tail_alpha > 0.0, "sampling alpha underflow");
        let estimate = failures as f64 / paths as f64;
        let radius = -tail_alpha.ln() / paths as f64;
        let interval = [lower(estimate, radius), upper(estimate, radius)];
        let status = if interval[1] <= self.max_failure_probability {
            Status::Admissible
        } else if interval[0] > self.max_failure_probability {
            Status::Inadmissible
        } else {
            Status::InsufficientEvidence
        };
        Ok(Assessment {
            status,
            failures,
            paths,
            estimate,
            interval,
            empirical_within_tolerance: estimate <= self.max_failure_probability,
            max_failure_probability: self.max_failure_probability,
            sampling_alpha_family: self.sampling_alpha,
            family_pairs,
            method: "bernoulli_kl_chernoff_union_bound",
            scope: "fixed-design iid model futures only; no model-error or real-world guarantee",
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Admissible,
    Inadmissible,
    InsufficientEvidence,
}

#[derive(Clone, Debug, Serialize)]
pub struct Assessment {
    pub status: Status,
    pub failures: usize,
    pub paths: usize,
    pub estimate: f64,
    pub interval: [f64; 2],
    pub empirical_within_tolerance: bool,
    pub max_failure_probability: f64,
    pub sampling_alpha_family: f64,
    pub family_pairs: usize,
    pub method: &'static str,
    pub scope: &'static str,
}

fn kl(x: f64, p: f64) -> f64 {
    x * (x / p).ln() + (1.0 - x) * ((1.0 - x) / (1.0 - p)).ln()
}
fn upper(x: f64, radius: f64) -> f64 {
    if x == 1.0 {
        return 1.0;
    }
    if x == 0.0 {
        return -(-radius).exp_m1();
    }
    let (mut lo, mut hi) = (x, 1.0);
    for _ in 0..64 {
        let mid = lo + (hi - lo) / 2.0;
        if kl(x, mid) > radius {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}
fn lower(x: f64, radius: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    if x == 1.0 {
        return (-radius).exp();
    }
    let (mut lo, mut hi) = (0.0, x);
    for _ in 0..64 {
        let mid = lo + (hi - lo) / 2.0;
        if kl(x, mid) > radius {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

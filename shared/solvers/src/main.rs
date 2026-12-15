mod solver;
#[cfg(test)]
mod tests;

use serde::{Deserialize, Serialize};
use std::io::{self, Write};

#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Sense {
    #[default]
    Minimize,
    Maximize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Variable {
    lower: Option<f64>,
    upper: Option<f64>,
    #[serde(default)]
    integer: bool,
    #[serde(default)]
    objective: f64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Constraint {
    lower: Option<f64>,
    upper: Option<f64>,
    terms: Vec<(usize, f64)>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Problem {
    variables: Vec<Variable>,
    #[serde(default)]
    constraints: Vec<Constraint>,
    #[serde(default)]
    sense: Sense,
    #[serde(default)]
    objective_offset: f64,
    time_limit_seconds: Option<f64>,
    node_limit: Option<u64>,
    #[serde(default)]
    absolute_gap: f64,
    #[serde(default)]
    relative_gap: f64,
    #[serde(default = "enable_cross_check")]
    cross_check: bool,
}

const fn enable_cross_check() -> bool {
    true
}

impl Problem {
    fn validate(&mut self) -> Result<(), String> {
        for (index, variable) in self.variables.iter().enumerate() {
            if reversed(variable.lower, variable.upper) {
                return Err(format!("Variable {index} has reversed bounds"));
            }
        }
        for (index, constraint) in self.constraints.iter_mut().enumerate() {
            if reversed(constraint.lower, constraint.upper) {
                return Err(format!("Constraint {index} has reversed bounds"));
            }
            if constraint
                .terms
                .iter()
                .any(|&(column, _)| column >= self.variables.len())
            {
                return Err(format!(
                    "Constraint {index} has an out-of-range variable index"
                ));
            }
            constraint
                .terms
                .retain(|&(_, coefficient)| coefficient != 0.0);
            constraint.terms.sort_unstable_by_key(|&(column, _)| column);
            if constraint
                .terms
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0)
            {
                return Err(format!("Constraint {index} lists a variable twice"));
            }
        }
        if self.time_limit_seconds.is_some_and(|time| time < 0.0)
            || self.absolute_gap < 0.0
            || self.relative_gap < 0.0
        {
            return Err("Time and gap limits must be nonnegative".into());
        }
        Ok(())
    }
}

fn reversed(lower: Option<f64>, upper: Option<f64>) -> bool {
    matches!((lower, upper), (Some(lower), Some(upper)) if lower > upper)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Optimal,
    Feasible,
    Infeasible,
    Unbounded,
    #[default]
    Unknown,
    Error,
}

#[derive(Debug, Default, Serialize)]
struct Solution {
    status: Status,
    objective: Option<f64>,
    bound: Option<f64>,
    absolute_gap: Option<f64>,
    relative_gap: Option<f64>,
    nodes: Option<u64>,
    values: Option<Vec<f64>>,
    message: Option<String>,
}

impl Solution {
    fn error(message: String) -> Self {
        Self {
            status: Status::Error,
            message: Some(message),
            ..Self::default()
        }
    }
}

#[derive(Serialize)]
struct Response {
    highs: Solution,
    scip: Solution,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().nth(1).as_deref() == Some("--build-inputs") {
        // Permit an offline installer to detect a stale prebuilt adapter.
        let sources = [
            ("Cargo.toml", include_str!("../Cargo.toml")),
            ("Cargo.lock", include_str!("../Cargo.lock")),
            ("src/main.rs", include_str!("main.rs")),
            ("src/solver.rs", include_str!("solver.rs")),
        ];
        serde_json::to_writer(io::stdout().lock(), &sources)?;
        return Ok(());
    }
    let response = match serde_json::from_reader(io::stdin().lock()) {
        Ok(problem) => solve(problem),
        Err(error) => invalid(format!("Invalid problem JSON: {error}")),
    };
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, &response)?;
    writeln!(output)?;
    Ok(())
}

fn invalid(message: String) -> Response {
    Response {
        highs: Solution::error(message.clone()),
        scip: Solution::error(message),
    }
}

fn solve(mut problem: Problem) -> Response {
    if let Err(message) = problem.validate() {
        return invalid(message);
    }

    let highs = attempt(|| solver::highs(&problem));
    let scip = if problem.cross_check {
        attempt(|| solver::scip(&problem))
    } else {
        Solution::default()
    };
    Response { highs, scip }
}

fn attempt(run: impl FnOnce() -> Result<Solution, String> + std::panic::UnwindSafe) -> Solution {
    match std::panic::catch_unwind(run) {
        Ok(Ok(solution)) => solution,
        Ok(Err(message)) => Solution::error(message),
        Err(_) => Solution::error("Solver wrapper panicked".into()),
    }
}

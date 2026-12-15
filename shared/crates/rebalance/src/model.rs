use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

#[cfg(test)]
mod tests;

const INTEGRALITY_TOLERANCE: f64 = 1e-6;
const FEASIBILITY_TOLERANCE: f64 = 1e-6;
const SOLVER_MATRIX_MIN: f64 = 1e-9;
const OMITTED_ROW_TOLERANCE: f64 = 1e-8;

#[derive(Clone, Debug, Default)]
pub(crate) struct Expr {
    constant: f64,
    terms: BTreeMap<usize, f64>,
}

impl Expr {
    pub(crate) fn constant(constant: f64) -> Self {
        Self {
            constant,
            terms: BTreeMap::new(),
        }
    }

    pub(crate) fn add(&mut self, other: &Self, scale: f64) {
        if scale == 0.0 {
            return;
        }
        self.constant += other.constant * scale;
        for (&column, &coefficient) in &other.terms {
            let term = self.terms.entry(column).or_default();
            *term += coefficient * scale;
            if *term == 0.0 {
                self.terms.remove(&column);
            }
        }
    }

    pub(crate) fn scaled(&self, scale: f64) -> Self {
        let mut result = Self::default();
        result.add(self, scale);
        result
    }

    pub(crate) fn plus(&self, constant: f64) -> Self {
        let mut result = self.clone();
        result.constant += constant;
        result
    }

    pub(crate) fn eval(&self, values: &[f64]) -> f64 {
        self.terms
            .iter()
            .fold(self.constant, |total, (&column, &coefficient)| {
                coefficient.mul_add(values[column], total)
            })
    }

    fn evaluation_scale(&self, values: &[f64]) -> f64 {
        self.terms
            .iter()
            .fold(self.constant.abs(), |total, (&column, &coefficient)| {
                coefficient.abs().mul_add(values[column].abs(), total)
            })
    }
}

#[derive(Serialize)]
struct Variable {
    lower: f64,
    upper: f64,
    integer: bool,
    objective: f64,
}

struct Constraint {
    lower: Option<f64>,
    upper: Option<f64>,
    expression: Expr,
}

#[derive(Serialize)]
struct SolverConstraint<'a> {
    lower: Option<f64>,
    upper: Option<f64>,
    terms: Vec<(&'a usize, &'a f64)>,
}

#[derive(Serialize)]
struct Request<'a> {
    variables: Vec<Variable>,
    constraints: Vec<SolverConstraint<'a>>,
    objective_offset: f64,
    time_limit_seconds: f64,
    absolute_gap: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Optimal,
    Feasible,
    Infeasible,
    Unbounded,
    Unknown,
    Error,
}

#[derive(Deserialize)]
struct Claim {
    status: Status,
    objective: Option<f64>,
    bound: Option<f64>,
    values: Option<Vec<f64>>,
    message: Option<String>,
}

#[derive(Deserialize)]
struct Response {
    highs: Claim,
    scip: Claim,
}

struct Candidate {
    values: Vec<f64>,
    cost: f64,
    bound: Option<f64>,
    finished: bool,
    status: Status,
}

#[derive(Debug)]
pub(crate) struct Solution {
    pub values: Vec<f64>,
    pub cost: f64,
    pub bound: Option<f64>,
    pub verification: String,
    pub status: String,
}

#[derive(Default)]
pub(crate) struct Model {
    variables: Vec<Variable>,
    constraints: Vec<Constraint>,
}

impl Model {
    pub(crate) fn var(&mut self, lower: f64, upper: f64, integer: bool) -> Expr {
        let column = self.variables.len();
        self.variables.push(Variable {
            lower,
            upper,
            integer,
            objective: 0.0,
        });
        Expr {
            constant: 0.0,
            terms: BTreeMap::from([(column, 1.0)]),
        }
    }

    pub(crate) fn constrain(&mut self, expr: &Expr, lower: Option<f64>, upper: Option<f64>) {
        self.constraints.push(Constraint {
            lower,
            upper,
            expression: expr.clone(),
        });
    }

    pub(crate) fn bounds(&self, expr: &Expr) -> (f64, f64) {
        expr.terms.iter().fold(
            (expr.constant, expr.constant),
            |(lower, upper), (&column, &coef)| {
                let var = &self.variables[column];
                let (lo, hi) = if coef < 0.0 {
                    (var.upper, var.lower)
                } else {
                    (var.lower, var.upper)
                };
                (coef.mul_add(lo, lower), coef.mul_add(hi, upper))
            },
        )
    }

    pub(crate) fn solve(
        &self,
        cost: &Expr,
        time: f64,
        absolute_gap: f64,
    ) -> Result<Solution, String> {
        let request = self.request(cost, time, absolute_gap)?;
        let request = serde_json::to_vec(&request).map_err(|error| error.to_string())?;
        let path = solver_path()?;
        let mut child = Command::new(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|error| format!("Launching solver {}: {error}", path.display()))?;
        let written = child
            .stdin
            .take()
            .expect("solver stdin was piped")
            .write_all(&request);
        let result = child
            .wait_with_output()
            .map_err(|error| format!("Waiting for solver: {error}"))?;
        if !result.status.success() {
            let stderr = String::from_utf8_lossy(&result.stderr);
            return Err(format!(
                "Solver process exited with {}: {}",
                result.status,
                stderr.trim()
            ));
        }
        written.map_err(|error| format!("Sending model to solver: {error}"))?;
        let response = serde_json::from_slice(&result.stdout)
            .map_err(|error| format!("Reading solver response: {error}"))?;
        self.judge(cost, absolute_gap, response)
    }

    fn request<'a>(
        &'a self,
        cost: &Expr,
        time: f64,
        absolute_gap: f64,
    ) -> Result<Request<'a>, String> {
        if !time.is_finite() || time < 0.0 || !absolute_gap.is_finite() || absolute_gap < 0.0 {
            return Err("Solver time and absolute gap must be finite and nonnegative".into());
        }
        self.validate_expression(cost)?;
        let mut variables = Vec::with_capacity(self.variables.len());
        for (index, variable) in self.variables.iter().enumerate() {
            if variable.lower.is_nan()
                || variable.lower == f64::INFINITY
                || variable.upper.is_nan()
                || variable.upper == f64::NEG_INFINITY
                || variable.lower > variable.upper
            {
                return Err(format!("Invalid bounds for solver variable {index}"));
            }
            variables.push(Variable {
                lower: variable.lower,
                upper: variable.upper,
                integer: variable.integer,
                objective: cost.terms.get(&index).copied().unwrap_or_default(),
            });
        }
        let mut constraints = Vec::with_capacity(self.constraints.len());
        for (index, constraint) in self.constraints.iter().enumerate() {
            self.validate_expression(&constraint.expression)?;
            let mut terms = Vec::with_capacity(constraint.expression.terms.len());
            let (mut omitted_lower, mut omitted_upper) = (0.0, 0.0);
            for (column, coefficient) in &constraint.expression.terms {
                if coefficient.abs() > SOLVER_MATRIX_MIN {
                    terms.push((column, coefficient));
                } else {
                    let variable = &self.variables[*column];
                    let first = coefficient * variable.lower;
                    let last = coefficient * variable.upper;
                    omitted_lower += first.min(last);
                    omitted_upper += first.max(last);
                }
            }
            let omitted_magnitude = omitted_lower.abs().max(omitted_upper.abs());
            if !omitted_lower.is_finite()
                || !omitted_upper.is_finite()
                || omitted_magnitude > OMITTED_ROW_TOLERANCE
            {
                return Err(format!(
                    "Constraint {index} contains small matrix coefficients with material activity"
                ));
            }
            // Relax each side by the omitted activity extrema. The numerical
            // bound then applies to the full model, audited against the original row.
            let lower = constraint
                .lower
                .map(|value| value - constraint.expression.constant - omitted_upper);
            let upper = constraint
                .upper
                .map(|value| value - constraint.expression.constant - omitted_lower);
            if lower.is_some_and(|value| !value.is_finite())
                || upper.is_some_and(|value| !value.is_finite())
                || matches!((lower, upper), (Some(lower), Some(upper)) if lower > upper)
            {
                return Err(format!("Invalid bounds for solver constraint {index}"));
            }
            constraints.push(SolverConstraint {
                lower,
                upper,
                terms,
            });
        }
        Ok(Request {
            variables,
            constraints,
            objective_offset: cost.constant,
            time_limit_seconds: time,
            absolute_gap,
        })
    }

    fn validate_expression(&self, expression: &Expr) -> Result<(), String> {
        if !expression.constant.is_finite()
            || expression
                .terms
                .iter()
                .any(|(&index, &value)| index >= self.variables.len() || !value.is_finite())
        {
            return Err("Invalid solver expression".into());
        }
        Ok(())
    }

    fn audit(&self, cost: &Expr, claim: &Claim) -> Result<Candidate, String> {
        if !matches!(claim.status, Status::Optimal | Status::Feasible) {
            return Err(format!(
                "{:?}{}",
                claim.status,
                claim
                    .message
                    .as_ref()
                    .map(|message| format!(" ({message})"))
                    .unwrap_or_default()
            ));
        }
        let values = claim.values.as_ref().ok_or("missing incumbent")?;
        if values.len() != self.variables.len() || values.iter().any(|value| !value.is_finite()) {
            return Err("incumbent has missing or nonfinite variable values".into());
        }
        self.audit_feasibility(values)?;
        let reported_cost = claim
            .objective
            .filter(|cost| cost.is_finite())
            .ok_or("missing objective")?;
        let evaluated_cost = cost.eval(values);
        let scale = cost.evaluation_scale(values);
        if !evaluated_cost.is_finite()
            || !scale.is_finite()
            || (reported_cost - evaluated_cost).abs() > tolerance(scale)
        {
            return Err("incumbent objective does not match model".into());
        }

        let mut rounded = values.clone();
        for (index, (variable, value)) in self.variables.iter().zip(&mut rounded).enumerate() {
            if variable.integer {
                let integer = value.round();
                if (*value - integer).abs() > INTEGRALITY_TOLERANCE {
                    return Err(format!("variable {index} is fractional"));
                }
                *value = integer;
            }
        }
        self.audit_feasibility(&rounded)?;
        let evaluated_cost = cost.eval(&rounded);
        let rounded_scale = cost.evaluation_scale(&rounded);
        let allowance = tolerance(rounded_scale);
        if !evaluated_cost.is_finite() || !rounded_scale.is_finite() {
            return Err("rounded incumbent has a nonfinite objective".into());
        }
        let bound = match claim.bound {
            Some(bound)
                if bound.is_finite()
                    && bound <= evaluated_cost + allowance
                    && bound <= reported_cost + allowance =>
            {
                Some(bound.min(evaluated_cost))
            }
            Some(_) => return Err("proven bound exceeds incumbent objective".into()),
            None if claim.status == Status::Optimal => {
                return Err("optimality claim is missing a bound".into());
            }
            None => None,
        };
        let mut status = claim.status;
        if status == Status::Optimal {
            if claim
                .bound
                .is_some_and(|bound| reported_cost - bound > tolerance(scale))
            {
                return Err("optimality claim has a positive gap".into());
            }
            if bound.is_some_and(|bound| evaluated_cost - bound > allowance) {
                status = Status::Feasible;
            }
        }
        Ok(Candidate {
            values: rounded,
            cost: evaluated_cost,
            bound,
            finished: status == Status::Optimal
                || (claim.status == Status::Feasible
                    && matches!(claim.message.as_deref(), Some("Optimal" | "GapLimit"))),
            status,
        })
    }

    fn audit_feasibility(&self, values: &[f64]) -> Result<(), String> {
        for (index, (variable, &value)) in self.variables.iter().zip(values).enumerate() {
            if value < variable.lower - tolerance(value.abs())
                || value > variable.upper + tolerance(value.abs())
            {
                return Err(format!("variable {index} violates its bounds"));
            }
        }
        for (index, constraint) in self.constraints.iter().enumerate() {
            let value = constraint.expression.eval(values);
            let scale = constraint.expression.evaluation_scale(values);
            let allowance = tolerance(scale);
            if !value.is_finite()
                || !scale.is_finite()
                || constraint
                    .lower
                    .is_some_and(|lower| value < lower - allowance)
                || constraint
                    .upper
                    .is_some_and(|upper| value > upper + allowance)
            {
                return Err(format!("incumbent violates constraint {index}"));
            }
        }
        Ok(())
    }

    fn judge(
        &self,
        cost: &Expr,
        absolute_gap: f64,
        response: Response,
    ) -> Result<Solution, String> {
        let highs = self.audit(cost, &response.highs);
        let scip = self.audit(cost, &response.scip);
        match (highs, scip) {
            (Ok(highs), Ok(scip)) => Ok(compare(highs, scip, absolute_gap)),
            (Ok(highs), Err(reason)) => {
                Ok(only("HiGHS", highs, "SCIP", response.scip.status, &reason))
            }
            (Err(reason), Ok(scip)) => {
                Ok(only("SCIP", scip, "HiGHS", response.highs.status, &reason))
            }
            (Err(highs), Err(scip)) => {
                let status = match (response.highs.status, response.scip.status) {
                    (Status::Infeasible, Status::Unbounded)
                    | (Status::Unbounded, Status::Infeasible) => "solver disagreement",
                    (Status::Infeasible, _) | (_, Status::Infeasible) => "infeasible model",
                    (Status::Unbounded, _) | (_, Status::Unbounded) => "unbounded model",
                    _ => "no audited solution",
                };
                Err(format!("{status}: HiGHS {highs}, SCIP {scip}"))
            }
        }
    }
}

fn tolerance(scale: f64) -> f64 {
    FEASIBILITY_TOLERANCE + 8.0 * f64::EPSILON * scale
}

fn solver_path() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("MERRILLFRONT_SOLVER_BIN") {
        return Ok(path.into());
    }
    let exe =
        std::env::current_exe().map_err(|error| format!("Locating solver executable: {error}"))?;
    Ok(exe.with_file_name(format!("mf-milp{}", std::env::consts::EXE_SUFFIX)))
}

fn only(
    engine: &str,
    candidate: Candidate,
    checker: &str,
    status: Status,
    reason: &str,
) -> Solution {
    let note = if matches!(status, Status::Infeasible | Status::Unbounded) {
        format!("DISAGREEMENT: {checker} reported {reason} despite the audited {engine} incumbent")
    } else {
        format!("unverified: {checker} has no audited incumbent ({reason}); using {engine}")
    };
    retain(candidate, None, note)
}

fn compare(highs: Candidate, scip: Candidate, absolute_gap: f64) -> Solution {
    // Each independently audited incumbent can use one feasibility tolerance.
    let pair_tolerance = |scale| 2. * tolerance(scale);
    if scip
        .bound
        .is_some_and(|bound| highs.cost < bound - pair_tolerance(bound.abs()))
    {
        let (engine, candidate) = if highs.finished {
            ("HiGHS", highs)
        } else {
            ("SCIP", scip)
        };
        let note = format!("DISAGREEMENT: HiGHS incumbent beats the SCIP bound; using {engine}");
        return retain(candidate, None, note);
    }
    if highs
        .bound
        .is_some_and(|bound| scip.cost < bound - pair_tolerance(bound.abs()))
    {
        return retain(
            scip,
            None,
            "DISAGREEMENT: SCIP incumbent beats the HiGHS bound; using SCIP".into(),
        );
    }

    let highs_bound = highs.bound;
    let candidate =
        if highs.finished && highs.cost <= scip.cost + absolute_gap + tolerance(scip.cost.abs()) {
            highs
        } else {
            scip
        };
    let note = match highs_bound {
        Some(bound) if bound - candidate.cost > pair_tolerance(candidate.cost.abs()) => {
            "unverified: audited incumbent is below the HiGHS bound".into()
        }
        Some(bound) if candidate.cost - bound <= absolute_gap + tolerance(candidate.cost.abs()) => {
            "verified".into()
        }
        Some(bound) => format!(
            "unverified: HiGHS bound is ${:.2} below the audited incumbent",
            candidate.cost - bound
        ),
        None => "unverified: HiGHS did not supply a bound".into(),
    };
    let cross_bound =
        highs_bound.filter(|bound| *bound <= candidate.cost + pair_tolerance(candidate.cost.abs()));
    retain(candidate, cross_bound, note)
}

fn retain(candidate: Candidate, cross_bound: Option<f64>, verification: String) -> Solution {
    let bound = cross_bound
        .or(candidate.bound)
        .map(|bound| bound.min(candidate.cost));
    Solution {
        values: candidate.values,
        cost: candidate.cost,
        bound,
        verification,
        status: if candidate.status == Status::Optimal {
            "optimal"
        } else {
            "feasible"
        }
        .into(),
    }
}

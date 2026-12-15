use crate::{Problem, Sense, Solution, Status};

const INFINITE_BOUND: f64 = 1e20;

pub(crate) fn highs(problem: &Problem) -> Result<Solution, String> {
    use highs::{HighsModelStatus, HighsSolutionStatus, RowProblem};

    // HiGHS drops small terms and treats large finite bounds and costs as infinity.
    // Reject those inputs for this backend instead of changing the submitted model.
    check_range(problem, 1e-9, 1e15)?;
    let mut model = RowProblem::new();
    let columns: Vec<_> = problem
        .variables
        .iter()
        .map(|variable| {
            let lower = variable.lower.unwrap_or(f64::NEG_INFINITY);
            let upper = variable.upper.unwrap_or(f64::INFINITY);
            if variable.integer {
                model.add_integer_column(variable.objective, lower..=upper)
            } else {
                model.add_column(variable.objective, lower..=upper)
            }
        })
        .collect();
    if columns.is_empty() {
        model.add_column(0.0, 0.0..=0.0);
    }
    for constraint in &problem.constraints {
        let lower = constraint.lower.unwrap_or(f64::NEG_INFINITY);
        let upper = constraint.upper.unwrap_or(f64::INFINITY);
        model.add_row(
            lower..=upper,
            constraint
                .terms
                .iter()
                .map(|&(column, value)| (columns[column], value)),
        );
    }
    let sense = match problem.sense {
        Sense::Minimize => highs::Sense::Minimise,
        Sense::Maximize => highs::Sense::Maximise,
    };
    let mut model = model
        .try_optimise(sense)
        .map_err(|status| format!("Building model: {status:?}"))?;
    // The model owns this pointer and exposes it while its objective is editable.
    let status = unsafe {
        highs_sys::Highs_changeObjectiveOffset(model.as_mut_ptr(), problem.objective_offset)
    };
    if status != highs_sys::STATUS_OK {
        return Err(format!("Setting objective offset: {status}"));
    }
    model.try_set_option("threads", 1).map_err(option_error)?;
    model
        .try_set_option("parallel", "off")
        .map_err(option_error)?;
    model
        .try_set_option("random_seed", 0)
        .map_err(option_error)?;
    model
        .try_set_option("mip_abs_gap", problem.absolute_gap)
        .map_err(option_error)?;
    model
        .try_set_option("mip_rel_gap", problem.relative_gap)
        .map_err(option_error)?;
    if let Some(time) = problem.time_limit_seconds {
        model
            .try_set_option("time_limit", time)
            .map_err(option_error)?;
    }
    if let Some(nodes) = problem.node_limit {
        let nodes =
            i32::try_from(nodes).map_err(|_| "Node limit exceeds the HiGHS integer range")?;
        model
            .try_set_option("mip_max_nodes", nodes)
            .map_err(option_error)?;
    }
    let model = model
        .try_solve()
        .map_err(|status| format!("Solving model: {status:?}"))?;
    let native_status = model.status();
    let status = match native_status {
        HighsModelStatus::Optimal => Status::Optimal,
        HighsModelStatus::Infeasible => Status::Infeasible,
        HighsModelStatus::Unbounded => Status::Unbounded,
        HighsModelStatus::LoadError
        | HighsModelStatus::ModelError
        | HighsModelStatus::PresolveError
        | HighsModelStatus::SolveError
        | HighsModelStatus::PostsolveError => Status::Error,
        _ => Status::Unknown,
    };
    let mixed_integer = problem.variables.iter().any(|variable| variable.integer);
    let nodes = if mixed_integer {
        let mut nodes = 0;
        // The live solved model and writable output match the HiGHS C API.
        let status = unsafe {
            highs_sys::Highs_getInt64InfoValue(
                model.as_ptr(),
                c"mip_node_count".as_ptr(),
                &mut nodes,
            )
        };
        (status == highs_sys::STATUS_OK)
            .then(|| nodes.try_into().ok())
            .flatten()
    } else {
        Some(0)
    };
    let bound = if mixed_integer {
        model
            .double_info_value(c"mip_dual_bound")
            .ok()
            .filter(|value| value.is_finite())
    } else if status == Status::Optimal {
        Some(model.objective_value())
    } else {
        None
    };
    let incumbent = if reports_incumbent(status)
        && model.primal_solution_status() == HighsSolutionStatus::Feasible
    {
        let values = model.get_solution().columns()[..columns.len()].to_vec();
        Some((model.objective_value(), values))
    } else {
        None
    };
    report(
        problem.sense,
        status,
        format!("{native_status:?}"),
        incumbent,
        bound,
        nodes,
    )
}

fn option_error(error: impl std::fmt::Debug) -> String {
    format!("Setting solver option: {error:?}")
}

#[cfg(all(test, feature = "scip-validation"))]
pub(crate) fn scip(problem: &Problem) -> Result<Solution, String> {
    use russcip::{
        Model, ProblemOrSolving, VarType, Variable, WithSolutions, WithSolvingStats, ffi,
    };

    check_range(problem, 1e-9, INFINITE_BOUND)?;
    let model = Model::try_new().map_err(|status| format!("Creating model: {status:?}"))?;
    let model = model
        .hide_output()
        .include_default_plugins()
        .create_prob("sparse_milp");
    let mut model = match problem.sense {
        Sense::Minimize => model.minimize(),
        Sense::Maximize => model.maximize(),
    };
    // The SCIP model is live for this call and SCIP owns its pointer.
    let infinity = unsafe { ffi::SCIPinfinity(model.scip_ptr()) };
    let columns: Vec<_> = problem
        .variables
        .iter()
        .enumerate()
        .map(|(index, variable)| {
            let kind = if variable.integer {
                VarType::Integer
            } else {
                VarType::Continuous
            };
            model.add_var(
                variable.lower.unwrap_or(-infinity),
                variable.upper.unwrap_or(infinity),
                variable.objective,
                &format!("x{index}"),
                kind,
            )
        })
        .collect();
    if problem.objective_offset != 0.0 {
        // The model is in SCIP_STAGE_PROBLEM and owns this pointer.
        let status =
            unsafe { ffi::SCIPaddOrigObjoffset(model.scip_ptr(), problem.objective_offset) };
        if status != ffi::SCIP_Retcode_SCIP_OKAY {
            return Err(format!("Setting objective offset: {status}"));
        }
    }
    for (index, constraint) in problem.constraints.iter().enumerate() {
        let (variables, coefficients): (Vec<&Variable>, Vec<f64>) = constraint
            .terms
            .iter()
            .map(|&(column, value)| (&columns[column], value))
            .unzip();
        model.add_cons(
            variables,
            &coefficients,
            constraint.lower.unwrap_or(-infinity),
            constraint.upper.unwrap_or(infinity),
            &format!("row{index}"),
        );
    }
    model = model
        .set_int_param("parallel/maxnthreads", 1)
        .map_err(option_error)?
        .set_int_param("lp/threads", 1)
        .map_err(option_error)?
        .set_int_param("randomization/randomseedshift", 0)
        .map_err(option_error)?
        .set_real_param("limits/absgap", problem.absolute_gap)
        .map_err(option_error)?
        .set_real_param("limits/gap", problem.relative_gap)
        .map_err(option_error)?;
    if let Some(time) = problem.time_limit_seconds {
        model = model
            .set_real_param("limits/time", time)
            .map_err(option_error)?;
    }
    if let Some(nodes) = problem.node_limit {
        let nodes =
            i64::try_from(nodes).map_err(|_| "Node limit exceeds the SCIP integer range")?;
        model = model
            .set_longint_param("limits/totalnodes", nodes)
            .map_err(option_error)?;
    }
    let model = model
        .try_solve()
        .map_err(|status| format!("Solving model: {status:?}"))?;
    let native_status = model.status();
    let status = match native_status {
        russcip::Status::Optimal => Status::Optimal,
        russcip::Status::Infeasible => Status::Infeasible,
        russcip::Status::Unbounded => Status::Unbounded,
        _ => Status::Unknown,
    };
    let bound = model.best_bound();
    let bound = (bound.is_finite() && bound.abs() < infinity).then_some(bound);
    // SCIPgetNTotalNodes includes all restarts and the solved model owns this pointer.
    let nodes = unsafe { ffi::SCIPgetNTotalNodes(model.scip_ptr()) }
        .try_into()
        .ok();
    let incumbent = if reports_incumbent(status) {
        model.best_sol().map(|solution| {
            let values = columns
                .iter()
                .map(|variable| solution.val(variable))
                .collect();
            (solution.obj_val(), values)
        })
    } else {
        None
    };
    report(
        problem.sense,
        status,
        format!("{native_status:?}"),
        incumbent,
        bound,
        nodes,
    )
}

fn check_range(problem: &Problem, small_matrix: f64, large_matrix: f64) -> Result<(), String> {
    let out_of_range = |value: f64| value.abs() >= INFINITE_BOUND;
    if out_of_range(problem.objective_offset) {
        return Err("Objective offset exceeds the solver's finite range".into());
    }
    for (index, variable) in problem.variables.iter().enumerate() {
        if variable.lower.is_some_and(out_of_range)
            || variable.upper.is_some_and(out_of_range)
            || out_of_range(variable.objective)
        {
            return Err(format!(
                "Variable {index} exceeds the solver's finite range"
            ));
        }
    }
    for (index, constraint) in problem.constraints.iter().enumerate() {
        if constraint.lower.is_some_and(out_of_range) || constraint.upper.is_some_and(out_of_range)
        {
            return Err(format!(
                "Constraint {index} bounds exceed the solver's finite range"
            ));
        }
        if constraint.terms.iter().any(|&(_, coefficient)| {
            coefficient.abs() <= small_matrix || coefficient.abs() > large_matrix
        }) {
            return Err(format!(
                "Constraint {index} has a coefficient outside the solver's matrix range"
            ));
        }
    }
    Ok(())
}

fn reports_incumbent(status: Status) -> bool {
    matches!(status, Status::Optimal | Status::Unknown)
}

fn report(
    sense: Sense,
    status: Status,
    message: String,
    incumbent: Option<(f64, Vec<f64>)>,
    bound: Option<f64>,
    nodes: Option<u64>,
) -> Result<Solution, String> {
    let mut result = Solution {
        status,
        nodes,
        message: Some(message),
        ..Solution::default()
    };
    if !reports_incumbent(status) {
        return Ok(result);
    }
    result.bound = bound;
    if let Some((objective, values)) = incumbent {
        if !objective.is_finite() || values.iter().any(|value| !value.is_finite()) {
            return Err("Solver returned a nonfinite incumbent".into());
        }
        result.status = if let Some(bound) = bound {
            let gap = match sense {
                Sense::Minimize => objective - bound,
                Sense::Maximize => bound - objective,
            };
            let roundoff = 8.0 * f64::EPSILON * objective.abs().max(bound.abs());
            if gap < -roundoff || !gap.is_finite() {
                return Err("Solver returned an inconsistent objective bound".into());
            }
            let absolute_gap = gap.max(0.0);
            result.absolute_gap = Some(absolute_gap);
            result.relative_gap = if absolute_gap == 0.0 {
                Some(0.0)
            } else {
                let relative_gap = absolute_gap / objective.abs();
                relative_gap.is_finite().then_some(relative_gap)
            };
            if gap <= roundoff {
                Status::Optimal
            } else {
                Status::Feasible
            }
        } else {
            Status::Feasible
        };
        result.objective = Some(objective);
        result.values = Some(values);
    } else if status == Status::Optimal {
        return Err("Solver reported optimality without an incumbent".into());
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_limited_solve_can_report_an_incumbent_with_a_proven_bound() {
        for (bound, expected_status) in [(9.9, Status::Feasible), (10.0, Status::Optimal)] {
            let result = report(
                Sense::Minimize,
                Status::Unknown,
                "TimeLimit".into(),
                Some((10.0, vec![1.0])),
                Some(bound),
                Some(4),
            )
            .unwrap();
            assert_eq!(result.status, expected_status);
            assert_eq!(result.bound, Some(bound));
        }
    }
}

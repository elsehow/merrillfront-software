use super::*;

fn claim(value: f64, bound: Option<f64>, finished: bool) -> Claim {
    Claim {
        status: if bound == Some(value) && finished {
            Status::Optimal
        } else {
            Status::Feasible
        },
        objective: Some(value),
        bound,
        values: Some(vec![value]),
        message: Some(if finished { "Optimal" } else { "TimeLimit" }.into()),
    }
}

fn no_incumbent(status: Status) -> Claim {
    Claim {
        status,
        objective: None,
        bound: None,
        values: None,
        message: None,
    }
}

fn judge(highs: Claim, gap: f64) -> Result<Solution, String> {
    let mut model = Model::default();
    let cost = model.var(0.0, 1000.0, false);
    model.judge(&cost, gap, Response { highs })
}

#[test]
fn only_a_tight_audited_highs_bound_passes() {
    let exact = judge(claim(100.0, Some(100.0), true), 0.0).unwrap();
    assert_eq!(exact.status, "optimal");
    assert_eq!(exact.verification, "verified");

    let limited = judge(claim(100.0, Some(99.8), false), 0.2).unwrap();
    assert_eq!(limited.status, "feasible");
    assert_eq!(limited.bound, Some(99.8));
    assert_eq!(limited.verification, "verified");
    for bound in [Some(99.79), None] {
        let candidate = judge(claim(100.0, bound, false), 0.2).unwrap();
        assert!(candidate.verification.starts_with("unverified"));
    }
    let mut false_optimum = claim(100.0, Some(99.9), true);
    false_optimum.status = Status::Optimal;
    assert!(judge(false_optimum, 1.0).is_err());
}

#[test]
fn no_fallback_on_solver_failure_or_stale_dual_backend() {
    for (status, reason) in [
        (Status::Infeasible, "infeasible model"),
        (Status::Unbounded, "unbounded model"),
        (Status::Unknown, "no audited solution"),
        (Status::Error, "no audited solution"),
    ] {
        assert!(
            judge(no_incumbent(status), 1.0)
                .unwrap_err()
                .contains(reason)
        );
    }
    let old = r#"{"highs":{"status":"error"},"scip":{"status":"optimal","objective":1,"values":[1],"bound":1}}"#;
    assert!(serde_json::from_str::<Response>(old).is_err());
}

#[test]
fn integer_audit_checks_constraints_before_and_after_rounding() {
    let mut model = Model::default();
    let shares = model.var(0.0, 10.0, true);
    let nearly_four = claim(3.999_999_99, None, false);
    assert_eq!(
        model.audit(&shares, &nearly_four).unwrap().values,
        vec![4.0]
    );
    assert!(model.audit(&shares, &claim(4.1, None, false)).is_err());

    let turnover = shares.scaled(100.0);
    model.constrain(&turnover, None, Some(399.999_999_1));
    assert!(
        model
            .audit(&shares, &claim(4.000_000_01, None, false))
            .is_err()
    );

    let mut model = Model::default();
    let shares = model.var(0.0, 10.0, true);
    model.constrain(&shares.scaled(100.0), None, Some(399.999_95));
    let technically_feasible = claim(3.999_999_5, None, false);
    assert!(model.audit(&shares, &technically_feasible).is_err());
}

#[test]
fn objective_and_bound_must_match_the_audited_model() {
    let mut model = Model::default();
    let quantity = model.var(0.0, 10.0, false);
    let cost = quantity.plus(9.0);
    let mut result = claim(4.0, Some(13.0), false);
    assert!(model.audit(&cost, &result).is_err());
    result.objective = Some(13.0);
    assert_eq!(model.audit(&cost, &result).unwrap().cost, 13.0);
    result.bound = Some(15.0);
    assert!(model.audit(&cost, &result).is_err());
}

#[test]
fn negligible_terms_relax_solver_rows_and_remain_in_the_audit() {
    let mut model = Model::default();
    let tiny = model.var(-20.0, 100.0, false).scaled(1e-12);
    let cost = model.var(0.0, 10.0, false);
    let mut row = cost.clone();
    row.add(&tiny, 1.0);
    model.constrain(&row, Some(1.0), Some(2.0));
    let request = model.request(&cost, 2.0, 0.0).unwrap();
    assert_eq!(request.constraints[0].lower, Some(1.0 - 1e-10));
    assert_eq!(request.constraints[0].upper, Some(2.0 + 2e-11));
    assert_eq!(request.constraints[0].terms, vec![(&1, &1.0)]);
    assert_eq!(
        model.constraints[0].expression.eval(&[100.0, 1.0]),
        1.0 + 1e-10
    );

    let wide = model.var(0.0, 1e12, false);
    model.constrain(&wide.scaled(1e-10), Some(1.0), Some(2.0));
    assert!(model.request(&cost, 2.0, 0.0).is_err());
}

#[test]
#[ignore = "requires the installed mf-milp executable with HiGHS"]
fn native_solver_certifies_an_enumerable_problem_and_its_restriction() {
    let worth = [60.0, 100.0, 120.0, 75.0, 40.0];
    let size = [10.0, 20.0, 30.0, 15.0, 5.0];
    let mut model = Model::default();
    let mut cost = Expr::constant(5000.0);
    let mut supplies = Expr::default();
    let selections: Vec<_> = worth
        .into_iter()
        .zip(size)
        .map(|(worth, size)| {
            let selected = model.var(0.0, 1.0, true);
            cost.add(&selected, -worth);
            supplies.add(&selected, size);
            selected
        })
        .collect();
    model.constrain(&supplies, None, Some(50.0));

    let best = |forbid_first: bool| {
        (0..32)
            .filter(|mask| !forbid_first || mask & 1 == 0)
            .filter_map(|mask| {
                let values: Vec<_> = (0..5)
                    .map(|column| if mask & (1 << column) == 0 { 0.0 } else { 1.0 })
                    .collect();
                (supplies.eval(&values) <= 50.0).then(|| cost.eval(&values))
            })
            .min_by(f64::total_cmp)
            .unwrap()
    };
    let unrestricted = model.solve(&cost, 2.0, 0.2).unwrap();
    model.constrain(&selections[0], None, Some(0.0));
    let restricted = model.solve(&cost, 2.0, 0.2).unwrap();
    assert_eq!(unrestricted.cost, best(false));
    assert_eq!(restricted.cost, best(true));
    assert!(unrestricted.cost < restricted.cost);
    for candidate in [unrestricted, restricted] {
        assert_eq!(candidate.verification, "verified");
        assert_eq!(candidate.bound, Some(candidate.cost));
    }
}

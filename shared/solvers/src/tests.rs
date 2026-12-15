use super::*;

fn run(input: serde_json::Value) -> Response {
    solve(serde_json::from_value(input).unwrap())
}

#[test]
fn both_solvers_match_an_enumerable_milp_in_both_senses() {
    use serde_json::json;

    for (sense, expected) in [("minimize", -2.5), ("maximize", 6.5)] {
        // Integer x can be 0, 1, or 2. At each x, continuous y ranges over
        // [max(-1, 1-x), min(2, 4-2*x)]. The cost is 3*x - y - 0.5.
        let response = run(json!({
            "variables": [
                {"lower":0,"upper":2,"integer":true,"objective":3},
                {"lower":-1,"upper":2,"objective":-1}
            ],
            "constraints": [
                {"lower":1,"terms":[[1,1],[0,1]]},
                {"upper":4,"terms":[[1,1],[0,2]]}
            ],
            "sense":sense,
            "objective_offset":-0.5,
            "time_limit_seconds":2,
            "node_limit":100
        }));
        for result in [response.highs, response.scip] {
            assert_eq!(result.status, Status::Optimal, "{result:?}");
            assert_eq!(result.objective, Some(expected));
            assert_eq!(result.bound, Some(expected));
            assert_eq!(result.absolute_gap, Some(0.0));
            assert_eq!(result.relative_gap, Some(0.0));
            assert!(result.nodes.is_some_and(|nodes| nodes <= 100));
        }
    }
}

#[test]
fn proven_statuses_have_no_incumbent() {
    use serde_json::json;

    let infeasible = run(json!({"variables": [], "constraints": [{"lower":1,"terms":[]}]}));
    let unbounded = run(json!({"variables": [{"lower":0,"objective":-1}]}));
    for (response, expected) in [
        (infeasible, Status::Infeasible),
        (unbounded, Status::Unbounded),
    ] {
        for result in [response.highs, response.scip] {
            assert_eq!(result.status, expected, "{result:?}");
            assert!(result.objective.is_none());
            assert!(result.bound.is_none());
            assert!(result.values.is_none());
        }
    }
}

#[test]
fn rowless_and_constant_linear_problems_have_equal_bounds() {
    use serde_json::json;

    for (response, expected) in [
        (
            run(json!({"variables": [{"lower":1,"upper":2,"objective":3}], "objective_offset":8})),
            11.0,
        ),
        (run(json!({"variables": [], "objective_offset":-4})), -4.0),
    ] {
        for result in [response.highs, response.scip] {
            assert_eq!(result.status, Status::Optimal);
            assert_eq!(result.objective, Some(expected));
            assert_eq!(result.bound, Some(expected));
        }
    }
}

#[test]
fn secondary_runs_after_primary_error_and_can_be_disabled() {
    use serde_json::json;

    let response = run(json!({"variables": [], "node_limit": i64::from(i32::MAX) + 1}));
    assert_eq!(response.highs.status, Status::Error);
    assert_eq!(response.scip.status, Status::Optimal);
    let response = run(json!({"variables": [], "cross_check": false}));
    assert_eq!(response.highs.status, Status::Optimal);
    assert_eq!(response.scip.status, Status::Unknown);
    assert!(response.scip.message.is_none());
}

#[test]
fn malformed_row_never_reaches_a_solver() {
    let response = run(serde_json::json!({"variables": [], "constraints": [{"terms": [[0, 2]]}]}));
    for result in [response.highs, response.scip] {
        assert_eq!(result.status, Status::Error);
        assert!(result.message.unwrap().contains("out-of-range"));
    }
}

#[test]
fn time_limit_does_not_invent_an_incumbent() {
    let response =
        run(serde_json::json!({"variables":[{"integer": true}], "time_limit_seconds":0}));
    assert_eq!(response.scip.status, Status::Unknown, "{:?}", response.scip);
    assert!(response.scip.values.is_none());
    assert!(response.scip.objective.is_none());
}

use super::*;
use serde_json::json;

fn run(input: serde_json::Value) -> Solution {
    solve(serde_json::from_value(input).unwrap()).highs
}

// Run the very same examples against the optional independent solver.
// Both must match the analytically known outcome, even if optima are tied.
fn solutions(input: serde_json::Value) -> impl Iterator<Item = Solution> {
    let highs = run(input.clone());
    #[cfg(feature = "scip-validation")]
    {
        let mut problem: Problem = serde_json::from_value(input).unwrap();
        problem.validate().unwrap();
        let scip = solver::scip(&problem).unwrap();
        [highs, scip].into_iter()
    }
    #[cfg(not(feature = "scip-validation"))]
    std::iter::once(highs)
}

#[test]
fn enumerable_milp_matches_in_both_senses() {
    for (sense, expected) in [("minimize", -2.5), ("maximize", 6.5)] {
        // Integer x can be 0, 1, or 2. At each x, continuous y ranges over
        // [max(-1, 1-x), min(2, 4-2*x)]. The cost is 3*x - y - 0.5.
        let response = solutions(json!({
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
        for result in response {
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
    let infeasible = solutions(json!({"variables": [], "constraints": [{"lower":1,"terms":[]}]}));
    let unbounded = solutions(json!({"variables": [{"lower":0,"objective":-1}]}));
    for (response, expected) in [
        (infeasible, Status::Infeasible),
        (unbounded, Status::Unbounded),
    ] {
        for result in response {
            assert_eq!(result.status, expected, "{result:?}");
            assert!(result.objective.is_none());
            assert!(result.bound.is_none());
            assert!(result.values.is_none());
        }
    }
}

#[test]
fn rowless_and_constant_linear_problems_have_equal_bounds() {
    for (response, expected) in [
        (
            solutions(
                json!({"variables": [{"lower":1,"upper":2,"objective":3}], "objective_offset":8}),
            ),
            11.0,
        ),
        (
            solutions(json!({"variables": [], "objective_offset":-4})),
            -4.0,
        ),
    ] {
        for result in response {
            assert_eq!(result.status, Status::Optimal);
            assert_eq!(result.objective, Some(expected));
            assert_eq!(result.bound, Some(expected));
        }
    }
}

#[test]
fn runtime_returns_only_highs_and_refuses_a_requested_cross_check() {
    for input in [
        json!({"variables":[]}),
        json!({"variables":[],"cross_check":false}),
    ] {
        let response = solve(serde_json::from_value(input).unwrap());
        assert_eq!(response.highs.status, Status::Optimal);
        assert_eq!(
            serde_json::to_value(response)
                .unwrap()
                .as_object()
                .unwrap()
                .len(),
            1
        );
    }
    assert_eq!(
        run(json!({"variables":[],"cross_check":true})).status,
        Status::Error
    );
    let response = run(json!({"variables": [], "node_limit": i64::from(i32::MAX) + 1}));
    assert_eq!(response.status, Status::Error);
}

#[test]
fn malformed_row_never_reaches_a_solver() {
    let result = run(json!({"variables": [], "constraints": [{"terms": [[0, 2]]}]}));
    assert_eq!(result.status, Status::Error);
    assert!(result.message.unwrap().contains("out-of-range"));
}

#[test]
fn time_limit_does_not_invent_an_incumbent() {
    // A presolver can finish a trivial model before checking the time limit.
    for result in solutions(json!({"variables":[{"integer": true}], "time_limit_seconds":0})) {
        match result.status {
            Status::Optimal => assert_eq!(result.objective, Some(0.0)),
            Status::Unknown => {
                assert!(result.values.is_none());
                assert!(result.objective.is_none());
            }
            _ => panic!("unexpected termination: {result:?}"),
        }
    }
}

#[test]
fn lot_sales_and_a_replacement_ban_match_exhaustive_search() {
    // Sell whole lots to cover a cash need. Buying the replacement earns
    // a credit but is forbidden when the first lot is harvested.
    let amounts = [13, 17, 26, 34, 41];
    let costs = [-2, 1, 3, 5, 6];
    for need in [10, 40, 75, 110] {
        let variables: Vec<_> = costs
            .iter()
            .chain([&-4])
            .map(|cost| json!({"lower":0,"upper":1,"integer":true,"objective":cost}))
            .collect();
        let terms: Vec<_> = amounts.iter().enumerate().collect();
        let expected = (0..32)
            .filter_map(|mask| {
                let sum = |entries: &[i32]| {
                    entries
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, x)| x)
                        .sum::<i32>()
                };
                (sum(&amounts) >= need).then(|| sum(&costs) - if mask & 1 == 0 { 4 } else { 0 })
            })
            .min()
            .unwrap();
        for result in solutions(json!({"variables":variables,"constraints":[
            {"lower":need,"terms":terms},{"upper":1,"terms":[[0,1],[5,1]]}
        ]})) {
            assert_eq!(result.status, Status::Optimal);
            assert!((result.objective.unwrap() - f64::from(expected)).abs() < 1e-7);
            let x = result.values.unwrap();
            assert_eq!(x.len(), 6);
            assert!(x.iter().all(|v| v.abs().min((1.0 - v).abs()) < 1e-6));
            let selected = |entries: &[i32]| {
                entries
                    .iter()
                    .zip(&x)
                    .map(|(amount, value)| amount * value.round() as i32)
                    .sum::<i32>()
            };
            assert!(selected(&amounts) >= need);
            assert!(x[0].round() + x[5].round() <= 1.0);
            assert_eq!(selected(&costs) - 4 * x[5].round() as i32, expected);
            assert!((result.bound.unwrap() - f64::from(expected)).abs() < 1e-7);
        }
    }
}

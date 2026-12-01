//! Bounded composition experiment, NOT a household policy or production route.
//! Run: cargo run -p strategy --example adaptive_housing
//! Four exactly enumerated toy worlds; no frozen study or household data.
#[path = "adaptive_housing/model.rs"]
mod model;
#[path = "adaptive_housing/opportunities.rs"]
mod opportunities;
#[path = "adaptive_housing/policy.rs"]
mod policy;
#[path = "adaptive_housing/range.rs"]
mod range;

use model::{Model, run};
use policy::{Choice, Mode};
use serde_json::json;

fn main() {
    if std::env::args().any(|a| a == "--housing-range") {
        range::report();
        return;
    }
    let model = Model::new();
    if std::env::args().any(|a| a == "--fixed-only") {
        let rows: Vec<_> = [-0.2, 0.5].into_iter().flat_map(|p| [-0.25, 0.25].into_iter().map(move |f| (p,f)))
            .map(|(p,f)| json!({"prefix":p,"future":f,"stay":run(&model,Mode::Fixed(Choice::Stay),&model.world(p,f)),"sell":run(&model,Mode::Fixed(Choice::Sell),&model.world(p,f))})).collect();
        println!("{}", serde_json::to_string_pretty(&rows).unwrap());
        return;
    }
    let mut rows = Vec::new();
    for prefix in [-0.2, 0.5] {
        for future in [-0.25, 0.25] {
            let returns = model.world(prefix, future);
            let stay = run(&model, Mode::Fixed(Choice::Stay), &returns);
            let sell = run(&model, Mode::Fixed(Choice::Sell), &returns);
            let adaptive = run(&model, Mode::Adaptive, &returns);
            rows.push(json!({
                "prefix_shock": prefix, "future_shock": future, "probability": 0.25,
                "stay": stay, "sell": sell, "adaptive": adaptive,
            }));
        }
    }
    let summaries: Vec<_> = ["stay", "sell", "adaptive"].into_iter().map(|name| {
        let utility = rows.iter().map(|r| r[name]["utility"].as_f64().unwrap() / 4.).sum::<f64>();
        let failure = rows.iter().filter(|r| r[name]["essential_failure"] == true).count() as f64 / 4.;
        json!({"policy": name, "expected_utility": utility,
            "essential_failure_probability": failure, "admissible_in_toy_population": failure <= 0.00001})
    }).collect();
    println!("{}", serde_json::to_string_pretty(&json!({
        "kind": "adaptive-housing-composition-poc-v1",
        "scope": "exact four-world synthetic population, not a Monte Carlo estimate or household recommendation",
        "rra": 0.79, "draft_weights": {"housing": 1.0, "travel": 0.5},
        "synthetic_inputs": {
            "opening_liquid": 120000, "monthly_income": 1000,
            "monthly_nonhousing_essential": 1000, "monthly_travel_target": 2000,
            "home_price": 100000, "opening_mortgage": 80000, "mortgage_months": 240,
            "mortgage_rate": 0, "purchase_cost": 2000, "selling_fraction": 0.05,
            "monthly_owner_carrying": 2000, "monthly_fallback_rent": 1000,
            "target_and_owned_home": "4 bedrooms, niceness percentile 80",
            "fallback_home": "3 bedrooms, niceness percentile 80"
        },
        "max_essential_failure_probability": 0.00001,
        "months": model::MONTHS, "decision_month": model::DECISION,
        "distinct_external_worlds": 4,
        "main_comparison_native_path_executions": 28,
        "severe_stress_extra_path_executions": 4,
        "observed_prefix_replays": 5,
        "execution_count_note": "12 outer policy/world runs plus 16 inner continuations; repeated observed nodes are not cached",
        "conditional_forecast": "two equally likely future shocks, independent of observed prefix; future tape unavailable to chooser",
        "execution_authority": false,
        "limitations": ["one decision; stay commits for remaining horizon",
            "synthetic real-USD/real-CAD parity, flat house price, zero-rate mortgage; no tax/hazards",
            "full-history native replay, not constant-time checkpoint/resume",
            "exact zero failures here does not certify household risk or model correctness",
            "toy housing rank and weights are not elicited household preferences"],
        "summaries": summaries, "worlds": rows,
        "severe_shock_no_eligible_continuation": policy::decide(&model, &model.world(-0.65, 0.)[..model::DECISION])
    })).unwrap());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adaptive_policy_uses_observed_prefix_not_actual_suffix() {
        let m = Model::new();
        for prefix in [-0.2, 0.5] {
            let a = run(&m, Mode::Adaptive, &m.world(prefix, -0.25));
            let b = run(&m, Mode::Adaptive, &m.world(prefix, 0.25));
            assert_eq!(a.decision, b.decision);
            assert_eq!(a.months[..model::DECISION], b.months[..model::DECISION]);
        }
    }

    #[test]
    fn adaptive_policy_matches_selected_native_arm_and_preserves_history() {
        let m = Model::new();
        for prefix in [-0.2, 0.5] {
            for future in [-0.25, 0.25] {
                let w = m.world(prefix, future);
                let a = run(&m, Mode::Adaptive, &w);
                let fixed = run(
                    &m,
                    Mode::Fixed(a.decision.as_ref().unwrap().chosen.unwrap()),
                    &w,
                );
                assert_eq!(a.months, fixed.months);
                assert_eq!(a.utility, fixed.utility);
                assert_eq!(a.terminal_liquid, fixed.terminal_liquid);
                let other = run(&m, Mode::Fixed(Choice::Sell), &w);
                assert_eq!(a.months[..model::DECISION], other.months[..model::DECISION]);
            }
        }
    }

    #[test]
    fn native_sale_charges_costs_and_releases_equity_only_once() {
        let m = Model::new();
        let a = run(&m, Mode::Fixed(Choice::Sell), &m.world(0., 0.));
        let sales: Vec<_> = a.months.iter().filter(|r| r.sale_proceeds > 0.).collect();
        assert_eq!(sales.len(), 1);
        assert_eq!(sales[0].month, model::DECISION);
        // 100k home, 5% selling cost, 80k opening loan, five funded 80k/240
        // payments before sale. Origination month has no scheduled payment.
        assert!(
            (sales[0].sale_proceeds - (95_000. - (80_000. - 5. * 80_000. / 240.))).abs() < 0.01
        );
        // Down payment + purchase costs + first carrying bill.
        assert_eq!(a.months[0].housing_cash, 24_000.);
        assert!(a.months[model::DECISION..].iter().all(|r| !r.owned));
    }

    #[test]
    fn complete_life_quality_keeps_prefix_and_original_target() {
        let m = Model::new();
        let a = run(&m, Mode::Fixed(Choice::Sell), &m.world(0.5, 0.25));
        assert!(!a.essential_failure);
        // Six months in 4BR p80, eighteen in 3BR p80; aspiration remains 4BR p80.
        assert_eq!(a.housing_attainment, (6. + 18. * 0.75) / 24.);
        assert_eq!(a.travel_planned, 24. * model::TRAVEL);
    }

    #[test]
    fn surplus_estate_adds_no_utility_after_goals_are_funded() {
        let m = Model::new();
        let a = run(&m, Mode::Fixed(Choice::Stay), &m.world(0.5, -0.25));
        let b = run(&m, Mode::Fixed(Choice::Stay), &m.world(0.5, 0.25));
        assert!(b.terminal_estate_diagnostic_only > a.terminal_estate_diagnostic_only);
        assert_eq!(a.utility, 1.);
        assert_eq!(a.utility, b.utility);
    }

    #[test]
    fn exact_population_value_of_adaptation_and_distinct_choices() {
        let m = Model::new();
        let mut means = [0.; 3];
        let mut chosen = Vec::new();
        for p in [-0.2, 0.5] {
            for f in [-0.25, 0.25] {
                for (i, mode) in [
                    Mode::Fixed(Choice::Stay),
                    Mode::Fixed(Choice::Sell),
                    Mode::Adaptive,
                ]
                .into_iter()
                .enumerate()
                {
                    let a = run(&m, mode, &m.world(p, f));
                    means[i] += a.utility / 4.;
                    if i == 2 {
                        assert!(!a.essential_failure);
                        chosen.push(a.decision.unwrap().chosen.unwrap());
                    }
                }
            }
        }
        assert!(chosen.contains(&Choice::Stay) && chosen.contains(&Choice::Sell));
        assert!(means[2] > means[0] && means[2] > means[1]);
    }

    #[test]
    fn severe_shock_reports_no_eligible_native_continuation() {
        let m = Model::new();
        let d = policy::decide(&m, &m.world(-0.65, 0.)[..model::DECISION]);
        assert_eq!(d.chosen, None);
        assert!(d.candidates.iter().all(|c| c.failure_probability > 0.00001));
    }

    #[test]
    fn essentials_reject_utility_gain_and_no_eligible_option_is_explicit() {
        use policy::{Candidate, select};
        let bad = Candidate {
            choice: Choice::Stay,
            expected_utility: 1.,
            failure_probability: 0.5,
        };
        let good = Candidate {
            choice: Choice::Sell,
            expected_utility: 0.5,
            failure_probability: 0.,
        };
        assert_eq!(select(&[bad.clone(), good]), Some(Choice::Sell));
        assert_eq!(select(&[bad]), None);
    }
}

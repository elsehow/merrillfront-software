use super::*;
fn model() -> Model {
    Model::new(include_str!("profile.json")).unwrap()
}
#[test]
fn prefix_replay_and_selected_native_arm_match() {
    let m = model();
    let node = evaluate_candidates(&m, 0.5, &[0, 8, 27, 35, 108]);
    assert!(node.chosen.is_some());
    for future in [-0.25, 0.25] {
        let (a, book) = adaptive(&m, std::slice::from_ref(&node), &world(0.5, future));
        assert_eq!(book, node.book);
        let fixed = m
            .run(&world(0.5, future), &|c| {
                Ok(Some(if c.month < DECISION {
                    0
                } else {
                    node.chosen.unwrap()
                }))
            })
            .0;
        assert_eq!(a, fixed);
        assert_eq!(a.travel_planned, 48000.);
    }
}
#[test]
fn decisions_cannot_see_the_sampled_future() {
    let m = model();
    let seen = std::sync::Mutex::new(Vec::new());
    for future in [-0.25, 0.25] {
        m.run(&world(-0.2, future), &|c| {
            if c.month == DECISION {
                seen.lock().unwrap().push(c.portfolio.clone());
            }
            Ok(Some(0))
        });
    }
    assert_eq!(
        {
            let seen = seen.lock().unwrap();
            seen[0].clone()
        },
        {
            let seen = seen.lock().unwrap();
            seen[1].clone()
        }
    );
    assert_eq!(
        seen.lock().unwrap()[0],
        m.prefix(&world(-0.2, 0.)[..DECISION])
    );
}
#[test]
fn outcome_uses_all_lived_months_and_fixed_aspirations() {
    let m = model();
    let o = m.run(&world(0.5, 0.25), &|_| Ok(Some(0))).0;
    assert!(!o.essential_failure);
    assert_eq!(
        o.goals["family_housing_quality"],
        (6. + 18. * 10. / 320.) / 24.
    );
    assert_eq!(
        o.months[..DECISION]
            .iter()
            .map(|m| m.travel_funded)
            .sum::<f64>(),
        12000.
    );
}
#[test]
fn unknown_profile_capabilities_fail_explicitly() {
    let mut profile: serde_json::Value =
        serde_json::from_str(include_str!("profile.json")).unwrap();
    profile["spending"] = json!([]);
    assert!(Model::new(&profile.to_string()).is_err());
}

#[test]
fn passthrough_hook_preserves_default_native_behavior() {
    let m = model();
    for (p, f) in [(-0.2, -0.25), (0.5, 0.25)] {
        assert_eq!(
            m.run_optional(&world(p, f), None).0,
            m.run(&world(p, f), &|_| Ok(None)).0
        );
    }
}
#[test]
fn funded_purchase_and_sale_preserve_native_debt_and_charge_costs_once() {
    let m = model();
    let index = m.offers.iter().position(|o| o.owned).unwrap();
    let o = m
        .run(&world(0.5, 0.), &|c| {
            Ok(Some(if (DECISION..12).contains(&c.month) {
                index
            } else {
                0
            }))
        })
        .0;
    let price = m.offers[index].cost_mid_cad;
    assert!((o.months[DECISION].housing_cash - price * (0.22 + 0.02 / 12.)).abs() < 0.01);
    assert!((o.months[DECISION].debt - price * 0.8).abs() < 0.01);
    assert_eq!(o.months.iter().filter(|m| m.sale_proceeds > 0.).count(), 1);
    assert!((o.months[12].sale_proceeds - (price * 0.95 - o.months[11].debt)).abs() < 0.01);
    assert_eq!(o.months[12].debt, 0.);
}

//! Same scorer, spending policy and external worlds; explicit opportunity sets.
use super::{
    model::{DECISION, Model, run},
    opportunities::{self},
    policy::{self, Mode},
};
use serde_json::json;

pub fn report() {
    let catalogue = opportunities::generate(
        &home_cost::AnchorTable::embedded().unwrap(),
        opportunities::NEIGHBOURHOOD,
    );
    let legacy = Model::new();
    let expanded = Model::new().with_offers(catalogue.offers.clone(), true);
    let priced = Model::new().with_offers(catalogue.offers.clone(), false);
    let mut rows = Vec::new();
    for shock in [-0.65, -0.2, 0.5] {
        let prefix = legacy.world(shock, 0.)[..DECISION].to_vec();
        let mut sets = Vec::new();
        for (name, model) in [
            ("original_two", &legacy),
            ("superset_including_toy_fallback", &expanded),
            ("stay_plus_snapshot_priced_options", &priced),
        ] {
            let decision = policy::decide(model, &prefix);
            let outcomes = decision.chosen.map(|choice| [-0.25, 0.25].map(|future| {
                // Execute exactly the selected fixed continuation; adaptive
                // parity is separately tested without exposing the actual suffix.
                let result = run(model, Mode::Fixed(choice), &model.world(shock, future));
                json!({"future_shock":future,"utility":result.utility,"essential_failure":result.essential_failure,
                    "housing_attainment":result.housing_attainment,"travel_attainment":result.travel_attainment})
            }));
            sets.push(
                json!({"opportunity_set":name,"decision":decision,"selected_lives":outcomes}),
            );
        }
        rows.push(json!({"observed_shock":shock,"sets":sets}));
    }
    println!("{}",serde_json::to_string_pretty(&json!({
        "kind":"housing-opportunity-set-poc-v1", "scope":"one-decision development experiment, not household advice or a new MC study",
        "candidate_space":{"bedrooms":[1,2,3,4],"niceness_percentiles":opportunities::PERCENTILES,
            "tenures":["rent","buy"],"types":["condo","townhouse","detached"]},
        "price_source":"embedded July 2026 home-cost snapshot; mid estimates, bands retained",
        "catalogue":catalogue,
        "unchanged":"original wealth, owned home, shocks, TPAW anchor/spending, fixed aspirations, RRA .79, trial housing:travel weights 1:.5, essential cutoff 1e-5",
        "new_purchase_terms":"explicit synthetic assumptions: 20% down, 2% purchase cost, 2% annual carrying, 5% selling cost, 240-month zero-rate loan; FX=1; no tax or underwriting",
        "set_comparison":"superset retains the deliberately synthetic $1000 fallback; priced-only removes that fallback and is not a superset claim",
        "limitations":["estimates are not available listings or financing approval","finite grid is not exhaustive of the continuous niceness range",
            "fixed short horizon, toy financial state and no tax/hazards", "no household range, financing or preference adoption",
            "unknown quote is not impossible housing; no eligible option refers only to evaluated candidates",
            "full-history replay; no compute reduction claimed"],
        "execution_authority":false,"nodes":rows
    })).unwrap());
}

#[cfg(test)]
mod tests {
    use super::super::{opportunities::Offer, policy::Choice};
    use super::*;

    fn offers() -> Vec<Offer> {
        opportunities::generate(
            &home_cost::AnchorTable::embedded().unwrap(),
            opportunities::NEIGHBOURHOOD,
        )
        .offers
    }

    #[test]
    fn catalogue_spans_declared_range_and_matches_existing_pricing() {
        let table = home_cost::AnchorTable::embedded().unwrap();
        let c = opportunities::generate(&table, opportunities::NEIGHBOURHOOD);
        assert_eq!(c.requested, 216);
        assert_eq!(c.offers.len() + c.unpriced.len(), 216);
        for beds in 1..=4 {
            for nice in opportunities::PERCENTILES {
                assert!(
                    c.offers
                        .iter()
                        .any(|o| o.bedrooms == beds && o.niceness == u32::from(nice) && !o.owned)
                );
                assert!(
                    c.offers
                        .iter()
                        .any(|o| o.bedrooms == beds && o.niceness == u32::from(nice) && o.owned)
                );
            }
        }
        for o in &c.offers {
            let property = o.property_type.parse().unwrap();
            let percentile = home_cost::Percentile::new(o.niceness as u16).unwrap();
            let expected = if o.owned {
                table
                    .price(
                        opportunities::NEIGHBOURHOOD,
                        property,
                        o.bedrooms as u8,
                        percentile,
                    )
                    .unwrap()
                    .mid
            } else if property == home_cost::PropertyType::Detached {
                table
                    .imputed_house_rent(
                        opportunities::NEIGHBOURHOOD,
                        property,
                        o.bedrooms as u8,
                        percentile,
                        home_cost::BandEdge::Mid,
                    )
                    .unwrap()
            } else {
                table
                    .rent(
                        opportunities::NEIGHBOURHOOD,
                        property,
                        o.bedrooms as u8,
                        percentile,
                    )
                    .unwrap()
                    .mid
            };
            assert_eq!(o.cost_mid_cad, expected.to_f64_lossy());
        }
    }

    #[test]
    fn missing_prices_are_explicit_and_do_not_create_free_homes() {
        let c = opportunities::generate(
            &home_cost::AnchorTable::embedded().unwrap(),
            "nonexistent-fixture-neighbourhood",
        );
        assert!(c.offers.is_empty());
        assert_eq!(c.unpriced.len(), 216);
        assert!(c.unpriced.iter().all(|o| !o.reason.is_empty()));
    }

    #[test]
    fn expanding_available_choices_cannot_worsen_the_selected_admissible_value() {
        let original = Model::new();
        let expanded = Model::new().with_offers(offers(), true);
        for shock in [-0.65, -0.2, 0.5] {
            let prefix = original.world(shock, 0.)[..DECISION].to_vec();
            let a = policy::decide(&original, &prefix);
            let b = policy::decide(&expanded, &prefix);
            if let Some(choice) = a.chosen {
                let old = a.candidates.iter().find(|c| c.choice == choice).unwrap();
                let new = b
                    .candidates
                    .iter()
                    .find(|c| Some(c.choice) == b.chosen)
                    .unwrap();
                assert!(new.expected_utility >= old.expected_utility);
                // Adding alternatives cannot change a retained option's life.
                assert_eq!(
                    old,
                    b.candidates.iter().find(|c| c.choice == choice).unwrap()
                );
            }
        }
    }

    #[test]
    fn enumeration_order_does_not_change_the_decision_or_ties() {
        let options = offers();
        let a = Model::new().with_offers(options.clone(), false);
        let b = Model::new().with_offers(options.into_iter().rev().collect(), false);
        let prefix = a.world(0.5, 0.)[..DECISION].to_vec();
        assert_eq!(
            policy::decide(&a, &prefix).chosen,
            policy::decide(&b, &prefix).chosen
        );
        let tie = |choice| policy::Candidate {
            choice,
            expected_utility: 0.9,
            failure_probability: 0.,
        };
        assert_eq!(
            policy::select(&[tie(Choice::Sell), tie(Choice::Stay)]),
            Some(Choice::Stay)
        );
    }

    #[test]
    fn unaffordable_purchases_are_excluded_before_native_commitment() {
        let m = Model::new().with_offers(offers(), false);
        let d = policy::decide(&m, &m.world(-0.65, 0.)[..DECISION]);
        assert!(!d.excluded.is_empty());
        assert!(
            d.excluded
                .iter()
                .all(|e| !d.candidates.iter().any(|c| c.choice == e.choice))
        );
    }

    #[test]
    fn range_policy_preserves_history_target_and_future_blindness() {
        let m = Model::new().with_offers(offers(), false);
        // The favourable state has the existing Stay option regardless of
        // missing/expensive new alternatives. No experiment-picked bailout.
        let a = run(&m, Mode::Adaptive, &m.world(0.5, -0.25));
        let b = run(&m, Mode::Adaptive, &m.world(0.5, 0.25));
        assert_eq!(a.decision, b.decision);
        let cheap = offers()
            .into_iter()
            .find(|o| !o.owned && o.bedrooms == 1 && o.niceness == 10)
            .unwrap();
        let fixed = run(&m, Mode::Fixed(cheap.choice), &m.world(0.5, 0.25));
        assert_eq!(a.months[..DECISION], fixed.months[..DECISION]);
        assert_eq!(fixed.housing_attainment, (6. + 18. * 10. / 320.) / 24.);
        assert_eq!(fixed.travel_planned, 24. * super::super::model::TRAVEL);
    }
}

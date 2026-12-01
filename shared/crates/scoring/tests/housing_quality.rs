use scoring::goal_utility::housing::{self, Home, Period, Phase};
fn home(bedrooms: u32, niceness_percentile: u32) -> Home {
    Home {
        bedrooms,
        niceness_percentile,
    }
}
fn phase(name: &str, start: u32, end: u32, target: Home) -> Phase {
    Phase {
        phase: name.into(),
        goal: format!("{name}_housing_quality"),
        start_month: start,
        end_month: end,
        target,
        replaces: vec![format!("{name}_grade_r1")],
    }
}
fn period(month: u32, phase: &str, h: Home) -> Period {
    Period {
        month,
        phase: Some(phase.into()),
        home: Some(h),
        funded: true,
    }
}
#[test]
fn product_values_niceness_instead_of_assuming_more_bedrooms_satisfies_every_grade() {
    let phases = [phase("family", 0, 1, home(5, 80))];
    let score = |h| {
        housing::measure(&phases, Some(&[period(0, "family", h)]), 1)
            .unwrap()
            .unwrap()["family_housing_quality"]
            .attainment
    };
    assert_eq!(score(home(3, 80)), 0.6);
    assert_eq!(score(home(4, 50)), 0.5);
    assert_eq!(score(home(5, 80)), 1.);
    assert_eq!(score(home(6, 100)), 1.);
    assert_eq!(score(home(3, 0)), 0.);
}
#[test]
fn duration_phase_targets_lifetime_and_monthly_caps_are_preserved() {
    let phases = [
        phase("family", 0, 3, home(4, 80)),
        phase("empty_nest", 3, 5, home(2, 80)),
    ];
    let mut months = vec![
        period(0, "family", home(4, 80)),
        period(1, "family", home(4, 80)),
        period(2, "family", home(3, 80)),
        period(3, "empty_nest", home(2, 80)),
        period(4, "empty_nest", home(2, 80)),
    ];
    let out = housing::measure(&phases, Some(&months), 5)
        .unwrap()
        .unwrap();
    assert_eq!(out["family_housing_quality"].attainment, 2.75 / 3.);
    assert_eq!(out["empty_nest_housing_quality"].attainment, 1.);
    months[0].home = Some(home(10, 100));
    assert_eq!(
        housing::measure(&phases, Some(&months), 5)
            .unwrap()
            .unwrap()["family_housing_quality"]
            .attainment,
        2.75 / 3.
    );
    // Death truncates relevant months; unexperienced later obligations retain
    // the existing vacuous-attainment convention, never missing-data success.
    let out = housing::measure(&phases, Some(&months[..2]), 2)
        .unwrap()
        .unwrap();
    assert_eq!(out["family_housing_quality"].attainment, 1.);
    assert_eq!(out["empty_nest_housing_quality"].lived_months, 0);
    months[0].funded = false;
    assert_eq!(
        housing::measure(&phases, Some(&months), 5)
            .unwrap()
            .unwrap()["family_housing_quality"]
            .attainment,
        1.75 / 3.
    );
}
#[test]
fn unavailable_is_not_failure_or_success_and_invalid_months_are_rejected() {
    let phases = [phase("family", 0, 2, home(4, 80))];
    assert!(housing::measure(&phases, None, 2).unwrap().is_none());
    assert!(housing::measure(&phases, Some(&[]), 2).is_err());
    let mut m = vec![
        period(0, "family", home(4, 80)),
        period(1, "family", home(4, 80)),
    ];
    m[0].home = None;
    assert!(housing::measure(&phases, Some(&m), 2).unwrap().is_none());
    m[0].home = Some(home(4, 101));
    assert!(housing::measure(&phases, Some(&m), 2).is_err());
    m[0] = m[1].clone();
    assert!(housing::measure(&phases, Some(&m), 2).is_err());
    let mut overlapping = phases.to_vec();
    overlapping.push(phase("empty_nest", 1, 3, home(2, 80)));
    assert!(housing::validate(&overlapping).is_err());
}

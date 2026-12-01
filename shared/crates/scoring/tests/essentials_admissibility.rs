use scoring::goal_utility::admissibility::{EVENT, Policy, Status};
fn policy() -> Policy {
    Policy {
        event: EVENT.into(),
        max_failure_probability: 1e-5,
        sampling_alpha: 0.05,
        source: "synthetic diagnostic; not a confidence preference".into(),
    }
}

#[test]
fn rare_failure_tolerance_does_not_turn_zero_observations_into_proof() {
    let p = policy();
    let small = p.assess(0, 4096, 1).unwrap();
    assert!(small.empirical_within_tolerance);
    assert_eq!(small.status, Status::InsufficientEvidence);
    let exact_zero_upper = 1.0 - 0.0125_f64.powf(1.0 / 4096.0);
    assert!((small.interval[1] - exact_zero_upper).abs() < 1e-15);
    assert_eq!(p.assess(0, 500_000, 1).unwrap().status, Status::Admissible);
    assert_eq!(
        p.assess(0, 500_000, 10).unwrap().status,
        Status::InsufficientEvidence
    );
    assert_eq!(
        p.assess(500_000, 500_000, 1).unwrap().status,
        Status::Inadmissible
    );
    assert_eq!(
        p.assess(5, 500_000, 1).unwrap().status,
        Status::InsufficientEvidence
    );
}

#[test]
fn bounds_enclose_exact_binomial_mass_at_small_sample_size() {
    // Enumerate the sampling distribution, not model futures: total probability
    // of bounds missing the true rate cannot exceed the arm's allocated budget.
    let p = policy();
    for n in [2, 10, 30] {
        for truth in [0.001_f64, 0.1, 0.5, 0.9, 0.999] {
            let mut missed = 0.0;
            let mut choose = 1.0;
            let mut previous = [0., 0.];
            for k in 0..=n {
                let a = p.assess(k, n, 1).unwrap();
                assert!(a.interval[0] >= previous[0] && a.interval[1] >= previous[1]);
                assert!(a.interval[0] <= a.estimate && a.estimate <= a.interval[1]);
                if truth < a.interval[0] || truth > a.interval[1] {
                    missed += choose * truth.powi(k as i32) * (1. - truth).powi((n - k) as i32);
                }
                previous = a.interval;
                if k < n {
                    choose *= (n - k) as f64 / (k + 1) as f64;
                }
            }
            assert!(missed <= p.sampling_alpha / 2. + 1e-14);
        }
    }
}

#[test]
fn invalid_counts_and_unspecified_statistical_parameters_are_rejected() {
    let mut p = policy();
    assert!(p.assess(1, 0, 1).is_err());
    assert!(p.assess(2, 1, 1).is_err());
    assert!(p.assess(0, 1, 0).is_err());
    p.sampling_alpha = 0.;
    assert!(p.validate().is_err());
    p = policy();
    p.max_failure_probability = f64::NAN;
    assert!(p.validate().is_err());
}

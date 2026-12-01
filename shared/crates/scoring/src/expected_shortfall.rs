//! Expected Shortfall — R-U 2002 Proposition 8 closed form for
//! equiprobable atomic distributions (N MC paths, each mass 1/N).
//!
//! Reference: Rockafellar & Uryasev (2002), "Conditional value-at-risk
//! for general loss distributions", J. Banking & Finance 26, 1443–1471.
//! Proposition 8 (eq. 25). We expose `tail_alpha` (tail probability —
//! retirement-planning natural framing); the R-U paper uses
//! `α = 1 - tail_alpha` (confidence level).
//!
//! Coherence (sub-additivity, monotonicity, translation invariance,
//! positive homogeneity) per Acerbi-Tasche (2002) Prop 3.1.

/// R-U 2002 Expected Shortfall on N equiprobable atoms.
///
/// `losses[k]` is the per-path loss (higher = worse). `tail_alpha ∈
/// (0, 1]` is the tail probability — `tail_alpha = 0.05` means "average
/// of the worst 5% of paths."
///
/// Returns the **coherent** CVaR (R-U 2002's φ_α, not the non-coherent
/// CVaR⁺ that a naive top-k mean would give on atoms).
///
/// Formula: with confidence α = 1 - tail_alpha and k = ⌈α·N⌉:
///
/// ```text
/// ES = (1/tail_alpha) · [ (k/N - α) · sorted[k-1]      (atom-split at VaR)
///                       + (1/N) · Σ_{j ≥ k} sorted[j] ]  (mass past VaR)
/// ```
///
/// # Panics
/// - if `losses` is empty
/// - if `tail_alpha` is not in (0, 1]
/// - if any loss is NaN
pub fn expected_shortfall(losses: &[f64], tail_alpha: f64) -> f64 {
    assert!(!losses.is_empty(), "ES undefined on empty sample");
    assert!(
        tail_alpha > 0.0 && tail_alpha <= 1.0,
        "tail_alpha must be in (0, 1], got {}",
        tail_alpha
    );
    assert!(losses.iter().all(|x| !x.is_nan()), "NaN in losses");

    let n = losses.len();
    let mut sorted = losses.to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());

    let confidence = 1.0 - tail_alpha;
    // k = ⌈confidence · N⌉, clamped to [1, N].
    let k_unclamped = (confidence * n as f64).ceil() as usize;
    let k = k_unclamped.max(1).min(n);

    let atom_split_weight = (k as f64) / (n as f64) - confidence;
    let var_term = atom_split_weight * sorted[k - 1];
    let tail_term: f64 = if k < n {
        sorted[k..].iter().sum::<f64>() / (n as f64)
    } else {
        0.0
    };

    (var_term + tail_term) / tail_alpha
}

/// Lower-tail CVaR of a "higher is better" quantity: the mean of the *worst*
/// (lowest) `tail_alpha` fraction of values. Reuses the coherent R-U 2002
/// `expected_shortfall` on the negated series, then negates back. Used to
/// maximize a robust floor (e.g. the child-weighted bequest, ADR 0061).
pub fn lower_tail_cvar(values: &[f64], tail_alpha: f64) -> f64 {
    let negated: Vec<f64> = values.iter().map(|v| -v).collect();
    -expected_shortfall(&negated, tail_alpha)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lower_tail_cvar_is_mean_of_worst_low_values() {
        // values (higher = better): [100, 500, 50, 900, 10]. tail_alpha 0.40 →
        // worst (lowest) 2 are 10 and 50 → mean = 30.0.
        let values = [100.0, 500.0, 50.0, 900.0, 10.0];
        let got = lower_tail_cvar(&values, 0.40);
        assert!((got - 30.0).abs() < 1e-6, "got {got}");
    }

    #[test]
    fn lower_tail_cvar_full_alpha_is_mean() {
        let values = [100.0, 200.0, 300.0, 400.0];
        let got = lower_tail_cvar(&values, 1.0);
        assert!((got - 250.0).abs() < 1e-6, "got {got}");
    }

    /// R-U Prop 8 worked example from spec brainstorm:
    /// N=21, tail_alpha=0.10, confidence=0.90, k=⌈18.9⌉=19.
    /// atom_split = 19/21 - 0.9 ≈ 0.00476.
    /// ES = (1/0.10) · [0.00476 · sorted[18] + (sorted[19] + sorted[20])/21]
    ///    ≈ 0.0476 · z_18 + 0.476 · z_19 + 0.476 · z_20  (0-indexed)
    #[test]
    fn r_u_prop_8_hand_worked_n21_alpha010() {
        let losses: Vec<f64> = (1..=21).map(|i| i as f64).collect();
        // sorted: 1..21 already. sorted[18] = 19, sorted[19] = 20, sorted[20] = 21.
        let es = expected_shortfall(&losses, 0.10);
        let expected = 0.0476 * 19.0 + 0.476 * 20.0 + 0.476 * 21.0;
        assert!(
            (es - expected).abs() < 0.01,
            "es={}, expected≈{}",
            es,
            expected
        );
    }

    /// At tail_alpha = 1.0, ES is the sample mean (full distribution).
    #[test]
    fn es_recovers_sample_mean_at_alpha_one() {
        let losses = vec![1.0, 2.0, 3.0, 4.0, 5.0];
        let es = expected_shortfall(&losses, 1.0);
        let mean = losses.iter().sum::<f64>() / losses.len() as f64;
        assert!((es - mean).abs() < 1e-9);
    }

    /// Equiprobable case where confidence · N is integer: atom_split = 0.
    /// (N=20, β=0.10 → confidence=0.9, k=⌈18⌉=18, atom_split=18/20-0.9=0,
    /// ES = mean(sorted[18], sorted[19]) = mean(19, 20) = 19.5)
    #[test]
    fn es_integer_tail_no_atom_split() {
        let losses: Vec<f64> = (1..=20).map(|i| i as f64).collect();
        let es = expected_shortfall(&losses, 0.10);
        let expected = (19.0 + 20.0) / 2.0;
        assert!(
            (es - expected).abs() < 1e-9,
            "es={}, expected={}",
            es,
            expected
        );
    }

    /// Translation invariance: ES(X + a) = ES(X) + a.
    #[test]
    fn coherence_translation_invariance() {
        let losses = vec![1.0, 2.0, 3.5, 7.0, 10.0, 100.0];
        let a = 13.0;
        let shifted: Vec<f64> = losses.iter().map(|x| x + a).collect();
        let es_orig = expected_shortfall(&losses, 0.3);
        let es_shifted = expected_shortfall(&shifted, 0.3);
        assert!(
            (es_shifted - es_orig - a).abs() < 1e-9,
            "es(X+a)={}, es(X)+a={}",
            es_shifted,
            es_orig + a
        );
    }

    /// Positive homogeneity: ES(h·X) = h·ES(X).
    #[test]
    fn coherence_positive_homogeneity() {
        let losses = vec![1.0, 2.0, 3.5, 7.0, 10.0, 100.0];
        let h = 2.5;
        let scaled: Vec<f64> = losses.iter().map(|x| x * h).collect();
        let es_orig = expected_shortfall(&losses, 0.3);
        let es_scaled = expected_shortfall(&scaled, 0.3);
        assert!(
            (es_scaled - h * es_orig).abs() < 1e-9,
            "es(h·X)={}, h·es(X)={}",
            es_scaled,
            h * es_orig
        );
    }

    /// Monotonicity: X ≤ Y element-wise → ES(X) ≤ ES(Y).
    #[test]
    fn coherence_monotonicity() {
        let x = vec![1.0, 2.0, 3.0, 4.0, 5.0];
        let y = vec![2.0, 3.0, 4.0, 5.0, 6.0];
        let es_x = expected_shortfall(&x, 0.4);
        let es_y = expected_shortfall(&y, 0.4);
        assert!(es_x <= es_y, "es_x={}, es_y={}", es_x, es_y);
    }

    /// ES is monotone non-decreasing as tail_alpha decreases.
    #[test]
    fn es_monotone_in_alpha() {
        let losses: Vec<f64> = (1..=100).map(|i| i as f64).collect();
        let es_50 = expected_shortfall(&losses, 0.50);
        let es_25 = expected_shortfall(&losses, 0.25);
        let es_10 = expected_shortfall(&losses, 0.10);
        let es_05 = expected_shortfall(&losses, 0.05);
        assert!(es_50 <= es_25, "es(0.50)={}, es(0.25)={}", es_50, es_25);
        assert!(es_25 <= es_10);
        assert!(es_10 <= es_05);
    }

    #[test]
    #[should_panic(expected = "ES undefined on empty sample")]
    fn es_panics_on_empty() {
        expected_shortfall(&[], 0.1);
    }

    #[test]
    #[should_panic(expected = "tail_alpha must be in (0, 1]")]
    fn es_panics_on_alpha_zero() {
        expected_shortfall(&[1.0, 2.0], 0.0);
    }

    #[test]
    #[should_panic(expected = "tail_alpha must be in (0, 1]")]
    fn es_panics_on_alpha_over_one() {
        expected_shortfall(&[1.0, 2.0], 1.5);
    }

    #[test]
    #[should_panic(expected = "NaN in losses")]
    fn es_panics_on_nan_loss() {
        // panic-safety (2ox): a NaN loss is rejected by the explicit guard
        // BEFORE the `partial_cmp().unwrap()` sort — so the failure mode is a
        // clear assertion message, not an opaque unwrap panic in the sort.
        expected_shortfall(&[1.0, f64::NAN, 2.0], 0.1);
    }
}

#[cfg(test)]
mod property_tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        /// ES ≥ sample mean (upper-tail conditional expectation).
        #[test]
        fn es_at_least_mean(
            mut losses in proptest::collection::vec(-1000.0_f64..1000.0, 2..50),
            tail_alpha in 0.01_f64..=1.0,
        ) {
            losses.retain(|x| !x.is_nan());
            prop_assume!(losses.len() >= 2);
            let mean = losses.iter().sum::<f64>() / losses.len() as f64;
            let es = expected_shortfall(&losses, tail_alpha);
            prop_assert!(es >= mean - 1e-9, "es={}, mean={}", es, mean);
        }

        /// Translation invariance over arbitrary losses + shifts.
        #[test]
        fn translation_invariance_prop(
            mut losses in proptest::collection::vec(-100.0_f64..100.0, 2..30),
            shift in -50.0_f64..50.0,
            tail_alpha in 0.05_f64..=1.0,
        ) {
            losses.retain(|x| !x.is_nan());
            prop_assume!(losses.len() >= 2);
            let shifted: Vec<f64> = losses.iter().map(|x| x + shift).collect();
            let es_orig = expected_shortfall(&losses, tail_alpha);
            let es_shifted = expected_shortfall(&shifted, tail_alpha);
            prop_assert!(
                (es_shifted - es_orig - shift).abs() < 1e-6,
                "es_shifted={}, es_orig+shift={}",
                es_shifted,
                es_orig + shift
            );
        }
    }
}

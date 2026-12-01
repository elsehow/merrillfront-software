// crates/strategy/src/das_dp/math.rs

/// Normal CDF via Abramowitz & Stegun 26.2.17.
/// Accurate to 7.5e-8.
pub(super) fn normal_cdf(x: f64) -> f64 {
    const P: f64 = 0.2316419;
    const B: [f64; 5] = [
        0.319381530,
        -0.356563782,
        1.781477937,
        -1.821255978,
        1.330274429,
    ];
    let t = 1.0 / (1.0 + P * x.abs());
    let poly = t * (B[0] + t * (B[1] + t * (B[2] + t * (B[3] + t * B[4]))));
    let pdf = (-0.5 * x * x).exp() / (2.0 * std::f64::consts::PI).sqrt();
    let cdf = 1.0 - pdf * poly;
    if x >= 0.0 { cdf } else { 1.0 - cdf }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_cdf_at_zero_is_half() {
        assert!((normal_cdf(0.0) - 0.5).abs() < 1e-7);
    }

    #[test]
    fn normal_cdf_at_1_96_is_97_5_pct() {
        assert!((normal_cdf(1.96) - 0.9750021).abs() < 1e-5);
    }

    #[test]
    fn normal_cdf_symmetry() {
        for x in [-2.0_f64, -1.0, 0.5, 1.5, 3.0] {
            assert!(
                (normal_cdf(x) + normal_cdf(-x) - 1.0).abs() < 1e-7,
                "symmetry failed at x={x}"
            );
        }
    }

    #[test]
    fn normal_cdf_monotone() {
        let xs = [-3.0_f64, -1.0, 0.0, 1.0, 3.0];
        for w in xs.windows(2) {
            assert!(normal_cdf(w[0]) < normal_cdf(w[1]));
        }
    }
}

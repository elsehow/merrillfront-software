//! Cross-check: pin the Rust Kaplan math to the Python reference port
//! (ADR 0122 §Cross-check).
//!
//! Fixtures: `tests/kaplan_fixtures/kaplan_vanilla_fixtures.json`,
//! generated with the pure `run_vanilla` reference function from
//! `vanilla_monthly.py` (reference port revision 63783cf), using four
//! independently authored arithmetic scenarios. Its historical scenario
//! factory is not used. Each
//! scenario carries the canned inputs (rf, σ_stocks, θ, ρ, η, βs, monthly
//! income/essential schedules, survival vector, F0) and the expected
//! derived params, balance-sheet components H/L, divisor Δ, CD(t), and
//! clipped stock fraction, all evaluated at F(t) ≡ F0.
//!
//! Tolerances: the shared scalars pin to 1e-10 relative (identical
//! formulas, both f64); the vectors to 1e-9 relative (summation order may
//! differ between numpy and the Rust loop).

use events::StrategyId;
use serde::Deserialize;
use strategy::kaplan::strategy::{KaplanBudgetStrategy, KaplanParams};

#[derive(Deserialize)]
struct Fixture {
    input: Input,
    expected: Expected,
}

#[derive(Deserialize)]
struct Input {
    rf: f64,
    sigma_stocks: f64,
    theta: f64,
    rho: f64,
    eta: f64,
    beta_hc: f64,
    beta_liab: f64,
    f0: f64,
    income_by_month: Vec<f64>,
    essential_by_month: Vec<f64>,
    survival: Vec<f64>,
}

#[derive(Deserialize)]
struct Expected {
    params: ExpectedParams,
    #[serde(rename = "H")]
    h: Vec<f64>,
    #[serde(rename = "L")]
    l: Vec<f64>,
    delta: Vec<f64>,
    cd_annual: Vec<f64>,
    stock_fraction: Vec<f64>,
}

#[derive(Deserialize)]
struct ExpectedParams {
    sigma_sdf: f64,
    #[serde(rename = "kY")]
    k_y: f64,
    #[serde(rename = "kC")]
    k_c: f64,
    h: f64,
    g: f64,
}

fn rel_close(a: f64, b: f64, tol: f64) -> bool {
    (a - b).abs() <= tol * a.abs().max(b.abs()).max(1.0)
}

fn assert_vec_close(name: &str, scenario: &str, got: &[f64], want: &[f64], tol: f64) {
    assert_eq!(got.len(), want.len(), "{scenario}/{name}: length");
    for (i, (g, w)) in got.iter().zip(want.iter()).enumerate() {
        assert!(
            rel_close(*g, *w, tol),
            "{scenario}/{name}[{i}]: got {g}, want {w}"
        );
    }
}

fn load_fixtures() -> std::collections::BTreeMap<String, Fixture> {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/kaplan_fixtures/kaplan_vanilla_fixtures.json"
    );
    let text = std::fs::read_to_string(path).expect("fixture file readable");
    serde_json::from_str(&text).expect("fixture JSON parses")
}

#[test]
fn kaplan_math_matches_python_reference_port() {
    let fixtures = load_fixtures();
    assert!(
        fixtures.len() >= 4,
        "expected the four canned scenarios, found {}",
        fixtures.len()
    );

    for (scenario, fx) in &fixtures {
        let inp = &fx.input;
        let params = KaplanParams {
            rho: inp.rho,
            eta: inp.eta,
            beta_hc: inp.beta_hc,
            beta_liab: inp.beta_liab,
        };
        let flex = vec![0.0; inp.income_by_month.len()];
        let s = KaplanBudgetStrategy::new(
            StrategyId(format!("kaplan-cross-check-{scenario}").into()),
            inp.theta,
            params,
            inp.rf,
            inp.sigma_stocks,
            inp.income_by_month.clone(),
            inp.essential_by_month.clone(),
            flex,
            inp.survival.clone(),
            domain::time::Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap()),
        );

        // Derived scalars — identical formulas, tight pin.
        let d = s.derived;
        let ep = &fx.expected.params;
        assert!(
            rel_close(d.sigma_sdf, ep.sigma_sdf, 1e-10),
            "{scenario}/sigma_sdf: got {}, want {}",
            d.sigma_sdf,
            ep.sigma_sdf
        );
        assert!(rel_close(d.k_y, ep.k_y, 1e-10), "{scenario}/kY");
        assert!(rel_close(d.k_c, ep.k_c, 1e-10), "{scenario}/kC");
        assert!(rel_close(d.h, ep.h, 1e-10), "{scenario}/h");
        assert!(rel_close(d.g, ep.g, 1e-10), "{scenario}/g");

        // Balance-sheet vectors + divisor.
        let (h, l, delta) = s.balance_sheet();
        assert_vec_close("H", scenario, h, &fx.expected.h, 1e-9);
        assert_vec_close("L", scenario, l, &fx.expected.l, 1e-9);
        assert_vec_close("delta", scenario, delta, &fx.expected.delta, 1e-9);

        // CD(t) and the clipped allocation at F(t) ≡ F0.
        let months = h.len();
        let cd: Vec<f64> = (0..months).map(|m| s.cd_annual(inp.f0, m)).collect();
        assert_vec_close("cd_annual", scenario, &cd, &fx.expected.cd_annual, 1e-9);
        let sf: Vec<f64> = (0..months)
            .map(|m| {
                strategy::kaplan::math::stock_fraction(
                    inp.theta,
                    inp.f0,
                    h[m],
                    l[m],
                    inp.beta_hc,
                    inp.beta_liab,
                )
            })
            .collect();
        assert_vec_close(
            "stock_fraction",
            scenario,
            &sf,
            &fx.expected.stock_fraction,
            1e-9,
        );
    }
}

#[test]
fn retire_corner_allocation_responds_to_collapsed_human_capital() {
    // Independently authored allocation-clipping scenario: θ = 1.0,
    // income stops at m = 60. Before the cliff the (clipped) equity
    // recommendation must exceed the recommendation well after it, at the
    // same F — the arm's distinguishing state-responsiveness.
    let fixtures = load_fixtures();
    let fx = &fixtures["invented_allocation_clip"];
    let sf = &fx.expected.stock_fraction;
    assert!(
        sf[0] > sf[119],
        "equity must fall as human capital collapses: sf[0]={} sf[119]={}",
        sf[0],
        sf[119]
    );
}

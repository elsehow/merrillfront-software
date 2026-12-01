//! Goldens for the `finplan score` subcommand. JSON output is
//! byte-identical for fixed `(plan, trial)` — checked via diff.

use std::path::PathBuf;
use std::process::Command;

fn finplan_bin() -> PathBuf {
    // Cargo supplies the executable built for THIS source tree and profile,
    // including custom target directories; an existing release binary may be stale.
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

fn fixture(rel: &str) -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push(rel);
    p
}

fn plan_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/cli -> crates
    p.push("plan-loader/tests/fixtures/minimal_household.yaml");
    p
}

fn lifecycle_template_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/cli -> crates
    p.pop(); // crates -> workspace root
    p.push("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml");
    p
}

fn v7_reference_toml_path() -> PathBuf {
    if market::SYNTHETIC_DATA {
        fixture("tests/score_goldens/invented_reference_calibration.toml")
    } else {
        PathBuf::from(
            std::env::var_os("MERRILLFRONT_MARKET_DATA_DIR")
                .expect("Historical golden validation requires explicit private market inputs"),
        )
        .join("crates/cli/tests/score_goldens/v7_reference_calibration.toml")
    }
}

fn run_score(trial_file: &str) -> String {
    let trial = fixture(&format!("tests/score_goldens/{trial_file}"));
    // Pin calibration independently of live refreshes. Development uses an
    // invented calibration and separate goldens; historical validation
    // requires explicitly supplied private reference data.
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial.to_str().unwrap()])
        .args(["--initial_wealth", "100000.0"])
        .args(["--discretionary_spending_floor", "1000.0"])
        .args([
            "--calibration_toml",
            v7_reference_toml_path().to_str().unwrap(),
        ])
        .args([
            "--lifecycle_template",
            lifecycle_template_path().to_str().unwrap(),
        ])
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan exited non-zero on {}: stderr = {}",
        trial_file,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("stdout is UTF-8")
}

fn assert_golden(trial_file: &str, expected_file: &str) {
    let got = run_score(trial_file);
    // Synthetic observations have their own regression baseline. Never
    // overwrite historical results to make a development profile pass.
    let golden_path = if market::SYNTHETIC_DATA {
        fixture(&format!("tests/score_goldens/invented.{expected_file}"))
    } else {
        PathBuf::from(
            std::env::var_os("MERRILLFRONT_MARKET_DATA_DIR")
                .expect("Historical goldens require explicit private data"),
        )
        .join(format!("crates/cli/tests/score_goldens/{expected_file}"))
    };
    if std::env::var_os("UPDATE_GOLDENS").is_some() {
        std::fs::create_dir_all(golden_path.parent().unwrap()).expect("mkdir score_goldens");
        std::fs::write(&golden_path, &got).expect("write golden");
        eprintln!("Blessed {}", golden_path.display());
        return;
    }
    let expected = std::fs::read_to_string(&golden_path)
        .unwrap_or_else(|e| panic!("missing {expected_file}: {e}. Re-bless with: UPDATE_GOLDENS=1 cargo test -p cli --test score_golden"));
    assert_eq!(
        got.trim(),
        expected.trim(),
        "score output diverged from golden for {trial_file}. Re-bless with: UPDATE_GOLDENS=1 cargo test -p cli --test score_golden"
    );
}

#[test]
fn tpaw_minimal_matches_golden() {
    assert_golden("tpaw_minimal.trial.json", "tpaw_minimal.expected.json");
}

#[test]
fn tpaw_low_gamma_matches_golden() {
    // γ=1.0 (log utility) — Merton's α → ∞ ⇒ stocks clamp to 100%.
    // Edge case verifying numerical safety at the γ→0 boundary.
    assert_golden("tpaw_low_gamma.trial.json", "tpaw_low_gamma.expected.json");
}

#[test]
fn tpaw_high_gamma_matches_golden() {
    // γ=12.0 (highly risk-averse) — Merton's α small ⇒ stocks-bonds
    // allocation tilts toward bonds. Edge case at upper bound.
    assert_golden(
        "tpaw_high_gamma.trial.json",
        "tpaw_high_gamma.expected.json",
    );
}

#[test]
fn tpaw_tilt_extremes_matches_golden() {
    // tilt = ρ = 0.03 (upper bounds). Verifies the bound-corner stays
    // deterministic and consistent with the calibration.
    assert_golden(
        "tpaw_tilt_extremes.trial.json",
        "tpaw_tilt_extremes.expected.json",
    );
}

#[test]
fn tpaw_minimal_is_deterministic() {
    let a = run_score("tpaw_minimal.trial.json");
    let b = run_score("tpaw_minimal.trial.json");
    assert_eq!(
        a, b,
        "finplan score should be byte-identical across invocations"
    );
}

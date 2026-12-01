//! Batch-mode equivalence (ADR 0073, bead ve50).
//!
//! `--trial_batch` must produce, per trial, EXACTLY the JSON a single-trial
//! invocation produces (compared as parsed values; batch emits compact
//! NDJSON, singles pretty-print). This holds the whole wiring end-to-end:
//! the pre-tax case routes eligible strategies through the log-free
//! KERNEL against the shared frozen-driver capture, and the tax-aware case
//! routes through the oracle with the REPLAY chain — both must be
//! indistinguishable from the live-chain single-trial runs.

use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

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
    p.pop();
    p.push("plan-loader/tests/fixtures/batch_transport.yaml");
    p
}

fn lifecycle_template_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop();
    p.pop();
    p.push("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml");
    p
}

fn calibration_path() -> PathBuf {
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

/// The two trials under test: the tpaw_minimal golden and a γ-perturbed
/// variant (distinct decisions, same seeds — the CRN batch contract).
fn trials() -> (Value, Value) {
    let base: Value = serde_json::from_str(
        &std::fs::read_to_string(fixture("tests/score_goldens/tpaw_minimal.trial.json"))
            .expect("read tpaw_minimal trial"),
    )
    .expect("parse tpaw_minimal trial");
    let mut variant = base.clone();
    let gamma = variant["params"]["gamma"]
        .as_f64()
        .expect("tpaw trial has params.gamma");
    variant["params"]["gamma"] = serde_json::json!(gamma + 1.0);
    (base, variant)
}

fn write_temp(name: &str, value: &Value) -> PathBuf {
    let p = std::env::temp_dir().join(format!("finplan_batch_test_{}_{name}", std::process::id()));
    std::fs::write(&p, serde_json::to_string(value).unwrap()).expect("write temp trial");
    p
}

fn run_score(extra: &[&str]) -> String {
    run_score_for(&plan_path(), extra)
}

fn run_score_for(plan: &std::path::Path, extra: &[&str]) -> String {
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan.to_str().unwrap()])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args([
            "--lifecycle_template",
            lifecycle_template_path().to_str().unwrap(),
        ])
        .args(extra)
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan exited non-zero: stderr = {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("stdout is UTF-8")
}

#[test]
fn long_horizon_unbound_depletion_keeps_valid_quotes() {
    // Preserve the full-horizon reproducer separately from the short transport
    // matrix. Scalar reconciliation once rounded bonds negative, causing a
    // fictitious buy into that negative balance and a zero-priced position.
    let plan = plan_path().with_file_name("minimal_household.yaml");
    let (trial, _) = trials();
    let path = write_temp("long_depletion.json", &trial);
    let output = run_score_for(
        &plan,
        &[
            "--trial",
            path.to_str().unwrap(),
            "--initial_wealth",
            "100000.0",
            "--discretionary_spending_floor",
            "1000.0",
        ],
    );
    assert!(serde_json::from_str::<Value>(&output).unwrap().is_object());
    std::fs::remove_file(path).unwrap();
}

fn assert_batch_matches_singles(mode_args: &[&str], label: &str) {
    let (trial_a, trial_b) = trials();
    let a_path = write_temp(&format!("{label}_a.json"), &trial_a);
    let b_path = write_temp(&format!("{label}_b.json"), &trial_b);
    let batch_path = write_temp(
        &format!("{label}_batch.json"),
        &Value::Array(vec![trial_a, trial_b]),
    );

    let single_a: Value = serde_json::from_str(&run_score(
        &[&["--trial", a_path.to_str().unwrap()], mode_args].concat(),
    ))
    .expect("single A parses");
    let single_b: Value = serde_json::from_str(&run_score(
        &[&["--trial", b_path.to_str().unwrap()], mode_args].concat(),
    ))
    .expect("single B parses");

    let batch_out =
        run_score(&[&["--trial_batch", batch_path.to_str().unwrap()], mode_args].concat());
    let lines: Vec<&str> = batch_out.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 2, "[{label}] batch emits one line per trial");
    let batch_a: Value = serde_json::from_str(lines[0]).expect("batch line 0 parses");
    let batch_b: Value = serde_json::from_str(lines[1]).expect("batch line 1 parses");

    assert_eq!(single_a, batch_a, "[{label}] trial A: batch != single");
    assert_eq!(single_b, batch_b, "[{label}] trial B: batch != single");

    for p in [a_path, b_path, batch_path] {
        let _ = std::fs::remove_file(p);
    }
}

/// Pre-tax: both trials are kernel-eligible (`tpaw`), so this holds the
/// KERNEL fast path against live-chain single-trial oracle runs.
#[test]
fn batch_matches_single_pretax_kernel_path() {
    assert_batch_matches_singles(
        &[
            "--initial_wealth",
            "100000.0",
            "--discretionary_spending_floor",
            "1000.0",
        ],
        "pretax",
    );
}

/// Tax-aware + kernel-eligible strategy: batch runs the full-fidelity
/// kernel (`run_path_with_rewriter`, kernel v2c) against the shared
/// capture; singles run the live-chain oracle. Exact-JSON equality here
/// (policy_score + tax_summary + per_path) is the end-to-end kernel-v2
/// equivalence gate.
#[test]
fn batch_matches_single_tax_aware_kernel_path() {
    assert_batch_matches_singles(&["--sequencer", "tax-aware"], "taxaware");
}

/// Tax-aware OVERLAY strategy (kernel v2d): batch runs the kernel with the
/// overlay seams open (`with_overlay_seams` — pre-fold funding trades,
/// lots-bearing views); singles run the live-chain oracle. Uses
/// `tpaw-flex-sleeve` — the annuity arms were retired (the fraction-dial family
/// in c3z8; annuitize-the-floor in tzfe3v as an informative null), so an
/// overlay-eligible arm is picked that is non-vacuous on the minimal fixture:
/// `sleeve.flex_years > 0` draws the flexible plan from a USD-cash sleeve, so
/// the overlay's funding trades fire on the minimal household's flexible expense.
/// (Annuity-overlay kernel-vs-oracle parity is now pinned at the library level in
/// `tax-optimize/tests/kernel_tax_parity.rs::kernel_overlay_annuity_matches_oracle`.)
#[test]
fn batch_matches_single_tax_aware_overlay_kernel_path() {
    let (mut trial_a, mut trial_b) = trials();
    for trial in [&mut trial_a, &mut trial_b] {
        trial["strategy"] = Value::String("tpaw-flex-sleeve".into());
        let params = trial["params"].as_object_mut().expect("params object");
        params.insert("sleeve.flex_years".into(), 2.0.into());
    }
    let a_path = write_temp("overlay_a.json", &trial_a);
    let batch_path = write_temp(
        "overlay_batch.json",
        &Value::Array(vec![trial_a, trial_b.clone()]),
    );
    let b_path = write_temp("overlay_b.json", &trial_b);
    let mode_args = ["--sequencer", "tax-aware"];

    let single_a: Value = serde_json::from_str(&run_score(&[
        "--trial",
        a_path.to_str().unwrap(),
        mode_args[0],
        mode_args[1],
    ]))
    .expect("single A parses");
    let single_b: Value = serde_json::from_str(&run_score(&[
        "--trial",
        b_path.to_str().unwrap(),
        mode_args[0],
        mode_args[1],
    ]))
    .expect("single B parses");

    let batch_out = run_score(&[
        "--trial_batch",
        batch_path.to_str().unwrap(),
        mode_args[0],
        mode_args[1],
    ]);
    let lines: Vec<&str> = batch_out.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 2, "[overlay] batch emits one line per trial");
    let batch_a: Value = serde_json::from_str(lines[0]).expect("batch line 0 parses");
    let batch_b: Value = serde_json::from_str(lines[1]).expect("batch line 1 parses");

    assert_eq!(single_a, batch_a, "[overlay] trial A: batch != single");
    assert_eq!(single_b, batch_b, "[overlay] trial B: batch != single");

    for p in [a_path, b_path, batch_path] {
        let _ = std::fs::remove_file(p);
    }
}

/// Serve mode must match single-trial runs exactly, per trial, like batch
/// mode — one long-lived process, trials over stdin, NDJSON out.
#[test]
fn serve_matches_single_pretax_kernel_path() {
    use std::io::{BufRead, BufReader, Write};
    let (trial_a, trial_b) = trials();
    let a_path = write_temp("serve_a.json", &trial_a);
    let b_path = write_temp("serve_b.json", &trial_b);
    let mode_args: &[&str] = &[
        "--initial_wealth",
        "100000.0",
        "--discretionary_spending_floor",
        "1000.0",
    ];

    let single_a: Value = serde_json::from_str(&run_score(
        &[&["--trial", a_path.to_str().unwrap()], mode_args].concat(),
    ))
    .expect("single A parses");
    let single_b: Value = serde_json::from_str(&run_score(
        &[&["--trial", b_path.to_str().unwrap()], mode_args].concat(),
    ))
    .expect("single B parses");

    let mut child = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args([
            "--lifecycle_template",
            lifecycle_template_path().to_str().unwrap(),
        ])
        .arg("--trial_serve")
        .args(mode_args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn finplan serve");
    {
        let stdin = child.stdin.as_mut().expect("child stdin");
        writeln!(stdin, "{}", serde_json::to_string(&trial_a).unwrap()).unwrap();
        writeln!(stdin, "{}", serde_json::to_string(&trial_b).unwrap()).unwrap();
    }
    let mut lines = Vec::new();
    {
        let stdout = BufReader::new(child.stdout.as_mut().expect("child stdout"));
        for line in stdout.lines().map_while(Result::ok) {
            if !line.trim().is_empty() {
                lines.push(line);
            }
            if lines.len() == 2 {
                break;
            }
        }
    }
    drop(child.stdin.take()); // EOF → server exits
    let status = child.wait().expect("server exits");
    assert!(status.success(), "serve process exited non-zero");

    assert_eq!(lines.len(), 2, "serve emits one line per trial");
    let serve_a: Value = serde_json::from_str(&lines[0]).expect("serve line 0 parses");
    let serve_b: Value = serde_json::from_str(&lines[1]).expect("serve line 1 parses");
    assert_eq!(single_a, serve_a, "trial A: serve != single");
    assert_eq!(single_b, serve_b, "trial B: serve != single");

    for p in [a_path, b_path] {
        let _ = std::fs::remove_file(p);
    }
}

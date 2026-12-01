//! Private historical priority regression. Explicit private inputs and native
//! historical data are required; never runs in the development gate.

use std::path::PathBuf;
use std::process::Command;

fn finplan_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

#[allow(clippy::assertions_on_constants)]
fn workspace_path(rel: &str) -> PathBuf {
    // This ignored private test must compile in development, but explicitly
    // invoking it with a synthetic build must fail before reading private data.
    assert!(
        !market::SYNTHETIC_DATA,
        "Historical validation requires a private-data build"
    );
    let root = PathBuf::from(
        std::env::var_os("MERRILLFRONT_PRIVATE_TEST_INPUTS")
            .expect("Private regression inputs must be supplied explicitly"),
    );
    assert!(
        root.is_absolute(),
        "Private test inputs must use an absolute path"
    );
    root.join(rel)
}

fn trial_fixture() -> PathBuf {
    workspace_path("crates/cli/tests/fixtures/rt22_seeds1to128.trial.json")
}

fn family_home_funded_paths(plan: &str) -> usize {
    let csv_out = std::env::temp_dir().join(format!(
        "family_home_defect_{}.csv",
        plan.replace(['/', '.'], "_")
    ));
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", workspace_path(plan).to_str().unwrap()])
        .args(["--sequencer", "tax-aware"])
        .args(["--discretionary_spending_ceiling", "0"])
        .args(["--cash_buffer_target", "0"])
        .args(["--trial", trial_fixture().to_str().unwrap()])
        .arg("--emit_goal_scorecard")
        .args(["--goal_scores_per_path_csv", csv_out.to_str().unwrap()])
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan score --plan {plan} exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );

    let text = std::fs::read_to_string(&csv_out).expect("goal scores CSV written");
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("CSV header").split(',').collect();
    let col = header
        .iter()
        .position(|h| *h == "family_home")
        .expect("family_home column present");
    let rows: Vec<_> = lines.filter(|l| !l.is_empty()).collect();
    assert_eq!(rows.len(), 128, "every original future must be scored");
    rows.into_iter()
        .filter(|l| {
            l.split(',')
                .nth(col)
                .and_then(|v| v.parse::<f64>().ok())
                .map(|v| v > 0.5)
                .unwrap_or(false)
        })
        .count()
}

#[test]
#[ignore = "explicit private historical validation; not a development fixture"]
fn removing_donations_does_not_starve_the_higher_priority_family_home_goal() {
    let with_donations =
        family_home_funded_paths("crates/cli/tests/fixtures/priority_blind_junior_goal_stack.yaml");
    let without_donations = family_home_funded_paths(
        "crates/cli/tests/fixtures/priority_blind_no_junior_goal_stack.yaml",
    );

    assert!(
        without_donations >= with_donations,
        "priority-blind-withdrawal defect (tk wsj1bk): removing the lowest-priority donation \
         goals REDUCED funding of the higher-priority family_home goal — \
         family_home funded on {with_donations}/128 paths WITH donations but only \
         {without_donations}/128 WITHOUT. A senior goal must never be starved by deleting a \
         junior one; the fix is a priority-aware flexible withdrawal."
    );
}

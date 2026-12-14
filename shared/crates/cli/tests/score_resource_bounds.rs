//! A score run's time and memory must stay bounded. The binary runs under a
//! hard address-space cap and a wall-clock limit, so a regression fails this
//! test in seconds instead of taking the machine's memory.
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// An invented 86-year-old spending to 2050: a long life with a sale every
/// month. Proportional lot relief sells part of every lot; each part sold at a
/// loss cuts the next replacement purchase into another lot, so the lot ledger
/// and the path log grow geometrically. Two seeds once took about 3 minutes
/// and 31 GB.
const PLAN: &str = r#"
evaluation_date: 2026-01-01
tax: proportional
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1940, sex: female}
income: []
expenses:
  essential: []
  flexible:
    - {name: housing, amount_per_yr: 10000, end_year: 2050}
    - {name: travel, amount_per_yr: 1000, end_year: 2050}
goals:
  - id: housing
    priority: 1
    binds: [{lines: [housing]}]
  - id: travel
    priority: 2
    binds: [{lines: [travel]}]
"#;

const TRIAL: &str = r#"{"strategy":"fixed-e90","params":{"gamma":4,"additional_spending_tilt":0,"time_preference":0.01},"seeds":[1,2],"tail_alpha":0.1}"#;

/// Address space for the run, in KiB. Two worker threads and two malloc arenas
/// keep the reservation small; a bounded run needs well under this.
const CAP_KIB: u32 = 1_000_000;
const LIMIT: Duration = Duration::from_secs(60);

/// Fails today, in about two seconds at the cap: the ledger fragments long
/// before the life ends, and `sim`'s lot-ledger check stops it only at about
/// 6 GB. Run with `--ignored` once lot relief is changed.
#[test]
#[ignore = "proportional lot relief fragments the lot ledger; enable once lot relief is decided"]
fn a_long_life_scores_within_bounded_time_and_memory() {
    let dir = tempfile::tempdir().unwrap();
    let plan = dir.path().join("plan.yaml");
    let trial = dir.path().join("trial.json");
    let scored = dir.path().join("scored.csv");
    let stderr = dir.path().join("stderr.txt");
    std::fs::write(&plan, PLAN).unwrap();
    std::fs::write(&trial, TRIAL).unwrap();
    let mut child = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -c 0 && ulimit -v {CAP_KIB} && exec \"$0\" \"$@\""
        ))
        .arg(env!("CARGO_BIN_EXE_finplan"))
        .args(["score", "--plan"])
        .arg(&plan)
        .arg("--trial")
        .arg(&trial)
        .arg("--per_path_csv")
        .arg(&scored)
        .current_dir(dir.path())
        .env("RAYON_NUM_THREADS", "2")
        .env("MALLOC_ARENA_MAX", "2")
        .stdout(Stdio::null())
        .stderr(std::fs::File::create(&stderr).unwrap())
        .spawn()
        .unwrap();
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if start.elapsed() > LIMIT {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("score took longer than {LIMIT:?}");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert!(
        status.success(),
        "score failed within {CAP_KIB} KiB after {:?}: {}",
        start.elapsed(),
        std::fs::read_to_string(&stderr).unwrap()
    );
    let rows = std::fs::read_to_string(&scored).unwrap();
    assert_eq!(rows.lines().count(), 3, "{rows}");
}

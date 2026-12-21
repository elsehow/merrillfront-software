#![cfg(unix)]

//! Drive the landing workflow through the modeled schedules against invented repositories.

#[path = "landing/model.rs"]
mod model;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

const NAMES: &[&str] = &["A", "B"];
const CHECKER: &str = env!("CARGO_BIN_EXE_mf-workspace-check");

struct Temporary(PathBuf);

impl Temporary {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let base = std::env::temp_dir().canonicalize().unwrap();
        let path = base.join(format!(
            "mf-landing-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).trim().to_owned()
}

fn success(output: &Output) {
    assert!(
        output.status.success(),
        "{}\n{}",
        stdout(output),
        stderr(output)
    );
}

fn write(path: &Path, contents: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn executable(path: &Path, source: &str) {
    write(path, source);
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

fn git_environment(command: &mut Command) {
    command.envs([
        ("GIT_AUTHOR_NAME", "Invented"),
        ("GIT_COMMITTER_NAME", "Invented"),
        ("GIT_AUTHOR_EMAIL", "invented@example.invalid"),
        ("GIT_COMMITTER_EMAIL", "invented@example.invalid"),
        ("GIT_CONFIG_NOSYSTEM", "1"),
        ("GIT_CONFIG_GLOBAL", "/dev/null"),
    ]);
}

fn git(directory: &Path, args: &[&str]) -> String {
    let mut command = Command::new("git");
    git_environment(&mut command);
    let output = command.current_dir(directory).args(args).output().unwrap();
    success(&output);
    stdout(&output)
}

fn commit(directory: &Path, files: &[(&str, &str)], subject: &str) {
    for (name, contents) in files {
        write(&directory.join(name), contents);
    }
    git(directory, &["add", "-A"]);
    git(directory, &["commit", "-q", "-m", subject]);
}

struct Site {
    root: PathBuf,
    origin: PathBuf,
    primary: PathBuf,
    base: usize,
}

impl Site {
    fn new(root: &Path) -> Self {
        let origin = root.join("origin.git");
        let primary = root.join("primary");
        git(
            root,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        git(
            root,
            &[
                "clone",
                "-q",
                origin.to_str().unwrap(),
                primary.to_str().unwrap(),
            ],
        );
        git(&primary, &["symbolic-ref", "HEAD", "refs/heads/main"]);
        executable(
            &primary.join("shared/tools/land"),
            include_str!("../../../shared/tools/land"),
        );
        executable(&primary.join("tools/land"), include_str!("../../land"));
        write(
            &primary.join("tools/check.py"),
            include_str!("../../check.py"),
        );

        executable(
            &primary.join("tools/check"),
            &format!(
                r#"#!/bin/sh
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
if [ "$#" -ne 0 ]; then
    exec "{}" --root "$root" "$@"
fi
echo "Invented development gate passed"
"#,
                CHECKER
            ),
        );
        commit(
            &primary,
            &[
                (".gitignore", "**/target/\n"),
                ("README.md", "# Invented\n"),
                ("shared/notes.md", "invented\n"),
                ("broker/README.md", "# Invented\n"),
            ],
            "base",
        );
        git(&primary, &["push", "-q", "origin", "main"]);
        let base = Self::history(&origin).len();
        Self {
            root: root.to_owned(),
            origin,
            primary,
            base,
        }
    }

    fn lander(&self, name: &str, files: &[(&str, &str)]) -> PathBuf {
        let worktree = self.root.join(format!("lander-{name}"));
        git(
            &self.primary,
            &[
                "worktree",
                "add",
                "-q",
                "-b",
                &format!("land-{name}"),
                worktree.to_str().unwrap(),
                "main",
            ],
        );
        commit(&worktree, files, name);
        worktree
    }

    fn standard_lander(&self, index: usize) -> PathBuf {
        self.lander(
            NAMES[index],
            &[(&format!("shared/{}.md", NAMES[index]), "invented\n")],
        )
    }

    fn history(repository: &Path) -> Vec<String> {
        git(repository, &["log", "--reverse", "--format=%s", "main"])
            .lines()
            .map(str::to_owned)
            .collect()
    }

    fn landed(&self, repository: &Path) -> Vec<usize> {
        Self::history(repository)[self.base..]
            .iter()
            .map(|subject| NAMES.iter().position(|&name| name == subject).unwrap())
            .collect()
    }

    fn status(&self) -> String {
        git(
            &self.primary,
            &["status", "--porcelain", "--untracked-files=no"],
        )
    }
}

fn land(directory: &Path) -> Command {
    let mut command = Command::new("sh");
    git_environment(&mut command);
    command.current_dir(directory).args(["tools/land"]);
    command
}

#[test]
fn clean_main_and_disjoint_owner_edits_follow_the_landing() {
    for edit in [false, true] {
        let temp = Temporary::new();
        let site = Site::new(&temp.0);
        if edit {
            write(
                &site.primary.join("README.md"),
                "# Owner edit in progress\n",
            );
        }
        success(&land(&site.standard_lander(0)).output().unwrap());
        assert_eq!(site.landed(&site.origin), [0]);
        assert_eq!(site.landed(&site.primary), [0]);
        assert!(site.primary.join("shared/A.md").is_file());
        assert_eq!(site.status(), if edit { "M README.md" } else { "" });
        if edit {
            assert_eq!(
                fs::read_to_string(site.primary.join("README.md")).unwrap(),
                "# Owner edit in progress\n"
            );
        }
    }
}

#[test]
fn overlapping_owner_edits_keep_local_main_at_its_initial_commit() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    write(
        &site.primary.join("shared/notes.md"),
        "owner edit in progress\n",
    );
    let output = land(&site.lander("A", &[("shared/notes.md", "landed\n")]))
        .output()
        .unwrap();
    success(&output);
    assert_eq!(site.landed(&site.origin), [0]);
    assert!(site.landed(&site.primary).is_empty());
    assert_eq!(site.status(), "M shared/notes.md");
    assert!(stderr(&output).contains(&format!(
        "git -C {} merge --ff-only origin/main",
        site.primary.display()
    )));
}

#[test]
fn diverged_local_main_is_preserved() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    let worktree = site.standard_lander(0);
    commit(
        &site.primary,
        &[("shared/local.md", "never pushed\n")],
        "local only",
    );
    let output = land(&worktree).output().unwrap();
    success(&output);
    assert_eq!(site.landed(&site.origin), [0]);
    assert_eq!(&Site::history(&site.primary)[site.base..], ["local only"]);
    assert!(site.status().is_empty());
    assert!(stderr(&output).contains("local main did not move"));
}

#[test]
fn local_main_follows_when_it_is_not_checked_out() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    let worktree = site.standard_lander(0);
    git(&site.primary, &["checkout", "-q", "--detach"]);
    success(&land(&worktree).output().unwrap());
    assert_eq!(site.landed(&site.origin), [0]);
    assert_eq!(site.landed(&site.primary), [0]);
}

#[test]
fn wrong_branch_or_dirty_tracked_paths_cannot_land() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    let main = land(&site.primary).output().unwrap();
    assert!(!main.status.success());
    assert!(stderr(&main).contains("Switch to your feature branch"));
    let worktree = site.standard_lander(0);
    write(&worktree.join("README.md"), "# uncommitted\n");
    let dirty = land(&worktree).output().unwrap();
    assert!(!dirty.status.success());
    assert!(stderr(&dirty).contains("commit or stash first"));
    assert!(site.landed(&site.origin).is_empty());
}

#[test]
fn publish_boundary_refuses_mixed_checkouts_and_staged_private_paths() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    let worktree = site.standard_lander(0);
    let clean = Command::new(CHECKER)
        .args(["--publish-boundary", "--checkout", "--root"])
        .arg(&worktree)
        .output()
        .unwrap();
    success(&clean);
    write(&worktree.join("transactions.csv"), "invented\n");
    write(&worktree.join("resume.md"), "invented\n");
    write(
        &worktree.join("shared/target/debug/finplan-tax"),
        "ignored build output\n",
    );
    write(&site.primary.join(".git/info/exclude"), "/resume.md\n");
    let mixed = land(&worktree)
        .env("LAND_SKIP_TESTS", "1")
        .output()
        .unwrap();
    assert!(!mixed.status.success());
    assert!(stderr(&mixed).contains("publish boundary: transactions.csv: untracked file"));
    assert!(stderr(&mixed).contains("publish boundary: resume.md: hidden only by"));
    assert!(!stderr(&mixed).contains("shared/target"));
    assert!(site.landed(&site.origin).is_empty());

    write(&worktree.join("paper.pdf"), "invented\n");
    git(&worktree, &["add", "-A"]);
    let staged = Command::new(CHECKER)
        .args(["--publish-boundary", "--root"])
        .arg(&worktree)
        .output()
        .unwrap();
    assert!(!staged.status.success());
    assert!(stderr(&staged).contains("publish boundary: paper.pdf:"));
    assert!(stderr(&staged).contains("publish boundary: transactions.csv:"));
}

#[test]
fn markdown_skip_and_gate_failures_stop_the_push() {
    let temp = Temporary::new();
    let site = Site::new(&temp.0);
    let worktree = site.lander("A", &[("shared/tools/tool.rs", "// invented\n")]);
    let refused = land(&worktree)
        .env("LAND_SKIP_TESTS", "1")
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert!(stderr(&refused).contains("restricted to Markdown-only changes"));
    assert!(site.landed(&site.origin).is_empty());

    let failing = site.lander(
        "B",
        &[(
            "tools/check",
            "#!/bin/sh\nif [ \"$#\" = 0 ]; then exit 7; fi\nexit 0\n",
        )],
    );
    let output = land(&failing).output().unwrap();
    assert_eq!(output.status.code(), Some(7));
    assert!(site.landed(&site.origin).is_empty());
}

struct Processes(Vec<Child>);

impl Drop for Processes {
    fn drop(&mut self) {
        for child in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn wait_until(description: &str, mut condition: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !condition() {
        assert!(Instant::now() < deadline, "{description}");
        thread::sleep(Duration::from_millis(5));
    }
}

fn run_schedule(site: &Site, schedule: &[(usize, model::Command)]) -> Vec<bool> {
    let shim = site.root.join("shim/git");
    let control = site.root.join("control");
    fs::create_dir(&control).unwrap();
    executable(
        &shim,
        r#"#!/bin/sh
step=
case "$1 $2" in
    "fetch origin") step=fetch ;;
    "rebase origin/main") step=rebase ;;
    "push origin") step=push ;;
    "fetch .") step=fast_forward ;;
esac
case " $* " in *" merge --ff-only "*) step=fast_forward ;; esac
if [ -n "$step" ] && [ -n "$LAND_SCHEDULE" ]; then
    : > "$LAND_SCHEDULE/$LANDER.$step.waiting"
    while [ ! -e "$LAND_SCHEDULE/$LANDER.$step.go" ]; do sleep 0.005; done
fi
command -p git "$@"
"#,
    );
    let original = std::env::var_os("PATH").unwrap();
    let path = std::env::join_paths(
        std::iter::once(shim.parent().unwrap().to_owned()).chain(std::env::split_paths(&original)),
    )
    .unwrap();
    let mut processes = Processes(Vec::new());
    let worktrees: Vec<_> = (0..NAMES.len())
        .map(|index| site.standard_lander(index))
        .collect();
    for (worktree, name) in worktrees.iter().zip(NAMES) {
        processes.0.push(
            land(worktree)
                .env("PATH", &path)
                .env("LAND_SCHEDULE", &control)
                .env("LANDER", name)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .unwrap(),
        );
    }
    let marker = |index, command, suffix| {
        let step = match command {
            model::Command::Fetch => "fetch",
            model::Command::Rebase => "rebase",
            model::Command::Push => "push",
            model::Command::FastForward => "fast_forward",
            _ => unreachable!(),
        };
        control.join(format!("{}.{step}.{suffix}", NAMES[index]))
    };

    let mut rejected = vec![false; NAMES.len()];
    for (position, &(index, command)) in schedule.iter().enumerate() {
        let waiting = marker(index, command, "waiting");
        wait_until(
            &format!("{schedule:?} stalled waiting for {waiting:?}"),
            || waiting.exists(),
        );
        fs::write(marker(index, command, "go"), "").unwrap();
        if let Some(&(_, next)) = schedule[position + 1..]
            .iter()
            .find(|&&(who, _)| who == index)
        {
            let waiting = marker(index, next, "waiting");
            wait_until(
                &format!("{schedule:?} stalled waiting for {waiting:?}"),
                || waiting.exists(),
            );
        } else {
            wait_until(
                &format!("{schedule:?} stalled waiting for {} to exit", NAMES[index]),
                || {
                    let Some(status) = processes.0[index].try_wait().unwrap() else {
                        return false;
                    };
                    rejected[index] = !status.success();
                    true
                },
            );
        }
    }
    rejected
}

#[test]
fn every_modelled_schedule_of_two_landers_agrees_with_real_git() {
    let temp = Temporary::new();
    let schedules = model::schedules(2);
    assert!(schedules.len() > 50);
    for (number, (schedule, expected)) in schedules.into_iter().enumerate() {
        let directory = temp.0.join(number.to_string());
        fs::create_dir(&directory).unwrap();
        let site = Site::new(&directory);
        assert_eq!(
            run_schedule(&site, &schedule),
            expected
                .landers
                .iter()
                .map(|lander| lander.rejected)
                .collect::<Vec<_>>(),
            "{schedule:?}"
        );
        assert_eq!(site.landed(&site.origin), expected.origin, "{schedule:?}");
        assert_eq!(site.landed(&site.primary), expected.main, "{schedule:?}");
        assert!(site.status().is_empty(), "{schedule:?}");
    }
}

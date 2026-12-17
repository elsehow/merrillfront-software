#![cfg(target_os = "linux")]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard};

const BOOTSTRAP: &str = include_str!("../../bootstrap_linux.sh");
const UV_CHECKSUM: &str = "0a1ab27383c28ef1c041f85cbbc609d8e3752dfb4b238d2ad97b208a52232baf";
const RUSTUP_CHECKSUM: &str = "20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c";

// A concurrent fork can inherit another test's writable script descriptor
// until exec, making Linux reject that script with ETXTBSY. Keep the three
// short write-and-execute fixtures disjoint for their entire lifetimes.
struct Fixture {
    root: PathBuf,
    _scripts: MutexGuard<'static, ()>,
}

impl Fixture {
    fn new() -> Self {
        static SCRIPTS: Mutex<()> = Mutex::new(());
        let guard = SCRIPTS.lock().unwrap_or_else(|e| e.into_inner());
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let fixture = Self {
            root: std::env::temp_dir().join(format!(
                "mf-bootstrap-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            )),
            _scripts: guard,
        };
        for directory in ["bin", "home", "shared", "broker", "tools"] {
            fs::create_dir_all(fixture.root.join(directory)).unwrap();
        }
        fixture.executable("bin/id", "#!/bin/sh\necho 1000\n");
        fixture.executable(
            "bin/uname",
            "#!/bin/sh\ncase $1 in -m) echo x86_64;; -s) echo Linux;; esac\n",
        );
        fixture.executable(
            "bin/curl",
            r#"#!/bin/sh
while [ "$1" != --output ]; do shift; done
target=$2
url=$4
printf '%s\n' "$url" >> "$HOME/download.log"
case "$url" in
    */uv.tar.gz|*/uv-x86_64-unknown-linux-gnu.tar.gz) cp "$HOME/uv.tar.gz" "$target" ;;
    */rustup-init) cp "$HOME/rustup-init" "$target" ;;
    *) exit 1 ;;
esac
"#,
        );
        fixture
    }

    fn executable(&self, relative: &str, source: &str) {
        let path = self.root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, source).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
    }

    fn archive(&self, malicious: bool) {
        let base = self.root.join("archive");
        self.executable(
            "archive/uv-x86_64-unknown-linux-gnu/uv",
            r#"#!/bin/sh
printf '%s|%s\n' "$PWD" "$*" >> "$HOME/uv.log"
if [ "$1 $2" = "python find" ]; then echo "/invented/python"; fi
"#,
        );
        if malicious {
            std::os::unix::fs::symlink(
                "/invented/private",
                base.join("uv-x86_64-unknown-linux-gnu/invalid"),
            )
            .unwrap();
        }
        assert!(
            Command::new("tar")
                .current_dir(base)
                .arg("-czf")
                .arg(self.root.join("home/uv.tar.gz"))
                .arg("uv-x86_64-unknown-linux-gnu")
                .status()
                .unwrap()
                .success()
        );
        self.executable(
            "home/rustup-init",
            "#!/bin/sh\nprintf '%s\n' \"$*\" > \"$HOME/rustup.log\"\n",
        );
    }

    fn run(&self, source: &str) -> Output {
        self.executable("tools/bootstrap_linux.sh", source);
        let path = std::env::join_paths([
            self.root.join("bin"),
            PathBuf::from("/usr/bin"),
            PathBuf::from("/bin"),
        ])
        .unwrap();
        Command::new(self.root.join("tools/bootstrap_linux.sh"))
            .env_clear()
            .env("PATH", path)
            .env("HOME", self.root.join("home"))
            .env("TMPDIR", &self.root)
            .output()
            .unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn digest(path: &Path) -> String {
    let output = Command::new("sha256sum").arg(path).output().unwrap();
    assert!(output.status.success());
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .next()
        .unwrap()
        .to_owned()
}

#[test]
fn root_stops_before_writing_files_or_downloading() {
    let fixture = Fixture::new();
    fixture.executable("bin/id", "#!/bin/sh\necho 0\n");
    let output = fixture.run(BOOTSTRAP);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("unprivileged"));
    assert!(!fixture.root.join("home/.local").exists());
    assert!(!fixture.root.join("home/download.log").exists());
}

#[test]
fn checksum_and_member_type_are_validated_before_installing_tools() {
    for authenticated in [false, true] {
        let fixture = Fixture::new();
        fixture.archive(true);
        let archive = fixture.root.join("home/uv.tar.gz");
        let source = if authenticated {
            BOOTSTRAP.replace(UV_CHECKSUM, &digest(&archive))
        } else {
            BOOTSTRAP.to_owned()
        };
        let output = fixture.run(&source);
        assert!(!output.status.success());
        let error = String::from_utf8_lossy(&output.stderr);
        let expected = if authenticated {
            "Unexpected uv archive member"
        } else {
            "checksum differs"
        };
        assert!(error.contains(expected), "{error}");
        assert!(!fixture.root.join("home/uv.log").exists());
        assert!(!fixture.root.join("home/rustup.log").exists());
        assert!(
            !fixture
                .root
                .join("home/.local/merrillfront-tools/path.txt")
                .exists()
        );
    }
}

#[test]
fn authentic_tools_install_pinned_dependencies_and_record_the_path() {
    let fixture = Fixture::new();
    fixture.archive(false);
    let source = BOOTSTRAP
        .replace(UV_CHECKSUM, &digest(&fixture.root.join("home/uv.tar.gz")))
        .replace(
            RUSTUP_CHECKSUM,
            &digest(&fixture.root.join("home/rustup-init")),
        );
    let output = fixture.run(&source);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let uv = fs::read_to_string(fixture.root.join("home/uv.log")).unwrap();
    assert_eq!(uv.lines().count(), 4);
    assert!(uv.contains("|python install 3.12.12\n"));
    assert!(uv.contains("|python find 3.12.12\n"));
    for component in ["shared", "broker"] {
        assert!(uv.contains(&format!(
            "{}|sync --locked --python /invented/python\n",
            fixture.root.join(component).display()
        )));
    }
    let rustup = fs::read_to_string(fixture.root.join("home/rustup.log")).unwrap();
    assert!(rustup.contains("--default-toolchain 1.95 --component rustfmt,clippy"));
    let record =
        fs::read_to_string(fixture.root.join("home/.local/merrillfront-tools/path.txt")).unwrap();
    assert!(record.starts_with(&format!(
            "{}:",
            fixture
                .root
                .join("home/.local/merrillfront-tools/uv-x86_64-unknown-linux-gnu")
                .display()
        )));
}

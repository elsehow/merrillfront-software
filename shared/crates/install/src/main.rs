//! Destination-native packaging and integrity checks. Run from a trusted copy
//! outside the installation. Selection never starts an installed process.
use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand, ValueEnum};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;
use wait_timeout::ChildExt;

mod archive;
mod export;
mod package;
mod release;

const COMPONENTS: [&str; 2] = ["shared", "broker"];
const BINARIES: &str = include_str!("../../../tools/native-binaries.toml");

#[derive(Parser)]
struct Cli {
    #[command(subcommand)]
    action: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Check a complete review, optionally copying the exact allowlist.
    Export {
        #[command(flatten)]
        review: export::Review,
        #[arg(long)]
        destination: Option<PathBuf>,
    },
    /// Archive an explicit reviewed export for offline benchmarking.
    Bundle {
        #[command(flatten)]
        review: export::Review,
        output: PathBuf,
    },
    /// Capture, verify or restore a local private migration archive.
    #[command(subcommand)]
    Archive(archive::Action),
    /// Build and seal reviewed exports, without selecting or starting them.
    Build(Box<package::Build>),
    /// Seal a completed installation once, at its final path.
    Seal {
        #[arg(long)]
        root: PathBuf,
        #[arg(long)]
        profile: Profile,
    },
    /// Compare installed bytes, permissions and platform against a pinned digest.
    Verify {
        #[arg(long)]
        root: PathBuf,
        #[arg(long)]
        sha256: String,
    },
    /// Record a separately authorized selection or rollback after validation.
    Select(release::Selection),
}

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum Profile {
    Demo,
    Private,
}
impl Profile {
    fn name(self) -> &'static str {
        match self {
            Self::Demo => "demo",
            Self::Private => "private",
        }
    }
}

fn main() -> Result<()> {
    match Cli::parse().action {
        Action::Export {
            review,
            destination,
        } => println!("{}", review.run(destination.as_deref(), false)?),
        Action::Bundle { review, output } => println!("{}", review.run(Some(&output), true)?),
        Action::Archive(action) => println!("{}", action.run()?),
        Action::Build(build) => {
            let hash = build.run()?;
            println!(
                "{}",
                json!({"installation_sha256":hash,"selected":false,"started":false})
            );
        }
        Action::Seal { root, profile } => println!("{}", release::seal(&root, profile)?),
        Action::Verify { root, sha256 } => {
            release::verify(&root, &sha256)?;
            println!("Verified installation");
        }
        Action::Select(choice) => println!("{}", choice.record()?),
    }
    Ok(())
}

fn read(path: &Path) -> Result<Value> {
    serde_json::from_reader(File::open(path)?).with_context(|| path.display().to_string())
}

fn directory(path: &Path) -> Result<()> {
    ensure!(
        path.is_absolute() && path.is_dir() && path.canonicalize()?.as_os_str() == path.as_os_str(),
        "Use a canonical absolute directory, without symlink parents: {}",
        path.display()
    );
    Ok(())
}

fn mkdir(path: &Path) -> Result<()> {
    fs::DirBuilder::new().mode(0o700).create(path)?;
    Ok(())
}

fn sha(path: &Path) -> Result<String> {
    sha_reader(&mut File::open(path)?)
}

fn sha_reader(reader: &mut impl io::Read) -> Result<String> {
    let mut hash = Sha256::new();
    io::copy(reader, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn executable(path: &Path) -> bool {
    path.metadata()
        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

/// File output avoids blocking the child on a full pipe before the deadline.
fn probe(command: &mut Command, input: Option<&Value>) -> Result<Value> {
    use std::io::{Seek, SeekFrom};
    let mut out = tempfile::tempfile()?;
    let mut child = command
        .stdout(out.try_clone()?)
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .spawn()?;
    let sent = if let Some(data) = input {
        serde_json::to_writer(child.stdin.take().context("missing probe stdin")?, data)
    } else {
        Ok(())
    };
    let Some(status) = child.wait_timeout(Duration::from_secs(10))? else {
        let _ = child.kill();
        child.wait()?;
        anyhow::bail!("probe timed out: {command:?}");
    };
    sent?;
    ensure!(status.success(), "probe failed: {command:?}");
    out.seek(SeekFrom::Start(0))?;
    Ok(serde_json::from_reader(out)?)
}

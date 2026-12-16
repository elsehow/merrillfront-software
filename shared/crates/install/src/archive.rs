//! Local private archives retain ignored inputs and Git history.
use super::{mkdir, sha_reader};
use anyhow::{Context, Result, ensure};
use clap::Subcommand;
use rustix::fs::{CWD, Mode, OFlags, RenameFlags, open, renameat_with};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Seek, Write};
use std::os::unix::fs::{DirBuilderExt, FileTypeExt, OpenOptionsExt, PermissionsExt, symlink};
use std::path::{Component, Path, PathBuf};
use std::process::Command;

const KIND: &str = "private_migration_archive";
const OMIT: [&str; 8] = [
    ".DS_Store",
    ".mypy_cache",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "node_modules",
    "target",
];

#[derive(Subcommand)]
pub enum Action {
    /// Capture a checkout into a new private archive outside the checkout.
    Capture {
        source: PathBuf,
        destination: PathBuf,
    },
    /// Verify the hashes of the archived objects against the manifest.
    Verify { destination: PathBuf },
    /// Restore a private archive into a new directory.
    Restore {
        destination: PathBuf,
        target: PathBuf,
        /// Restore only the named manifest member. Repeat to select more members.
        #[arg(long = "member")]
        members: Vec<String>,
    },
}

impl Action {
    pub fn run(self) -> Result<Value> {
        match self {
            Self::Capture {
                source,
                destination,
            } => capture(&source, &destination),
            Self::Verify { destination } => {
                let (manifest, objects) = Manifest::load(&destination)?;
                for entry in manifest.files.values() {
                    if let Member::File { bytes, sha256, .. } = &entry.member {
                        verified_object(&objects, sha256, *bytes)?;
                    }
                }
                Ok(json!({"verified_files":manifest.files.len(),"export_authorized":false}))
            }
            Self::Restore {
                destination,
                target,
                members,
            } => restore(&destination, &target, &members),
        }
    }
}

#[derive(Deserialize, Serialize)]
struct Manifest {
    schema_version: u32,
    kind: String,
    source: String,
    head: String,
    branch: String,
    status: String,
    omitted_rebuildable_names: Vec<String>,
    files: BTreeMap<String, Entry>,
    export_authorized: bool,
    off_device_backup: bool,
}

#[derive(Deserialize, Serialize)]
struct Entry {
    #[serde(flatten)]
    member: Member,
    category: String,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Member {
    File {
        bytes: u64,
        mode: u32,
        sha256: String,
    },
    Symlink {
        target: String,
    },
    RuntimeSocketNotArchived,
}

impl Manifest {
    fn load(destination: &Path) -> Result<(Self, PathBuf)> {
        let destination = destination.canonicalize()?;
        let manifest: Self = serde_json::from_reader(regular(&destination.join("manifest.json"))?)
            .map_err(|_| anyhow::anyhow!("Invalid private archive manifest"))?;
        ensure!(
            manifest.schema_version == 1
                && manifest.kind == KIND
                && !manifest.export_authorized
                && !manifest.off_device_backup,
            "Unsupported private archive manifest"
        );
        for (name, entry) in &manifest.files {
            ensure!(
                name.split('/').all(|part| !matches!(part, "" | "." | ".."))
                    && !name.contains('\0'),
                "Unsafe archive member"
            );
            ensure!(
                name.match_indices('/')
                    .all(|(index, _)| !manifest.files.contains_key(&name[..index])),
                "Archive member is nested below another member"
            );
            if let Member::File { mode, sha256, .. } = &entry.member {
                ensure!(
                    *mode <= 0o7777
                        && sha256.len() == 64
                        && sha256
                            .bytes()
                            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
                    "Invalid file record in private archive manifest"
                );
            }
        }
        let objects = destination.join("objects");
        ensure!(
            objects.symlink_metadata()?.is_dir(),
            "Private archive objects directory is invalid"
        );
        Ok((manifest, objects))
    }
}

fn regular(path: &Path) -> Result<File> {
    let file = File::from(open(
        path,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )?);
    ensure!(file.metadata()?.is_file(), "Expected a regular file");
    Ok(file)
}

fn verified_object(objects: &Path, hash: &str, bytes: u64) -> Result<File> {
    let mut object = regular(&objects.join(hash)).context("Missing or invalid archive object")?;
    ensure!(
        object.metadata()?.len() == bytes && sha_reader(&mut object)? == hash,
        "Private archive does not match its manifest"
    );
    object.rewind()?;
    Ok(object)
}

fn copy_object(input: &mut File, path: &Path) -> Result<()> {
    #[cfg(target_vendor = "apple")]
    if rustix::fs::fclonefileat(&*input, CWD, path, rustix::fs::CloneFlags::NOOWNERCOPY).is_ok() {
        // APFS clones have distinct inodes and preserve space on the same volume.
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
        return Ok(());
    }
    input.rewind()?;
    let mut output = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    io::copy(input, &mut output)?;
    Ok(())
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    let result = Command::new("git")
        .args(["--no-optional-locks", "-C"])
        .arg(root)
        .args(args)
        .output()?;
    ensure!(result.status.success(), "Could not read checkout Git state");
    Ok(String::from_utf8(result.stdout)
        .context("Git state is not UTF-8")?
        .trim()
        .to_owned())
}

fn category(name: &str) -> &'static str {
    let first = name.split('/').next().unwrap_or(name);
    let file = name.rsplit('/').next().unwrap_or(name);
    if first == ".git" {
        "private_git_history"
    } else if matches!(
        first,
        "config" | "data" | ".tk" | ".beads" | "docs" | "notes"
    ) || name.starts_with("web/public/")
        || name.starts_with("tools/bo/studies/")
        || file.starts_with('.')
        || Path::new(file).extension().is_some_and(|ext| {
            ["log", "xml", "xlsx", "pdf", "png", "jpg"]
                .iter()
                .any(|suffix| ext == *suffix)
        })
    {
        "private_or_review_required"
    } else {
        "software_candidate_requires_review"
    }
}

fn inventory(
    root: &Path,
    directory: &Path,
    objects: &Path,
    files: &mut BTreeMap<String, Entry>,
) -> Result<()> {
    ensure!(
        directory.canonicalize()? == directory,
        "Source directory changed during capture"
    );
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        if OMIT.iter().any(|name| entry.file_name() == *name) {
            continue;
        }
        let path = entry.path();
        let metadata = path.symlink_metadata()?;
        let kind = metadata.file_type();
        if kind.is_dir() {
            inventory(root, &path, objects, files)?;
            continue;
        }
        let name = path
            .strip_prefix(root)?
            .to_str()
            .context("Non-UTF-8 archive member")?;
        let member = if kind.is_symlink() {
            Member::Symlink {
                target: fs::read_link(&path)?
                    .into_os_string()
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("Non-UTF-8 symlink target"))?,
            }
        } else if kind.is_file() {
            let mut input = regular(&path)?;
            let sha256 = sha_reader(&mut input)?;
            let object = objects.join(&sha256);
            if !object.try_exists()? {
                copy_object(&mut input, &object)?;
                verified_object(objects, &sha256, metadata.len())?;
            }
            ensure!(
                sha_reader(&mut regular(&path)?)? == sha256,
                "Source changed during capture"
            );
            Member::File {
                bytes: metadata.len(),
                mode: metadata.permissions().mode() & 0o7777,
                sha256,
            }
        } else if kind.is_socket() {
            Member::RuntimeSocketNotArchived
        } else {
            anyhow::bail!("Unsupported filesystem entry in source checkout");
        };
        files.insert(
            name.to_owned(),
            Entry {
                member,
                category: category(name).to_owned(),
            },
        );
    }
    Ok(())
}

fn output_path(path: &Path) -> Result<PathBuf> {
    let absolute = std::path::absolute(path)?;
    let name = absolute
        .file_name()
        .context("Output must be a new directory")?;
    let parent = absolute.parent().context("Output must have a parent")?;
    for ancestor in parent.ancestors() {
        match ancestor.canonicalize() {
            Ok(existing) => {
                let suffix = parent.strip_prefix(ancestor)?;
                ensure!(
                    existing.is_dir()
                        && suffix
                            .components()
                            .all(|part| matches!(part, Component::Normal(_))),
                    "Invalid output parent directory"
                );
                return Ok(existing.join(suffix).join(name));
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                ensure!(!ancestor.is_symlink(), "Invalid output parent directory");
            }
            Err(error) => return Err(error.into()),
        }
    }
    anyhow::bail!("Output must have an existing ancestor")
}

fn publish(output: &Path, fill: impl FnOnce(&Path) -> Result<Value>) -> Result<Value> {
    ensure!(
        !output.try_exists()? && !output.is_symlink(),
        "Output must be a new directory"
    );
    let parent = output.parent().context("Output must have a parent")?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(parent)?;
    ensure!(parent.canonicalize()? == parent, "Output parent changed");
    let staged = tempfile::tempdir_in(parent)?;
    let tree = staged.path().join("output");
    mkdir(&tree)?;
    let result = fill(&tree)?;
    renameat_with(CWD, tree, CWD, output, RenameFlags::NOREPLACE)?;
    Ok(result)
}

fn capture(source: &Path, destination: &Path) -> Result<Value> {
    let root = source.canonicalize()?;
    let destination = output_path(destination)?;
    ensure!(
        !destination.starts_with(&root),
        "Private archive must be outside the source checkout"
    );
    let source = root
        .to_str()
        .context("Non-UTF-8 source directory")?
        .to_owned();
    publish(&destination, |tree| {
        let objects = tree.join("objects");
        mkdir(&objects)?;
        let mut files = BTreeMap::new();
        inventory(&root, &root, &objects, &mut files)?;
        let logical_bytes: u64 = files
            .values()
            .filter_map(|entry| match entry.member {
                Member::File { bytes, .. } => Some(bytes),
                _ => None,
            })
            .sum();
        let manifest = Manifest {
            schema_version: 1,
            kind: KIND.to_owned(),
            source,
            head: git(&root, &["rev-parse", "HEAD"])?,
            branch: git(&root, &["branch", "--show-current"])?,
            status: git(
                &root,
                &["status", "--porcelain=v1", "--untracked-files=all"],
            )?,
            omitted_rebuildable_names: OMIT.iter().map(|name| (*name).to_owned()).collect(),
            files,
            export_authorized: false,
            off_device_backup: false,
        };
        let mut out = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(tree.join("manifest.json"))?;
        serde_json::to_writer_pretty(&mut out, &manifest)?;
        writeln!(out)?;
        Ok(
            json!({"captured_files":manifest.files.len(),"logical_bytes":logical_bytes,"export_authorized":false}),
        )
    })
}

fn restore(destination: &Path, target: &Path, members: &[String]) -> Result<Value> {
    let destination = destination.canonicalize()?;
    let (manifest, objects) = Manifest::load(&destination)?;
    let target = output_path(target)?;
    ensure!(
        !target.starts_with(&destination),
        "Restore target must be outside the archive"
    );
    let selected: BTreeMap<_, _> = if members.is_empty() {
        manifest.files.iter().collect()
    } else {
        members
            .iter()
            .map(|name| {
                let entry = manifest
                    .files
                    .get(name)
                    .context("Requested archive member is missing")?;
                Ok((name, entry))
            })
            .collect::<Result<_>>()?
    };
    publish(&target, |tree| {
        let restored_entries = selected
            .iter()
            .filter(|(_, entry)| !matches!(entry.member, Member::RuntimeSocketNotArchived));
        let restored_files = restored_entries.clone().count();
        // Create every parent before any symlink, including on filesystems that
        // treat differently spelled manifest paths as the same path.
        for (name, _) in restored_entries.clone() {
            let path = tree.join(name);
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(path.parent().context("Archive member has no parent")?)?;
        }
        for (name, entry) in restored_entries {
            let path = tree.join(name);
            match &entry.member {
                Member::Symlink { target } => symlink(target, path)?,
                Member::File {
                    bytes,
                    mode,
                    sha256,
                } => {
                    let mut object = verified_object(&objects, sha256, *bytes)?;
                    let mut restored = OpenOptions::new()
                        .read(true)
                        .write(true)
                        .create_new(true)
                        .mode(0o600)
                        .open(path)?;
                    io::copy(&mut object, &mut restored)?;
                    restored.rewind()?;
                    ensure!(
                        sha_reader(&mut restored)? == *sha256,
                        "Restored bytes differ from archive"
                    );
                    restored.set_permissions(fs::Permissions::from_mode(*mode))?;
                }
                Member::RuntimeSocketNotArchived => unreachable!(),
            }
        }
        Ok(json!({"restored_files":restored_files,"export_authorized":false}))
    })
}

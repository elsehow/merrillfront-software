//! A review authorizes individual source bytes, never an entire checkout.
use super::*;
use rustix::fs::{CWD, RenameFlags, renameat_with};
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(clap::Args)]
pub struct Review {
    #[arg(long)]
    source: PathBuf,
    #[arg(long)]
    review: PathBuf,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema_version: u32,
    review_complete: bool,
    files: BTreeMap<String, Entry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    sha256: String,
    classification: String,
    review: String,
    provenance: String,
    redistribution: String,
}

fn allowed(name: &str) -> bool {
    let within_component = name.strip_prefix("shared/").unwrap_or(name);
    name != "export-receipt.json"
        && within_component != "crates/sim/data/disability/termination.toml"
        && ![
            "data/vendor/",
            "data/calibration/",
            "crates/market/data/",
            "crates/home-cost/data/",
        ]
        .iter()
        .any(|prefix| within_component.starts_with(prefix))
        && !name.contains('\\')
        && !name.chars().any(char::is_control)
        && name.split('/').all(|part| {
            !matches!(
                part,
                "" | "."
                    | ".."
                    | ".git"
                    | ".env"
                    | ".venv"
                    | "node_modules"
                    | "target"
                    | "__pycache__"
                    | ".aws"
                    | ".ssh"
                    | ".codex"
                    | ".agents"
                    | ".tk"
                    | ".beads"
            ) && !part.starts_with(".env.")
        })
}

impl Manifest {
    fn check(&self, source: &Path) -> Result<()> {
        ensure!(
            self.schema_version == 1 && self.review_complete && !self.files.is_empty(),
            "A complete source review is required"
        );
        for (name, entry) in &self.files {
            ensure!(
                allowed(name),
                "Private, restricted or unsafe export path: {name}"
            );
            ensure!(
                matches!(
                    entry.classification.as_str(),
                    "software" | "invented_fixture" | "public_dataset" | "reviewed_documentation"
                ) && [&entry.review, &entry.provenance, &entry.redistribution]
                    .iter()
                    .all(|v| !v.trim().is_empty()),
                "Every source needs explicit provenance and redistribution review: {name}"
            );
            let path = source.join(name);
            ensure!(
                path.canonicalize()? == path && path.is_file() && sha(&path)? == entry.sha256,
                "Reviewed source changed or linked: {name}"
            );
        }
        Ok(())
    }

    fn stage(&self, source: &Path, tree: &Path, hash: &str) -> Result<()> {
        mkdir(tree)?;
        let mut files = BTreeMap::new();
        for (name, entry) in &self.files {
            let from = source.join(name);
            let to = tree.join(name);
            fs::create_dir_all(to.parent().unwrap())?;
            fs::copy(&from, &to)?;
            fs::set_permissions(
                &to,
                fs::Permissions::from_mode(if executable(&from) { 0o755 } else { 0o644 }),
            )?;
            files.insert(
                name,
                json!({"sha256":entry.sha256, "classification":entry.classification}),
            );
        }
        let receipt = json!({"schema_version":1,"kind":"reviewed_software_export",
            "review_sha256":hash,"git_history_included":false,"files":files});
        let mut out = File::create_new(tree.join("export-receipt.json"))?;
        serde_json::to_writer_pretty(&mut out, &receipt)?;
        writeln!(out)?;
        release::reviewed(tree, true)?;
        Ok(())
    }

    fn archive(&self, tree: &Path, output: &Path) -> Result<()> {
        // NUL-delimited names prevent options and whitespace from being reinterpreted.
        let mut list = tempfile::tempfile()?;
        for name in self
            .files
            .keys()
            .map(String::as_str)
            .chain(["export-receipt.json"])
        {
            list.write_all(name.as_bytes())?;
            list.write_all(&[0])?;
        }
        std::io::Seek::rewind(&mut list)?;
        let status = Command::new("/usr/bin/tar")
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .current_dir(tree)
            .stdin(list)
            .args([
                "--null",
                "--no-recursion",
                "--mtime=@0",
                "--owner=0",
                "--group=0",
                "-czf",
            ])
            .arg(output)
            .args(["-T", "-"])
            .status()?;
        ensure!(status.success(), "Failed to write reviewed archive");
        Ok(())
    }
}

impl Review {
    pub fn run(&self, destination: Option<&Path>, bundle: bool) -> Result<Value> {
        let source = self.source.canonicalize()?;
        let bytes = fs::read(&self.review)?;
        let manifest: Manifest = serde_json::from_slice(&bytes)?;
        manifest.check(&source)?;
        let files = manifest.files.len();
        let Some(destination) = destination else {
            return Ok(json!({"valid":true,"files":files,"exported":false}));
        };
        let destination = std::path::absolute(destination)?;
        let parent = destination.parent().context("missing output parent")?;
        ensure!(
            !destination.starts_with(&source),
            "Destination must be outside source"
        );
        // Check the existing prefix before creating even a single directory.
        ensure!(
            !parent
                .components()
                .any(|c| c == std::path::Component::ParentDir),
            "Use a canonical destination"
        );
        for ancestor in parent.ancestors() {
            if ancestor.try_exists()? || ancestor.is_symlink() {
                directory(ancestor)?;
                break;
            }
        }
        fs::create_dir_all(parent)?;
        directory(parent)?;
        ensure!(
            !destination.try_exists()? && !destination.is_symlink(),
            "Output must be new"
        );
        let work = tempfile::tempdir_in(parent)?;
        let tree = work.path().join("tree");
        let hash = digest(&bytes);
        manifest.stage(&source, &tree, &hash)?;
        let (output, result) = if bundle {
            let output = work.path().join("source.tar.gz");
            manifest.archive(&tree, &output)?;
            let info = json!({"bundle_sha256":sha(&output)?,"files":files,
                "review_sha256":hash,"bundle":destination});
            (output, info)
        } else {
            (
                tree,
                json!({"exported":true,"files":files,"git_history_included":false}),
            )
        };
        manifest.check(&source)?;
        ensure!(
            fs::read(&self.review)? == bytes,
            "Export review changed while copying"
        );
        renameat_with(CWD, output, CWD, destination, RenameFlags::NOREPLACE)?;
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    fn example(root: &Path) -> Result<Review> {
        let source = root.join("source");
        let review = root.join("review.json");
        mkdir(&source)?;
        let app = source.join("-app name");
        fs::write(&app, "invented source")?;
        fs::set_permissions(&app, fs::Permissions::from_mode(0o700))?;
        fs::write(source.join(".env"), "invented secret")?;
        fs::write(source.join("unreviewed"), "placeholder")?;
        mkdir(&source.join(".git"))?;
        fs::write(
            &review,
            json!({"schema_version":1,"review_complete":true,
            "files":{"-app name":{"classification":"software","sha256":sha(&app)?,
            "review":"Inspected","provenance":"Invented","redistribution":"Authored here"}}})
            .to_string(),
        )?;
        Ok(Review { source, review })
    }

    #[test]
    fn exact_allowlist_with_no_history_or_replacement() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let review = example(tmp.path())?;
        assert_eq!(review.run(None, false)?["exported"], false);
        for bundle in [false, true] {
            let output = tmp
                .path()
                .join(if bundle { "test.tar.gz" } else { "export" });
            let result = review.run(Some(&output), bundle)?;
            assert_eq!(result["files"], 1);
            assert!(review.run(Some(&output), bundle).is_err());
            if bundle {
                assert_eq!(result["bundle_sha256"], sha(&output)?);
                let list = Command::new("/usr/bin/tar")
                    .args(["-tzf"])
                    .arg(output)
                    .output()?;
                assert!(list.status.success());
                assert_eq!(list.stdout, b"-app name\nexport-receipt.json\n");
            } else {
                release::reviewed(&output, true)?;
                let receipt = read(&output.join("export-receipt.json"))?;
                assert_eq!(receipt["git_history_included"], false);
                assert_eq!(receipt["review_sha256"], sha(&review.review)?);
                assert!(executable(&output.join("-app name")));
                assert_eq!(fs::read_dir(output)?.count(), 2);
            }
        }
        Ok(())
    }

    #[test]
    fn restricted_inputs_are_never_eligible() {
        for name in [
            "../escape",
            ".git/config",
            ".env",
            ".env.local",
            "a/../app",
            "x//file",
            "export-receipt.json",
            "/file",
            "a\\b",
            "data/vendor/gfd/x",
            "shared/data/vendor/gfd/x",
            "data/calibration/y",
            "crates/market/data/z",
            "crates/home-cost/data/q",
            "crates/sim/data/disability/termination.toml",
        ] {
            assert!(!allowed(name), "{name}");
        }
    }

    #[test]
    fn no_publication_on_incomplete_review_edits_or_links() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let review = example(tmp.path())?;
        let output = tmp.path().join("archive");
        assert!(
            review
                .run(Some(&review.source.join("dest")), false)
                .is_err()
        );
        let link = tmp.path().join("link");
        symlink(&review.source, &link)?;
        assert!(
            review
                .run(Some(&link.join("nested/export")), false)
                .is_err()
        );
        assert!(!review.source.join("nested").exists());
        let approved = read(&review.review)?;
        for (field, value) in [("review_complete", json!(false)), ("extra", json!(true))] {
            let mut bad = approved.clone();
            bad[field] = value;
            fs::write(&review.review, bad.to_string())?;
            assert!(review.run(Some(&output), true).is_err());
        }
        fs::write(&review.review, approved.to_string())?;
        let app = review.source.join("-app name");
        fs::rename(&app, tmp.path().join("file"))?;
        symlink(tmp.path().join("file"), &app)?;
        assert!(review.run(Some(&output), true).is_err());
        fs::remove_file(&app)?;
        fs::write(app, "edited")?;
        assert!(review.run(Some(&output), true).is_err());
        assert!(!output.exists());
        Ok(())
    }
}

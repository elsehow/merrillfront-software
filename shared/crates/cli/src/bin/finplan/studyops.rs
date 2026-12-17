//! Offline study staging and reading of declared run evidence.

mod family;
mod metrics;
mod reference;
mod run;
mod study;

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::{Args, Subcommand};
use serde::de::DeserializeOwned;
use serde_json::Value;
use sha2::{Digest, Sha256};

#[derive(Args)]
pub struct StudyArgs {
    #[command(subcommand)]
    action: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Stage declared life inputs after their source-relative files were copied.
    Stage {
        #[arg(long)]
        directory: PathBuf,
        #[arg(long)]
        model: PathBuf,
        #[arg(long)]
        source_revision: Option<String>,
    },
    /// Execute a declared capacity study phase using the supplied engine.
    Run(run::RunArgs),
    /// Measure complete native Plan or Check observations from JSON on stdin.
    Measure { metric: metrics::Measure },
    /// Validate, locate, or embed retained native reference observations.
    Reference { operation: reference::Operation },
}

pub fn execute(args: StudyArgs) -> Result<()> {
    match args.action {
        Action::Stage {
            directory,
            model,
            source_revision,
        } => {
            println!("{}", study::stage(&directory, &model, source_revision)?);
            Ok(())
        }
        Action::Run(args) => run::execute(args),
        Action::Measure { metric } => {
            let input = serde_json::from_reader(std::io::stdin().lock())?;
            println!("{}", metrics::evaluate(metric, input)?);
            Ok(())
        }
        Action::Reference { operation } => {
            let input = serde_json::from_reader(std::io::stdin().lock())?;
            println!("{}", reference::execute(operation, input)?);
            Ok(())
        }
    }
}

fn read_json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_slice(&fs::read(path)?).with_context(|| format!("reading {}", path.display()))
}

fn read_yaml(path: &Path) -> Result<Value> {
    serde_yaml::from_slice(&fs::read(path)?).with_context(|| format!("reading {}", path.display()))
}

fn write_json(path: &Path, value: &Value) -> Result<()> {
    let mut file = fs::File::create_new(path)?;
    serde_json::to_writer_pretty(&mut file, value)?;
    writeln!(file)?;
    Ok(())
}

fn write_yaml(path: &Path, value: &Value) -> Result<()> {
    let file = fs::File::create_new(path)?;
    serde_yaml::to_writer(file, value)?;
    Ok(())
}

fn hash(path: &Path) -> Result<String> {
    let mut hasher = Sha256::new();
    std::io::copy(&mut fs::File::open(path)?, &mut hasher)?;
    Ok(format!("{:x}", hasher.finalize()))
}

fn array<'a>(item: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    item[key]
        .as_array()
        .with_context(|| format!("{key} must be an array"))
}

fn list<'a>(item: &'a mut Value, key: &str) -> Result<&'a mut Vec<Value>> {
    item[key]
        .as_array_mut()
        .with_context(|| format!("{key} must be an array"))
}

fn text<'a>(item: &'a Value, key: &str) -> Result<&'a str> {
    item[key]
        .as_str()
        .with_context(|| format!("{key} must be text"))
}

fn year(item: &Value, key: &str) -> Result<i32> {
    item[key]
        .as_i64()
        .and_then(|n| i32::try_from(n).ok())
        .with_context(|| format!("{key} must be a year"))
}

fn number(item: &Value, key: &str) -> Result<f64> {
    item[key]
        .as_f64()
        .filter(|n| n.is_finite())
        .with_context(|| format!("{key} must be finite"))
}

fn yearly(plan: &Value) -> Result<i32> {
    text(plan, "evaluation_date")?
        .get(..4)
        .context("invalid evaluation date")?
        .parse()
        .context("invalid evaluation date")
}

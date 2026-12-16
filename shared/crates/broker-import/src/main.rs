use std::fs;
use std::io::{self, Read};
use std::path::Path;

use anyhow::{Context, Result, bail};
use mf_broker_import::{flex, ishares_evidence, portfolio, reference};
use serde_json::json;

const USAGE: &str = "Usage: mf-broker-import flex check|derive|verify|security INPUT\n       mf-broker-import flex write INPUT OUTPUT_DIRECTORY\n       mf-broker-import portfolio POSITIONS REALIZED\n       mf-broker-import reference ishares|schwab|vanguard|ishares-observations INPUT\n       mf-broker-import reference ishares-bridge ORIGINAL ENRICHED\n\nUse - as INPUT to read reference bytes or check/derive Flex XML on standard input.";

fn input(name: &str) -> Result<Vec<u8>> {
    if name == "-" {
        let mut bytes = Vec::new();
        io::stdin().read_to_end(&mut bytes)?;
        Ok(bytes)
    } else {
        fs::read(name).with_context(|| format!("reading {name}"))
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    let result = match args.as_slice() {
        ["flex", "check", source] => flex::normalize(&input(source)?)?.audit,
        ["flex", "derive", source] => {
            let report = flex::normalize(&input(source)?)?;
            json!({"audit": report.audit,
                   "positions": String::from_utf8(report.positions)?,
                   "realized": String::from_utf8(report.realized)?})
        }
        ["flex", "verify", manifest] => flex::verify_bundle(Path::new(manifest))?,
        ["flex", "write", source, output] => {
            json!({"manifest": flex::write_bundle(Path::new(source), Path::new(output))?})
        }
        ["flex", "security", manifest] => {
            let (audit, positions) = flex::security_positions(Path::new(manifest))?;
            json!({"audit": audit, "positions": positions})
        }
        ["portfolio", positions, realized] => {
            serde_json::to_value(portfolio::load(Path::new(positions), Path::new(realized))?)?
        }
        ["reference", "ishares", source] => {
            serde_json::to_value(reference::ishares(&input(source)?)?)?
        }
        ["reference", "schwab", source] => {
            serde_json::to_value(reference::schwab(&input(source)?)?)?
        }
        ["reference", "vanguard", source] => {
            serde_json::to_value(reference::vanguard(&input(source)?)?)?
        }
        ["reference", "ishares-observations", source] => ishares_evidence::read(&input(source)?)?,
        ["reference", "ishares-bridge", original, enriched] => {
            ishares_evidence::bridge(&input(original)?, &input(enriched)?)?
        }
        ["reference", "ishares-bridge", "-"] => {
            ishares_evidence::bridge_stream(io::stdin().lock())?
        }
        ["--help" | "-h"] => {
            println!("{USAGE}");
            return Ok(());
        }
        _ => bail!("{USAGE}"),
    };
    serde_json::to_writer(io::stdout().lock(), &result)?;
    println!();
    Ok(())
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("Broker import failed: {error:#}");
            std::process::ExitCode::FAILURE
        }
    }
}

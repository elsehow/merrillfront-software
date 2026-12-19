use std::fs;
use std::io::{self, Read};
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use mf_broker_import::{
    activity_statement, composition_source, flex, market, portfolio, reference, valuation,
};
use serde_json::json;

const USAGE: &str = "Usage: mf-broker-import flex check|derive|verify|security INPUT\n       mf-broker-import flex write INPUT OUTPUT_DIRECTORY\n       mf-broker-import portfolio POSITIONS REALIZED [POSITION_EVIDENCE]\n       mf-broker-import market freeze -\n       mf-broker-import market-NOPE\n       mf-broker-import valuation exposure|marked-holdings|outside-holdings -\n       mf-broker-import activity REALIZED\n       mf-broker-import activity-statement write INPUT PREVIOUS_POSITIONS OUTPUT_DIRECTORY\n       mf-broker-import activity-statement verify MANIFEST\n       mf-broker-import activity-statement prior-lots POSITIONS\n       mf-broker-import reference composition INPUT PROVIDER\n\nUse - as INPUT to read reference bytes or check/derive Flex XML on standard input.";

fn input(name: &str) -> Result<Vec<u8>> {
    if name == "-" {
        let mut bytes = Vec::new();
        io::stdin().read_to_end(&mut bytes)?;
        Ok(bytes)
    } else {
        fs::read(name).with_context(|| format!("reading {name}"))
    }
}

fn reference_input(name: &str) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let bound = reference::MAX_BYTES as u64 + 1;
    if name == "-" {
        io::stdin().lock().take(bound).read_to_end(&mut bytes)?;
    } else {
        fs::File::open(name)
            .with_context(|| format!("reading {name}"))?
            .take(bound)
            .read_to_end(&mut bytes)?;
    }
    ensure!(
        bytes.len() <= reference::MAX_BYTES,
        "provider holdings file exceeds 32 MiB"
    );
    Ok(bytes)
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
        ["portfolio", positions, realized, evidence] => {
            serde_json::to_value(portfolio::load_with_evidence(
                Path::new(positions),
                Path::new(realized),
                Some(Path::new(evidence)),
            )?)?
        }
        ["market", operation, "-"] => market::read(operation, io::stdin().lock())?,
        ["valuation", operation, "-"] => valuation::read(operation, io::stdin().lock())?,
        ["activity-statement", "write", source, previous, output] => {
            json!({"manifest": activity_statement::write_bundle(
                Path::new(source), Path::new(previous), Path::new(output),
            )?})
        }
        ["activity-statement", "verify", manifest] => {
            activity_statement::verify_bundle(Path::new(manifest))?
        }
        ["activity-statement", "prior-lots", positions] => {
            let bytes = fs::read(positions).with_context(|| format!("reading {positions}"))?;
            serde_json::to_value(activity_statement::previous_lots(&bytes)?)?
        }
        ["activity", realized] => {
            serde_json::to_value(portfolio::verify_activity(Path::new(realized))?)?
        }
        ["reference", "composition", source, provider] => {
            composition_source::parse(provider, &reference_input(source)?)?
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

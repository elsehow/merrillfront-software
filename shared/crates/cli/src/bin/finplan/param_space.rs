use clap::Parser;

use super::registry;

#[derive(Parser, Debug)]
pub struct ParamSpaceArgs {
    #[arg(long)]
    pub strategy: String,
}

pub fn run(args: ParamSpaceArgs) -> anyhow::Result<()> {
    let entry = registry::STRATEGIES
        .iter()
        .find(|e| e.name == args.strategy.as_str())
        .ok_or_else(|| {
            let known: Vec<&str> = registry::STRATEGIES.iter().map(|e| e.name).collect();
            anyhow::anyhow!(
                "unknown strategy {:?}; known: {}",
                args.strategy,
                known.join(", ")
            )
        })?;
    registry::ensure_not_deprecated(entry)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&(entry.parameter_space)())?
    );
    Ok(())
}

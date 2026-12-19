//! `finplan` CLI binary.

mod composition;

use clap::{Parser, Subcommand};

#[derive(Parser)]
#[command(name = "finplan", about = "merrillfront CLI", version)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Identify the compiled data profile without reading any household files.
    RuntimeInfo,
    /// Project portfolio company drift against a frozen target fund; no scoring or trades.
    CompositionProject(composition::CompositionArgs),
    /// Compile an explicitly conditional physical-stock analysis scenario (demo only).
    CompositionScenario(composition::CompositionArgs),
    /// Structured findings; never waives admission or execution gates.
    RebalanceWarnings(composition::CompositionArgs),
    /// Compile company-drift constraints for the existing lot optimizer.
    CompositionOptimizer(composition::CompositionArgs),
    /// Reproject emitted trades against frozen company targets.
    CompositionReview(composition::CompositionArgs),
    /// Canonical asset classes for proposed securities, including new purchases.
    ClassifySecurities {
        #[arg(required = true)]
        symbols: Vec<String>,
    },
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::RuntimeInfo => {
            println!(
                "{}",
                serde_json::json!({
                    "schema_version":1,
                    "market_data_profile":market::DATA_PROFILE,
                    "synthetic_data":market::SYNTHETIC_DATA,
                    "synthetic_housing_data":home_cost::SYNTHETIC_DATA,
                    "disability_termination_profile": if market::SYNTHETIC_DATA {
                        "invented-development-termination-v1"
                    } else {
                        "external-actuarial-table"
                    },
                    "reference_cad_usd":domain::currency::REFERENCE_CAD_USD.to_string()
                })
            );
            Ok(())
        }
        Commands::CompositionProject(args) => composition::run(args),
        Commands::CompositionScenario(args) => composition::scenario(args),
        Commands::RebalanceWarnings(args) => composition::warnings(args),
        Commands::CompositionOptimizer(args) => composition::optimizer(args),
        Commands::CompositionReview(args) => composition::review(args),
        Commands::ClassifySecurities { symbols } => {
            let classes: std::collections::BTreeMap<_, _> = symbols
                .into_iter()
                .map(|s| {
                    let class = domain::asset_class::AssetClass::classify_symbol(
                        &domain::symbol::Symbol::new(&s),
                    );
                    (s, class)
                })
                .collect();
            println!("{}", serde_json::to_string(&classes)?);
            Ok(())
        }
    }
}

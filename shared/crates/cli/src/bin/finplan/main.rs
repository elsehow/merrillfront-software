//! `finplan` CLI binary.

mod acquisition_history;
mod composition;
mod describe_plan;
mod market_inputs;
#[path = "score/opening_trades.rs"]
pub(crate) mod opening_trades;
mod plan_view;
mod score;
mod score_provenance;
mod tpaw_preview;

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
    /// Export the compiled calibration for a reproducible offline study.
    ExportCalibration,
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
    /// Invented-only bounded equity reallocation exercise; no lots, taxes, costs or execution.
    CompositionPaper(composition::CompositionArgs),
    /// Dry-run supplied baskets on native books; no futures, orders or writes.
    Pretrade(score::pretrade::Args),
    /// Join reported executions to surviving positions; no tax eligibility claim.
    ReconcileAcquisitions(acquisition_history::Args),
    /// Validate dated fund inputs and account routes without generating futures.
    MarketInputs(market_inputs::Args),
    /// Fast, explicitly approximate TPAW comparisons across life plans.
    TpawPreview(tpaw_preview::PreviewArgs),
    /// Emit plan-derived aggregates (horizon, essentials, flex) for BO ref-point.
    DescribePlan(describe_plan::DescribePlanArgs),
    /// Emit the materialized priority ladder (ADR 0077)
    /// (essentials floor + flex goals in priority order, housing + children
    /// materialized) + uncertainty facets as JSON.
    PlanView(plan_view::PlanViewArgs),
    /// Canonical asset classes for proposed securities, including new purchases.
    ClassifySecurities {
        #[arg(required = true)]
        symbols: Vec<String>,
    },
}

/// Commands that read no embedded market or housing history: runtime identity,
/// security classification, and the composition/rebalance commands, which work
/// only on supplied holdings and fund files. A synthetic-data build may serve
/// them outside demo mode; every simulation, projection and recommendation
/// command still requires MERRILLFRONT_MODE=demo in such a build.
fn independent_of_embedded_data(command: &Commands) -> bool {
    matches!(
        command,
        Commands::RuntimeInfo
            | Commands::ClassifySecurities { .. }
            | Commands::CompositionProject(_)
            | Commands::CompositionScenario(_)
            | Commands::RebalanceWarnings(_)
            | Commands::CompositionOptimizer(_)
            | Commands::CompositionReview(_)
            | Commands::CompositionPaper(_)
    )
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    if !independent_of_embedded_data(&cli.command)
        && (market::SYNTHETIC_DATA || home_cost::SYNTHETIC_DATA)
    {
        anyhow::ensure!(
            domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
            "Synthetic-data executable requires MERRILLFRONT_MODE=demo; it cannot serve private recommendations"
        );
    }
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
        Commands::ExportCalibration => {
            print!("{}", market::calibration::EMBEDDED_TOML);
            Ok(())
        }
        Commands::Pretrade(args) => score::pretrade::run(args),
        Commands::CompositionProject(args) => composition::run(args),
        Commands::CompositionScenario(args) => composition::scenario(args),
        Commands::RebalanceWarnings(args) => composition::warnings(args),
        Commands::CompositionOptimizer(args) => composition::optimizer(args),
        Commands::CompositionReview(args) => composition::review(args),
        Commands::CompositionPaper(args) => composition::paper(args),
        Commands::ReconcileAcquisitions(args) => acquisition_history::run(args),
        Commands::MarketInputs(args) => market_inputs::run(args),
        Commands::TpawPreview(args) => tpaw_preview::run(args),
        Commands::DescribePlan(args) => describe_plan::run(args),
        Commands::PlanView(args) => plan_view::run(args),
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

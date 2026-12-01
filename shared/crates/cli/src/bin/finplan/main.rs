//! `finplan` CLI binary. v1.0 ships one subcommand: `score`.

mod acquisition_history;
mod afford;
mod capacity;
mod composition;
mod describe_plan;
mod expand_uncertainty;
mod funded_ratio;
mod goal_compare;
mod goal_diff;
mod goal_price;
mod goal_rank;
mod housing_staleness;
mod market_inputs;
#[path = "score/opening_trades.rs"]
pub(crate) mod opening_trades;
mod param_space;
mod plan_fingerprint;
mod plan_view;
mod registry;
mod robust_equity;
mod score;
mod score_csv;
mod score_provenance;
mod spending_review;
mod stats;
mod tax_inputs;
mod tpaw_preview;
mod trade_compare;
mod trade_recommend;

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
    /// Stress assumed drift error bounds; these are not measured confidence intervals.
    CompositionSensitivity(composition::CompositionArgs),
    CompositionBasketDiagnostic(composition::CompositionArgs),
    /// Structured findings; never waives admission or execution gates.
    RebalanceWarnings(composition::CompositionArgs),
    /// Compile company-drift constraints for the existing lot optimizer.
    CompositionOptimizer(composition::CompositionArgs),
    /// Reproject emitted trades against frozen company targets.
    CompositionReview(composition::CompositionArgs),
    /// Invented-only bounded equity reallocation exercise; no lots, taxes, costs or execution.
    CompositionPaper(composition::CompositionArgs),
    /// Bind supplied opening accounting evidence to scenarios with identical custody.
    PrepareAccounting(score::custody_source::prepare::Args),
    /// Join reported executions to surviving positions; no tax eligibility claim.
    ReconcileAcquisitions(acquisition_history::Args),
    /// Validate dated fund inputs and account routes without generating futures.
    MarketInputs(market_inputs::Args),
    /// Fast, explicitly approximate TPAW comparisons across life plans.
    TpawPreview(tpaw_preview::PreviewArgs),
    /// Compare planned spending cuts from complete, verified score/trace runs.
    SpendingReview(spending_review::SpendingReviewArgs),
    /// Joint allocation and recurring spending evidence for the One Tool view.
    Capacity(capacity::CapacityArgs),
    /// The affordability grid the web front door reads (tk sv3h0y): reduce one
    /// swept cell, or aggregate reduced cells into `grid_afford.json`.
    Afford(afford::AffordArgs),
    /// Score one trial against a plan; emit PolicyScore JSON to stdout.
    Score(Box<score::ScoreArgs>),
    /// Emit plan-derived aggregates (horizon, essentials, flex) for BO ref-point.
    DescribePlan(describe_plan::DescribePlanArgs),
    /// Print the ParameterSpace for a named strategy as JSON.
    ParamSpace(param_space::ParamSpaceArgs),
    /// ADR 0076 enumerate-and-rank reducer: leximin co-optimal cluster over
    /// candidate goal scorecards (from retained per-path scores; no BO).
    GoalRank(goal_rank::GoalRankArgs),
    /// Signed cash-compensation bounds using existing household priorities.
    GoalPrice(goal_price::GoalPriceArgs),
    /// Validate executable proposals and reduce native household evidence to one recommendation.
    TradeRecommend(trade_recommend::Args),
    /// Compare audited outcomes with a goal profile or the legacy resource objective.
    TradeCompare(trade_compare::Args),
    /// Compare retained paired futures using an explicit goal-utility profile.
    GoalCompare(goal_compare::Args),
    /// ADR 0088 two-plan diff: JND-normalized, CRN-paired per-goal delta over
    /// two candidates' retained per-path scores (ASCII chart; `--compact` → JSON).
    GoalDiff(goal_diff::GoalDiffArgs),
    /// ADR 0099 expander: materialize a plan's `uncertainty:` block into the
    /// base × {alternatives} ensemble of single-valued instances + ensemble.json.
    ExpandUncertainty(expand_uncertainty::ExpandUncertaintyArgs),
    /// ADR 0099 reducer: from a base plan's declared uncertainty + per-corner
    /// scorecards, select today's robust t0 equity `E*` + cost-of-uncertainty.
    RobustEquity(robust_equity::RobustEquityArgs),
    /// ADR 0108 §4 plan identity: print the plan's fingerprint (canonicalized
    /// YAML + referenced input files) as JSON — the hash `run.json` is stamped
    /// with and the webserver's drift check compares against.
    PlanFingerprint(plan_fingerprint::PlanFingerprintArgs),
    /// Plan Viewer read-model (ADR 0077): emit the materialized priority ladder
    /// (essentials floor + flex goals in leximin order, housing + children
    /// materialized) + uncertainty facets as JSON.
    PlanView(plan_view::PlanViewArgs),
    /// Canonical asset classes for proposed securities, including new purchases.
    ClassifySecurities {
        #[arg(required = true)]
        symbols: Vec<String>,
    },
    /// Housing data-freshness gate: exit non-zero when the embedded snapshot /
    /// whole-house listings vintages exceed their declared max age (pipeline
    /// scripts refuse expensive runs on stale prices; SKIP_STALENESS=1 overrides).
    HousingStaleness(housing_staleness::HousingStalenessArgs),
    /// ADR 0125 deterministic funded-ratio SCREEN ahead of the MC essentials
    /// gate: PV(wealth + net-of-tax income) vs PV(essentials + purchase
    /// outlays) on the safe real curve; `dead`/`safe` skip the 2000p cell,
    /// `near` still runs it. Milliseconds per cell.
    FundedRatio(funded_ratio::FundedRatioArgs),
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
            | Commands::CompositionSensitivity(_)
            | Commands::CompositionBasketDiagnostic(_)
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
        Commands::PrepareAccounting(args) => score::custody_source::prepare::run(args),
        Commands::CompositionProject(args) => composition::run(args),
        Commands::CompositionScenario(args) => composition::scenario(args),
        Commands::CompositionSensitivity(args) => composition::sensitivity(args),
        Commands::CompositionBasketDiagnostic(args) => composition::basket(args),
        Commands::RebalanceWarnings(args) => composition::warnings(args),
        Commands::CompositionOptimizer(args) => composition::optimizer(args),
        Commands::CompositionReview(args) => composition::review(args),
        Commands::CompositionPaper(args) => composition::paper(args),
        Commands::ReconcileAcquisitions(args) => acquisition_history::run(args),
        Commands::MarketInputs(args) => market_inputs::run(args),
        Commands::TpawPreview(args) => tpaw_preview::run(args),
        Commands::SpendingReview(args) => spending_review::run(args),
        Commands::Capacity(args) => capacity::run(args),
        Commands::Afford(args) => afford::run(args),
        Commands::Score(args) => score::run(*args),
        Commands::DescribePlan(args) => describe_plan::run(args),
        Commands::ParamSpace(args) => param_space::run(args),
        Commands::GoalRank(args) => goal_rank::run(args),
        Commands::GoalDiff(args) => goal_diff::run(args),
        Commands::GoalPrice(args) => goal_price::run(args),
        Commands::TradeRecommend(args) => trade_recommend::run(args),
        Commands::TradeCompare(args) => trade_compare::run(args),
        Commands::GoalCompare(args) => goal_compare::run(args),
        Commands::ExpandUncertainty(args) => expand_uncertainty::run(args),
        Commands::RobustEquity(args) => robust_equity::run(args),
        Commands::PlanFingerprint(args) => plan_fingerprint::run(args),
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
        Commands::HousingStaleness(args) => housing_staleness::run(args),
        Commands::FundedRatio(args) => funded_ratio::run(args),
    }
}

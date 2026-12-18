//! One bound nominal policy for native simulation and independent extraction.
//! No sampler, tax formula, or alternative household model lives here.
use super::args::{FxRisk, ScoreArgs, TaxMode, TrialJson};
use anyhow::{Result, ensure};
use strategy::conditional_plan::native::{NativeAccounting, NativeSpec};
use tax_optimize::nominal_report::{NominalPathReport, NominalReportPolicy};

#[derive(Default, serde::Serialize)]
pub(super) struct AnnualTaxSummary {
    paired_path_years: usize,
    compatibility_path_years: std::collections::BTreeMap<String, usize>,
}

impl AnnualTaxSummary {
    fn record(&mut self, report: &NominalPathReport) {
        for year in &report.years {
            if year.assessed.native_taxes().is_some() {
                self.paired_path_years += 1;
            } else if let Some(reason) = year.assessed.compatibility_reason() {
                *self
                    .compatibility_path_years
                    .entry(reason.to_owned())
                    .or_default() += 1;
            }
        }
    }

    fn merge(&mut self, other: Self) {
        self.paired_path_years += other.paired_path_years;
        for (reason, count) in other.compatibility_path_years {
            *self.compatibility_path_years.entry(reason).or_default() += count;
        }
    }
}

pub(crate) fn policy(
    trial: &TrialJson,
    args: &ScoreArgs,
    start: domain::time::Timestamp,
) -> Result<Option<NativeAccounting>> {
    if trial.strategy != "conditional-plan" {
        return Ok(None);
    }
    let spec: NativeSpec = serde_json::from_value(trial.params.clone())?;
    let market = super::run::resolve_market_spec(args);
    if spec.market_forecast.is_some() || spec.dated_market_forecast.is_some() {
        ensure!(
            args.equity_real_drift.is_none(),
            "native market forecast differs from simulation; export a policy for the selected market before evaluation"
        );
        // Also validate on zero-world admission, before any study futures exist.
        strategy::conditional_plan::native::PreparedNative::for_market(spec.clone(), &market)?;
    }
    let Some(policy) = spec.accounting else {
        return Ok(None);
    };
    policy.validate(start)?;
    ensure!(
        !matches!(args.sequencer, None | Some(TaxMode::Off)),
        "native nominal accounting requires tax settlement"
    );
    ensure!(
        matches!(args.fx_risk, Some(FxRisk::On)),
        "native nominal accounting requires source-date actual tax FX on the shared global calendar"
    );
    use sim::global_developed::{global_developed_columns, global_developed_columns_with_housing};
    let columns = match market {
        sim::MarketSpec::Dated { deck, .. } => deck.columns().to_vec(),
        sim::MarketSpec::GlobalDeveloped {
            equity, safe_asset, ..
        } => global_developed_columns(equity, safe_asset),
        sim::MarketSpec::GlobalDevelopedWithHousing {
            equity, safe_asset, ..
        } => global_developed_columns_with_housing(equity, safe_asset),
        _ => anyhow::bail!(
            "native local-currency accounting requires a complete shared global market calendar"
        ),
    };
    // Validate the same historical support as the live anchored sampler during
    // zero-world admission, including the observation preceding each FX change.
    sim::market_forecast::opening_columns(&columns).map_err(anyhow::Error::msg)?;
    for name in [
        sim::inflation::US_CONTRACT,
        sim::inflation::CA_CONTRACT,
        "SYNTH_CADUSD",
    ] {
        ensure!(
            columns.iter().any(
                |c| matches!(c, sim::Column::Sampled { symbol, .. } if symbol.as_str() == name)
            ),
            "native currency calendar is missing {name}"
        );
    }
    if spec
        .housing
        .as_ref()
        .is_some_and(|h| !h.contracts.is_empty())
        || spec
            .shared
            .iter()
            .any(|s| s.housing.as_ref().is_some_and(|h| !h.contracts.is_empty()))
    {
        for name in [
            sim::global_developed::CA_NOMINAL_GOVERNMENT_RATE,
            "SYNTH_HOUSE_CAPGAIN",
        ] {
            ensure!(
                columns.iter().any(
                    |c| matches!(c, sim::Column::Sampled { symbol, .. } if symbol.as_str() == name)
                ),
                "native housing calendar is missing {name}"
            );
        }
    }
    Ok(Some(policy))
}

/// Every extraction mode validates the same completed source accounting, even
/// if that caller only wants goals, traces or spending. A failed reconciliation
/// is an error, never a numeric zero or a publishable path, and so is a path
/// whose rewriter refused a year (`sim::Refused`).
#[allow(clippy::too_many_arguments)]
pub(super) fn run<C, St, R, MkR, X, T>(
    runner: &sim::MCRunner<C, St>,
    prior: &events::EventLog,
    seeds: &[u64],
    alpha: f64,
    make_rewriter: MkR,
    extract: X,
    policy: Option<&NominalReportPolicy>,
) -> anyhow::Result<(scoring::Scored<T>, AnnualTaxSummary)>
where
    C: sim::SamplerChain + Sync,
    St: sim::Strategy + Sync,
    R: sim::ActionRewriter,
    MkR: Fn() -> R + Sync,
    X: Fn(&sim::runner::PathResult, Option<&NominalPathReport>) -> T + Sync,
    T: Send,
{
    let (policy_score, per_path, extracted) = scoring::run_experiment_with_rewriter(
        runner,
        prior,
        seeds,
        alpha,
        make_rewriter,
        |result| {
            let report = policy
                .map(|p| {
                    tax_optimize::nominal_report::replay_modeled(result, p).map_err(|e| {
                        anyhow::anyhow!(
                            "native completed-path accounting reconciliation failed: {e}"
                        )
                    })
                })
                .transpose()?;
            let mut summary = AnnualTaxSummary::default();
            if let Some(report) = &report {
                summary.record(report);
            }
            Ok::<_, anyhow::Error>((extract(result, report.as_ref()), summary))
        },
    )?;
    let mut summary = AnnualTaxSummary::default();
    let extracted = extracted
        .into_iter()
        .map(|row| {
            let (item, path_summary) = row?;
            summary.merge(path_summary);
            Ok(item)
        })
        .collect::<anyhow::Result<Vec<T>>>()?;
    Ok(((policy_score, per_path, extracted), summary))
}

pub(super) fn assessed_totals(report: &NominalPathReport) -> (f64, f64, f64) {
    report
        .years
        .iter()
        .fold((0., 0., 0.), |(us, ca, ftc), year| {
            let assessed = year.assessed_real_usd();
            (
                us + assessed.us_paid.to_f64_lossy(),
                ca + assessed.ca_paid.to_f64_lossy(),
                ftc + assessed.ftc.to_f64_lossy(),
            )
        })
}

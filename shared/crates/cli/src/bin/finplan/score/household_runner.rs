//! Shared native account/tax/runner assembly. The caller supplies the world
//! and opening log; reference construction must supply the adopted log before
//! proposed trades, while candidate scoring supplies the intervened log.
//! No world generation, alternative tax model or spending policy lives here.
use super::args::{FxRisk, ScoreArgs, SequencerKind, TrialJson};
use anyhow::Context;
use domain::{
    AccountType,
    id::{AccountId, MemberId},
    time::Timestamp,
};
use events::EventLog;
use sim::runner::checkpoint::{CheckpointRewriter, ErasedRewriter};
use sim::{MCRunner, Strategy, strategy::StrategySeams};
use std::collections::BTreeMap;
use tax::ca::CaLossCarryforward;
use tax_optimize::sequencing::{ProportionalSequencer, TaxAwareSequencer};
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

type PersistableRewriter = Box<dyn CheckpointRewriter<Archive = serde_json::Value>>;

mod checkpoint_sources;

/// Scores consume live custody, tax journals and cashflow observations.
/// Keep the existing conditional-plan log for all its outputs. Other
/// strategies retain the full audit trail when producing diagnostics.
/// The same decision is recorded in the run manifest.
pub(super) fn uses_compact_trade_log(strategy: &str, args: &ScoreArgs) -> bool {
    strategy == "conditional-plan"
        || (args.accounting_csv.is_none()
            && args.trace_csv.is_none()
            && args.per_path_csv.is_none()
            && !args.emit_monthly_profile
            && args.emit_spending_null.is_none())
}

/// Zero-world admission and scoring initialize the same source-bound state.
pub(crate) fn opening_state(
    log: &EventLog,
    args: &ScoreArgs,
    accounting: Option<strategy::conditional_plan::native::NativeAccounting>,
    start: Option<domain::time::Date>,
) -> anyhow::Result<sim::PortfolioState> {
    if let Some(openings) = &args.pooled_openings {
        let policy =
            accounting.context("pooled custody requires conditional nominal accounting")?;
        let reserve = openings.executed().cash_reserve;
        anyhow::ensure!(
            args.cash_buffer_target.unwrap_or(0.) == reserve.map_or(0., |r| r.target_real_usd)
                && (reserve.is_none()
                    || args.cash_buffer_currency == domain::currency::CurrencyFacet::Usd),
            "pooled cash reserve differs from the bound continuation policy"
        );
        use rust_decimal::prelude::ToPrimitive;
        anyhow::ensure!(
            openings.executed().valuation.cad_to_usd().to_f64()
                == Some(policy.currency.initial_cad_to_usd),
            "pooled opening FX differs from conditional accounting"
        );
        anyhow::ensure!(
            args.purchase_policies.is_empty()
                || args.purchase_policies == openings.executed().purchase_policies,
            "runner purchase policy differs from pooled continuation"
        );
    }
    // A custody opening's costs are the proved books'.
    sim::opening_sales::initial_state_routed(
        log,
        start,
        args.pooled_openings.as_ref().map(|p| p.executed().clone()),
        &args.fund_routes,
    )
    .context("building tax-aware state from opening source")
}

pub(crate) struct Setup<'a> {
    plan_log: &'a EventLog,
    args: &'a ScoreArgs,
    trial: TrialJson,
    pub account_types: BTreeMap<AccountId, AccountType>,
    pub withholding: BTreeMap<i32, f64>,
    pub withholding_compatibility: BTreeMap<i32, String>,
    pub tax_fx_pinned: bool,
    kind: SequencerKind,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    pub accounting: Option<strategy::conditional_plan::native::NativeAccounting>,
    rewriter_policy: TaxRewriterPolicy,
}
impl<'a> Setup<'a> {
    pub(super) fn annual_tax_policy(
        &self,
        results: &super::conditional_accounting::AnnualTaxSummary,
    ) -> serde_json::Value {
        serde_json::json!({
            "mode": "native_preferred",
            "foreign_tax_credit": "modeled_payment_spot",
            "withholding": "modeled_household_set_aside",
            "withholding_compatibility": self.withholding_compatibility,
            "path_years": results,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new<St: Strategy>(
        strategy: &St,
        kind: SequencerKind,
        start: Timestamp,
        plan_log: &'a EventLog,
        trial: &TrialJson,
        args: &'a ScoreArgs,
        ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
        us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    ) -> anyhow::Result<Self> {
        let accounting = super::conditional_accounting::policy(trial, args, start)?;
        let account_types = project_account_types(plan_log)?;
        let tax_fx_pinned = matches!(
            args.fx_risk.expect("hazard toggle resolved in run()"),
            FxRisk::SpendingOnly
        );
        let sources = strategy.forecast_sources();
        // Fixed from the common opening forecast; settlement charges the
        // actual liability of each realized life.
        let opening_log = sources.as_ref().map_or(plan_log, |s| s.opening_log());
        let (withholding, withholding_compatibility) = match accounting {
            Some(policy) => build_modeled_withholding(opening_log, start, policy)?,
            None => (build_withholding_table(opening_log)?, BTreeMap::new()),
        };
        Ok(Self {
            plan_log,
            args,
            trial: trial.clone(),
            account_types,
            withholding,
            withholding_compatibility,
            tax_fx_pinned,
            kind,
            ca_loss_banks: ca_loss_banks.clone(),
            us_carryover,
            accounting,
            rewriter_policy: TaxRewriterPolicy {
                reserve_pre_fold_trades: trial.strategy == "fixed-plan-h",
                conditional_plan: trial.strategy == "conditional-plan",
                nominal_tables: accounting.map(|p| p.tax_tables),
                sources,
                recording: false,
            },
        })
    }

    pub fn rewriter_factory(&self) -> impl Fn() -> Box<dyn sim::ActionRewriter> + use<> {
        let factory = self
            .rewriter_factory_with_recording(false)
            .expect("ordinary runs do not require checkpoint sources");
        move || Box::new(factory()) as Box<dyn sim::ActionRewriter>
    }

    /// Same production stack, with optional annual-input recording for a
    /// durable native checkpoint. Recording does not change account routing,
    /// settlement, withholding, forecast sources or the closing authority.
    pub fn rewriter_factory_with_recording(
        &self,
        recording: bool,
    ) -> anyhow::Result<impl Fn() -> PersistableRewriter + use<>> {
        let sources = recording
            .then(|| checkpoint_sources::Sources::capture(self))
            .transpose()?;
        let mut policy = self.rewriter_policy.clone();
        policy.recording = recording;
        let factory = checkpoint_tax_rewriter_factory(
            self.kind,
            self.account_types.clone(),
            self.ca_loss_banks.clone(),
            self.us_carryover,
            self.tax_fx_pinned,
            self.withholding.clone(),
            policy,
        );
        Ok(move || match &sources {
            Some(sources) => Box::new(ErasedRewriter(checkpoint_sources::Rewriter::new(
                factory(),
                sources.clone(),
            ))),
            None => factory(),
        })
    }

    pub fn report_policy(&self) -> Option<tax_optimize::nominal_report::NominalReportPolicy> {
        self.accounting
            .map(|p| tax_optimize::nominal_report::NominalReportPolicy {
                table_index: p.tax_tables,
                withholding_rates: self.withholding.clone(),
                initial_ca_loss_banks: self.ca_loss_banks.clone(),
                initial_us_carryover: self.us_carryover,
                tax_fx_pinned: self.tax_fx_pinned,
            })
    }

    pub fn runner<C: sim::SamplerChain, St: Strategy + StrategySeams>(
        &self,
        chain: C,
        strategy: St,
        turns: &[Timestamp],
        snapshot_months: &[u32],
    ) -> anyhow::Result<MCRunner<C, St>> {
        let args = self.args;
        let plan_log = self.plan_log;
        let initial = opening_state(
            plan_log,
            args,
            self.accounting,
            turns.first().map(|t| t.date()),
        )?;
        let mut runner =
            MCRunner::with_strategy_and_portfolio(chain, strategy, turns.to_vec(), initial)
                .with_rebalance_policy(args.rebalance_band, args.rebalance_cadence_months)
                .with_withdrawal_sourcing(args.withdrawal_sourcing.into())
                .with_snapshot_months(snapshot_months.iter().copied())
                .with_withholding_rates(self.withholding.clone())
                .with_tax_fx_pinned(self.tax_fx_pinned);
        if args.pooled_openings.is_none() {
            runner = runner.with_cash_buffer(
                args.cash_buffer_target.unwrap_or(0.0),
                args.cash_buffer_currency,
            );
        }
        if let Some(policy) = self.accounting {
            runner = runner
                .with_currency_policy(policy.currency)
                .with_lot_selection(policy.lot_selection)
                .map_err(anyhow::Error::msg)?;
        }
        if args.pooled_openings.is_none() {
            runner = runner
                .with_purchase_policies(&args.purchase_policies)
                .map_err(anyhow::Error::msg)?;
        }
        if super::run::deck_emits_foreign_dividends(args) {
            runner = runner.with_foreign_dividend_emission();
        }
        if let Some(model) = &args.security_risk_model {
            runner = runner.with_security_risk(std::sync::Arc::clone(model));
        }
        if let Some(relief) = args.lot_relief {
            runner = runner
                .with_lot_selection(relief.into())
                .map_err(anyhow::Error::msg)?;
        }
        if let Some(books) = args.proved_books {
            // With a custody opening the state keeps its cost on these books
            // (`opening_state`).
            runner = books.apply(runner);
        }
        if uses_compact_trade_log(&self.trial.strategy, args) {
            runner = runner.with_compact_trade_log();
        }
        Ok(runner)
    }
}

type ModeledWithholding = (BTreeMap<i32, f64>, BTreeMap<i32, String>);

fn build_modeled_withholding(
    log: &EventLog,
    start: Timestamp,
    policy: strategy::conditional_plan::native::NativeAccounting,
) -> anyhow::Result<ModeledWithholding> {
    use cashflow::{
        CashflowEvent, CashflowState, CashflowView, PathDependenceFacet, TaxFacet, YearMonth,
        accounting::{AccountingValuation, CashflowValuation},
    };
    use domain::{
        currency::{Currency, ExchangeRate},
        time::Date,
    };
    use rust_decimal::Decimal;
    use tax::{TaxYear as ReturnYear, engine::native::Observation};

    let spot = Decimal::try_from(policy.currency.initial_cad_to_usd)?;
    let fx = ExchangeRate::new(spot, start);
    let opening_valuation = CashflowValuation::common_usd(
        AccountingValuation::new(Decimal::ONE, spot)
            .context("invalid modeled opening valuation")?,
    );
    let state = CashflowState::from_log(log);
    let view = CashflowView::new(&state);
    let mut observations: BTreeMap<i32, Vec<Observation>> = BTreeMap::new();
    let mut prices = BTreeMap::new();
    for (month, flows) in &view.schedule().by_month {
        prices.insert(*month, opening_valuation);
        for flow in flows.iter().filter(|flow| flow.is_earned_income()) {
            // A setup estimate uses the model's month bucket, its opening
            // price and spot throughout. It never uses an unobserved path.
            let at = Date::from_ymd(month.year(), month.month(), 1)?.max(start.date());
            let mut facets = flow.facets.clone();
            facets.path_dependence = PathDependenceFacet::Nominal;
            observations
                .entry(month.year())
                .or_default()
                .push(Observation {
                    event: CashflowEvent::IncomeObserved {
                        id: flow.source_event.to_string().into(),
                        category: "modeled_withholding".into(),
                        member: flow.member,
                        amount: flow.amount,
                        at,
                        facets,
                    },
                    usd_per_cad: Some(spot),
                });
        }
    }
    for env in log.iter() {
        if let Ok(CashflowEvent::TaxYearOpening {
            as_of,
            mut income,
            provenance,
            ..
        }) = cashflow::codec::decode(env)
        {
            income.retain(|entry| {
                matches!(
                    entry.facets.tax,
                    TaxFacet::EmploymentSalary | TaxFacet::SelfEmploymentNet
                )
            });
            if !income.is_empty() {
                observations
                    .entry(as_of.year())
                    .or_default()
                    .push(Observation {
                        event: CashflowEvent::TaxYearOpening {
                            as_of,
                            income,
                            provenance,
                            tax_paid_usd: Currency::zero(),
                            tax_paid_cad: BTreeMap::new(),
                        },
                        usd_per_cad: None,
                    });
            }
        }
    }
    let household = tax_optimize::household_from_log(log)?;
    let mut rates = BTreeMap::new();
    let mut compatibility = BTreeMap::new();
    for (year, rows) in observations {
        if year < start.year() {
            continue;
        }
        prices.insert(YearMonth::new(year, 1)?, opening_valuation);
        let indices = policy.tax_tables.index(year, &prices);
        let filing = tax_optimize::terminal::filing_on_log(log, year);
        let (rate, reason) = tax_optimize::withholding::modeled_earned_income_withholding_rate(
            &household,
            ReturnYear(year),
            &rows,
            fx,
            indices,
            filing,
        )?;
        if let Some(rate) = rate {
            rates.insert(year, rate);
        }
        if let Some(reason) = reason {
            compatibility.insert(year, reason);
        }
    }
    Ok((rates, compatibility))
}

/// Build the per-year earned-income withholding-rate table (ADR 0079; tk
/// `nqm89s`) from the plan's deterministic earned-income streams. Computed once
/// at pinned FX (path-independent) and shared by the runner's cashflow views
/// (which net income reads) and the settlement rewriter (which debits only the
/// investment-tax remainder). Empty when the plan has no earned income (a pure
/// retiree) — then nothing is withheld and behavior is byte-identical to
/// pre-0079. Only the tax-aware path builds this; frictionless runs never do.
pub(super) fn build_withholding_table(plan_log: &EventLog) -> anyhow::Result<BTreeMap<i32, f64>> {
    use cashflow::{CashflowState, CashflowView};
    use domain::currency::{CAD, Currency, USD};
    use tax_optimize::withholding::{EarnedObs, earned_income_withholding_rates};

    let state = CashflowState::from_log(plan_log);
    let view = CashflowView::new(&state);
    let pinned = tax::fx::pinned_cad_usd();
    // One observation per earned-income flow; the precompute's `observe`
    // accumulates same-(member, line) amounts into the annual return, so no
    // pre-aggregation is needed (and `TaxFacet` / `SocialInsuranceFacet` aren't
    // `Ord`, so they can't key a `BTreeMap` anyway).
    let mut obs_by_year: BTreeMap<i32, Vec<EarnedObs>> = BTreeMap::new();
    for (ym, flows) in view.schedule().by_month.iter() {
        for f in flows {
            if !f.is_earned_income() {
                continue;
            }
            // The schedule stores a flow's amount as its face value typed USD;
            // a CAD-tagged flow is the CAD face, converted to USD at the engine's
            // pinned reference (mirrors the projection's USD↔CAD seam).
            let usd = match f.facets.currency {
                cashflow::CurrencyFacet::Cad => {
                    tax::fx::cad_to_usd_at(Currency::<CAD>::new(f.amount.amount()), pinned).amount()
                }
                cashflow::CurrencyFacet::Usd => f.amount.amount(),
            };
            obs_by_year.entry(ym.year()).or_default().push(EarnedObs {
                member: f.member,
                amount_usd: Currency::<USD>::new(usd),
                tax: f.facets.tax,
                si: f.facets.social_insurance,
            });
        }
    }
    // The effective tax rate needs full-year earnings, while the cashflow view
    // applies it only to FUTURE income. Opening income is tax-only and never
    // enters the schedule above; include it explicitly in this rate estimate.
    for env in plan_log.iter() {
        if let Ok(cashflow::CashflowEvent::TaxYearOpening { as_of, income, .. }) =
            cashflow::codec::decode(env)
        {
            for entry in income {
                if matches!(
                    entry.facets.tax,
                    cashflow::TaxFacet::EmploymentSalary | cashflow::TaxFacet::SelfEmploymentNet
                ) {
                    obs_by_year
                        .entry(as_of.year())
                        .or_default()
                        .push(EarnedObs {
                            member: entry.member,
                            amount_usd: entry.usd,
                            tax: entry.facets.tax,
                            si: entry.facets.social_insurance,
                        });
                }
            }
        }
    }
    let household = tax_optimize::household_from_log(plan_log)?;
    Ok(earned_income_withholding_rates(&household, &obs_by_year)?)
}

/// The per-`AccountId` → `AccountType` lookup, projected from the plan log.
/// Both the sequencer and the settlement rewriter carry a clone.
fn project_account_types(plan_log: &EventLog) -> anyhow::Result<BTreeMap<AccountId, AccountType>> {
    let accounts = events::project(plan_log, &portfolio::AccountProjection, None)
        .context("projecting accounts for tax-aware sequencing")?;
    Ok(accounts
        .into_iter()
        .map(|(id, acct)| (id, acct.account_type))
        .collect())
}

#[derive(Clone, Default)]
pub(super) struct TaxRewriterPolicy {
    reserve_pre_fold_trades: bool,
    conditional_plan: bool,
    sources: Option<std::sync::Arc<sim::forecast_source::ForecastSources>>,
    nominal_tables: Option<tax::numeraire::AnnualOpeningTableIndex>,
    recording: bool,
}

/// Build the fresh-per-path rewriter factory for the tax-aware path (rewriters
/// are stateful `&mut`, folding per-turn across the path). Both kinds chain
/// `TaxSettlementRewriter` — both compute + pay tax; only the sequencer
/// differs. ONE factory builder shared by the scored run and the ADR 0080
/// expected-tax estimation pass, so the two chains can never drift.
///
/// 9zk.71: the debit rewriter settles PER MEMBER (the same per-member CA
/// assembly the report path uses) — seeded with the per-member CA loss banks,
/// not the old household-aggregate sentinel bank. nqt Task 5: the US §1212
/// carryover comes from household.yaml (`Copy`, so the move-closure captures
/// it).
pub(super) fn tax_rewriter_factory(
    kind: SequencerKind,
    account_types: BTreeMap<AccountId, AccountType>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    tax_fx_pinned: bool,
    withholding: BTreeMap<i32, f64>,
    policy: TaxRewriterPolicy,
) -> impl Fn() -> Box<dyn sim::ActionRewriter> {
    let factory = checkpoint_tax_rewriter_factory(
        kind,
        account_types,
        ca_loss_banks,
        us_carryover,
        tax_fx_pinned,
        withholding,
        policy,
    );
    move || Box::new(factory()) as Box<dyn sim::ActionRewriter>
}

fn checkpoint_tax_rewriter_factory(
    kind: SequencerKind,
    account_types: BTreeMap<AccountId, AccountType>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    tax_fx_pinned: bool,
    withholding: BTreeMap<i32, f64>,
    policy: TaxRewriterPolicy,
) -> impl Fn() -> PersistableRewriter {
    move || -> PersistableRewriter {
        let settlement = || match policy.nominal_tables {
            Some(index) => (if policy.recording {
                TaxSettlementRewriter::new_nominal_recording
            } else {
                TaxSettlementRewriter::new_nominal
            })(
                account_types.clone(),
                ca_loss_banks.clone(),
                us_carryover,
                index,
            )
            .with_modeled_native_tax()
            .expect("a fresh nominal scoring rewriter accepts modeled tax FX"),
            None => TaxSettlementRewriter::new(
                account_types.clone(),
                ca_loss_banks.clone(),
                us_carryover,
            ),
        };
        let inner: PersistableRewriter = match kind {
            SequencerKind::Proportional => Box::new(ErasedRewriter(ChainedRewriter::new(
                SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
                settlement()
                    .with_fx_pinned(tax_fx_pinned)
                    .with_withholding_rates(withholding.clone())
                    .with_forecast_sources(policy.sources.clone())
                    .with_tax_forecast(policy.conditional_plan)
                    .with_consumption_funding(policy.conditional_plan),
            ))),
            SequencerKind::TaxAware => Box::new(ErasedRewriter(ChainedRewriter::new(
                {
                    let sequencer = SequencerRewriter::new(
                        TaxAwareSequencer::new(account_types.clone()),
                        account_types.clone(),
                    );
                    if policy.reserve_pre_fold_trades {
                        sequencer.with_trade_reservations()
                    } else {
                        sequencer
                    }
                },
                settlement()
                    .with_fx_pinned(tax_fx_pinned)
                    .with_withholding_rates(withholding.clone())
                    .with_forecast_sources(policy.sources.clone())
                    .with_tax_forecast(policy.conditional_plan)
                    .with_consumption_funding(policy.conditional_plan),
            ))),
        };
        inner
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;
    use domain::{rate::ReturnRate, symbol::Symbol, time::Date};
    use serde_json::json;
    use sim::{BlockBootstrapSampler, Column, action::Action};
    use strategy::conditional_plan::native::{NativeSpec, PreparedNative};

    #[derive(Parser)]
    struct TestArgs {
        #[command(flatten)]
        score: ScoreArgs,
    }

    #[test]
    fn accounted_reference_uses_scoring_assembly_and_preserves_a_market_loss() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(
            &path,
            r#"
evaluation_date: 2026-01-01
tax: tax-aware
members: [{name: alice, birth_year: 1970, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, balance: 1000000}]
income: [{name: salary, member: alice, amount_per_yr: 120000, end_year: 2027}]
expenses:
  essential: [{name: rent, amount_per_yr: 60000, end_year: 2027}]
  flexible: [{name: travel, amount_per_yr: 24000, end_year: 2027}]
"#,
        )
        .unwrap();
        let loaded = plan_loader::load_plan(&path).unwrap();
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let turns: Vec<_> = (0..24)
            .map(|m| {
                Timestamp::from_date(Date::from_ymd(2026 + m / 12, (m % 12 + 1) as u32, 1).unwrap())
            })
            .collect();
        let mut args = TestArgs::parse_from([
            "test",
            "--plan",
            path.to_str().unwrap(),
            "--trial",
            "unused.json",
            "--sequencer",
            "tax-aware",
            "--fx_risk",
            "on",
            "--market_deck",
            "global-developed-with-housing",
            "--cash_buffer_target",
            "2000",
        ])
        .score;
        let spec: NativeSpec = serde_json::from_value(json!({
            "schema_version":2, "spending":"tpaw", "expected_wealth_usd":1000000.,
            "assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},
            "own":{"income":vec![10000.;24],"essential":vec![5000.;24],"flexible":vec![2000.;24]}, "shared":[],
            "accounting":{"schema_version":1,
                "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":1.002_f64.powi(12)-1.,"expected_ca_inflation_annual":1.0025_f64.powi(12)-1.},
                "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}
        })).unwrap();
        let trial = TrialJson {
            strategy: "conditional-plan".into(),
            params: serde_json::to_value(&spec).unwrap(),
            seeds: vec![42],
            tail_alpha: 0.1,
        };
        args.unemployment = Some(false);
        args.disability = Some(false);
        args.per_path_csv = Some(dir.path().join("unused.csv"));
        args.score_provenance = super::super::run::resolved_run_manifest(
            &args,
            std::slice::from_ref(&trial),
            &loaded.log,
            &plan_loader::load_plan_schema(&path).unwrap(),
        )
        .unwrap();
        let prepared = PreparedNative::new(spec).unwrap();
        let policy = || {
            prepared
                .policy(start)
                .unwrap()
                .with_observed_forecast(true)
                .unwrap()
        };
        let setup = Setup::new(
            &policy(),
            SequencerKind::TaxAware,
            start,
            &loaded.log,
            &trial,
            &args,
            &BTreeMap::new(),
            Default::default(),
        )
        .unwrap();
        assert!(setup.withholding.values().any(|rate| *rate > 0.));
        // Recording admission checks the real executable and resolved source
        // identities before any path is generated. Ordinary runs stay available.
        for pointer in [
            None,
            Some("/engine/executable_sha256"),
            Some("/household/plan_sha256"),
            Some("/decision/params"),
            Some("/futures/seed_digest"),
            Some("/binding/household_accounting"),
            Some("/compatibility/worlds"),
        ] {
            let mut changed = args.clone();
            match pointer {
                None => changed.score_provenance = None,
                Some(pointer) => {
                    *changed
                        .score_provenance
                        .as_mut()
                        .unwrap()
                        .pointer_mut(pointer)
                        .unwrap() = json!("wrong source");
                }
            }
            let changed_setup = Setup::new(
                &policy(),
                SequencerKind::TaxAware,
                start,
                &loaded.log,
                &trial,
                &changed,
                &BTreeMap::new(),
                Default::default(),
            )
            .unwrap();
            assert!(changed_setup.rewriter_factory_with_recording(true).is_err());
            assert!(changed_setup.rewriter_factory_with_recording(false).is_ok());
        }
        let make_rewriter = setup.rewriter_factory();
        // Synthetic constant columns isolate the policy/accounting seam. This
        // is neither a production reference calibration nor a study future.
        let world = |loss| {
            let columns = [
                ("SYNTH_STOCKS", if loss { -0.02 } else { 0.004 }),
                ("SYNTH_BONDS", 0.001),
                (sim::inflation::US_CONTRACT, 0.002),
                (sim::inflation::CA_CONTRACT, 0.0025),
                ("SYNTH_CADUSD", 1. / 0.73),
                ("SYNTH_BOND_INTEREST", 0.003),
                ("SYNTH_DIV_US_QUAL", 0.001),
                ("SYNTH_DIV_CA_ELIG", 0.),
                ("SYNTH_DIV_FGN_QUAL", 0.0004),
                ("SYNTH_DIV_FGN_ORD", 0.),
                ("SYNTH_DIV_WHT_QUAL", 0.00006),
                ("SYNTH_DIV_WHT_ORD", 0.),
            ]
            .into_iter()
            .map(|(name, value)| Column::Sampled {
                symbol: Symbol::new(name),
                series: vec![ReturnRate::new(rust_decimal::Decimal::try_from(value).unwrap()); 24],
            })
            .collect();
            BlockBootstrapSampler::from_columns(
                columns,
                12,
                0,
                start,
                events::SamplerId("reference-assembly-test".into()),
            )
        };
        let binding = "d".repeat(64);
        let capture = policy()
            .capture_accounted_reference(binding.clone())
            .unwrap();
        let runner = setup.runner(world(false), capture, &turns, &[]).unwrap();
        let (expected, state) = runner
            .run_path_with_rewriter_and_state(&loaded.log, 42, &mut make_rewriter())
            .unwrap();
        let reference = state.into_inner().into_accounted_reference().unwrap();
        assert_eq!(reference.financial_wealth().len(), 24);
        let report = setup.report_policy().unwrap();
        tax_optimize::nominal_report::replay_modeled(&expected, &report).unwrap();
        // Reuse the complete reconciled reference, not candidate wealth or a
        // scored future. Cloned score arguments share this invocation's cache.
        let cached = args
            .reference_cache
            .get_or_build(&binding, || {
                Ok((reference.clone(), json!({"input_sha256":binding})))
            })
            .unwrap();
        let again = args
            .clone()
            .reference_cache
            .get_or_build(&binding, || {
                anyhow::bail!("an already validated reference must not be reconstructed")
            })
            .unwrap();
        assert_eq!(
            serde_json::to_value(&cached.0).unwrap(),
            serde_json::to_value(&again.0).unwrap()
        );
        // Changed inputs cannot reuse it; failed or mismatched construction
        // cannot create a cache entry under a different binding.
        let changed = "e".repeat(64);
        assert!(
            args.reference_cache
                .get_or_build(&changed, || {
                    anyhow::bail!("changed reference must be constructed")
                })
                .is_err()
        );
        assert!(
            args.reference_cache
                .get_or_build(&changed, || Ok(cached.clone()))
                .is_err()
        );
        let isolated = super::super::conditional_reference::Cache::default();
        assert!(
            isolated
                .get_or_build(&binding, || {
                    anyhow::bail!("another invocation has no adopted reference")
                })
                .is_err()
        );
        let actions = |result: &sim::runner::PathResult| {
            result
                .log
                .iter()
                .filter_map(|e| sim::action::codec::decode(e).ok())
                .collect::<Vec<_>>()
        };
        let replay = policy()
            .with_accounted_reference(&binding, reference.clone())
            .unwrap();
        let runner = setup.runner(world(false), replay, &turns, &[]).unwrap();
        let same = runner
            .run_path_with_rewriter(&loaded.log, 42, &mut make_rewriter())
            .unwrap();
        let make_recording = setup.rewriter_factory_with_recording(true).unwrap();
        let mut recorded_tax = make_recording();
        let recorded = runner
            .run_path_with_rewriter(&loaded.log, 42, &mut recorded_tax)
            .unwrap();
        assert_eq!(
            same.log.iter().collect::<Vec<_>>(),
            recorded.log.iter().collect::<Vec<_>>()
        );
        // This legacy scalar fixture mints UUIDs for cash-buffer placeholder
        // lots on each execution. Normalize ONLY those non-custody identities;
        // keep every real account/lot, quantity, price and basis in the check.
        let comparable_accounts = |book: &sim::PortfolioState| {
            book.accounts()
                .map(|(id, account)| {
                    let mut account = account.clone();
                    if book
                        .cash_buffer()
                        .is_some_and(|buffer| buffer.account_id == *id)
                    {
                        for (i, lot) in account.bond.lots.iter_mut().enumerate() {
                            lot.id = domain::id::LotId::from_path_local(0, i as u64);
                        }
                    }
                    (*id, account)
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(
            comparable_accounts(&same.portfolio_state),
            comparable_accounts(&recorded.portfolio_state)
        );
        assert_eq!(
            same.portfolio_state.total_balance(),
            recorded.portfolio_state.total_balance()
        );
        assert_eq!(
            same.realized_price_level_by_month,
            recorded.realized_price_level_by_month
        );
        assert_eq!(same.currency, recorded.currency);
        tax_optimize::nominal_report::replay_modeled(&recorded, &report).unwrap();
        let context = sim::runner::checkpoint::Context {
            binding: &binding,
            seed: 42,
            last_turn: turns.last().copied(),
            previous_turn: turns.get(turns.len() - 2).copied(),
            terminated: false,
        };
        let saved: serde_json::Value = serde_json::from_slice(
            &serde_json::to_vec(&recorded_tax.capture(&context).unwrap()).unwrap(),
        )
        .unwrap();
        let undeclared_world = sim::runner::checkpoint::Context {
            seed: 43,
            ..context
        };
        assert!(recorded_tax.capture(&undeclared_world).is_err());
        let mut restored_tax = make_recording();
        assert_eq!(
            saved["state"][1]["configuration"],
            restored_tax.capture(&context).unwrap()["state"][1]["configuration"]
        );
        restored_tax
            .restore(&saved, &recorded.log, &context)
            .unwrap();
        assert_eq!(saved, restored_tax.capture(&context).unwrap());
        // Identical plan text recompiled into fresh envelope identities is not
        // the archived opening. Resume must restore the retained input log.
        let mut recompiled = EventLog::in_memory();
        for (i, event) in loaded.log.iter().enumerate() {
            let mut event = event.clone();
            if i == 0 {
                event.id = domain::id::EventId::new();
            }
            recompiled.append(event).unwrap();
        }
        let recompiled_setup = Setup::new(
            &policy(),
            SequencerKind::TaxAware,
            start,
            &recompiled,
            &trial,
            &args,
            &BTreeMap::new(),
            Default::default(),
        )
        .unwrap();
        let mut fresh = recompiled_setup
            .rewriter_factory_with_recording(true)
            .unwrap()();
        let before = fresh.capture(&context).unwrap();
        assert!(fresh.restore(&saved, &recorded.log, &context).is_err());
        assert_eq!(before, fresh.capture(&context).unwrap());
        for pointer in [
            "/state/0/configuration",
            "/state/1/schema_version",
            "/sources/compiled_opening_sha256",
            "/sources/runtime_inputs/params",
            "/sources/run_manifest/engine/executable_sha256",
            "/sources/run_manifest/compatibility/worlds",
        ] {
            let mut invalid = saved.clone();
            *invalid.pointer_mut(pointer).unwrap() = if pointer.ends_with("schema_version") {
                json!(999)
            } else {
                json!("changed routing")
            };
            let mut fresh = make_recording();
            let before = fresh.capture(&context).unwrap();
            assert!(fresh.restore(&invalid, &recorded.log, &context).is_err());
            assert_eq!(before, fresh.capture(&context).unwrap());
        }
        assert!(
            setup.rewriter_factory_with_recording(false).unwrap()()
                .capture(&context)
                .is_err()
        );
        // Each runner creates a new internal reserve-account UUID. Name only
        // that synthetic account consistently; keep every economic action,
        // real account identity and numeric attribution in the comparison.
        let comparable_actions = |result: &sim::runner::PathResult| {
            let buffer_id = result.portfolio_state.cash_buffer().unwrap().account_id;
            serde_json::to_string(&actions(result))
                .unwrap()
                .replace(&buffer_id.to_string(), "$runner_cash_reserve")
        };
        assert_eq!(comparable_actions(&expected), comparable_actions(&same));
        assert_eq!(
            expected.portfolio_state.total_balance(),
            same.portfolio_state.total_balance()
        );
        tax_optimize::nominal_report::replay_modeled(&same, &report).unwrap();
        let adopted = policy()
            .with_accounted_reference(&binding, reference)
            .unwrap();
        let runner = setup.runner(world(true), adopted, &turns, &[]).unwrap();
        let loss = runner
            .run_path_with_rewriter(&loaded.log, 42, &mut make_rewriter())
            .unwrap();
        tax_optimize::nominal_report::replay_modeled(&loss, &report).unwrap();
        let flexible = |result: &sim::runner::PathResult| {
            actions(result)
                .into_iter()
                .filter_map(|a| match a {
                    Action::Withdrawal(w) => Some(w.flexible.to_f64_lossy()),
                    _ => None,
                })
                .sum::<f64>()
        };
        assert!(
            flexible(&loss) < flexible(&same),
            "a realized loss must still affect spending relative to the adopted reference"
        );
        let mut changed_source = std::fs::read(&path).unwrap();
        changed_source.push(b'\n');
        std::fs::write(&path, changed_source).unwrap();
        assert!(setup.rewriter_factory_with_recording(true).is_err());
    }
    #[test]
    fn supplied_native_evidence_traverses_cli_zero_world_admission() {
        crate::opening_trades::tests::with_native_source_fixture(
            |loaded, req, mut source, path| {
                let n = sim::horizon::horizon_from_log(&loaded.compiled.log).len_months as usize;
                let root = path.parent().unwrap();
                let trial_path = root.join("trial.json");
                let request_path = root.join("request.json");
                let scores = root.join("scores.csv");
                let audit = root.join("audit");
                let cash = source
                    .opening
                    .usd_cash
                    .as_ref()
                    .unwrap()
                    .accounts()
                    .next()
                    .unwrap()
                    .0;
                source.opening.cash_reserve = Some(sim::opening_sales::BoundCashReserve {
                    account: cash,
                    target_real_usd: 3000.,
                    coverage: Default::default(),
                });
                let market = sim::market_forecast::GlobalForecast::household();
                let moments = market.opening_moments().unwrap();
                let currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
                    1. / req.cad_per_usd,
                    &market.columns(),
                )
                .unwrap();
                let trial = json!({"strategy":"conditional-plan","seeds":[23],"tail_alpha":0.1,
                "params":{"schema_version":2,"spending":"tpaw","expected_wealth_usd":22000.,"accounted_reference":true,
                "market_forecast":market,
                "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,"bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
                "own_source":{"path":path,"fingerprint":plan_loader::plan_fingerprint(&path).unwrap()},
                "own":{"income":vec![0.;n],"essential":vec![100.;n],"flexible":vec![50.;n]},"shared":[],
                "accounting":{"schema_version":1,
                    "currency":currency,
                    "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}}});
                std::fs::write(&trial_path, serde_json::to_vec(&trial).unwrap()).unwrap();
                std::fs::write(&request_path, serde_json::to_vec(&req).unwrap()).unwrap();
                let accounting = root.join("accounting.json");
                let evidence =
                    super::super::custody_source::tests::evidence(&loaded, &source, root);
                std::fs::write(&accounting, serde_json::to_vec(&evidence).unwrap()).unwrap();
                let args = TestArgs::parse_from([
                    "test",
                    "--plan",
                    path.to_str().unwrap(),
                    "--trial",
                    trial_path.to_str().unwrap(),
                    "--opening_trades",
                    request_path.to_str().unwrap(),
                    "--opening_accounting",
                    accounting.to_str().unwrap(),
                    "--opening_audit_dir",
                    audit.to_str().unwrap(),
                    "--offline_conditional_comparison",
                    "--validate_only",
                    "--per_path_csv",
                    scores.to_str().unwrap(),
                    "--sequencer",
                    "tax-aware",
                    "--fx_risk",
                    "on",
                    "--market_deck",
                    "global-developed-with-housing",
                    "--cash_buffer_target",
                    "3000",
                ])
                .score;
                let repeat = args.clone();
                super::super::run::run(args).unwrap();
                let read = |id: &str| -> serde_json::Value {
                    serde_json::from_slice(
                        &std::fs::read(audit.join(format!("validation.{id}.json"))).unwrap(),
                    )
                    .unwrap()
                };
                let held = read("hold");
                let traded = read(&req.candidates[0].id);
                // Fresh compilation must preserve the entire native admission,
                // including retained-reference and household input identities.
                super::super::run::run(repeat).unwrap();
                assert_eq!(read("hold"), held);
                assert_eq!(read(&req.candidates[0].id), traded);
                assert_eq!(
                    held["provenance"]["household"]["inputs_sha256"],
                    traded["provenance"]["household"]["inputs_sha256"]
                );
                let binding = &held["provenance"]["decision"]["opening_custody"]["adopted_sha256"];
                assert_eq!(binding.as_str().unwrap().len(), 64);
                for row in [&held, &traded] {
                    let custody = &row["provenance"]["decision"]["opening_custody"];
                    assert_eq!(&custody["adopted_sha256"], binding);
                    assert_eq!(
                        &row["accounted_reference"]["inputs"]["native_custody_sha256"],
                        binding
                    );
                    assert_eq!(
                        row["provenance"]["decision"]["opening_cash_minimum_usd"],
                        "2000"
                    );
                    let input = &row["provenance"]["household"]["opening_accounting"];
                    assert_eq!(input["sha256"].as_str().unwrap().len(), 64);
                    assert_eq!(input["independently_verified"], false);
                    assert_eq!(row["worlds_generated"], 0);
                    assert_eq!(row["accounted_reference"]["reference_worlds_generated"], 0);
                    assert_eq!(row["execution_authority"], false);
                }
                assert_ne!(
                    held["provenance"]["decision"]["opening_custody"]["executed_sha256"],
                    traded["provenance"]["decision"]["opening_custody"]["executed_sha256"]
                );

                assert!(!scores.exists());
                assert!(!root.join("scores.hold.csv").exists());
                assert!(
                    !root
                        .join(format!("scores.{}.csv", req.candidates[0].id))
                        .exists()
                );
            },
        );
    }

    #[test]
    fn conditional_runner_uses_paired_custody_and_shared_nominal_tax() {
        paired_custody_run(None);
    }

    #[test]
    fn conditional_runner_uses_the_same_bound_cash_reserve_in_both_arms() {
        paired_custody_run(Some(3000.));
    }

    fn paired_custody_run(reserve_target: Option<f64>) {
        use rust_decimal::{Decimal, prelude::FromPrimitive};
        crate::opening_trades::tests::with_paired_custody_fixture(
            |adopted_log, executed_log, pair, start| {
                let pair = if let Some(target_real_usd) = reserve_target {
                    let mut adopted = pair.adopted().clone();
                    let mut executed = pair.executed().clone();
                    let account = adopted
                        .usd_cash
                        .as_ref()
                        .unwrap()
                        .accounts()
                        .next()
                        .unwrap()
                        .0;
                    let reserve = sim::opening_sales::BoundCashReserve {
                        account,
                        target_real_usd,
                        coverage: Default::default(),
                    };
                    let before = adopted.binding_sha256().unwrap();
                    adopted.cash_reserve = Some(reserve);
                    assert_ne!(before, adopted.binding_sha256().unwrap());
                    assert!(
                        sim::opening_sales::PairedOpening::new(adopted.clone(), executed.clone())
                            .is_err()
                    );
                    executed.cash_reserve = Some(reserve);
                    sim::opening_sales::PairedOpening::new(adopted, executed).unwrap()
                } else {
                    pair
                };
                let mut args = TestArgs::parse_from([
                    "test",
                    "--plan",
                    "unused.yaml",
                    "--trial",
                    "unused.json",
                    "--sequencer",
                    "tax-aware",
                    "--fx_risk",
                    "on",
                    "--market_deck",
                    "global-developed-with-housing",
                    "--cash_buffer_target",
                    "0",
                ])
                .score;
                let spec: NativeSpec = serde_json::from_value(json!({
            "schema_version":2,"spending":"tpaw","expected_wealth_usd":22000.,
            "assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},
            "own":{"income":[0.,0.,0.],"essential":[100.,100.,100.],"flexible":[50.,50.,50.]},"shared":[],
            "accounting":{"schema_version":1,
                "currency":{"initial_cad_to_usd":1./1.5,"expected_us_inflation_annual":0.,"expected_ca_inflation_annual":0.},
                "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}
        })).unwrap();
                args.pooled_openings = Some(pair.clone());
                let accounting = spec.accounting;
                assert!(opening_state(executed_log, &args, None, Some(start.date())).is_err());
                assert!(opening_state(adopted_log, &args, accounting, Some(start.date())).is_err());
                args.cash_buffer_target = Some(2000.);
                assert!(
                    opening_state(executed_log, &args, accounting, Some(start.date())).is_err()
                );
                args.cash_buffer_target = Some(reserve_target.unwrap_or(0.));
                assert!(opening_state(executed_log, &args, accounting, Some(start.date())).is_ok());
                let trial = TrialJson {
                    strategy: "conditional-plan".into(),
                    params: serde_json::to_value(&spec).unwrap(),
                    seeds: vec![19],
                    tail_alpha: 0.1,
                };
                let prepared = PreparedNative::new(spec).unwrap();
                let turns: Vec<_> = [10, 11, 12]
                    .into_iter()
                    .map(|month| Timestamp::from_date(Date::from_ymd(2026, month, 5).unwrap()))
                    .collect();
                let losses = BTreeMap::new();
                // On the proved books, by default and as asked
                // (`--proved_books realize`), which keep the currency books
                // and the bound reserve.
                for (books, reference) in [None, Some(crate::score::args::ProvedBooks::Realize)]
                    .into_iter()
                    .flat_map(|books| [(books, true), (books, false)])
                {
                    args.proved_books = books;
                    args.pooled_openings = Some(if reference {
                        pair.for_reference()
                    } else {
                        pair.clone()
                    });
                    let opening_log = if reference { adopted_log } else { executed_log };
                    let policy = prepared
                        .policy(start)
                        .unwrap()
                        .with_observed_forecast(true)
                        .unwrap();
                    let setup = Setup::new(
                        &policy,
                        clap::ValueEnum::from_str("tax-aware", false).unwrap(),
                        start,
                        opening_log,
                        &trial,
                        &args,
                        &losses,
                        Default::default(),
                    )
                    .unwrap();
                    let columns = [
                        ("SYNTH_STOCKS", 0.),
                        ("SYNTH_BONDS", 0.),
                        (sim::inflation::US_CONTRACT, 0.),
                        (sim::inflation::CA_CONTRACT, 0.),
                        ("SYNTH_CADUSD", 1.5),
                        ("SYNTH_BOND_INTEREST", 0.),
                    ]
                    .into_iter()
                    .map(|(name, value)| sim::Column::Sampled {
                        symbol: Symbol::new(name),
                        series: vec![
                            domain::rate::ReturnRate::new(
                                Decimal::from_f64(value).unwrap()
                            );
                            3
                        ],
                    })
                    .collect();
                    let world = sim::BlockBootstrapSampler::from_columns(
                        columns,
                        2,
                        0,
                        start,
                        events::SamplerId("paired-custody-conditional-test".into()),
                    );
                    let runner = setup.runner(world, policy, &turns, &[]).unwrap();
                    let result = runner
                        .run_path_with_rewriter(opening_log, 19, &mut setup.rewriter_factory()())
                        .unwrap();
                    tax_optimize::nominal_report::replay_modeled(
                        &result,
                        &setup.report_policy().unwrap(),
                    )
                    .unwrap();
                    let initial = if reference { 22000. } else { 21990. };
                    assert!(result.portfolio_state.total_balance() < initial - 250.);
                    assert!(result.portfolio_state.usd_cash_book().is_some());
                    assert!(result.portfolio_state.proved_books_open());
                    assert_eq!(
                        result.portfolio_state.cash_buffer().map(|b| b.target),
                        reserve_target
                    );
                    if let Some(buffer) = result.portfolio_state.cash_buffer() {
                        assert!(
                            result
                                .portfolio_state
                                .usd_cash_book()
                                .unwrap()
                                .custody(buffer.account_id)
                                .is_ok()
                        );
                        assert!(
                            !result
                                .portfolio_state
                                .account(&buffer.account_id)
                                .unwrap()
                                .overlay_managed
                        );
                    }
                }
            },
        );
    }
}

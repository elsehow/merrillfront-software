//! Read-only, input-bound handoff from a prepared Plan study to native scoring.
//! No simulation, target selection, trade authorization or cache publication.
use super::*;
use strategy::conditional_plan::native::{
    NativeAccounting, NativeSourceRef, NativeSpec, NativeSpending, NativeStretch, PreparedNative,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExportRequest {
    #[serde(default)]
    market_inputs: Option<PathBuf>,
    #[serde(default)]
    lot_selection: Option<sim::lot_selection::LotSelection>,
    #[serde(default)]
    accounted_reference: bool,
    selected: Vec<String>,
    relative_risk_aversion: f64,
    #[serde(default)]
    spending: NativeSpending,
    #[serde(default)]
    chain: Vec<SharedStretch>,
}

/// Freeze the existing deck's unconditional inflation forecast alongside the
/// prepared household inputs. Later tax-table vintages require an explicit
/// opening index; never silently restart the 2026 tables at a future date.
pub(super) fn accounting(year: i32, fx: f64) -> Result<Option<NativeAccounting>> {
    if year != tax_optimize::settle::FROZEN_TAX_YEAR {
        return Ok(None);
    }
    let columns = sim::global_developed::global_developed_columns_with_housing(
        sim::global_developed::GlobalEquity::CapWeight,
        sim::global_developed::GlobalSafeAsset::NominalBill,
    );
    let currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(fx, &columns)
        .map_err(anyhow::Error::msg)?;
    Ok(Some(NativeAccounting {
        schema_version: 1,
        // Interim household continuation heuristic approved 2026-10-12.
        // Historical prepared references retain their own explicit policy.
        lot_selection: sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity,
        currency,
        tax_tables: tax::numeraire::AnnualOpeningTableIndex {
            bc_indexation: tax::numeraire::BcTableIndexation::Freeze2027Through2030,
            opening_year: year,
            opening_index: tax::numeraire::TableIndices::BASE,
        },
    }))
}

fn source(life: &Life) -> NativeSourceRef {
    NativeSourceRef {
        path: life.spec.plan.clone(),
        fingerprint: life.fingerprint.clone(),
    }
}
fn forecast(life: &Life) -> Forecast {
    Forecast {
        income: life.income.clone(),
        essential: life.essential.clone(),
        flexible: life.flexible.clone(),
    }
}
fn spec(
    bundle: &Bundle,
    life: &Life,
    request: &ExportRequest,
    inputs: Option<&crate::market_inputs::Resolved>,
) -> Result<NativeSpec> {
    ensure!(
        request.relative_risk_aversion.is_finite()
            && request.relative_risk_aversion > 0.
            && request.relative_risk_aversion <= 1000.,
        "invalid relative risk aversion"
    );
    let market = sim::market_forecast::GlobalForecast::household();
    let dated = inputs
        .map(|m| sim::market_forecast::DatedForecast::bind(&m.deck).map_err(anyhow::Error::msg))
        .transpose()?;
    let moments = match (inputs, &dated) {
        (Some(inputs), Some(forecast)) => forecast.opening_moments(&inputs.deck),
        _ => market.opening_moments(),
    }
    .map_err(anyhow::Error::msg)?;
    let mut accounting = bundle.native_accounting.context(
        "prepared native accounting is missing; prepare with an explicit supported tax-table vintage"
    )?;
    ensure!(
        accounting.tax_tables.opening_year == 2026,
        "current BC tax-table policy requires the supported 2026 opening vintage"
    );
    accounting.tax_tables.bc_indexation = tax::numeraire::BcTableIndexation::Freeze2027Through2030;
    if let Some(selection) = request.lot_selection {
        accounting.lot_selection = selection;
    }
    let columns = inputs.map_or_else(|| market.columns(), |inputs| inputs.deck.columns().to_vec());
    accounting.currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
        accounting.currency.initial_cad_to_usd,
        &columns,
    )
    .map_err(anyhow::Error::msg)?;
    let assumptions = Assumptions {
        gamma: request.relative_risk_aversion as f32,
        stock_monthly: moments.stock_monthly,
        bond_monthly: moments.bond_monthly,
        stock_annual_log_variance: moments.stock_annual_log_variance,
    };
    // Validate with the same chain compiler used by the fast study; never use
    // the incumbent's downstream chain for a different candidate allocation.
    let sources = shared_sources(
        bundle,
        &request.chain,
        assumptions.gamma,
        assumptions.stock_monthly,
        assumptions.bond_monthly,
        assumptions.stock_annual_log_variance,
    )?;
    for input in std::iter::once(life).chain(sources.iter().map(|s| s.0)) {
        ensure!(
            input.account_continuation == life.account_continuation,
            "conditional sources must share account continuation rules"
        );
        ensure!(
            input.spec.home == "rent" || !input.housing_inputs.is_empty(),
            "native handoff requires the prepared discrete owner catalogue"
        );
        ensure!(
            input.housing_inputs.is_empty() == input.native_housing.is_none(),
            "prepared housing contracts are missing; prepare the study again"
        );
        if let Some(h) = &input.native_housing {
            ensure!(
                h.phases == input.housing_inputs,
                "native housing catalogue differs from the prepared Plan choices"
            );
        }
        ensure!(
            bundle.reserved_accounts_usd <= 0. || input.account_continuation.is_some(),
            "retirement continuation inputs are missing; prepare the study again"
        );
    }
    let spec = NativeSpec {
        accounted_reference: request.accounted_reference,
        spending: request.spending,
        accounting: Some(accounting),
        schema_version: 2,
        market_forecast: inputs.is_none().then_some(market),
        dated_market_forecast: dated,
        expected_wealth_usd: bundle.liquid_wealth_usd,
        assumptions,
        own: forecast(life),
        own_source: Some(source(life)),
        shared: sources
            .into_iter()
            .map(|(life, until, _, _, held)| NativeStretch {
                source: Some(source(life)),
                until_month: until,
                held_stock: held,
                forecast: forecast(life),
                housing: life.native_housing.clone(),
            })
            .collect(),
        housing: life.native_housing.clone(),
    };
    let prepared = match inputs {
        Some(inputs) => PreparedNative::for_market(spec.clone(), &inputs.market_spec()),
        None => PreparedNative::new(spec.clone()),
    }?;
    prepared.policy(domain::time::Timestamp::from_date(Date::from_ymd(
        bundle.start_year,
        bundle.start_month,
        1,
    )?))?;
    Ok(spec)
}

pub(super) fn run(
    bundle: &Bundle,
    request: ExportRequest,
    bundle_hash: String,
) -> Result<serde_json::Value> {
    export(bundle, request, bundle_hash, false)
}

pub(super) fn planning_inputs(
    bundle: &Bundle,
    request: ExportRequest,
    bundle_hash: String,
) -> Result<serde_json::Value> {
    ensure!(
        request.chain.is_empty(),
        "planning inputs require independent life forecasts"
    );
    export(bundle, request, bundle_hash, true)
}

fn export(
    bundle: &Bundle,
    request: ExportRequest,
    bundle_hash: String,
    planning_inputs: bool,
) -> Result<serde_json::Value> {
    ensure!(bundle.schema_version == 4, "unsupported preview bundle");
    let market = request
        .market_inputs
        .as_deref()
        .map(crate::market_inputs::load)
        .transpose()?;
    let wanted: BTreeSet<_> = request.selected.iter().collect();
    ensure!(
        !wanted.is_empty() && wanted.len() == request.selected.len(),
        "select distinct lives"
    );
    let lives: Vec<_> = bundle
        .lives
        .iter()
        .filter(|l| wanted.contains(&l.spec.id))
        .collect();
    ensure!(lives.len() == wanted.len(), "unknown selected life");
    let used: BTreeSet<_> = wanted
        .into_iter()
        .chain(request.chain.iter().map(|s| &s.life))
        .collect();
    for id in used {
        let life = bundle
            .lives
            .iter()
            .find(|l| &l.spec.id == id)
            .context("unknown shared-stretch life")?;
        ensure!(
            plan_loader::fingerprint::plan_fingerprint(&life.spec.plan)? == life.fingerprint,
            "prepared life input changed; prepare the study again"
        );
        let authored = plan_loader::load_plan_schema(&life.spec.plan)?;
        let current = plan_loader::retirement::continuation_accounts(&authored)?;
        ensure!(
            life.account_continuation.as_ref() == Some(&current),
            "prepared account continuation differs from saved inputs; prepare the study again"
        );
        if let Some(market) = &market {
            let loaded = plan_loader::load_for_scoring(
                &life.spec.plan,
                life.spec.plan.parent(),
                None,
                0,
                None,
            )?;
            let accounts = plan_loader::retirement::bind_continuation(
                &loaded.expanded,
                &loaded.compiled.log,
                &loaded.compiled.members,
            )?;
            let holdings =
                events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
            let openings =
                events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
            let book = sim::PortfolioState::from_holdings_with_accounts(&holdings, &openings);
            market.bind(&accounts, &book)?;
            market.bind_purchases(&accounts, &book)?;
        }
    }
    let policies = lives.iter().map(|life| -> Result<_> {
        let params = spec(bundle, life, &request, market.as_ref())?;
        let policy_hash = digest(&serde_json::to_vec(&params)?);
        let mut row = serde_json::json!({
            "life":life.spec.id,"plan":life.spec.plan,"plan_fingerprint":life.fingerprint,
            "strategy":"conditional-plan","params":params,"policy_sha256":policy_hash,
            "retirement_continuation":life.retirement_continuation(),
            "account_continuation":life.account_continuation,
            "future_home_assumption":life.native_housing.as_ref().and_then(|h|h.ownership_assumption).map(|a|a.label()),
        });
        if planning_inputs {
            let prepared = match &market {
                Some(inputs) => PreparedNative::for_market(params, &inputs.market_spec()),
                None => PreparedNative::new(params),
            }?;
            row["opening_forecast_budget"] = serde_json::to_value(prepared.opening_forecast_budget()?)?;
        }
        Ok(row)
    }).collect::<Result<Vec<_>>>()?;
    let mut exported = serde_json::json!({"schema_version":1,"kind":"conditional_native_policy_inputs",
        "as_of":bundle.as_of,"bundle_sha256":bundle_hash,"policies":policies,
        "accounting_forecast_basis":"unconditional monthly inflation means from the shared global housing calendar; current nominal FX held in forward cashflow forecasts; each country tax tables indexed at January opening",
        "recommendation_eligible":false});
    if let Some(valuation) = &bundle.opening_valuation {
        exported["opening_valuation"] = valuation.clone();
    }
    if let Some(market) = market {
        exported["market_inputs"] = market.receipt();
        exported["accounting_forecast_basis"] = "unconditional monthly means from the exact declared dated window; current nominal FX held in forward cashflow forecasts; each country tax tables indexed at January opening".into();
    }
    if planning_inputs {
        ensure!(
            bundle.liquid_wealth_usd.is_finite() && bundle.liquid_wealth_usd > 0.,
            "planning inputs require positive liquid wealth"
        );
        let current = 100. * (bundle.current_equity_usd - bundle.reserved_equity_usd)
            / bundle.liquid_wealth_usd;
        ensure!(
            current.is_finite() && (0. ..=100.).contains(&current),
            "invalid current allocation"
        );
        exported["kind"] = "conditional_planning_inputs".into();
        exported["current_liquid_stock_percent"] = current.into();
        exported["relative_risk_aversion"] = request.relative_risk_aversion.into();
        exported["accounts"] = bundle.accounts.clone();
        exported["portfolio"] = serde_json::json!({
            "liquid_wealth_usd":bundle.liquid_wealth_usd,
            "reserved_accounts_usd":bundle.reserved_accounts_usd,
            "reserved_equity_usd":bundle.reserved_equity_usd,
            "total_wealth_usd":bundle.total_wealth_usd,
            "current_equity_usd":bundle.current_equity_usd,
        });
        exported["worlds_generated"] = 0.into();
        exported["forecast_budget_scope"] =
            "scheduled_policy_inputs_only_not_simulated_outcomes_or_captured_accounting_reference"
                .into();
    }
    Ok(exported)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fresh_preparation_uses_approved_interim_lot_heuristic() {
        assert_eq!(
            accounting(2026, 0.75).unwrap().unwrap().lot_selection,
            sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity
        );
    }

    #[test]
    fn liquidation_choice_is_explicit_bound_and_inherited_when_omitted() {
        use sim::lot_selection::LotSelection;
        let mut b = bundle();
        let base = serde_json::json!({"selected":["a"],"relative_risk_aversion":0.79});
        let mut request: ExportRequest = serde_json::from_value(base.clone()).unwrap();
        let original = spec(&b, &b.lives[0], &request, None).unwrap();
        assert!(original.accounting.unwrap().lot_selection.is_proportional());
        request.lot_selection = Some(LotSelection::UsHighestBasisWithinSecurity);
        let selected = spec(&b, &b.lives[0], &request, None).unwrap();
        assert_eq!(
            selected.accounting.unwrap().lot_selection,
            LotSelection::UsHighestBasisWithinSecurity
        );
        let old = serde_json::to_value(&original).unwrap();
        let mut changed = serde_json::to_value(&selected).unwrap();
        assert_ne!(
            digest(&serde_json::to_vec(&old).unwrap()),
            digest(&serde_json::to_vec(&changed).unwrap())
        );
        changed["accounting"]
            .as_object_mut()
            .unwrap()
            .remove("lot_selection");
        assert_eq!(
            changed, old,
            "no unrelated decision or accounting assumption changes"
        );
        assert!(b.native_accounting.unwrap().lot_selection.is_proportional());
        b.native_accounting.as_mut().unwrap().lot_selection =
            LotSelection::UsHighestBasisWithinSecurity;
        request.lot_selection = None;
        assert_eq!(
            spec(&b, &b.lives[0], &request, None).unwrap().accounting,
            b.native_accounting
        );
        request.lot_selection = Some(LotSelection::Proportional);
        assert!(
            spec(&b, &b.lives[0], &request, None)
                .unwrap()
                .accounting
                .unwrap()
                .lot_selection
                .is_proportional()
        );
        for bad in [
            serde_json::json!("tax_optimal"),
            serde_json::json!(true),
            serde_json::json!(150),
        ] {
            let mut invalid = base.clone();
            invalid["lot_selection"] = bad;
            assert!(serde_json::from_value::<ExportRequest>(invalid).is_err());
        }
    }

    #[test]
    fn dated_export_binds_return_and_currency_forecasts_to_the_same_source_window() {
        let (dir, manifest) = crate::market_inputs::tests::fixture();
        let path = crate::market_inputs::tests::write(dir.path(), &manifest);
        let inputs = crate::market_inputs::load(&path).unwrap();
        let b = bundle();
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: Some(path),
            accounted_reference: true,
            spending: NativeSpending::Tpaw,
            selected: vec!["a".into()],
            relative_risk_aversion: 0.79,
            chain: vec![],
        };
        let params = spec(&b, &b.lives[0], &request, Some(&inputs)).unwrap();
        assert!(params.market_forecast.is_none());
        let forecast = params.dated_market_forecast.as_ref().unwrap();
        let moments = forecast.opening_moments(&inputs.deck).unwrap();
        assert!(moments.matches(
            params.assumptions.stock_monthly,
            params.assumptions.bond_monthly,
            params.assumptions.stock_annual_log_variance
        ));
        assert_eq!(
            params.accounting.unwrap().currency,
            sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
                0.75,
                inputs.deck.columns()
            )
            .unwrap()
        );
        let prepared = PreparedNative::for_market(params.clone(), &inputs.market_spec()).unwrap();
        let expected = ForecastPolicy::new(
            params.own.clone(),
            params.expected_wealth_usd,
            params.assumptions,
        )
        .unwrap()
        .opening_budget(params.expected_wealth_usd);
        assert_eq!(prepared.opening_forecast_budget().unwrap(), expected);
        assert!(PreparedNative::new(params).is_err());
    }
    fn bundle() -> Bundle {
        Bundle {
            opening_valuation: None,
            // Retained historical bundle: fresh preparation defaults must not
            // reinterpret its original proportional continuation.
            native_accounting: accounting(2026, 0.75).unwrap().map(|mut a| {
                a.lot_selection = sim::lot_selection::LotSelection::Proportional;
                a
            }),
            accounts: serde_json::Value::Null,
            schema_version: 4,
            as_of: "2026-10-01".into(),
            start_year: 2026,
            start_month: 10,
            cad_usd: 0.75,
            liquid_wealth_usd: 100_000.,
            reserved_accounts_usd: 0.,
            reserved_equity_usd: 0.,
            total_wealth_usd: 100_000.,
            current_equity_usd: 60_000.,
            expected_stock_annual: 0.04,
            expected_bond_annual: 0.01,
            stocks: (0..130)
                .map(|i| if i % 2 == 0 { 0.02 } else { -0.01 })
                .collect(),
            bonds: vec![0.001; 130],
            lives: vec![
                super::super::tests::life("a", 1000.),
                super::super::tests::life("b", 2000.),
            ],
            limitations: vec![],
        }
    }
    #[test]
    fn handoff_preserves_anchor_sources_fork_month_and_binds_native_beliefs() {
        let bundle = bundle();
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: true,
            spending: NativeSpending::default(),
            selected: vec!["b".into()],
            relative_risk_aversion: 0.79,
            chain: vec![SharedStretch {
                life: "a".into(),
                until_year: 2027,
                held_stock: 0.7,
            }],
        };
        let result = spec(&bundle, &bundle.lives[1], &request, None).unwrap();
        assert_eq!(result.schema_version, 2);
        assert!(result.accounted_reference);
        assert_eq!(result.accounting, bundle.native_accounting);
        assert_eq!(result.expected_wealth_usd, bundle.liquid_wealth_usd);
        assert_eq!(result.own.essential, bundle.lives[1].essential);
        assert_eq!(
            result.shared[0].forecast.essential,
            bundle.lives[0].essential
        );
        assert_eq!(result.shared[0].until_month, 3);
        assert_eq!(result.shared[0].held_stock, 0.7);
        let moments = result.market_forecast.unwrap().opening_moments().unwrap();
        assert!(moments.matches(
            result.assumptions.stock_monthly,
            result.assumptions.bond_monthly,
            result.assumptions.stock_annual_log_variance
        ));
        assert_eq!(
            result.assumptions.gamma,
            request.relative_risk_aversion as f32
        );
        assert_eq!(result.spending, NativeSpending::PlannedSpending);
        let allowance = spec(
            &bundle,
            &bundle.lives[1],
            &ExportRequest {
                spending: NativeSpending::Tpaw,
                ..request
            },
            None,
        )
        .unwrap();
        let mut expected = serde_json::to_value(&result).unwrap();
        expected["spending"] = serde_json::json!("tpaw");
        assert_eq!(serde_json::to_value(allowance).unwrap(), expected);
        assert!(result.shared[0].source.is_some());
    }
    #[test]
    fn native_forecast_does_not_depend_on_legacy_preview_drift_or_tax_drag() {
        let mut bundle = bundle();
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: false,
            spending: NativeSpending::default(),
            selected: vec!["a".into()],
            relative_risk_aversion: 0.79,
            chain: vec![],
        };
        let before = spec(&bundle, &bundle.lives[0], &request, None).unwrap();
        bundle.expected_stock_annual = 0.15;
        bundle.expected_bond_annual = 0.07;
        bundle.stocks.clear();
        bundle.bonds.clear();
        let after = spec(&bundle, &bundle.lives[0], &request, None).unwrap();
        assert_eq!(
            serde_json::to_value(before).unwrap(),
            serde_json::to_value(after).unwrap()
        );
    }

    #[test]
    fn native_export_requires_bound_accounting_and_explicit_table_vintage() {
        let mut bundle = bundle();
        bundle
            .native_accounting
            .as_mut()
            .unwrap()
            .tax_tables
            .bc_indexation = Default::default();
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: false,
            spending: NativeSpending::default(),
            selected: vec!["a".into()],
            relative_risk_aversion: 0.79,
            chain: vec![],
        };
        let exported = spec(&bundle, &bundle.lives[0], &request, None).unwrap();
        assert_eq!(
            exported.accounting.unwrap().tax_tables.bc_indexation,
            tax::numeraire::BcTableIndexation::Freeze2027Through2030
        );
        // Re-export changes the declared identity, never the prepared source.
        assert!(
            bundle
                .native_accounting
                .unwrap()
                .tax_tables
                .bc_indexation
                .is_shared()
        );
        bundle.native_accounting = None;
        assert!(spec(&bundle, &bundle.lives[0], &request, None).is_err());
        assert!(accounting(2027, 0.75).unwrap().is_none());
    }
    #[test]
    fn shared_lives_cannot_change_the_households_account_rules() {
        let mut bundle = bundle();
        let contract = plan_loader::retirement::AccountContinuation {
            name: "retirement".into(),
            owner: "alice".into(),
            account_type: domain::AccountType::Plan457b,
            access: Some(plan_loader::retirement::ContinuationAccess {
                available_from: Some(Date::from_ymd(2026, 1, 1).unwrap()),
                assumption: "saved access".into(),
            }),
            annual_nominal_credit: None,
        };
        for life in &mut bundle.lives {
            life.account_continuation = Some(vec![contract.clone()]);
        }
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: false,
            spending: NativeSpending::default(),
            selected: vec!["b".into()],
            relative_risk_aversion: 0.79,
            chain: vec![SharedStretch {
                life: "a".into(),
                until_year: 2027,
                held_stock: 0.7,
            }],
        };
        assert!(spec(&bundle, &bundle.lives[1], &request, None).is_ok());
        bundle.lives[0].account_continuation.as_mut().unwrap()[0]
            .access
            .as_mut()
            .unwrap()
            .available_from = None;
        assert!(
            spec(&bundle, &bundle.lives[1], &request, None)
                .err()
                .unwrap()
                .to_string()
                .contains("share account continuation rules")
        );
    }

    #[test]
    fn handoff_rejects_changed_or_missing_prepared_account_rules() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(&path, r#"
evaluation_date: 2026-10-01
members: [{name: member_a, birth_year: 1980, sex: male}]
expenses: {essential: [], flexible: []}
accounts:
  - name: deferred
    owner: member_a
    type: 457b
    balance: 1000
    retirement_facts: {confirmed_on: 2026-09-08, provenance: household_attestation, employment_ended: true}
"#).unwrap();
        let authored = plan_loader::load_plan_schema(&path).unwrap();
        let contracts = plan_loader::retirement::continuation_accounts(&authored).unwrap();
        let mut b = bundle();
        b.reserved_accounts_usd = 1000.;
        let life = &mut b.lives[0];
        life.spec.plan = path.clone();
        life.fingerprint = plan_loader::plan_fingerprint(&path).unwrap();
        life.account_continuation = Some(contracts);
        let request = || ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: false,
            spending: NativeSpending::default(),
            selected: vec!["a".into()],
            relative_risk_aversion: 0.79,
            chain: vec![],
        };
        let valid = run(&b, request(), "synthetic".into()).unwrap();
        assert_eq!(valid["recommendation_eligible"], false);
        let explicit_request = || {
            let mut r = request();
            r.lot_selection = Some(sim::lot_selection::LotSelection::UsHighestBasisWithinSecurity);
            r
        };
        let selected = run(&b, explicit_request(), "synthetic".into()).unwrap();
        assert_eq!(
            selected["policies"][0]["params"]["accounting"]["lot_selection"],
            "us_highest_basis_within_security"
        );
        assert_ne!(
            selected["policies"][0]["policy_sha256"],
            valid["policies"][0]["policy_sha256"]
        );
        let planning = planning_inputs(&b, explicit_request(), "synthetic".into()).unwrap();
        assert_eq!(planning["worlds_generated"], 0);
        assert_eq!(
            planning["policies"][0]["params"],
            selected["policies"][0]["params"]
        );
        assert_eq!(
            planning["policies"][0]["policy_sha256"],
            selected["policies"][0]["policy_sha256"]
        );

        assert_eq!(
            valid["policies"][0]["account_continuation"][0]["name"],
            "deferred"
        );
        b.lives[0].account_continuation.as_mut().unwrap()[0]
            .access
            .as_mut()
            .unwrap()
            .available_from = None;
        assert!(
            run(&b, request(), "synthetic".into())
                .unwrap_err()
                .to_string()
                .contains("account continuation")
        );
        b.lives[0].account_continuation = None;
        assert!(
            run(&b, request(), "synthetic".into())
                .unwrap_err()
                .to_string()
                .contains("account continuation")
        );
    }

    #[test]
    fn stale_or_incomplete_inputs_cannot_silently_export_a_rent_policy() {
        let mut bundle = bundle();
        let request = ExportRequest {
            lot_selection: None,
            market_inputs: None,
            accounted_reference: false,
            spending: NativeSpending::default(),
            selected: vec!["a".into()],
            relative_risk_aversion: 0.79,
            chain: vec![],
        };
        bundle.lives[0].spec.home = "buy".into();
        assert!(spec(&bundle, &bundle.lives[0], &request, None).is_err());
        bundle.lives[0].spec.home = "rent".into();
        bundle.reserved_accounts_usd = 1000.;
        assert!(spec(&bundle, &bundle.lives[0], &request, None).is_err());
        // Fixture paths are deliberately absent: the real command must verify
        // the source files, even when the pure payload itself can be prepared.
        bundle.reserved_accounts_usd = 0.;
        assert!(run(&bundle, request, "synthetic".into()).is_err());
    }
}

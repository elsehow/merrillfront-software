//! One source boundary for dated fund observations and named account routes.
//! Financial transformations live in market/sim; this module only loads,
//! verifies and binds their inputs. Passing this check is not calibration.
use anyhow::{Context, Result, ensure};
use clap::Args as ClapArgs;
use domain::YearMonth;
use market::historical::{
    bond_ladder::{
        DailyParYields, LadderSpec, historical_income_fund, historical_ladder, month_end_curves,
    },
    fund_history::{
        DailyFundPrice, DailyTotalReturnIndex, ReinvestedMonth, observed_months,
        proxy_prefix::{WeightedHistory, prepend_proxy},
        reinvested_index_months,
    },
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use sim::{
    account_market::{AccountMarkets, BondCoverage, Route},
    dated_market::{DatedMarket, IncomePrefixCapital},
    market_forecast::{DatedForecast, GlobalForecast},
};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
};

#[derive(ClapArgs)]
pub struct Args {
    /// Manifest naming exact source files, a shared historical window and routes.
    #[arg(long)]
    input: PathBuf,
    /// Also bind account names and check their saved wrappers/credit contracts.
    #[arg(long)]
    plan: Option<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema_version: u32,
    base: GlobalForecast,
    start: YearMonth,
    end: YearMonth,
    block_size: u32,
    #[serde(default)]
    equity_proxy: Option<EquityInput>,
    funds: BTreeMap<String, FundInput>,
    accounts: BTreeMap<String, Route>,
    #[serde(default)]
    purchase_policies: BTreeMap<String, sim::portfolio_state::purchases::PurchasePolicy>,
    #[serde(default)]
    bond_coverage: BondCoverage,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EquityInput {
    source: Source,
    dividend_assumption: EquityDividendAssumption,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum EquityDividendAssumption {
    RetainBaseDividendAndWithholdingLegs,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum FundInput {
    /// Split-normalized, unadjusted close plus ex-date distributions in USD.
    Observed {
        source: Source,
    },
    /// Observed price/cash history with an explicit earlier Treasury income
    /// proxy. The proxy never replaces gaps or the observed suffix.
    ObservedTreasuryIncomePrefix {
        source: Source,
        prefix: Source,
        spec: LadderSpec,
        original_term_months: Option<u32>,
        prefix_capital_distributions: IncomePrefixCapital,
    },
    /// Completed monthly USD total returns, with unreported cash components.
    /// Only deferred reinvesting routes can consume this source.
    ReinvestedMonthly {
        source: Source,
    },
    /// Observed fund returns after inception; a declared monthly fixed-weight
    /// proxy beforehand. No filling observed gaps or taxable-income inference.
    ReinvestedProxyPrefix {
        source: Source,
        components: BTreeMap<String, WeightedSource>,
    },
    /// A total-return index already includes reinvested distributions. Native
    /// aggregation preserves dates and supplies no taxable cash classification.
    ReinvestedIndex {
        source: Source,
    },
    TreasuryLadder {
        source: Source,
        spec: LadderSpec,
    },
    /// Monthly positive economic net income; capital distributions unresolved.
    TreasuryIncomeFund {
        source: Source,
        spec: LadderSpec,
        original_term_months: Option<u32>,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    path: PathBuf,
    sha256: String,
    label: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WeightedSource {
    weight: f64,
    source: Source,
}

#[derive(Serialize)]
struct SourceReceipt {
    path: PathBuf,
    sha256: String,
    label: String,
}

pub(crate) struct Resolved {
    pub deck: Arc<DatedMarket>,
    pub bond_coverage: BondCoverage,
    block_size: u32,
    routes: BTreeMap<String, Route>,
    purchase_policies: BTreeMap<String, sim::portfolio_state::purchases::PurchasePolicy>,
    manifest_path: PathBuf,
    manifest_sha256: String,
    sources: BTreeMap<String, SourceReceipt>,
    fund_proxies: BTreeMap<String, serde_json::Value>,
}

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn source<T: DeserializeOwned>(base: &Path, declared: Source) -> Result<(T, SourceReceipt)> {
    ensure!(
        !declared.label.trim().is_empty(),
        "market source label is empty"
    );
    let path = base
        .join(&declared.path)
        .canonicalize()
        .with_context(|| format!("locating market source {}", declared.path.display()))?;
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    let sha256 = hash(&bytes);
    ensure!(
        sha256 == declared.sha256,
        "market source hash changed: {}",
        path.display()
    );
    let rows = serde_json::from_slice(&bytes)
        .with_context(|| format!("parsing market source {}", path.display()))?;
    Ok((
        rows,
        SourceReceipt {
            path,
            sha256,
            label: declared.label,
        },
    ))
}

pub(crate) fn load(path: &Path) -> Result<Resolved> {
    let manifest_path = path
        .canonicalize()
        .context("locating market input manifest")?;
    let bytes = std::fs::read(&manifest_path)?;
    let manifest: Manifest =
        serde_json::from_slice(&bytes).context("parsing market input manifest")?;
    ensure!(
        manifest.schema_version == 1,
        "unsupported market input schema"
    );
    ensure!(
        manifest.block_size > 0,
        "market block size must be positive"
    );
    ensure!(
        !manifest.funds.is_empty() && !manifest.accounts.is_empty(),
        "fund inputs and named account routes are required"
    );
    let mut deck = DatedMarket::global(manifest.base)?.window(manifest.start, manifest.end)?;
    let mut sources = BTreeMap::new();
    let mut fund_proxies = BTreeMap::new();
    if let Some(input) = manifest.equity_proxy {
        // This field is mandatory: total returns do not supply tax character.
        let EquityDividendAssumption::RetainBaseDividendAndWithholdingLegs =
            input.dividend_assumption;
        let (rows, receipt) =
            source::<Vec<ReinvestedMonth>>(manifest_path.parent().unwrap(), input.source)?;
        deck = deck.with_equity_proxy(&receipt.label, &rows)?;
        sources.insert("equity_proxy".into(), receipt);
    }
    for (name, input) in manifest.funds {
        ensure!(
            name != "equity_proxy",
            "fund source collides with equity proxy identity"
        );
        let receipt;
        deck = match input {
            FundInput::ObservedTreasuryIncomePrefix {
                source: declared,
                prefix,
                spec,
                original_term_months,
                prefix_capital_distributions,
            } => {
                let (rows, bound) =
                    source::<Vec<DailyFundPrice>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                let observed = observed_months(&rows)?;
                let observed_from = observed[0].month;
                let proxy_months = deck.calendar().partition_point(|m| *m < observed_from);
                let (curves, bound) =
                    source::<Vec<DailyParYields>>(manifest_path.parent().unwrap(), prefix)?;
                let key = format!("{name}/prefix/treasury");
                sources.insert(key.clone(), bound);
                let proxy = historical_income_fund(
                    &month_end_curves(&curves)?,
                    spec,
                    original_term_months,
                )?;
                fund_proxies.insert(
                    name.clone(),
                    serde_json::json!({
                        "kind":"treasury_income_prefix",
                        "observed_from":observed_from,
                        "proxy_months":proxy_months,
                        "source":key,
                        "spec":spec,
                        "original_term_months":original_term_months,
                        "prefix_capital_distributions":prefix_capital_distributions,
                        "observed_cash_timing":"ex_date_reinvestment_not_payment_date_tax_ledger",
                        "calibration_validated":false,
                    }),
                );
                if proxy_months > 0 {
                    eprintln!(
                        "WARN fund_income_proxy_prefix: {name} uses {proxy_months} Treasury income proxy months before {}; capital payouts are unmodeled in that prefix; observed returns and payouts are preserved thereafter",
                        observed_from.as_string()
                    );
                }
                deck.with_observed_income_prefix(
                    &name,
                    &observed,
                    &proxy,
                    prefix_capital_distributions,
                )?
            }
            FundInput::ReinvestedProxyPrefix {
                source: declared,
                components,
            } => {
                let (observed, bound) =
                    source::<Vec<ReinvestedMonth>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                let mut histories = Vec::new();
                let mut weights = BTreeMap::new();
                for (component, declared) in components {
                    ensure!(
                        !component.is_empty()
                            && component
                                .bytes()
                                .all(|b| b.is_ascii_alphanumeric() || b == b'_'),
                        "invalid proxy component name"
                    );
                    let (months, bound) = source::<Vec<ReinvestedMonth>>(
                        manifest_path.parent().unwrap(),
                        declared.source,
                    )?;
                    let key = format!("{name}/prefix/{component}");
                    ensure!(
                        sources.insert(key.clone(), bound).is_none(),
                        "duplicate proxy source"
                    );
                    weights.insert(key, declared.weight);
                    histories.push(WeightedHistory {
                        weight: declared.weight,
                        months,
                    });
                }
                let prefixed = prepend_proxy(&observed, &histories, deck.calendar())
                    .map_err(anyhow::Error::msg)?;
                fund_proxies.insert(
                    name.clone(),
                    serde_json::json!({
                        "kind":"monthly_constant_weight_prefix",
                        "observed_from":prefixed.observed_from,
                        "proxy_months":prefixed.proxy_months,
                        "component_weights":weights,
                        "additional_costs":"not_applied",
                        "calibration_validated":false,
                    }),
                );
                if prefixed.proxy_months > 0 {
                    eprintln!(
                        "WARN fund_history_proxy_prefix: {name} uses {} proxy months before {}; observed returns are preserved thereafter",
                        prefixed.proxy_months,
                        prefixed.observed_from.as_string()
                    );
                }
                deck.with_reinvested_proxy_prefix(&name, &prefixed.months)?
            }
            FundInput::ReinvestedIndex { source: declared } => {
                let (rows, bound) = source::<Vec<DailyTotalReturnIndex>>(
                    manifest_path.parent().unwrap(),
                    declared,
                )?;
                receipt = bound;
                deck.with_reinvested_months(&name, &reinvested_index_months(&rows)?)?
            }
            FundInput::ReinvestedMonthly { source: declared } => {
                let (rows, bound) =
                    source::<Vec<ReinvestedMonth>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                deck.with_reinvested_months(&name, &rows)?
            }
            FundInput::Observed { source: declared } => {
                let (rows, bound) =
                    source::<Vec<DailyFundPrice>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                deck.with_observed_fund(&name, &observed_months(&rows)?)?
            }
            FundInput::TreasuryLadder {
                source: declared,
                spec,
            } => {
                let (rows, bound) =
                    source::<Vec<DailyParYields>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                deck.with_ladder(&name, &historical_ladder(&month_end_curves(&rows)?, spec)?)?
            }
            FundInput::TreasuryIncomeFund {
                source: declared,
                spec,
                original_term_months,
            } => {
                let (rows, bound) =
                    source::<Vec<DailyParYields>>(manifest_path.parent().unwrap(), declared)?;
                receipt = bound;
                deck.with_income_fund(
                    &name,
                    &historical_income_fund(&month_end_curves(&rows)?, spec, original_term_months)?,
                )?
            }
        };
        sources.insert(name, receipt);
    }
    ensure!(
        manifest.accounts.keys().all(|s| !s.trim().is_empty()),
        "account route name is empty"
    );
    // Validate fund existence and income declarations even without a household.
    // These local IDs never enter provenance or bind to actual account names.
    AccountMarkets::new(
        &deck,
        manifest
            .accounts
            .values()
            .enumerate()
            .map(|(i, route)| {
                (
                    domain::id::AccountId::from_path_local(0, i as u64),
                    route.clone(),
                )
            })
            .collect(),
    )
    .map_err(anyhow::Error::msg)?;
    DatedForecast::bind(&deck).map_err(anyhow::Error::msg)?;
    for policy in manifest.purchase_policies.values() {
        policy.validate().map_err(anyhow::Error::msg)?;
    }
    if deck.receipt().equity_proxy.is_some() {
        eprintln!(
            "WARN equity_proxy_dividend_assumption: equity total returns use the declared source; dividend and withholding composition retain the base historical proxy"
        );
    }
    Ok(Resolved {
        deck: Arc::new(deck),
        bond_coverage: manifest.bond_coverage,
        block_size: manifest.block_size,
        routes: manifest.accounts,
        purchase_policies: manifest.purchase_policies,
        manifest_path,
        manifest_sha256: hash(&bytes),
        sources,
        fund_proxies,
    })
}

impl Resolved {
    /// Scope of household bond taxation, not certification of fund income.
    /// Strict coverage also checks the actual book at admission and every
    /// growth step. Any base fallback or direct-interest route retains the
    /// individual-bond requirements. Deferred fund holdings tax withdrawals
    /// under their admitted wrapper rather than individual underlying coupons.
    pub(crate) fn fund_shareholder_bond_scope(&self) -> bool {
        !self.bond_coverage.allows_fallback()
            && self.routes.values().all(|route| {
                matches!(
                    route,
                    Route::BondFund {
                        income: sim::account_market::IncomeKind::OrdinaryDividendUs,
                        ..
                    } | Route::ReinvestingFund { .. }
                        | Route::ReinvestingBondFund { .. }
                )
            })
    }

    pub(crate) fn bind_purchases(
        &self,
        accounts: &[plan_loader::retirement::BoundContinuation],
        book: &sim::PortfolioState,
    ) -> Result<BTreeMap<domain::id::AccountId, sim::portfolio_state::purchases::PurchasePolicy>>
    {
        let mut bound = BTreeMap::new();
        for (name, policy) in &self.purchase_policies {
            let mut matches = accounts.iter().filter(|a| a.contract.name == *name);
            let account = matches
                .next()
                .with_context(|| format!("purchase policy names missing account {name}"))?;
            ensure!(
                matches.next().is_none(),
                "purchase account name is ambiguous: {name}"
            );
            ensure!(
                account.contract.annual_nominal_credit.is_none()
                    && !matches!(self.routes.get(name), Some(Route::ReinvestingFund { .. })),
                "whole-fund and credited accounts cannot use separate stock/bond purchase baskets: {name}"
            );
            ensure!(
                bound.insert(account.id, policy.clone()).is_none(),
                "duplicate purchase account binding"
            );
        }
        let mut check = book.clone();
        check
            .install_purchase_policies(&bound)
            .map_err(anyhow::Error::msg)?;
        Ok(bound)
    }

    pub(crate) fn market_spec(&self) -> sim::MarketSpec {
        sim::MarketSpec::Dated {
            deck: self.deck.clone(),
            block_size: self.block_size,
        }
    }

    /// Reuse the loader's named continuation bindings; never match minted IDs
    /// across independent compilations or reimplement account-order matching.
    pub(crate) fn bind(
        &self,
        accounts: &[plan_loader::retirement::BoundContinuation],
        book: &sim::PortfolioState,
    ) -> Result<AccountMarkets> {
        // Named future baskets participate in the SAME coverage check as
        // already installed opening-custody policies. Admission executes no
        // purchases; the source book stays unchanged.
        let mut covered_book = book.clone();
        let purchases = self.bind_purchases(accounts, book)?;
        covered_book
            .install_purchase_policies(&purchases)
            .map_err(anyhow::Error::msg)?;
        let book = &covered_book;
        let mut routes = BTreeMap::new();
        for (name, route) in &self.routes {
            let mut matches = accounts.iter().filter(|a| a.contract.name == *name);
            let account = matches
                .next()
                .with_context(|| format!("market route names missing account {name}"))?;
            ensure!(
                matches.next().is_none(),
                "market route account name is ambiguous: {name}"
            );
            ensure!(
                routes.insert(account.id, route.clone()).is_none(),
                "market routes bind the same account twice"
            );
        }
        let bound = AccountMarkets::new(&self.deck, routes)
            .map_err(anyhow::Error::msg)?
            .with_bond_coverage(self.bond_coverage);
        let credits = plan_loader::retirement::nominal_credits(accounts);
        if self.bond_coverage == BondCoverage::RequireNamed {
            let uncovered = bound.uncovered_bonds(book, &credits);
            ensure!(
                uncovered.is_empty(),
                "market bond sleeves lack named coverage: {}",
                uncovered
                    .iter()
                    .map(|id| accounts
                        .iter()
                        .find(|a| a.id == *id)
                        .map(|a| a.contract.name.clone())
                        .unwrap_or_else(|| id.to_string()))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
        bound
            .validate_book(book, &credits)
            .map_err(anyhow::Error::msg)?;
        Ok(bound)
    }

    pub(crate) fn receipt(&self) -> serde_json::Value {
        let deck = self.deck.receipt();
        let income_fund = deck
            .funds
            .iter()
            .any(|f| f.history_kind == "monthly_net_income_treasury_fund_proxy");
        let income_prefix = self.fund_proxies.values().any(|p| {
            p["kind"] == "treasury_income_prefix" && p["proxy_months"].as_u64().unwrap_or(0) > 0
        });
        let mut receipt = serde_json::json!({
            "kind": "dated_market_inputs_v1",
            "manifest": {"path": self.manifest_path, "sha256": self.manifest_sha256},
            "sources": self.sources,
            "deck": deck,
            "block_size": self.block_size,
            "accounts": self.routes,
            "direct_bond_tax_scope": if self.fund_shareholder_bond_scope() {
                "not_applicable_fund_shares_or_deferred_funds"
            } else {
                "direct_or_unresolved"
            },
            "calibration_validated": false,
            "recommendation_authority": false,
            "base_equity_definition": {
                "universe": "developed_markets",
                "weighting": match deck.base.unwrap().equity {
                    sim::global_developed::GlobalEquity::CapWeight => "country_gdp_proxy_for_market_cap",
                    sim::global_developed::GlobalEquity::UsTilt => "us_only",
                },
                "exact_global_mcw": false,
            },
        });
        if !self.bond_coverage.allows_fallback() {
            receipt["bond_coverage"] = serde_json::to_value(self.bond_coverage).unwrap();
        }
        if !self.fund_proxies.is_empty() {
            receipt["fund_proxies"] = serde_json::to_value(&self.fund_proxies).unwrap();
        }
        if !self.purchase_policies.is_empty() {
            receipt["purchase_policies"] = serde_json::to_value(&self.purchase_policies).unwrap();
        }
        if income_fund {
            receipt["fund_model_limitations"] = serde_json::json!([
                "monthly_positive_economic_net_income_distribution_assumption",
                "fund_capital_distribution_policy_unresolved",
                "fund_tax_elections_flows_and_in_kind_redemptions_unmodeled",
            ]);
        }
        if income_prefix {
            let limitations = receipt
                .as_object_mut()
                .unwrap()
                .entry("fund_model_limitations")
                .or_insert_with(|| serde_json::json!([]))
                .as_array_mut()
                .unwrap();
            limitations.extend(
                [
                    "prefix_monthly_positive_economic_net_income_distribution_assumption",
                    "prefix_fund_capital_distributions_unmodeled",
                    "observed_ex_date_reinvestment_not_payment_date_tax_ledger",
                ]
                .map(|s| serde_json::Value::String(s.into())),
            );
        }
        if self.routes.values().any(|route| {
            matches!(
                route,
                Route::BondFund {
                    capital_distributions: Some(_),
                    ..
                }
            )
        }) {
            receipt
                .as_object_mut()
                .unwrap()
                .entry("fund_model_limitations")
                .or_insert_with(|| serde_json::json!([]))
                .as_array_mut()
                .unwrap()
                .push(
                    "future_fund_payout_entitlement_uses_monthly_event_order_not_daily_ex_dates"
                        .into(),
                );
        }
        receipt
    }
}

pub fn run(args: Args) -> Result<()> {
    let resolved = load(&args.input)?;
    let mut receipt = resolved.receipt();
    receipt["worlds_generated"] = 0.into();
    receipt["account_book_validated"] = false.into();
    if let Some(path) = args.plan {
        let loaded = plan_loader::load_for_scoring(&path, path.parent(), None, 0, None)?;
        let accounts = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )?;
        let holdings = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
        let openings = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
        let book = sim::PortfolioState::from_holdings_with_accounts(&holdings, &openings);
        resolved.bind(&accounts, &book)?;
        resolved.bind_purchases(&accounts, &book)?;
        receipt["account_book_validated"] = true.into();
        receipt["unrouted_accounts"] = serde_json::to_value(
            accounts
                .iter()
                .filter(|a| !resolved.routes.contains_key(&a.contract.name))
                .map(|a| &a.contract.name)
                .collect::<Vec<_>>(),
        )?;
        receipt["plan_fingerprint"] = plan_loader::plan_fingerprint(&path)?.into();
    }
    println!("{}", serde_json::to_string_pretty(&receipt)?);
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use serde_json::{Value, json};

    #[test]
    fn explicit_prefix_binds_sources_preserves_observed_months_and_cannot_supply_taxable_cash() {
        let (dir, mut manifest) = fixture();
        let save = |name: &str, rows: Value| {
            let bytes = serde_json::to_vec(&rows).unwrap();
            std::fs::write(dir.path().join(name), &bytes).unwrap();
            json!({"path":name, "sha256":hash(&bytes), "label":name})
        };
        let observed = save(
            "observed.json",
            json!([
            {"month":"2000-03", "nominal_total_return":-0.3}]),
        );
        let component = save(
            "component.json",
            json!([
            {"month":"2000-01", "nominal_total_return":0.02},
            {"month":"2000-02", "nominal_total_return":-0.03},
            {"month":"2000-03", "nominal_total_return":0.4}]),
        );
        manifest["funds"]["TEST"] = json!({"kind":"reinvested_proxy_prefix",
            "source":observed, "components":{"global":{"weight":1.,"source":component}}});
        manifest["accounts"]["broker"] = json!({"kind":"reinvesting_fund","fund":"TEST"});
        let resolved = load(&write(dir.path(), &manifest)).unwrap();
        let receipt = resolved.receipt();
        assert_eq!(receipt["fund_proxies"]["TEST"]["proxy_months"], 2);
        assert_eq!(receipt["fund_proxies"]["TEST"]["observed_from"], "2000-03");
        assert_eq!(
            receipt["sources"]["TEST/prefix/global"]["sha256"],
            component["sha256"]
        );
        assert_eq!(
            receipt["deck"]["funds"][0]["history_kind"],
            "reinvested_monthly_proxy_prefix"
        );
        assert_eq!(receipt["deck"]["funds"][0]["cash_columns"], json!([]));
        let expected = DatedMarket::global(GlobalForecast::household())
            .unwrap()
            .window(
                YearMonth::new(2000, 1).unwrap(),
                YearMonth::new(2000, 3).unwrap(),
            )
            .unwrap()
            .with_reinvested_months(
                "TEST",
                &serde_json::from_value::<Vec<ReinvestedMonth>>(json!([
                {"month":"2000-01", "nominal_total_return":0.02},
                {"month":"2000-02", "nominal_total_return":-0.03},
                {"month":"2000-03", "nominal_total_return":-0.3}]))
                .unwrap(),
            )
            .unwrap();
        let fund_returns = |deck: &DatedMarket| {
            deck.columns()
                .iter()
                .filter_map(|c| match c {
                    sim::Column::Sampled { symbol, series }
                        if symbol.as_str() == "FUND_TEST_RETURN" =>
                    {
                        Some(series.clone())
                    }
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(fund_returns(&resolved.deck), fund_returns(&expected));
        let mut taxable = manifest.clone();
        taxable["accounts"]["broker"] =
            json!({"kind":"bond_fund","fund":"TEST","income":"ordinary_dividend_us"});
        assert!(error(&write(dir.path(), &taxable)).contains("deferred reinvesting"));
        std::fs::write(dir.path().join("component.json"), b"[]").unwrap();
        assert!(error(&write(dir.path(), &manifest)).contains("source hash changed"));
    }

    #[test]
    fn equity_source_requires_explicit_dividend_assumption_and_bound_history() {
        let (dir, mut manifest) = fixture();
        let bytes = serde_json::to_vec(&json!([
            {"month":"2000-01", "nominal_total_return":0.02},
            {"month":"2000-02", "nominal_total_return":-0.03},
            {"month":"2000-03", "nominal_total_return":0.01},
        ]))
        .unwrap();
        std::fs::write(dir.path().join("equity.json"), &bytes).unwrap();
        manifest["equity_proxy"] = json!({
            "source":{"path":"equity.json", "sha256":hash(&bytes), "label":"Synthetic all-world proxy"},
            "dividend_assumption":"retain_base_dividend_and_withholding_legs",
        });
        let path = write(dir.path(), &manifest);
        let resolved = load(&path).unwrap();
        let receipt = resolved.receipt();
        assert_eq!(receipt["sources"]["equity_proxy"]["sha256"], hash(&bytes));
        assert_eq!(
            receipt["deck"]["equity_proxy"]["label"],
            "Synthetic all-world proxy"
        );
        assert_eq!(
            receipt["base_equity_definition"]["weighting"],
            "country_gdp_proxy_for_market_cap"
        );
        assert_eq!(receipt["base_equity_definition"]["exact_global_mcw"], false);
        assert_eq!(receipt["calibration_validated"], false);
        let forecast = DatedForecast::bind(&resolved.deck).unwrap();
        let mut legacy = manifest.clone();
        legacy.as_object_mut().unwrap().remove("equity_proxy");
        let original = load(&write(dir.path(), &legacy)).unwrap();
        assert!(forecast.moments(&original.deck).is_err());
        for assumption in [None, Some("infer_from_total_returns")] {
            let mut wrong = manifest.clone();
            if let Some(value) = assumption {
                wrong["equity_proxy"]["dividend_assumption"] = value.into();
            } else {
                wrong["equity_proxy"]
                    .as_object_mut()
                    .unwrap()
                    .remove("dividend_assumption");
            }
            assert!(load(&write(dir.path(), &wrong)).is_err());
        }
        std::fs::write(dir.path().join("equity.json"), b"[]").unwrap();
        assert!(error(&write(dir.path(), &manifest)).contains("source hash changed"));
    }

    pub(crate) fn fixture() -> (tempfile::TempDir, Value) {
        let dir = tempfile::tempdir().unwrap();
        let start = chrono::NaiveDate::from_ymd_opt(1999, 12, 30).unwrap();
        let rows = (0..=94)
            .map(|i| {
                json!({
                    "date": start + chrono::Duration::days(i), "close": 100. + i as f64 * 0.01,
                    "distribution": if i == 34 { 0.1 } else { 0. }, "capital_gain_distribution": 0.,
                })
            })
            .collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&rows).unwrap();
        std::fs::write(dir.path().join("observed.json"), &bytes).unwrap();
        let manifest = json!({
            "schema_version": 1, "base": GlobalForecast::household(),
            "start": "2000-01", "end": "2000-03", "block_size": 2,
            "funds": {"TEST": {"kind": "observed", "source": {
                "path": "observed.json", "sha256": hash(&bytes), "label": "Synthetic daily fixture"
            }}},
            "accounts": {"broker": {"kind": "bond_fund", "fund": "TEST", "income": "ordinary_dividend_us"}},
        });
        (dir, manifest)
    }
    pub(crate) fn write(dir: &Path, manifest: &Value) -> PathBuf {
        let path = dir.join("manifest.json");
        std::fs::write(&path, serde_json::to_vec(manifest).unwrap()).unwrap();
        path
    }
    fn error(path: &Path) -> String {
        load(path).err().expect("must reject").to_string()
    }

    #[test]
    fn total_return_index_uses_the_native_calendar_and_requires_deferred_routing() {
        let (dir, mut manifest) = fixture();
        let prices: Vec<Value> =
            serde_json::from_slice(&std::fs::read(dir.path().join("observed.json")).unwrap())
                .unwrap();
        let rows: Vec<_> = prices
            .iter()
            .map(|r| json!({"date":r["date"], "value":r["close"]}))
            .collect();
        let bytes = serde_json::to_vec(&rows).unwrap();
        std::fs::write(dir.path().join("index.json"), &bytes).unwrap();
        manifest["funds"]["TEST"] = json!({"kind":"reinvested_index", "source":{
            "path":"index.json", "sha256":hash(&bytes), "label":"Synthetic total-return index"
        }});
        assert!(error(&write(dir.path(), &manifest)).contains("deferred reinvesting route"));
        manifest["accounts"]["broker"] = json!({"kind":"reinvesting_bond_fund", "fund":"TEST"});
        let index = load(&write(dir.path(), &manifest)).unwrap().receipt();
        assert_eq!(index["deck"]["months"], 3);
        assert_eq!(index["deck"]["funds"][0]["cash_columns"], json!([]));
        assert_eq!(index["calibration_validated"], false);
        let typed: Vec<DailyTotalReturnIndex> = serde_json::from_slice(&bytes).unwrap();
        let monthly = serde_json::to_vec(&reinvested_index_months(&typed).unwrap()).unwrap();
        std::fs::write(dir.path().join("monthly.json"), &monthly).unwrap();
        manifest["funds"]["TEST"] = json!({"kind":"reinvested_monthly", "source":{
            "path":"monthly.json", "sha256":hash(&monthly), "label":"Same native monthly returns"
        }});
        let retained = load(&write(dir.path(), &manifest)).unwrap().receipt();
        assert_eq!(index["deck"], retained["deck"]);
        assert_ne!(index["manifest"], retained["manifest"]);
    }

    #[test]
    fn retained_monthly_source_binds_without_fabricating_cash_or_tax_character() {
        let (dir, mut manifest) = fixture();
        let rows = json!([
            {"month":"2000-01", "nominal_total_return":0.01},
            {"month":"2000-02", "nominal_total_return":-0.02},
            {"month":"2000-03", "nominal_total_return":0.03}
        ]);
        let bytes = serde_json::to_vec(&rows).unwrap();
        std::fs::write(dir.path().join("retained.json"), &bytes).unwrap();
        manifest["funds"]["TEST"] = json!({"kind":"reinvested_monthly", "source":{
            "path":"retained.json", "sha256":hash(&bytes), "label":"Synthetic retained total returns"
        }});
        // Existing taxable route must reject total-return-only inputs.
        assert!(error(&write(dir.path(), &manifest)).contains("deferred reinvesting route"));
        manifest["accounts"]["broker"] = json!({"kind":"reinvesting_bond_fund", "fund":"TEST"});
        manifest["bond_coverage"] = json!("require_named");
        let path = write(dir.path(), &manifest);
        let resolved = load(&path).unwrap();
        assert!(resolved.fund_shareholder_bond_scope());
        let receipt = resolved.receipt();
        assert_eq!(receipt["deck"]["funds"][0]["cash_columns"], json!([]));
        assert_eq!(
            receipt["deck"]["funds"][0]["history_kind"],
            "reinvested_monthly_total_return"
        );
        assert_eq!(receipt["calibration_validated"], false);
        assert_eq!(receipt["recommendation_authority"], false);
        let mut changed = bytes;
        changed.push(b' ');
        std::fs::write(dir.path().join("retained.json"), changed).unwrap();
        assert!(error(&path).contains("source hash changed"));
    }

    #[test]
    fn exact_sources_and_window_bound_without_futures_or_calibration() {
        let (dir, manifest) = fixture();
        let path = write(dir.path(), &manifest);
        let resolved = load(&path).unwrap();
        let receipt = resolved.receipt();
        assert!(receipt.get("bond_coverage").is_none());
        assert_eq!(receipt["deck"]["months"], 3);
        assert_eq!(receipt["calibration_validated"], false);
        assert_eq!(receipt["deck"]["tax_character_validated"], false);
        assert_eq!(receipt["recommendation_authority"], false);
        assert_eq!(receipt, load(&path).unwrap().receipt());
        let bound = DatedForecast::bind(&resolved.deck).unwrap();
        assert!(bound.moments(&resolved.deck).is_ok());
        let source_path = dir.path().join("observed.json");
        let mut bytes = std::fs::read(&source_path).unwrap();
        bytes.push(b' '); // Even financially identical edits must be rebound.
        std::fs::write(source_path, bytes).unwrap();
        assert!(error(&path).contains("source hash changed"));
    }

    pub(crate) fn income_fixture() -> (tempfile::TempDir, Value) {
        let (dir, mut manifest) = fixture();
        let mut month = YearMonth::new(1996, 1).unwrap();
        let rows = (0..60).map(|_| {
            let row = json!({"date":chrono::NaiveDate::from_ymd_opt(month.year(),month.month(),28).unwrap(),
                "par_yields":{"12":0.04,"36":0.04,"60":0.04}});
            month = month.next(); row
        }).collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&rows).unwrap();
        std::fs::write(dir.path().join("curves.json"), &bytes).unwrap();
        manifest["funds"]["TEST"] = json!({"kind":"treasury_income_fund",
            "source":{"path":"curves.json","sha256":hash(&bytes),"label":"Synthetic curves"},
            "spec":{"min_months":12,"max_months":36,"annual_fee":0.0003},"original_term_months":null});
        (dir, manifest)
    }

    #[test]
    fn observed_income_prefix_binds_both_sources_and_requires_explicit_cash_contracts() {
        let (dir, mut manifest) = income_fixture();
        let prefix = manifest["funds"]["TEST"]["source"].clone();
        let spec = manifest["funds"]["TEST"]["spec"].clone();
        let prices: Vec<Value> =
            serde_json::from_slice(&std::fs::read(dir.path().join("observed.json")).unwrap())
                .unwrap();
        let prices: Vec<_> = prices
            .into_iter()
            .filter(|r| r["date"].as_str().unwrap() >= "2000-01-01")
            .map(|mut r| {
                if r["date"] == "2000-02-15" {
                    r["capital_gain_distribution"] = 0.2.into();
                }
                r
            })
            .collect();
        let bytes = serde_json::to_vec(&prices).unwrap();
        std::fs::write(dir.path().join("observed.json"), &bytes).unwrap();
        manifest["funds"]["TEST"] = json!({"kind":"observed_treasury_income_prefix",
            "source":{"path":"observed.json", "sha256":hash(&bytes), "label":"Synthetic fund"},
            "prefix":prefix,"spec":spec,"original_term_months":null,
            "prefix_capital_distributions":"no_capital_distributions_modeled"});
        let get_error = |m: &Value| error(&write(dir.path(), m));
        // Source-only intake is not account admission. A taxable book still
        // requires the same capital contract before any world can be drawn.
        let book = sim::PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let validate_book = |manifest: &Value| {
            let loaded = load(&write(dir.path(), manifest)).unwrap();
            AccountMarkets::new(
                &loaded.deck,
                BTreeMap::from([(
                    id,
                    serde_json::from_value(manifest["accounts"]["broker"].clone()).unwrap(),
                )]),
            )
            .unwrap()
            .validate_book(&book, &BTreeMap::new())
        };
        assert!(validate_book(&manifest).unwrap_err().contains("capital"));
        manifest["accounts"]["broker"]["capital_distributions"] =
            "us_ric_long_term_ca_foreign_income".into();
        assert!(validate_book(&manifest).is_ok());
        let receipt = load(&write(dir.path(), &manifest)).unwrap().receipt();
        assert_eq!(receipt["deck"]["months"], 3);
        assert_eq!(receipt["fund_proxies"]["TEST"]["proxy_months"], 1);
        assert_eq!(receipt["fund_proxies"]["TEST"]["observed_from"], "2000-02");
        assert_eq!(
            receipt["sources"]["TEST/prefix/treasury"]["sha256"],
            prefix["sha256"]
        );
        assert_eq!(receipt["sources"]["TEST"]["sha256"], hash(&bytes));
        assert_eq!(
            receipt["deck"]["funds"][0]["cash_columns"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
        assert_eq!(receipt["calibration_validated"], false);
        assert_eq!(receipt["recommendation_authority"], false);
        assert!(
            receipt["fund_model_limitations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v == "future_fund_payout_entitlement_uses_monthly_event_order_not_daily_ex_dates")
        );
        assert!(
            receipt["fund_model_limitations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v == "prefix_fund_capital_distributions_unmodeled")
        );
        let mut absent = manifest.clone();
        absent["funds"]["TEST"]
            .as_object_mut()
            .unwrap()
            .remove("prefix_capital_distributions");
        assert!(get_error(&absent).contains("parsing"));
        let mut interest = manifest.clone();
        interest["accounts"]["broker"]["income"] = "interest".into();
        interest["accounts"]["broker"]
            .as_object_mut()
            .unwrap()
            .remove("capital_distributions");
        assert!(get_error(&interest).contains("not direct bond interest"));
        std::fs::write(dir.path().join("curves.json"), b"[]").unwrap();
        assert!(get_error(&manifest).contains("source hash changed"));
    }

    #[test]
    fn economic_income_fund_is_explicit_source_bound_and_not_tax_certified() {
        let (dir, mut manifest) = income_fixture();
        let loaded = load(&write(dir.path(), &manifest)).unwrap();
        let receipt = loaded.receipt();
        assert_eq!(
            receipt["deck"]["funds"][0]["history_kind"],
            "monthly_net_income_treasury_fund_proxy"
        );
        assert_eq!(
            receipt["sources"]["TEST"]["sha256"],
            manifest["funds"]["TEST"]["source"]["sha256"]
        );
        assert_eq!(receipt["calibration_validated"], false);
        assert_eq!(receipt["deck"]["tax_character_validated"], false);
        assert!(
            receipt["fund_model_limitations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v == "fund_capital_distribution_policy_unresolved")
        );
        manifest["accounts"]["broker"]["income"] = "interest".into();
        assert!(
            error(&write(dir.path(), &manifest))
                .contains("fund distribution is not direct bond interest")
        );
        manifest["accounts"]["broker"]["income"] = "ordinary_dividend_us".into();
        manifest["accounts"]["broker"]["capital_distributions"] =
            "us_ric_long_term_ca_foreign_income".into();
        assert!(error(&write(dir.path(), &manifest)).contains("require an observed"));
    }

    #[test]
    fn direct_bond_tax_requirements_follow_coverage_and_the_actual_route() {
        let (dir, mut manifest) = income_fixture();
        let get = |manifest: &Value| load(&write(dir.path(), manifest)).unwrap();
        assert!(!get(&manifest).fund_shareholder_bond_scope());
        manifest["bond_coverage"] = "require_named".into();
        let fund = get(&manifest);
        assert!(fund.fund_shareholder_bond_scope());
        assert_eq!(
            fund.receipt()["direct_bond_tax_scope"],
            "not_applicable_fund_shares_or_deferred_funds"
        );
        assert_eq!(fund.receipt()["calibration_validated"], false);
        assert_eq!(fund.receipt()["deck"]["tax_character_validated"], false);
        // A direct Treasury sleeve needs its own accounting even when all
        // accounts are explicitly covered. It cannot borrow the fund's scope.
        manifest["funds"]["TEST"]["kind"] = "treasury_ladder".into();
        manifest["funds"]["TEST"]
            .as_object_mut()
            .unwrap()
            .remove("original_term_months");
        manifest["accounts"]["broker"]["income"] = "interest".into();
        let direct = get(&manifest);
        assert!(!direct.fund_shareholder_bond_scope());
        assert_eq!(
            direct.receipt()["direct_bond_tax_scope"],
            "direct_or_unresolved"
        );
        manifest["accounts"]["deferred"] = json!({"kind":"reinvesting_fund","fund":"TEST"});
        assert!(!get(&manifest).fund_shareholder_bond_scope());
        manifest["accounts"]
            .as_object_mut()
            .unwrap()
            .remove("broker");
        assert!(get(&manifest).fund_shareholder_bond_scope());
        // Without strict coverage, a future unrouted sleeve could use the base.
        manifest["bond_coverage"] = "allow_base_fallback".into();
        assert!(!get(&manifest).fund_shareholder_bond_scope());
    }

    #[test]
    fn strict_bond_coverage_is_bound_without_claiming_calibration() {
        let (dir, mut manifest) = fixture();
        manifest["bond_coverage"] = "require_named".into();
        let resolved = load(&write(dir.path(), &manifest)).unwrap();
        assert_eq!(resolved.bond_coverage, BondCoverage::RequireNamed);
        let receipt = resolved.receipt();
        assert_eq!(receipt["bond_coverage"], "require_named");
        assert_eq!(receipt["calibration_validated"], false);
        assert_eq!(receipt["recommendation_authority"], false);
        let plan = dir.path().join("plan.yaml");
        std::fs::write(dir.path().join("lots.csv"), "Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVT,100,10000,10000,20200102;120000,20200102;120000,STK\n").unwrap();
        std::fs::write(
            &plan,
            r#"
evaluation_date: 2026-10-05
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, balance: 10000}
  - {name: unmapped, owner: alice, type: taxable, lots_file: lots.csv}
income: []
expenses: {essential: [], flexible: []}
"#,
        )
        .unwrap();
        let loaded = plan_loader::load_for_scoring(&plan, Some(dir.path()), None, 0, None).unwrap();
        let accounts = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )
        .unwrap();
        let holdings =
            events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None).unwrap();
        let openings =
            events::project(&loaded.compiled.log, &portfolio::AccountProjection, None).unwrap();
        let mut book = sim::PortfolioState::from_holdings_with_accounts(&holdings, &openings);
        resolved.bind(&accounts, &book).unwrap();
        let mut future = manifest.clone();
        future["purchase_policies"] = json!({"unmapped": {
            "equity":{"VT":{"fraction":1.,"opening_price_usd":100.}},
            "bond":{"VGSH":{"fraction":1.,"opening_price_usd":50.}}
        }});
        let before = book.clone();
        let declared = load(&write(dir.path(), &future)).unwrap();
        assert!(
            declared
                .bind(&accounts, &book)
                .unwrap_err()
                .to_string()
                .contains("lack named coverage: unmapped")
        );
        assert_eq!(
            book, before,
            "preflight must not change holdings or execute declared purchases"
        );
        future["accounts"]["unmapped"] = future["accounts"]["broker"].clone();
        load(&write(dir.path(), &future))
            .unwrap()
            .bind(&accounts, &book)
            .unwrap();
        let unmapped = accounts
            .iter()
            .find(|a| a.contract.name == "unmapped")
            .unwrap()
            .id;
        book.apply_rebalance(
            &unmapped,
            100.,
            0.,
            domain::time::Date::from_ymd(2026, 10, 5).unwrap(),
            0,
            &mut 0,
        );
        let bind_error = resolved.bind(&accounts, &book).unwrap_err().to_string();
        assert!(
            bind_error.contains("lack named coverage: unmapped"),
            "{bind_error}"
        );
        manifest["bond_coverage"] = "assume_complete".into();
        assert!(error(&write(dir.path(), &manifest)).contains("parsing market input manifest"));
    }

    #[test]
    fn purchase_declarations_bind_named_accounts_and_reject_whole_fund_or_credit_contracts() {
        use plan_loader::retirement::{AccountContinuation, BoundContinuation};
        let (dir, mut manifest) = fixture();
        manifest["purchase_policies"] = json!({"broker": {
            "equity": {"VTI": {"fraction": 1., "opening_price_usd": 200.}},
            "bond": {"VGSH": {"fraction": 1., "opening_price_usd": 50.}}
        }});
        let resolved = load(&write(dir.path(), &manifest)).unwrap();
        let mut book = sim::PortfolioState::new(1000., 0.5);
        let id = *book.account_ids().next().unwrap();
        let mut accounts = vec![BoundContinuation {
            id,
            contract: AccountContinuation {
                name: "broker".into(),
                account_type: domain::AccountType::Taxable,
                owner: "alice".into(),
                access: None,
                annual_nominal_credit: None,
            },
        }];
        let receipt = resolved.receipt();
        assert_eq!(receipt["purchase_policies"], manifest["purchase_policies"]);
        assert_eq!(receipt["recommendation_authority"], false);
        let policies = resolved.bind_purchases(&accounts, &book).unwrap();
        assert_eq!(policies.len(), 1);
        book.install_purchase_policies(&policies).unwrap();
        assert!(resolved.bind_purchases(&[], &book).is_err());
        accounts[0].contract.annual_nominal_credit = Some(0.06);
        assert!(resolved.bind_purchases(&accounts, &book).is_err());
        accounts[0].contract.annual_nominal_credit = None;
        manifest["accounts"]["broker"] = json!({"kind":"reinvesting_fund", "fund":"TEST"});
        let whole = load(&write(dir.path(), &manifest)).unwrap();
        assert!(whole.bind_purchases(&accounts, &book).is_err());
        manifest["accounts"]["broker"] =
            json!({"kind":"bond_fund", "fund":"TEST", "income":"ordinary_dividend_us"});
        manifest["purchase_policies"]["broker"]["equity"]["VTI"]["opening_price_usd"] = 201.into();
        let changed = load(&write(dir.path(), &manifest)).unwrap();
        assert_ne!(
            receipt["manifest"]["sha256"],
            changed.receipt()["manifest"]["sha256"]
        );
        assert!(changed.bind_purchases(&accounts, &book).is_err());
        manifest["purchase_policies"]["broker"]["bond"]["VGSH"]["fraction"] = 0.5.into();
        assert!(load(&write(dir.path(), &manifest)).is_err());
    }

    #[test]
    fn missing_dates_and_undeclared_certification_cannot_fall_back() {
        let (dir, manifest) = fixture();
        let mut outside = manifest.clone();
        outside["start"] = "1999-12".into();
        assert!(error(&write(dir.path(), &outside)).contains("lacks a usable observation"));
        let mut unknown = manifest.clone();
        unknown["calibration_validated"] = true.into();
        assert!(error(&write(dir.path(), &unknown)).contains("parsing market input manifest"));
        let mut absent = manifest.clone();
        absent["accounts"]["broker"]["fund"] = "MISSING".into();
        assert!(error(&write(dir.path(), &absent)).contains("fund is absent"));
        let mut wrong_income = manifest.clone();
        wrong_income["accounts"]["broker"]["income"] = "interest".into();
        assert!(error(&write(dir.path(), &wrong_income)).contains("not direct bond interest"));
        let mut zero = manifest;
        zero["block_size"] = 0.into();
        assert!(error(&write(dir.path(), &zero)).contains("block size must be positive"));
    }

    #[test]
    fn named_routes_use_compiled_bindings_and_reject_credit_or_wrapper_conflicts() {
        let (dir, manifest) = fixture();
        let resolved = load(&write(dir.path(), &manifest)).unwrap();
        let plan = dir.path().join("plan.yaml");
        std::fs::write(
            &plan,
            r#"
evaluation_date: 2026-10-05
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, balance: 10000}
income: []
expenses: {essential: [], flexible: []}
"#,
        )
        .unwrap();
        let loaded = plan_loader::load_for_scoring(&plan, Some(dir.path()), None, 0, None).unwrap();
        let mut accounts = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )
        .unwrap();
        let holdings =
            events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None).unwrap();
        let openings =
            events::project(&loaded.compiled.log, &portfolio::AccountProjection, None).unwrap();
        let book = sim::PortfolioState::from_holdings_with_accounts(&holdings, &openings);
        resolved.bind(&accounts, &book).unwrap();
        accounts[0].contract.annual_nominal_credit = Some(0.06);
        assert!(
            resolved
                .bind(&accounts, &book)
                .err()
                .unwrap()
                .to_string()
                .contains("credited contract")
        );
        accounts[0].contract.annual_nominal_credit = None;
        let mut whole = manifest.clone();
        whole["accounts"]["broker"] = json!({"kind": "reinvesting_fund", "fund": "TEST"});
        assert!(
            load(&write(dir.path(), &whole))
                .unwrap()
                .bind(&accounts, &book)
                .err()
                .unwrap()
                .to_string()
                .contains("deferred wrapper")
        );
        accounts[0].contract.name = "other".into();
        assert!(
            resolved
                .bind(&accounts, &book)
                .err()
                .unwrap()
                .to_string()
                .contains("missing account broker")
        );
    }

    #[test]
    fn ladder_uses_native_curve_model_and_cannot_certify_fund_dividends() {
        let (dir, mut manifest) = fixture();
        let mut month = YearMonth::new(1995, 1).unwrap();
        let end = YearMonth::new(2000, 5).unwrap();
        let mut rows = Vec::new();
        while month < end {
            let next = month.next();
            rows.push(
                json!({"date": next.as_naive_date() - chrono::Duration::days(1),
                "par_yields": {"12": 0.03, "36": 0.04, "60": 0.05}}),
            );
            month = next;
        }
        let bytes = serde_json::to_vec(&rows).unwrap();
        std::fs::write(dir.path().join("yields.json"), &bytes).unwrap();
        manifest["funds"]["TEST"] = json!({"kind": "treasury_ladder", "source": {
            "path": "yields.json", "sha256": hash(&bytes), "label": "Synthetic yield fixture"
        }, "spec": {"min_months": 12, "max_months": 36, "annual_fee": 0.0003}});
        let path = write(dir.path(), &manifest);
        assert!(error(&path).contains("does not certify fund dividend"));
        manifest["accounts"]["broker"]["income"] = "interest".into();
        let resolved = load(&write(dir.path(), &manifest)).unwrap();
        assert_eq!(resolved.receipt()["deck"]["months"], 3);
        assert_eq!(
            resolved.receipt()["deck"]["funds"][0]["history_kind"],
            "rolling_treasury_ladder_proxy"
        );
    }
}

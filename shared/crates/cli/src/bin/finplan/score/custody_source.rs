//! Explicit source evidence -> invocation-local books. No tax formula, guessed
//! historical FX, or deserialization of mutable simulator state.
use super::opening_trades::{Request, batch::CustodySource};
use anyhow::{Context, Result, ensure};
use domain::{
    AccountType,
    currency::{CAD, Currency, CurrencyFacet, USD},
    quantity::Quantity,
    symbol::Symbol,
    time::Date,
};
use rust_decimal::Decimal;
use serde::Deserialize;
use sim::{
    opening_sales::{BoundCashReserve, PooledOpening},
    portfolio_state::{
        cash::CashGrowth,
        purchases::{PurchasePolicy, PurchaseProperty},
    },
};
use std::{collections::BTreeMap, path::Path};

#[cfg(test)]
mod broker_cad_tests;
mod cad;
mod declarations;
mod fund_history;
mod history;
pub(crate) mod inventory;
mod observed;
pub(crate) mod prepare;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    #[serde(default)]
    fund_distributions: Vec<fund_history::Evidence>,
    #[serde(rename = "schema_version")]
    _schema_version: u32,
    as_of: Date,
    household_inputs_sha256: String,
    provenance: String,
    securities: BTreeMap<String, Securities>,
    /// Optional custody-only observations. These create no taxable cost pools
    /// and never stand in for original acquisition history or legal scope.
    #[serde(default)]
    observed_securities: BTreeMap<String, observed::Evidence>,
    broker_cash: BTreeMap<String, CashReport>,
    currency_treatment: CurrencyTreatment,
    /// One historical CAD cost for the owner's complete admitted USD pool.
    usd_currency_cost_cad: BTreeMap<String, Currency<CAD>>,
    #[serde(default)]
    cad_cash: BTreeMap<String, cad::Evidence>,
    minimum_cash_usd: Currency<USD>,
    cash_reserve: Option<Reserve>,
    /// Original read models from the single-report importer, keyed by saved
    /// account name. Their facts are reconciled natively; not capacity claims.
    #[serde(default)]
    acquisition_history: BTreeMap<String, serde_json::Value>,
    /// Explicit household no-acquisition statements; never inferred from
    /// balances, absence of reports, or a holdings proxy.
    #[serde(default)]
    acquisition_declarations: Vec<declarations::Evidence>,
    /// Purchases by members' affiliates outside the household's accounts,
    /// as the household declares them; none is ever inferred.
    #[serde(default)]
    affiliate_purchases: Vec<declarations::AffiliatePurchase>,
}

/// The caller must explicitly declare the supported modeling domain. A balance
/// report or a CAD cost figure alone does not establish this classification.
#[derive(Deserialize, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum CurrencyTreatment {
    IndividualCapitalUsd,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Securities {
    lots: Vec<Lot>,
    purchases: PurchasePolicy,
    purchase_properties: BTreeMap<Symbol, Property>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lot {
    row: usize,
    symbol: Symbol,
    #[serde(with = "domain::decimal_serde")]
    quantity: Decimal,
    /// The lot's whole US basis and Canadian cost, as the opening holds them.
    us_basis: Currency<USD>,
    cad_cost: Currency<CAD>,
    reported_source: Option<portfolio::events::ReportedLotSource>,
    property: Property,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Property {
    identity: String,
    #[serde(with = "domain::decimal_serde")]
    shares_per_native_unit: Decimal,
}
impl Property {
    /// The household names identical properties by one security, so a share
    /// of the security is a share of its property.
    fn native(&self) -> Result<PurchaseProperty> {
        ensure!(
            !self.identity.trim().is_empty() && self.shares_per_native_unit == Decimal::ONE,
            "empty property identity, or a native share that is not one share of its property"
        );
        Ok(PurchaseProperty {
            property: self.identity.clone(),
            shares_per_native_unit: self.shares_per_native_unit,
        })
    }
}
/// The property the evidence names each security of the accounts Canada
/// pools in: one name per security, from the taxable accounts' lots and
/// purchases, and `observed`, the observed accounts' that Canada pools.
fn property_names(
    securities: &BTreeMap<String, Securities>,
    observed: Vec<(Symbol, String)>,
) -> Result<BTreeMap<Symbol, String>> {
    let mut names = BTreeMap::new();
    let mut named = Vec::new();
    for declared in securities.values() {
        let properties = declared
            .lots
            .iter()
            .map(|lot| (&lot.symbol, &lot.property))
            .chain(&declared.purchase_properties);
        for (symbol, property) in properties {
            named.push((symbol.clone(), property.native()?.property));
        }
    }
    named.extend(observed);
    for (symbol, identity) in named {
        let was = names.insert(symbol.clone(), identity.clone());
        ensure!(
            was.is_none_or(|was| was == identity),
            "opening evidence names {} two properties",
            symbol.as_str()
        );
    }
    Ok(names)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CashReport {
    reported_at: Date,
    positions_sha256: String,
    #[serde(with = "domain::decimal_serde")]
    cad_to_usd: Decimal,
    /// Historical USD cost/treatment for the report's native CAD balance.
    cad: Option<cad::Evidence>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reserve {
    broker_account: String,
    target_real_usd: Option<f64>,
    #[serde(default)]
    target_from_plan: bool,
    #[serde(default)]
    coverage: sim::portfolio_state::CashReserveCoverage,
}

/// Schema 2 uses exact whole-lot costs. Refuse per-unit evidence before
/// interpreting any of its monetary fields, including during preparation.
fn parse_evidence(bytes: &[u8]) -> Result<Evidence> {
    #[derive(Deserialize)]
    struct Header {
        schema_version: u32,
    }
    let header: Header = serde_json::from_slice(bytes)?;
    ensure!(
        header.schema_version == 2,
        "opening accounting requires schema 2 with whole-lot us_basis and cad_cost"
    );
    serde_json::from_slice(bytes).context("parsing opening accounting evidence")
}

/// External evidence files read during native admission, beyond the plan's
/// own source-file closure. Readers bind and recheck this same typed list.
pub(super) fn source_paths(bytes: &[u8], base: &Path) -> Result<Vec<std::path::PathBuf>> {
    let evidence = parse_evidence(bytes)?;
    Ok(fund_history::source_paths(
        &evidence.fund_distributions,
        base,
    ))
}

pub(super) fn load(
    path: &Path,
    base: &Path,
    loaded: plan_loader::LoadedPlan,
    request: &Request,
) -> Result<(plan_loader::LoadedPlan, CustodySource, serde_json::Value)> {
    let bytes = std::fs::read(path).context("reading opening accounting evidence")?;
    load_bytes(&bytes, base, loaded, request)
}

fn load_bytes(
    bytes: &[u8],
    base: &Path,
    mut loaded: plan_loader::LoadedPlan,
    request: &Request,
) -> Result<(plan_loader::LoadedPlan, CustodySource, serde_json::Value)> {
    let evidence = parse_evidence(bytes)?;
    ensure!(
        evidence.as_of == super::opening_trades::date(request.as_of),
        "opening accounting date differs from the trade snapshot"
    );
    ensure!(
        !evidence.provenance.trim().is_empty(),
        "opening accounting evidence needs provenance"
    );
    ensure!(
        evidence.household_inputs_sha256
            == crate::score_provenance::inputs_sha256(&loaded.expanded, base)?,
        "opening accounting evidence differs from household source inputs"
    );
    let named = plan_loader::retirement::bind_continuation(
        &loaded.expanded,
        &loaded.compiled.log,
        &loaded.compiled.members,
    )?;
    let ids: BTreeMap<_, _> = named
        .iter()
        .map(|a| (a.contract.name.clone(), a.id))
        .collect();
    let mut cash_ids = BTreeMap::new();
    let mut broker_cad = BTreeMap::new();
    for (name, report) in &evidence.broker_cash {
        let account = *ids
            .get(name)
            .context("cash evidence names an unknown account")?;
        let spec = loaded
            .authored
            .accounts
            .as_ref()
            .and_then(|a| a.iter().find(|a| &a.name == name))
            .context("cash evidence lacks an authored broker account")?;
        let positions = base.join(
            spec.lots_file
                .as_ref()
                .context("cash evidence requires a positions report")?,
        );
        let bound = plan_loader::broker_cash::bind_currencies(
            &loaded.compiled.log,
            account,
            &positions,
            report.reported_at,
            evidence.as_of,
            report.cad_to_usd,
        )?;
        ensure!(
            bound.source.positions_sha256 == report.positions_sha256,
            "cash evidence differs from the declared positions report"
        );
        match (&bound.source.cad, &report.cad) {
            (Some(cash), Some(declared)) => {
                ensure!(
                    spec.sole_owner() == Some(declared.owner.as_str())
                        && declared.reported_at == report.reported_at
                        && declared.units_cad == cash.units,
                    "broker CAD cost evidence differs from its report owner, date or units"
                );
                broker_cad.insert(cash.account, declared);
            }
            (None, None) => {}
            _ => anyhow::bail!("broker CAD cash requires exactly its own historical cost evidence"),
        }
        cash_ids.insert(name.clone(), bound.source.cash_account);
        loaded.compiled.log = bound.log;
    }
    let cad_cash = cad::admit(
        &mut loaded,
        &ids,
        &evidence.cad_cash,
        &broker_cad,
        evidence.as_of,
        request.valuation()?.cad_to_usd(),
    )?;
    let accounts = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    let mut books = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
    // Canada's pools are keyed by the property the evidence names each
    // security; the household names identical properties by one security.
    books
        .name_properties(&property_names(
            &evidence.securities,
            observed::pooled_property_names(&evidence.observed_securities, &named)?,
        )?)
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    let holdings = books.holdings();
    let (mut acquisition_history, mut history_receipt) = history::admit(
        &evidence.acquisition_history,
        &ids,
        &loaded.compiled.log,
        evidence.as_of,
    )?;
    let sources = events::project(
        &loaded.compiled.log,
        &portfolio::OpeningLotSourcesProjection,
        None,
    )?;
    let taxable: BTreeMap<_, _> = named
        .iter()
        .filter(|a| {
            matches!(
                a.contract.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            )
        })
        .map(|a| (a.contract.name.clone(), a.id))
        .collect();
    ensure!(
        taxable.keys().eq(evidence.securities.keys()),
        "opening evidence must cover exactly every taxable account"
    );
    let mut bindings = vec![];
    let mut purchase_policies = BTreeMap::new();
    let mut purchase_properties = BTreeMap::new();
    // Each owner's Canadian pools as the evidence declares them: its lots,
    // with every lot it does not declare as the source states it.
    let declared_lots = evidence
        .securities
        .keys()
        .filter_map(|name| holdings.per_account.get(&taxable[name]))
        .flat_map(|held| &held.lots)
        .map(|lot| lot.id)
        .collect();
    let mut declared_pools = books.canadian_pools_stated(&declared_lots);
    for (name, declared) in &evidence.securities {
        let account = taxable[name];
        let Some((_, domain::tax_attribution::TaxAttribution::SoleOwner(owner))) =
            books.account(&account)
        else {
            anyhow::bail!("opening evidence for {name} requires one tax owner");
        };
        let owner = *owner;
        let held = holdings
            .per_account
            .get(&account)
            .context("taxable holdings missing")?;
        ensure!(
            declared.lots.len() == held.lots.len(),
            "opening evidence omits or adds security lots for {name}"
        );
        for (row, (lot, actual)) in declared.lots.iter().zip(&held.lots).enumerate() {
            ensure!(
                lot.row == row
                    && lot.symbol == actual.symbol
                    && lot.quantity == actual.quantity.amount()
                    && lot.us_basis == actual.us_basis
                    && lot.reported_source.as_ref() == sources.get(&(account, actual.id)),
                "opening identity/quantity/tax cost/source mismatch for {name} row {row}"
            );
            // A lot all sold holds no shares and no cost, and adds to no pool.
            if lot.quantity != Decimal::ZERO || lot.cad_cost != Currency::zero() {
                let pool = declared_pools
                    .entry((owner, books.property(&lot.symbol)))
                    .or_default();
                pool.shares = Quantity::new(pool.shares.amount() + lot.quantity);
                pool.cost = pool.cost + lot.cad_cost;
            }
            let property = lot.property.native()?;
            bindings.push(tax::custody::PropertyBinding {
                account,
                lot: actual.id,
                property: property.property,
                shares_per_native_unit: property.shares_per_native_unit,
            });
        }
        purchase_policies.insert(account, declared.purchases.clone());
        purchase_properties.insert(
            account,
            declared
                .purchase_properties
                .iter()
                .map(|(symbol, p)| Ok((symbol.clone(), p.native()?)))
                .collect::<Result<_>>()?,
        );
    }
    // Canada fixes an owner's cost of a security across every account it does
    // not shelter (ITA s. 47(1)), not each lot's: the declared pools must be
    // the books' exactly, shares and cost.
    ensure!(
        declared_pools == books.canadian_pools(),
        "opening Canadian pools differ from the declared lots' Canadian costs"
    );
    let mut currency_custody = BTreeMap::new();
    for (id, account) in &accounts {
        if account.account_type != AccountType::Cash {
            continue;
        }
        if account.currency == CurrencyFacet::Cad {
            ensure!(
                cad_cash
                    .as_ref()
                    .is_some_and(|cash| cash.book().custody(*id).is_ok()),
                "CAD cash lacks admitted source custody"
            );
            continue;
        }
        let domain::tax_attribution::TaxAttribution::SoleOwner(owner) = account.tax_attribution
        else {
            anyhow::bail!("currency cost requires a resolved sole tax owner");
        };
        let held = holdings
            .per_account
            .get(id)
            .context("currency holding missing")?;
        ensure!(
            account.currency == CurrencyFacet::Usd && held.lots.is_empty(),
            "opening currency evidence requires native USD cash without security proxies"
        );
        currency_custody.insert(
            *id,
            tax::ca::currency::usd_cash::Custody {
                owner,
                units: held.cash,
            },
        );
    }
    let costs = evidence
        .usd_currency_cost_cad
        .iter()
        .map(|(name, cost)| {
            Ok((
                *loaded
                    .compiled
                    .members
                    .get(name)
                    .context("currency cost names an unknown owner")?,
                *cost,
            ))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    let currency = tax::ca::currency::usd_cash::Book::from_opening(currency_custody, &costs)
        .map_err(anyhow::Error::msg)?;
    let cash_growth = currency
        .accounts()
        .map(|(id, _)| (id, CashGrowth::ConstantNominal))
        .chain(cad_cash.iter().flat_map(|cash| {
            cash.book()
                .accounts()
                .map(|(id, _)| (id, CashGrowth::ConstantNominal))
        }))
        .collect();
    let cash_reserve = evidence
        .cash_reserve
        .map(|reserve| {
            ensure!(
                reserve.target_from_plan != reserve.target_real_usd.is_some(),
                "reserve needs either a real USD target or the plan's cash-buffer policy"
            );
            let target = if reserve.target_from_plan {
                read_model::cash_runway::resolve_cash_buffer(
                    &loaded.expanded.cash_buffer,
                    None,
                    read_model::cash_runway::monthly_burn_usd(
                        &loaded.expanded,
                        &loaded.compiled.log,
                    )?,
                )?
                .0
            } else {
                reserve.target_real_usd.unwrap()
            };
            ensure!(
                target.is_finite() && target > 0.,
                "reserve needs a positive finite target"
            );
            Ok::<_, anyhow::Error>(BoundCashReserve {
                account: *cash_ids
                    .get(&reserve.broker_account)
                    .context("reserve requires a bound broker cash account")?,
                target_real_usd: target,
                coverage: reserve.coverage,
            })
        })
        .transpose()?;
    let mut book =
        tax::custody::Custody::open(&accounts, &holdings, &bindings).map_err(anyhow::Error::msg)?;
    let observed = observed::admit(
        &evidence.observed_securities,
        &named,
        &loaded.compiled.members,
        &accounts,
        &holdings,
        &sources,
        &mut book,
    )?;
    purchase_policies.extend(observed.purchase_policies);
    purchase_properties.extend(observed.purchase_properties);
    let mut known_properties: std::collections::BTreeSet<_> = evidence
        .securities
        .values()
        .flat_map(|s| {
            s.lots
                .iter()
                .map(|l| l.property.identity.clone())
                .chain(s.purchase_properties.values().map(|p| p.identity.clone()))
        })
        .collect();
    known_properties.extend(observed.properties);
    let declarations = declarations::admit(
        &evidence.acquisition_declarations,
        &mut acquisition_history,
        &ids,
        &known_properties,
        &loaded.compiled.log,
        &book,
        evidence.as_of,
    )?;
    if !declarations.is_empty() {
        history_receipt["household_declarations"] = serde_json::json!(declarations);
    }
    let declared_properties = purchase_properties
        .values()
        .flat_map(|by_symbol| {
            by_symbol
                .iter()
                .map(|(symbol, p)| (symbol.clone(), p.property.clone()))
        })
        .collect();
    let affiliates = declarations::admit_affiliates(
        &evidence.affiliate_purchases,
        &mut acquisition_history,
        &loaded.compiled.members,
        &book,
        &declared_properties,
    )?;
    if !affiliates.is_empty() {
        history_receipt["affiliate_purchases"] = serde_json::json!(affiliates);
    }
    let (fund_history, fund_receipt) = fund_history::admit(
        &evidence.fund_distributions,
        base,
        evidence.as_of,
        &ids,
        &accounts,
    )?;
    let source = CustodySource {
        names: Some(source_names(&loaded)?),
        opening: PooledOpening {
            fund_history,
            custody: book,
            valuation: request.valuation()?,
            purchase_policies,
            purchase_properties,
            cash_growth,
            cad_cash,
            usd_cash: Some(currency),
            cash_reserve,
            acquisition_history,
        },
        minimum_cash_usd: evidence.minimum_cash_usd,
    };
    request.validate(&loaded)?;
    // Construction validates the full candidate set through the same source
    // path later used for scoring, but is performed only once by run_loaded.
    let receipt = serde_json::json!({
        "schema_version": 1, "sha256": super::output::sha256_hex(bytes),
        "as_of": evidence.as_of, "provenance": evidence.provenance,
        "currency_treatment": evidence.currency_treatment,
        "cad_cash": evidence.cad_cash,
        "broker_cad_cash": evidence.broker_cash.iter().filter_map(|(name,report)|
            report.cad.as_ref().map(|cad| (name,cad))).collect::<BTreeMap<_,_>>(),
        "cad_inheritance": "existing_eligible_irc1014_date_of_death_fmv_convention",
        "scope": "supplied_tax_cost_and_property_evidence", "independently_verified": false,
        "acquisition_history": history_receipt,
        "fund_distributions": fund_receipt,
        "observed_custody": observed.receipt,
        "canadian_finalization": {"mode":"proved_books", "sha256":null,
            "source":"period_end_matching_on_the_proved_books"},
    });
    Ok((loaded, source, receipt))
}

/// Saved account/member names and source row coordinates are independent of
/// compilation UUIDs. The enclosing input hash binds the complete source facts.
fn source_names(loaded: &plan_loader::LoadedPlan) -> Result<tax::custody_identity::Names> {
    let mut names = tax::custody_identity::Names::default();
    for (name, id) in &loaded.compiled.members {
        ensure!(
            names.members.insert(*id, name.clone()).is_none(),
            "duplicate compiled member identity"
        );
    }
    for bound in plan_loader::retirement::bind_continuation(
        &loaded.expanded,
        &loaded.compiled.log,
        &loaded.compiled.members,
    )? {
        ensure!(
            names
                .accounts
                .insert(bound.id, format!("saved/{}", bound.contract.name))
                .is_none(),
            "duplicate compiled account identity"
        );
    }
    for cash in
        portfolio::broker_cash::openings(&loaded.compiled.log).map_err(anyhow::Error::msg)?
    {
        let parent = names
            .account(cash.investment_account)
            .map_err(anyhow::Error::msg)?
            .to_owned();
        let label = format!("broker_cash/{parent}");
        ensure!(
            names.accounts.insert(cash.cash_account, label).is_none(),
            "duplicate derived cash identity"
        );
        if let Some(cad) = cash.cad {
            let label = format!("broker_cad_cash/{parent}");
            ensure!(
                names.accounts.insert(cad.account, label).is_none(),
                "duplicate derived CAD cash identity"
            );
        }
    }
    let accounts = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    ensure!(
        accounts.keys().eq(names.accounts.keys()),
        "source names must cover every account"
    );
    let holdings = portfolio::project_holdings(&loaded.compiled.log)?;
    for (account, held) in &holdings.per_account {
        for (row, lot) in held.lots.iter().enumerate() {
            ensure!(
                names
                    .lots
                    .insert((*account, lot.id), format!("source_row/{row}"))
                    .is_none(),
                "duplicate source lot identity"
            );
        }
    }
    names.validate().map_err(anyhow::Error::msg)?;
    Ok(names)
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use serde_json::{Value, json};

    pub(crate) fn acquisition_report(loaded: &plan_loader::LoadedPlan, name: &str) -> Value {
        let accounts = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )
        .unwrap();
        let account = accounts
            .iter()
            .find(|a| a.contract.name == name)
            .unwrap()
            .id;
        let holdings = portfolio::project_holdings(&loaded.compiled.log).unwrap();
        let sources = events::project(
            &loaded.compiled.log,
            &portfolio::OpeningLotSourcesProjection,
            None,
        )
        .unwrap();
        let mut positions = vec![];
        let mut executions = vec![];
        let mut positions_sha256 = None;
        for lot in &holdings.per_account[&account].lots {
            let Some(source) = sources.get(&(account, lot.id)) else {
                continue;
            };
            positions_sha256 = Some(&source.positions_sha256);
            let security = json!({"symbol":lot.symbol,"conid":"fixture-security","assetCategory":"STK","currency":"USD"});
            positions.push(json!({"position_row":source.position_row,"security":security,
                "remaining_quantity":lot.quantity.amount().to_string(),"purchased_at":lot.purchased_at.unwrap(),
                "holding_period_start":lot.acquired_at,"originating_transaction_id":source.originating_transaction_id,
                "originating_order_id":source.originating_order_id}));
            if let Some(transaction) = &source.originating_transaction_id {
                executions.push(json!({"source_row":source.position_row,"trade_id":format!("purchase-{}",source.position_row),
                    "transaction_id":transaction,"order_id":source.originating_order_id,"security":security,
                    "trade_date":lot.purchased_at.unwrap(),"signed_quantity":lot.quantity.amount().to_string(),
                    "open_close":"O","buy_sell":"BUY"}));
            }
        }
        positions.sort_by_key(|p| p["position_row"].as_u64().unwrap());
        json!({"schema_version":1,"source":{"format":"ibkr-flex-xml","statement_sha256":"a".repeat(64),
            "positions_sha256":positions_sha256.unwrap()},
            "coverage":{"account_id":"synthetic-broker","base_currency":"USD","from_date":"2020-01-01",
                "through_date":"2026-10-02","scope":"reported_account_only"},
            "executions":executions,"open_positions":positions,"trade_adjustments":[],"corporate_actions":[],
            "transfers":[],"cash_transactions":[],"reconciliation":{"status":"not_reconciled","replacement_capacity":null}})
    }

    #[test]
    fn original_acquisition_evidence_is_bound_without_inventing_capacity() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let mut value = evidence(&original, &source, base);
            value["acquisition_history"] = json!({"broker":acquisition_report(&original,"broker")});
            let mut prior = None;
            let mut prior_binding = None;
            for _ in 0..2 {
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                let (_, rebound, receipt) =
                    load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req).unwrap();
                let history = &receipt["acquisition_history"];
                assert_eq!(history["replacement_capacity_seeded"], false);
                assert_eq!(history["replacement_capacity_established"], false);
                assert_eq!(history["household_history_complete"], false);
                assert_eq!(history["unreported_named_accounts"], json!(["other"]));
                let broker = &history["accounts"]["broker"];
                assert_eq!(broker["unobserved_days_after_report"], 3);
                assert_eq!(broker["bound_positions"], 1);
                assert_eq!(broker["reported_purchases"], 1);
                assert_eq!(broker["unresolved_positions"], 0);
                assert_eq!(broker["inventory_sha256"].as_str().unwrap().len(), 64);
                assert!(broker.get("inventory").is_none());
                let binding = rebound
                    .opening
                    .named_binding_sha256(rebound.names.as_ref().unwrap())
                    .unwrap();
                if let Some(previous) = &prior_binding {
                    assert_eq!(&binding, previous);
                }
                prior_binding = Some(binding.clone());
                let mut without_history = rebound.opening.clone();
                without_history.acquisition_history = Default::default();
                assert_ne!(
                    binding,
                    without_history
                        .named_binding_sha256(rebound.names.as_ref().unwrap())
                        .unwrap()
                );
                assert_eq!(
                    without_history
                        .named_binding_sha256(rebound.names.as_ref().unwrap())
                        .unwrap(),
                    source
                        .opening
                        .named_binding_sha256(&source_names(&original).unwrap())
                        .unwrap()
                );
                if let Some(previous) = &prior {
                    assert_eq!(history, previous);
                }
                prior = Some(history.clone());
            }
            let mut no_execution = value.clone();
            no_execution["acquisition_history"]["broker"]["executions"] = json!([]);
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let (_, _, receipt) = load_bytes(
                &serde_json::to_vec(&no_execution).unwrap(),
                base,
                loaded,
                &req,
            )
            .unwrap();
            let inventory = &receipt["acquisition_history"]["accounts"]["broker"];
            assert_eq!(inventory["unresolved_positions"], 1);
            assert_eq!(inventory["reported_purchases"], 0);
            assert_ne!(receipt["acquisition_history"], prior.unwrap());
        });
    }

    #[test]
    fn original_history_survives_partial_and_full_sales_without_granting_capacity() {
        use crate::opening_trades::batch::PreparedBatch;
        use sim::opening_sales::{PairedOpening, initial_state};
        crate::opening_trades::tests::with_native_source_fixture(
            |original, mut req, source, path| {
                let base = path.parent().unwrap();
                let mut value = evidence(&original, &source, base);
                let mut report = acquisition_report(&original, "broker");
                // Both buys are wholly absent from current holdings. Preserve their
                // original executions, including the statutory boundary, without
                // inferring either zero or unused capacity from that absence.
                let security = report["open_positions"][0]["security"].clone();
                for (index, day) in ["2026-09-05", "2026-09-04"].iter().enumerate() {
                    report["executions"].as_array_mut().unwrap().push(json!({
                        "source_row":10+index,"trade_id":format!("prior-{index}"),
                        "transaction_id":format!("prior-transaction-{index}"),
                        "security":security,"trade_date":day,"signed_quantity":"12.125",
                        "open_close":"O","buy_sell":"BUY"
                    }));
                }
                value["acquisition_history"] = json!({"broker":report,
                    "other":acquisition_report(&original,"other")});
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                let (loaded, source, _) =
                    load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req).unwrap();
                let original_history = source.opening.acquisition_history.clone();
                let account = req.validate(&loaded).unwrap();
                // The supported post-sale matcher can consume the entire
                // fifty-share loss. It must not erase the unresolved prior buys.
                req.candidates[0].fees_usd = 0.;
                req.candidates[0].buys[0].quantity = 50.;
                req.candidates[0].buys[0].value_usd = 5000.;
                for fraction in [0.5, 1.] {
                    req.candidates[0].sales[0].fraction = fraction;
                    let batch =
                        PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source))
                            .unwrap();
                    let hold = batch.arm("hold").unwrap();
                    let arm = batch.arm(&req.candidates[0].id).unwrap();
                    let pair = arm.custody.as_ref().unwrap();
                    for opening in [
                        pair.adopted(),
                        pair.executed(),
                        pair.for_reference().executed(),
                    ] {
                        assert_eq!(opening.acquisition_history, original_history);
                    }
                    let hold_state =
                        initial_state(&hold.log, Some(value_date()), Some(pair.adopted().clone()))
                            .unwrap();
                    assert!(hold_state.prior_acquisition_candidates().is_empty());
                    let state =
                        initial_state(&arm.log, Some(value_date()), Some(pair.executed().clone()))
                            .unwrap();
                    assert_eq!(
                        state.original_acquisition_history(),
                        Some(&original_history)
                    );
                    assert_eq!(
                        state.clone().original_acquisition_history(),
                        Some(&original_history)
                    );
                    let candidates = state.prior_acquisition_candidates();
                    assert_eq!(candidates.len(), 3, "{candidates:?}");
                    // Actual purchase was October 1; the adjusted holding start
                    // is in 2020. Screening must not use the latter date.
                    let surviving = candidates
                        .iter()
                        .find(|c| {
                            c.purchase_account == account && c.purchase.trade_id == "purchase-0"
                        })
                        .unwrap();
                    assert_eq!(
                        surviving.purchase.purchased_at,
                        Date::from_ymd(2026, 10, 1).unwrap()
                    );
                    assert_eq!(
                        candidates
                            .iter()
                            .filter(|c| c.purchase_account != account)
                            .count(),
                        1
                    );
                    let prior = candidates
                        .iter()
                        .find(|c| c.purchase.trade_id == "prior-0")
                        .unwrap();
                    assert_eq!(prior.purchase.original_quantity, Decimal::new(12125, 3));
                    assert_eq!(prior.purchase.linked_remaining_quantity, Decimal::ZERO);
                    assert!(
                        candidates
                            .iter()
                            .all(|c| c.unused_replacement_capacity.is_none())
                    );
                    let review = arm.original_acquisition_review.as_ref().unwrap();
                    assert_eq!(review["reported_accounts"], 2);
                    assert_eq!(review["observed_prior_purchase_candidates"], 3);
                    assert_eq!(review["loss_sales_with_observed_prior_candidates"], 1);
                    assert_eq!(review["tax_eligibility_evaluated"], false);
                    // Tax arithmetic remains that of the existing supported matcher.
                    // Supplied historical records must not reapply adjustments.
                    let mut no_history = pair.executed().clone();
                    no_history.acquisition_history = Default::default();
                    assert!(
                        PairedOpening::new(pair.adopted().clone(), no_history.clone()).is_err()
                    );
                    let without =
                        initial_state(&arm.log, Some(value_date()), Some(no_history)).unwrap();
                    assert_eq!(state.total_balance(), without.total_balance());
                    let mut missing_sale = events::EventLog::in_memory();
                    for env in arm
                        .log
                        .iter()
                        .filter(|e| e.variant != "OpeningExecution::Sale")
                    {
                        missing_sale.append(env.clone()).unwrap();
                    }
                    let error = initial_state(
                        &missing_sale,
                        Some(value_date()),
                        Some(pair.executed().clone()),
                    )
                    .unwrap_err();
                    assert!(
                        error.to_string().contains("shares plus opening sales"),
                        "{error}"
                    );
                }
            },
        );
    }

    fn value_date() -> Date {
        Date::from_ymd(2026, 10, 5).unwrap()
    }

    #[test]
    fn acquisition_evidence_rejects_wrong_account_changed_position_and_future_coverage() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let mut value = evidence(&original, &source, base);
            value["acquisition_history"] = json!({"broker":acquisition_report(&original,"broker")});
            for (pointer, replacement) in [
                (
                    "/acquisition_history/broker/open_positions/0/remaining_quantity",
                    json!("99"),
                ),
                (
                    "/acquisition_history/broker/source/positions_sha256",
                    json!("b".repeat(64)),
                ),
                (
                    "/acquisition_history/broker/coverage/through_date",
                    json!("2026-10-06"),
                ),
                (
                    "/acquisition_history/broker/reconciliation/replacement_capacity",
                    json!("100"),
                ),
            ] {
                let mut changed = value.clone();
                *changed.pointer_mut(pointer).unwrap() = replacement;
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                assert!(
                    load_bytes(&serde_json::to_vec(&changed).unwrap(), base, loaded, &req).is_err(),
                    "{pointer}"
                );
            }
            value["acquisition_history"] = json!({"other":value["acquisition_history"]["broker"]});
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let error = load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req)
                .err()
                .unwrap();
            assert!(error.to_string().contains("different saved account"));
        });
    }

    pub(crate) fn evidence(
        loaded: &plan_loader::LoadedPlan,
        source: &CustodySource,
        base: &Path,
    ) -> Value {
        let named = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )
        .unwrap();
        let holdings = portfolio::project_holdings(&loaded.compiled.log).unwrap();
        let sources = events::project(
            &loaded.compiled.log,
            &portfolio::OpeningLotSourcesProjection,
            None,
        )
        .unwrap();
        let mut securities = BTreeMap::new();
        for account in &named {
            if !matches!(
                account.contract.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) {
                continue;
            }
            let lots: Vec<_> = holdings.per_account[&account.id].lots.iter().enumerate().map(|(row, lot)| {
                let (identity, scale) = source.opening.custody.property_units(account.id, lot.id).unwrap();
                json!({"row":row,"symbol":lot.symbol,"quantity":lot.quantity.amount().to_string(),
                    "us_basis":lot.us_basis,"cad_cost":lot.ca_cost,
                    "reported_source":sources.get(&(account.id, lot.id)),
                    "property":{"identity":identity,"shares_per_native_unit":scale.to_string()}})
            }).collect();
            let properties: BTreeMap<_,_> = source.opening.purchase_properties[&account.id].iter()
                .map(|(s,p)| (s.clone(), json!({"identity":p.property,"shares_per_native_unit":p.shares_per_native_unit.to_string()}))).collect();
            securities.insert(account.contract.name.clone(), json!({"lots":lots,
                "purchases":source.opening.purchase_policies[&account.id],"purchase_properties":properties}));
        }
        let mut broker_cash = BTreeMap::new();
        for cash in portfolio::broker_cash::openings(&loaded.compiled.log).unwrap() {
            let account = named
                .iter()
                .find(|a| a.id == cash.investment_account)
                .unwrap();
            broker_cash.insert(account.contract.name.clone(), json!({"reported_at":cash.reported_at,
                "positions_sha256":cash.positions_sha256,"cad_to_usd":source.opening.valuation.cad_to_usd().to_string()}));
        }
        let reserve = source.opening.cash_reserve.map(|reserve| {
            let sources = portfolio::broker_cash::openings(&loaded.compiled.log).unwrap();
            let parent = sources
                .iter()
                .find(|c| c.cash_account == reserve.account)
                .unwrap()
                .investment_account;
            let name = &named.iter().find(|a| a.id == parent).unwrap().contract.name;
            json!({"broker_account":name,"target_real_usd":reserve.target_real_usd,"coverage":reserve.coverage})
        });
        let costs: BTreeMap<_, _> = loaded
            .compiled
            .members
            .iter()
            .filter_map(|(name, id)| {
                source
                    .opening
                    .usd_cash
                    .as_ref()
                    .unwrap()
                    .owner_cost(*id)
                    .ok()
                    .map(|cost| (name.clone(), cost))
            })
            .collect();
        json!({"schema_version":2,"as_of":"2026-10-05",
            "household_inputs_sha256":crate::score_provenance::inputs_sha256(&loaded.expanded,base).unwrap(),
            "provenance":"synthetic explicit source-cost fixture", "securities":securities,
            "broker_cash":broker_cash,"currency_treatment":"individual_capital_usd",
            "usd_currency_cost_cad":costs,"minimum_cash_usd":source.minimum_cash_usd,
            "cash_reserve":reserve})
    }

    #[test]
    fn refuses_legacy_cost_units_before_loading_lots() {
        let old = br#"{"schema_version":1,"securities":{"old":{"lots":[{"us_per_unit":"3"}]}}}"#;
        let err = super::parse_evidence(old).err().unwrap();
        assert!(err.to_string().contains("whole-lot us_basis and cad_cost"));
    }

    #[test]
    fn evidence_rebinds_fresh_compilations_without_inventing_cost_or_property() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let value = evidence(&original, &source, base);
            let file = base.join("accounting.json");
            std::fs::write(&file, serde_json::to_vec(&value).unwrap()).unwrap();
            let mut prior = None;
            for _ in 0..2 {
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                let (loaded, rebound, receipt) = load(&file, base, loaded, &req).unwrap();
                assert_eq!(receipt["independently_verified"], false);
                assert_eq!(evidence(&loaded, &rebound, base), value);
                let account = req.validate(&loaded).unwrap();
                let prepared = super::super::opening_trades::batch::PreparedBatch::new(
                    &req,
                    &loaded.compiled.log,
                    account,
                    Some(&rebound),
                )
                .unwrap();
                let arm = prepared.arm(&req.candidates[0].id).unwrap();
                let custody = arm.custody.as_ref().unwrap();
                let identity =
                    serde_json::to_value(custody.comparison_identity().unwrap()).unwrap();
                assert_eq!(identity["identity_scope"], "named_source_custody_v1");
                assert_ne!(identity["adopted_sha256"], identity["executed_sha256"]);
                let reference = custody.for_reference().comparison_identity().unwrap();
                assert_eq!(reference.adopted_sha256, reference.executed_sha256);
                let raw = custody.adopted().binding_sha256().unwrap();
                if let Some((old_raw, old_identity)) = &prior {
                    assert_ne!(
                        &raw, old_raw,
                        "fixture must actually compile new identities"
                    );
                    assert_eq!(&identity, old_identity);
                }
                prior = Some((raw, identity));
                let state = sim::opening_sales::initial_state(
                    &arm.log,
                    Some(super::super::opening_trades::date(req.as_of)),
                    Some(arm.custody.as_ref().unwrap().executed().clone()),
                )
                .unwrap();
                assert!((state.total_balance() - 21990.).abs() < 1e-8);
            }
        });
    }

    #[test]
    fn named_binding_preserves_costs_contracts_and_rejects_missing_names() {
        crate::opening_trades::tests::with_native_source_fixture(|loaded, _req, source, _path| {
            let names = source_names(&loaded).unwrap();
            let original = source.opening.named_binding_sha256(&names).unwrap();
            let account = source.opening.custody.tax_accounts().next().unwrap().0;
            let (lot, _, units) = source
                .opening
                .custody
                .account_positions(account)
                .unwrap()
                .next()
                .unwrap();
            let mut changed = source.opening.clone();
            changed.custody.sell(account, lot, units).unwrap();
            assert_ne!(original, changed.named_binding_sha256(&names).unwrap());
            let mut omitted_retired = names.clone();
            omitted_retired.lots.remove(&(account, lot));
            assert!(changed.named_binding_sha256(&omitted_retired).is_err());
            let mut changed = source.opening.clone();
            changed
                .purchase_properties
                .get_mut(&account)
                .unwrap()
                .values_mut()
                .next()
                .unwrap()
                .shares_per_native_unit = Decimal::from(2);
            assert_ne!(original, changed.named_binding_sha256(&names).unwrap());
            let pair = sim::opening_sales::PairedOpening::new(
                source.opening.clone(),
                source.opening.clone(),
            )
            .unwrap();
            let mut renamed = names.clone();
            renamed
                .lots
                .get_mut(&(account, lot))
                .unwrap()
                .push_str("/other");
            assert!(pair.with_names(&names, &renamed).is_err());
            let cash = source
                .opening
                .usd_cash
                .as_ref()
                .unwrap()
                .accounts()
                .next()
                .unwrap()
                .0;
            let mut changed = source.opening.clone();
            // Equal units with a different historical cost must remain distinguishable.
            let held = changed.usd_cash.as_ref().unwrap().custody(cash).unwrap();
            let cost = changed
                .usd_cash
                .as_ref()
                .unwrap()
                .owner_cost(held.owner)
                .unwrap();
            changed.usd_cash = Some(
                tax::ca::currency::usd_cash::Book::from_opening(
                    BTreeMap::from([(
                        cash,
                        tax::ca::currency::usd_cash::Custody {
                            owner: held.owner,
                            units: held.units.to_currency().unwrap(),
                        },
                    )]),
                    &BTreeMap::from([(held.owner, cost + Currency::from_f64(1.))]),
                )
                .unwrap(),
            );
            assert_ne!(original, changed.named_binding_sha256(&names).unwrap());
            let mut changed = source.opening.clone();
            changed.cash_reserve = Some(BoundCashReserve {
                account: cash,
                target_real_usd: 100.,
                coverage: Default::default(),
            });
            assert_ne!(original, changed.named_binding_sha256(&names).unwrap());
            for missing in 0..3 {
                let mut bad = names.clone();
                match missing {
                    0 => bad.accounts.clear(),
                    1 => bad.members.clear(),
                    _ => bad.lots.clear(),
                }
                assert!(source.opening.named_binding_sha256(&bad).is_err());
            }
            let mut duplicate = names.clone();
            for name in duplicate.accounts.values_mut() {
                *name = "same".into();
            }
            assert!(source.opening.named_binding_sha256(&duplicate).is_err());
        });
    }

    #[test]
    fn authored_cash_joins_currency_custody_without_synthetic_securities() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let mut value = evidence(&original, &source, base);
            let mut yaml: serde_yaml::Value =
                serde_yaml::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            let owner = original.expanded.accounts.as_ref().unwrap()[0]
                .owner
                .clone()
                .unwrap();
            yaml["accounts"].as_sequence_mut().unwrap().push(
                serde_yaml::from_str(&format!(
                    "{{name: savings, owner: {owner}, type: cash, balance: 100}}"
                ))
                .unwrap(),
            );
            std::fs::write(&path, serde_yaml::to_string(&yaml).unwrap()).unwrap();
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            value["household_inputs_sha256"] =
                json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
            // Explicit fixture cost for the owner's enlarged USD pool. This is
            // historical input, deliberately not inferred from today's FX.
            let old: Currency<CAD> =
                serde_json::from_value(value["usd_currency_cost_cad"][&owner].clone()).unwrap();
            value["usd_currency_cost_cad"][&owner] = json!(old + Currency::from_f64(123.));
            let bytes = serde_json::to_vec(&value).unwrap();
            let (loaded, rebound, _) = load_bytes(&bytes, base, loaded, &req).unwrap();
            let names = rebound.names.as_ref().unwrap();
            let book = rebound.opening.usd_cash.as_ref().unwrap();
            let (cash, held) = book
                .accounts()
                .find(|(id, _)| names.account(*id).unwrap() == "saved/savings")
                .unwrap();
            assert_eq!(held.units, Currency::from_f64(100.));
            let holdings = portfolio::project_holdings(&loaded.compiled.log).unwrap();
            assert!(holdings.per_account[&cash].lots.is_empty());
            // The existing ACB primitive stores a Decimal per-unit average;
            // a repeating average can differ at the final Decimal digit.
            assert!(
                (book.owner_cost(held.owner).unwrap() - old - Currency::from_f64(123.))
                    .amount()
                    .abs()
                    < Decimal::new(1, 20)
            );
            let prepared = super::super::opening_trades::batch::PreparedBatch::new(
                &req,
                &loaded.compiled.log,
                req.validate(&loaded).unwrap(),
                Some(&rebound),
            )
            .unwrap();
            let arm = prepared.arm(&req.candidates[0].id).unwrap();
            let state = sim::opening_sales::initial_state(
                &arm.log,
                Some(super::super::opening_trades::date(req.as_of)),
                Some(arm.custody.as_ref().unwrap().executed().clone()),
            )
            .unwrap();
            assert!((state.total_balance() - 22090.).abs() < 1e-8);
            assert_eq!(
                state.usd_cash_book().unwrap().custody(cash).unwrap().units,
                Currency::from_f64(100.)
            );
            assert_eq!(state.account(&cash).unwrap().equity.value(), 0.);

            // Display-only CAD metadata must not silently enter the USD book,
            // even though the legacy compiled account itself is tagged USD.
            let mut foreign =
                plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let cash = foreign
                .expanded
                .accounts
                .as_mut()
                .unwrap()
                .iter_mut()
                .find(|a| a.name == "savings")
                .unwrap();
            cash.currency = plan_loader::schema::CurrencyYaml::Cad;
            value["household_inputs_sha256"] =
                json!(crate::score_provenance::inputs_sha256(&foreign.expanded, base).unwrap());
            let error = load_bytes(&serde_json::to_vec(&value).unwrap(), base, foreign, &req)
                .err()
                .unwrap();
            assert!(
                error.to_string().contains("need native CAD custody"),
                "{error}"
            );
        });
    }

    #[test]
    fn cad_bank_source_preserves_wealth_and_requires_explicit_cost_units_and_scope() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let mut value = evidence(&original, &source, base);
            let mut yaml: serde_yaml::Value =
                serde_yaml::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            let owner = original.expanded.accounts.as_ref().unwrap()[0]
                .owner
                .clone()
                .unwrap();
            let usd = Decimal::from(1000) * req.valuation().unwrap().cad_to_usd();
            yaml["accounts"].as_sequence_mut().unwrap().push(serde_yaml::from_str(&format!(
                "{{name: cad-bank, owner: {owner}, type: cash, currency: cad, native_balance: 1000, balance: {usd}}}"
            )).unwrap());
            std::fs::write(&path, serde_yaml::to_string(&yaml).unwrap()).unwrap();
            let load = || plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            value["household_inputs_sha256"] =
                json!(crate::score_provenance::inputs_sha256(&load().expanded, base).unwrap());
            value["cad_cash"] = json!({"cad-bank": {
                "owner": owner, "reported_at": value["as_of"], "provenance": "synthetic dated bank statement and cost ledger",
                "units_cad": Currency::<CAD>::from_f64(1000.), "cost_usd": Currency::<USD>::from_f64(600.),
                "basis_method": "consistent_pro_rata_bank_accounts", "treatment": "section988_investment"
            }});
            let (loaded, rebound, receipt) =
                load_bytes(&serde_json::to_vec(&value).unwrap(), base, load(), &req).unwrap();
            assert_eq!(receipt["cad_cash"], value["cad_cash"]);
            let cash = rebound.opening.cad_cash.as_ref().unwrap();
            let (id, held) = cash.book().accounts().next().unwrap();
            assert_eq!(held.units, Currency::<CAD>::from_f64(1000.));
            assert_eq!(held.cost, Currency::<USD>::from_f64(600.));
            assert_eq!(
                rebound.names.as_ref().unwrap().account(id).unwrap(),
                "saved/cad-bank"
            );
            assert!(
                rebound
                    .opening
                    .usd_cash
                    .as_ref()
                    .unwrap()
                    .custody(id)
                    .is_err()
            );
            let prepared = super::super::opening_trades::batch::PreparedBatch::new(
                &req,
                &loaded.compiled.log,
                req.validate(&loaded).unwrap(),
                Some(&rebound),
            )
            .unwrap();
            let arm = prepared.arm(&req.candidates[0].id).unwrap();
            let state = sim::opening_sales::initial_state(
                &arm.log,
                Some(super::super::opening_trades::date(req.as_of)),
                Some(arm.custody.as_ref().unwrap().executed().clone()),
            )
            .unwrap();
            assert!(
                (state.total_balance() - 21990. - usd.to_string().parse::<f64>().unwrap()).abs()
                    < 1e-8
            );
            strategy::conditional_plan::native::NativePolicy::validate_book(&state).unwrap();
            assert_eq!(state.account(&id).unwrap().currency, CurrencyFacet::Cad);
            assert!(state.account(&id).unwrap().lots_iter().next().is_none());
            assert_eq!(
                state.cad_cash_book().unwrap().book().custody(id).unwrap(),
                held
            );
            for (field, bad) in [
                ("owner", json!("unknown")),
                ("reported_at", json!("2099-01-01")),
                ("provenance", json!("")),
                ("units_cad", json!(999)),
                ("cost_usd", json!(-1)),
                ("treatment", json!("personal")),
                ("basis_method", json!("highest_basis_first")),
            ] {
                let mut changed = value.clone();
                changed["cad_cash"]["cad-bank"][field] = bad;
                assert!(
                    load_bytes(&serde_json::to_vec(&changed).unwrap(), base, load(), &req).is_err(),
                    "accepted bad {field}"
                );
            }
            for field in ["units_cad", "cost_usd", "treatment"] {
                let mut changed = value.clone();
                changed["cad_cash"]["cad-bank"]
                    .as_object_mut()
                    .unwrap()
                    .remove(field);
                assert!(
                    load_bytes(&serde_json::to_vec(&changed).unwrap(), base, load(), &req).is_err(),
                    "inferred missing {field}"
                );
            }
        });
    }

    #[test]
    fn incomplete_changed_or_substituted_evidence_cannot_admit_a_source() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let valid = evidence(&original, &source, base);
            let account = valid["securities"]
                .as_object()
                .unwrap()
                .keys()
                .next()
                .unwrap();
            let mutations = [
                (
                    "/household_inputs_sha256".to_string(),
                    json!("0".repeat(64)),
                ),
                ("/usd_currency_cost_cad".into(), json!({})),
                ("/currency_treatment".into(), json!("unspecified")),
                (
                    format!("/securities/{account}/lots/0/quantity"),
                    json!("101"),
                ),
                (format!("/securities/{account}/lots/0/cad_cost"), json!("0")),
                (
                    format!("/securities/{account}/lots/0/reported_source"),
                    Value::Null,
                ),
                (
                    format!("/securities/{account}/lots/0/property/shares_per_native_unit"),
                    json!("0"),
                ),
                (
                    format!("/securities/{account}/lots/0/property/identity"),
                    json!(" "),
                ),
                (format!("/securities/{account}/lots"), json!([])),
            ];
            for (pointer, replacement) in mutations {
                let mut changed = valid.clone();
                *changed.pointer_mut(&pointer).unwrap() = replacement;
                let file = base.join("changed-accounting.json");
                std::fs::write(&file, serde_json::to_vec(&changed).unwrap()).unwrap();
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                assert!(
                    load(&file, base, loaded, &req).is_err(),
                    "accepted {pointer}"
                );
            }
        });
    }
}

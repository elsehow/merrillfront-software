//! vererr: conditional tax-cost replay, not an optimized after-tax policy.
//! Decisions come from the fast path; both ledgers replay those SAME decisions.
//! Public detailed-engine realization, reinvestment and settlement primitives
//! retain native basis and cross-year banks. No tax/retirement cancellation.
use super::*;
use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::{
    AccountType,
    currency::{Currency, USD},
    id::{AccountId, MemberId},
};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::realization::{Realization, realize_taxable_withdrawal_at_fx};
use tax::annual::Jurisdiction;
use tax::projection::TaxReturnProjection;

#[derive(Clone)]
struct Account {
    id: AccountId,
    owner: MemberId,
    state: PortfolioState,
}
impl Account {
    fn balance(&self) -> f64 {
        self.state.total_balance()
    }
    fn observe_realization(&self, realization: &Realization, at: Date, ledger: &mut Taxes) {
        for line in &realization.income {
            ledger.observe(
                self.owner,
                at,
                line.facet,
                line.amount,
                sim::realization::gain_currency(line.facet),
            );
        }
    }
    fn realize(&mut self, realization: Realization, at: Date, ledger: &mut Taxes) {
        self.observe_realization(&realization, at, ledger);
        self.state.drain_lots(&self.id, &realization.decrements);
    }
    fn draw(&mut self, amount: f64, at: Date, ledger: &mut Taxes) {
        if amount <= 0.0 || self.balance() <= 0.0 {
            return;
        }
        let receipts = self.state.withdraw_tax_attribution(
            &BTreeMap::from([(self.id, Currency::from_f64_retain(amount))]),
            at,
        );
        for (_, receipt) in receipts {
            self.observe_realization(&receipt.equity, at, ledger);
            self.observe_realization(&receipt.bond, at, ledger);
        }
    }

    fn credit(&mut self, amount: f64, at: Date) {
        self.state
            .apply_exogenous_credit(&BTreeMap::from([(self.id, Currency::from_f64(amount))]), at);
    }
    fn grow(
        &mut self,
        sf: f32,
        stock: f64,
        bond: f64,
        at: Date,
        ledger: &mut Taxes,
        counter: &mut u64,
    ) {
        let a = self.state.account(&self.id).unwrap();
        let p =
            sim::rebalance::plan_rebalance(a.equity.value(), a.bond.value(), sf as f64, 0.0, 0.0);
        let e = realize_taxable_withdrawal_at_fx(
            &a.equity,
            p.equity_sell,
            at,
            self.state.tax_cad_to_usd(),
        );
        let b =
            realize_taxable_withdrawal_at_fx(&a.bond, p.bond_sell, at, self.state.tax_cad_to_usd());
        self.realize(e, at, ledger);
        self.realize(b, at, ledger);
        self.state
            .apply_rebalance(&self.id, p.equity_sell, p.bond_sell, at, 1, counter);
        self.state.fold_accounts(AccountFold {
            at,
            aggregate_ending_balance: self.balance()
                * (1.0 + sf as f64 * stock + (1.0 - sf as f64) * bond),
            stock_fraction: sf,
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: stock,
            returns_b: bond,
            withdrawal_total: 0.0,
            attribution: &BTreeMap::new(),
            income: 0.0,
        });
        self.state.coalesce_long_term_lots(at);
    }
}
struct Taxes {
    us: TaxReturnProjection<USD>,
    ca: BTreeMap<MemberId, TaxReturnProjection<domain::currency::CAD>>,
    threader: tax_optimize::YearThreader,
}
impl Taxes {
    fn new(loaded: &plan_loader::LoadedPlan, end: Date) -> Result<Self> {
        let (banks, carry) =
            crate::tax_inputs::seed_loss_carryovers(&loaded.authored, &loaded.compiled.members)?;
        let (us, mut ca) =
            tax_optimize::per_member_returns(&loaded.compiled.log, end, banks.keys().copied());
        for &owner in loaded.compiled.members.values() {
            ca.entry(owner)
                .or_insert_with(|| TaxReturnProjection::new_for_member(Jurisdiction::Ca, owner));
        }
        Ok(Self {
            us,
            ca,
            threader: tax_optimize::YearThreader::new(banks, carry)
                .with_household(tax_optimize::household_from_log(&loaded.compiled.log)?),
        })
    }
    fn observe(
        &mut self,
        member: MemberId,
        at: Date,
        tax: TaxFacet,
        amount: f64,
        currency: CurrencyFacet,
    ) {
        let event = CashflowEvent::IncomeObserved {
            id: "tax-replay".into(),
            category: "investment".into(),
            member,
            amount: Currency::from_f64(amount),
            at,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax,
                social_insurance: Default::default(),
                currency,
            },
        };
        self.us.observe(&event);
        self.ca.get_mut(&member).unwrap().observe(&event);
    }
    fn settle(&mut self, year: i32) -> Result<f64> {
        let year = tax::TaxYear(year);
        let ca = self
            .ca
            .iter()
            .map(|(id, p)| (*id, p.return_for_year(year)))
            .collect();
        Ok(self
            .threader
            .settle(
                &self.us.return_for_year(year),
                &ca,
                BTreeSet::new(),
                tax::us::federal::FilingStatus::MarriedJoint,
            )
            .context("replay tax settlement failed")?
            .total()
            .to_f64_lossy())
    }
}
fn total(accounts: &[Account]) -> f64 {
    accounts.iter().map(Account::balance).sum()
}
fn draw(accounts: &mut [Account], amount: f64, at: Date, ledger: &mut Taxes) -> f64 {
    let wealth = total(accounts);
    let funded = amount.min(wealth).max(0.0);
    if wealth > 0.0 {
        for a in accounts {
            let part = funded * a.balance() / wealth;
            a.draw(part, at, ledger);
        }
    }
    (amount - funded).max(0.0)
}
fn credit(accounts: &mut [Account], amount: f64, at: Date, weights: &BTreeMap<MemberId, f64>) {
    let weight_sum = weights.values().sum::<f64>();
    let wealth = total(accounts);
    let count = accounts.len() as f64;
    let owner_wealth: BTreeMap<_, _> = accounts
        .iter()
        .map(|a| {
            (
                a.owner,
                accounts
                    .iter()
                    .filter(|b| b.owner == a.owner)
                    .map(Account::balance)
                    .sum::<f64>(),
            )
        })
        .collect();
    let owner_count: BTreeMap<_, _> = accounts
        .iter()
        .map(|a| {
            (
                a.owner,
                accounts.iter().filter(|b| b.owner == a.owner).count() as f64,
            )
        })
        .collect();
    for a in accounts {
        let fraction = if weight_sum > 0.0 {
            weights.get(&a.owner).copied().unwrap_or(0.0) / weight_sum
                * if owner_wealth[&a.owner] > 0.0 {
                    a.balance() / owner_wealth[&a.owner]
                } else {
                    1.0 / owner_count[&a.owner]
                }
        } else if wealth > 0.0 {
            a.balance() / wealth
        } else {
            1.0 / count
        };
        a.credit(amount * fraction, at);
    }
}
fn accounts(loaded: &plan_loader::LoadedPlan, fx: f64) -> Result<Vec<Account>> {
    let original = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    let holdings = portfolio::project_holdings(&loaded.compiled.log)?;
    let mut result = vec![];
    for (id, mut account) in original {
        if !matches!(
            account.account_type,
            AccountType::Taxable | AccountType::Cash
        ) {
            continue;
        }
        ensure!(
            account.legal_owners.len() == 1,
            "replay requires sole-owner accounts"
        );
        let owner = *account.legal_owners.first().unwrap();
        let mut holding = holdings
            .per_account
            .get(&id)
            .context("missing account holding")?
            .clone();
        if account.currency == CurrencyFacet::Cad {
            ensure!(
                account.account_type == AccountType::Cash && holding.lots.is_empty(),
                "noncash CAD account requires native-price replay"
            );
            holding.cash = Currency::from_f64(holding.cash.to_f64_lossy() * fx);
        }
        // The preview invests its liquid cash in the chosen portfolio. The
        // replay models that transfer at par, in the SAME owner's taxable sleeve.
        account.currency = CurrencyFacet::Usd;
        account.account_type = AccountType::Taxable;
        let h = portfolio::Holdings {
            per_account: BTreeMap::from([(id, holding)]),
        };
        let mut state =
            PortfolioState::from_holdings_with_accounts(&h, &BTreeMap::from([(id, account)]));
        state.set_cad_to_usd(Some(tax::fx::pinned_cad_usd()));
        state.set_tax_fx_pinned(true);
        result.push(Account { id, owner, state });
    }
    ensure!(!result.is_empty(), "no liquid accounts");
    Ok(result)
}
fn date(bundle: &Bundle, m: usize) -> Date {
    if m == 0 {
        return serde_json::from_value(serde_json::json!(bundle.as_of))
            .expect("validated evaluation date");
    }
    let month = bundle.start_month as usize - 1 + m;
    Date::from_ymd(
        bundle.start_year + (month / 12) as i32,
        (month % 12 + 1) as u32,
        1,
    )
    .unwrap()
}
fn dividends() -> BTreeMap<String, Vec<f64>> {
    sim::global_developed::global_developed_columns(
        sim::global_developed::GlobalEquity::CapWeight,
        sim::global_developed::GlobalSafeAsset::RealTips,
    )
    .into_iter()
    .filter_map(|c| match c {
        sim::block_bootstrap::Column::Sampled { symbol, series }
            if symbol.as_str().starts_with("SYNTH_DIV_") =>
        {
            Some((
                symbol.as_str().to_owned(),
                series.iter().map(|x| x.value().to_f64().unwrap()).collect(),
            ))
        }
        _ => None,
    })
    .collect()
}
fn emit_dividends(
    accounts: &mut [Account],
    idx: usize,
    columns: &BTreeMap<String, Vec<f64>>,
    at: Date,
    taxes: &mut Taxes,
) -> f64 {
    let y = |name: &str| columns[name][idx];
    let yields = sim::foreign_dividend::DividendYields {
        us_qualified: y("SYNTH_DIV_US_QUAL"),
        ca_eligible: y("SYNTH_DIV_CA_ELIG"),
        foreign_qualified: y("SYNTH_DIV_FGN_QUAL"),
        foreign_ordinary: y("SYNTH_DIV_FGN_ORD"),
        withholding_qualified: y("SYNTH_DIV_WHT_QUAL"),
        withholding_ordinary: y("SYNTH_DIV_WHT_ORD"),
    };
    let mut withheld = 0.0;
    for a in accounts {
        for receipt in a.state.emit_account_dividends(&yields, at) {
            let result = receipt.emission;
            for leg in result.legs() {
                taxes.observe(a.owner, at, leg.facet, leg.gross, CurrencyFacet::Usd);
            }
            taxes.observe(
                a.owner,
                at,
                TaxFacet::ForeignWithholdingPaid,
                result.total_withholding(),
                CurrencyFacet::Usd,
            );
            withheld += result.total_withholding();
        }
    }
    withheld
}

pub(super) fn run(bundle: &Bundle, request: Request, hash: String) -> Result<serde_json::Value> {
    let as_of: Date =
        serde_json::from_value(serde_json::json!(bundle.as_of)).context("invalid bundle date")?;
    ensure!(
        as_of.year() == bundle.start_year && as_of.month() == bundle.start_month,
        "inconsistent bundle date"
    );
    ensure!(bundle.schema_version == 4, "unsupported bundle version");
    ensure!(
        !request.selected.is_empty() && request.seed.checked_add(request.paths as u64).is_some(),
        "invalid replay request"
    );
    ensure!(
        (1..=128).contains(&request.paths),
        "tax replay expects 1–128 paths"
    );
    ensure!(
        request.relative_risk_aversion.is_finite() && request.relative_risk_aversion > 0.0,
        "invalid RRA"
    );
    let stocks = shifted(&bundle.stocks, bundle.expected_stock_annual, 0.005);
    let bonds = shifted(&bundle.bonds, bundle.expected_bond_annual, 0.005);
    let stock = stocks.iter().sum::<f64>() / stocks.len() as f64;
    let bond = bonds.iter().sum::<f64>() / bonds.len() as f64;
    let mean = stocks.iter().map(|r| r.ln_1p()).sum::<f64>() / stocks.len() as f64;
    let variance = 12.0
        * stocks
            .iter()
            .map(|r| (r.ln_1p() - mean).powi(2))
            .sum::<f64>()
        / stocks.len() as f64;
    let gamma = request.relative_risk_aversion as f32;
    let sources = shared_sources(bundle, &request.chain, gamma, stock, bond, variance)?;
    let shared = shared_stretches(&sources);
    let drag = 0.995_f64.powf(1.0 / 12.0);
    let div = dividends();
    let dividend_hash = digest(&serde_json::to_vec(&div)?);
    ensure!(
        div.values().all(|v| v.len() == bundle.stocks.len())
            && bundle.bonds.len() == bundle.stocks.len(),
        "dividend/return calendars differ"
    );
    ensure!(
        (bundle.cad_usd - tax::fx::pinned_cad_usd().rate().to_f64().unwrap()).abs() < 1e-12,
        "tax replay requires the pinned FX rate"
    );
    let mut cases = vec![];
    for id in &request.selected {
        let life = bundle
            .lives
            .iter()
            .find(|l| &l.spec.id == id)
            .context("unknown life")?;
        ensure!(
            life.fingerprint == plan_loader::plan_fingerprint(&life.spec.plan)?,
            "plan changed since bundle preparation"
        );
        let loaded =
            plan_loader::load_for_scoring(&life.spec.plan, life.spec.plan.parent(), None, 0, None)?;
        let initial = accounts(&loaded, bundle.cad_usd)?;
        let opening_reserve = total(&initial) - bundle.liquid_wealth_usd;
        ensure!(
            opening_reserve >= -0.01,
            "opening liquid assets do not reconcile"
        );
        let prepaid = loaded
            .compiled
            .log
            .iter()
            .filter_map(|e| match cashflow::codec::decode(e) {
                Ok(CashflowEvent::TaxYearOpening {
                    as_of,
                    tax_paid_usd,
                    tax_paid_cad,
                    ..
                }) if as_of.year() == bundle.start_year => Some(
                    tax_paid_usd.to_f64_lossy()
                        + tax_paid_cad
                            .values()
                            .map(|v| v.to_f64_lossy() * bundle.cad_usd)
                            .sum::<f64>(),
                ),
                _ => None,
            })
            .sum::<f64>();
        let opening_tax = life
            .ordinary_tax_schedule
            .iter()
            .find(|y| y.year == bundle.start_year)
            .context("missing opening tax year")?
            .assessed_tax_usd;
        ensure!(
            (opening_reserve - (opening_tax - prepaid).max(0.0)).abs() < 0.05,
            "opening reserve differs from the prepared tax ledger"
        );
        let n = life.income.len();
        let mut owners = vec![BTreeMap::<MemberId, f64>::new(); n];
        for (ym, flows) in &CashflowView::new(&CashflowState::from_log(&loaded.compiled.log))
            .schedule()
            .by_month
        {
            let m = offset(YearMonth::new(bundle.start_year, bundle.start_month)?, *ym);
            if m < 0 || m as usize >= n {
                continue;
            }
            for f in flows.iter().filter(|f| f.is_income_not_savings()) {
                *owners[m as usize].entry(f.member).or_default() += usd(f, bundle.cad_usd);
            }
        }
        let baseline: BTreeMap<_, _> = life
            .ordinary_tax_schedule
            .iter()
            .map(|y| (y.year, y.assessed_tax_usd))
            .collect();
        let engine =
            housing::Engine::new(life, bundle.liquid_wealth_usd, gamma, stock, bond, variance);
        let fallback = policy(life, bundle.liquid_wealth_usd, gamma, stock, bond, variance);
        let schedule = continuation(&fallback, engine.as_ref(), &shared);
        for planned in [true, false] {
            let mut rows = vec![];
            for seed in request.seed..request.seed + request.paths as u64 {
                let indices = sim::block_bootstrap::block_bootstrap_indices(
                    seed,
                    120,
                    0,
                    n as u32,
                    stocks.len() as u32,
                );
                let mut reference = initial.clone();
                let mut control = initial.clone();
                let mut taxes = Taxes::new(&loaded, date(bundle, n))?;
                let mut control_taxes = Taxes::new(&loaded, date(bundle, n))?;
                draw(
                    &mut reference,
                    opening_reserve.max(0.0),
                    date(bundle, 0),
                    &mut taxes,
                );
                draw(
                    &mut control,
                    opening_reserve.max(0.0),
                    date(bundle, 0),
                    &mut control_taxes,
                );
                let mut policy_state = schedule.initial();
                let mut balance = bundle.liquid_wealth_usd;
                let mut discount = 1.0;
                let mut pv_gap = 0.0;
                let mut control_error = 0.0_f64;
                let mut unfunded = 0.0;
                let mut counter = 0;
                let mut last_year = bundle.start_year;
                let mut tax_paid = 0.0;
                let mut flat_paid = 0.0;
                for (m, &idx) in indices.iter().enumerate() {
                    let at = date(bundle, m);
                    if at.year() != last_year {
                        let liability = taxes.settle(last_year)?
                            - baseline
                                .get(&last_year)
                                .copied()
                                .context("missing ordinary-tax baseline year")?;
                        pv_gap += liability * discount;
                        tax_paid += liability;
                        if liability > 0.0 {
                            unfunded += draw(&mut reference, liability, at, &mut taxes);
                        } else {
                            credit(&mut reference, -liability, at, &BTreeMap::new());
                        }
                        last_year = at.year();
                    }
                    let sr = stocks[idx as usize] as f32;
                    let br = bonds[idx as usize] as f32;
                    let step = schedule.step(&mut policy_state, m, balance, sr, br, planned)?;
                    let out = step.outcome;
                    schedule.observe(&mut policy_state, m, out.month_result.withdrawals_essential);
                    let flow = out.month_result.withdrawals_total
                        - step.budget.income
                        - step.opening_cash_movement;
                    if flow >= 0.0 {
                        unfunded += draw(&mut reference, flow, at, &mut taxes);
                        draw(&mut control, flow, at, &mut control_taxes);
                    } else {
                        credit(&mut reference, -flow, at, &owners[m]);
                        credit(&mut control, -flow, at, &owners[m]);
                    }
                    let sf = out
                        .month_result
                        .after_withdrawals_allocation_savings_portfolio;
                    let gross_s = (1.0 + sr as f64) / drag - 1.0;
                    let gross_b = (1.0 + br as f64) / drag - 1.0;
                    let factor = 1.0 + sf as f64 * gross_s + (1.0 - sf as f64) * gross_b;
                    discount /= factor;
                    for a in &mut reference {
                        a.grow(sf, gross_s, gross_b, at, &mut taxes, &mut counter);
                    }
                    for a in &mut control {
                        a.grow(sf, gross_s, gross_b, at, &mut control_taxes, &mut counter);
                    }
                    let flat = total(&control) * (1.0 - drag);
                    for a in &mut control {
                        a.state.apply_exogenous_debit(
                            &BTreeMap::from([(
                                a.id,
                                Currency::from_f64(a.balance() * (1.0 - drag)),
                            )]),
                            false,
                        );
                    }
                    let withholding =
                        emit_dividends(&mut reference, idx as usize, &div, at, &mut taxes);
                    tax_paid += withholding;
                    flat_paid += flat;
                    pv_gap += (withholding - flat) * discount;
                    balance = out.balance_ending;
                    control_error =
                        control_error.max((total(&control) - balance).abs() / balance.max(1.0));
                }
                // Accrue the final year's tax. No assumed terminal sale/estate
                // tax; its funding-sale tax is explicitly outside this replay.
                let final_tax = taxes.settle(last_year)?
                    - baseline
                        .get(&last_year)
                        .copied()
                        .context("missing final tax year")?;
                pv_gap += final_tax * discount;
                tax_paid += final_tax;
                unfunded += (final_tax - total(&reference)).max(0.0);
                ensure!(
                    control_error < 1e-5,
                    "frictionless replay mismatch: {control_error}"
                );
                rows.push(serde_json::json!({"seed":seed,"tax_minus_flat_drag_pv_usd":pv_gap,"incremental_tax_usd":tax_paid,"flat_drag_usd":flat_paid,"unfunded_replay_usd":unfunded,"control_max_relative_error":control_error}));
            }
            let pv = rows
                .iter()
                .map(|r| r["tax_minus_flat_drag_pv_usd"].as_f64().unwrap())
                .sum::<f64>()
                / rows.len() as f64;
            let own = shared.first().map(|s| s.policy).unwrap_or_else(|| {
                engine
                    .as_ref()
                    .map(|e| e.initial_policy())
                    .unwrap_or(&fallback)
            });
            let adjusted = policy_from_core(
                ForecastPolicy::new(
                    own.core.forecast().clone(),
                    (bundle.liquid_wealth_usd - pv).max(0.0),
                    Assumptions {
                        gamma,
                        stock_monthly: stock,
                        bond_monthly: bond,
                        stock_annual_log_variance: variance,
                    },
                )?,
                (bundle.liquid_wealth_usd - pv).max(0.0),
            );
            let held = shared.first().and_then(|s| s.held).map(f64::from);
            let initial_share = held.unwrap_or(own.allocation);
            let share_change = held.map_or(adjusted.allocation - own.allocation, |_| 0.0);
            let unfunded_paths = rows
                .iter()
                .filter(|r| r["unfunded_replay_usd"].as_f64().unwrap() > 1.0)
                .count();
            let allowance = life.regular_budget_usd + own.extra;
            cases.push(serde_json::json!({"life_id":id,"trajectory":if planned {"planned_spending"} else {"full_allowance"},"opening_reserve_usd":opening_reserve,"mean_tax_minus_flat_drag_pv_usd":pv,"liquid_stock_percent":100.0*initial_share,"first_order_liquid_stock_percent_change":(unfunded_paths==0).then_some(100.0*share_change),"first_order_allowance_change_usd":(unfunded_paths==0).then_some(adjusted.extra-own.extra),"first_order_total_allowance_change_fraction":(unfunded_paths==0).then_some((adjusted.extra-own.extra)/allowance),"unfunded_paths":unfunded_paths,"paths":rows}));
        }
    }
    Ok(
        serde_json::json!({"kind":"conditional_tax_cost_replay","bundle_sha256":hash,"chain":request.chain,"dividend_columns_sha256":dividend_hash,"relative_risk_aversion":request.relative_risk_aversion,"paths_per_case":request.paths,"seed":request.seed,"cases":cases,"limitations":[
            "Replays the SAME decisions, housing cash movements and markets; native-basis lot realization, reinvested dividends and annual US/CA settlement replace flat drag.",
            "Fixed FX, fixed lifespan/income and excluded retirement accounts in BOTH ledgers. No estate liquidation. Real-return bond interest/inflation-accretion tax is absent from the shared detailed reference.",
            "Cash is invested at par in the same owner's taxable sleeve. Saved net pay follows gross-income ownership shares; other credits follow existing asset ownership. Sales are proportional, with monthly rebalancing to the prescribed allocation.",
            "Allowance changes are first-order PV diagnostics at the recorded policy, not a reoptimized after-tax recommendation or a 10% certification. Depleted replays understate subsequent taxes and must not calibrate the bridge.",
            "Final-year tax is accrued; the tax on selling assets to fund that final bill is not iterated. Wash-sale/superficial-loss deferrals are not applied by this replay. Future tax law and Roth/access elections are not validated here."
        ]}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::{id::LotId, quantity::Quantity, symbol::Symbol};
    use rust_decimal::Decimal;
    fn fixture(owner: MemberId) -> Account {
        let id = AccountId::new();
        let h = portfolio::Holdings {
            per_account: BTreeMap::from([(
                id,
                portfolio::AccountHoldings {
                    cash: Currency::zero(),
                    lots: vec![portfolio::Lot {
                        id: LotId::new(),
                        symbol: Symbol::new("SYNTH_STOCKS"),
                        quantity: Quantity::new(Decimal::from(100)),
                        us_basis: Currency::from_f64(100.0),
                        ca_cost: Currency::from_f64(150.0),
                        market_unit_price: Currency::from_f64(2.0),
                        acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                        purchased_at: None,
                    }],
                },
            )]),
        };
        let mut state = PortfolioState::from_holdings(&h);
        state.set_cad_to_usd(Some(tax::fx::pinned_cad_usd()));
        Account { id, owner, state }
    }
    fn taxes(owners: &[MemberId]) -> Taxes {
        Taxes {
            us: TaxReturnProjection::new(Jurisdiction::Us),
            ca: owners
                .iter()
                .map(|m| {
                    (
                        *m,
                        TaxReturnProjection::new_for_member(Jurisdiction::Ca, *m),
                    )
                })
                .collect(),
            threader: tax_optimize::YearThreader::new(
                BTreeMap::new(),
                tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            )
            .with_household(tax::engine::Household::born_on(
                owners,
                Date::from_ymd(1966, 1, 1).unwrap(),
            )),
        }
    }
    #[test]
    fn replay_sale_keeps_native_basis_and_full_liquidation_income() {
        let owner = MemberId::new();
        let mut a = fixture(owner);
        let mut t = taxes(&[owner]);
        let at = Date::from_ymd(2026, 9, 1).unwrap();
        let year = tax::TaxYear(2026);
        a.draw(100.0, at, &mut t);
        assert_eq!(a.balance(), 100.0);
        assert_eq!(
            a.state.account(&a.id).unwrap().equity.lots[0].quantity,
            50.0
        );
        assert!(
            (t.us
                .return_for_year(year)
                .line(tax::lines::US_1040_SCH_D_LONG_TERM)
                .to_f64_lossy()
                - 50.0)
                .abs()
                < 1e-8
        );
        assert!(
            (t.ca[&owner]
                .return_for_year(year)
                .line(tax::lines::CA_T1_LINE_12700)
                .to_f64_lossy()
                - (100.0 / 0.73 - 75.0))
                .abs()
                < 1e-8
        );
        a.draw(100.0, at, &mut t);
        a.draw(100.0, at, &mut t);
        assert_eq!(a.balance(), 0.0);
        assert!(
            (t.us
                .return_for_year(year)
                .line(tax::lines::US_1040_SCH_D_LONG_TERM)
                .to_f64_lossy()
                - 100.0)
                .abs()
                < 1e-8
        );
    }
    #[test]
    fn saved_pay_keeps_earner_ownership_and_adds_basis() {
        let member_a = MemberId::new();
        let member_b = MemberId::new();
        let mut accounts = vec![fixture(member_a), fixture(member_b)];
        let at = Date::from_ymd(2026, 9, 1).unwrap();
        credit(&mut accounts, 100.0, at, &BTreeMap::from([(member_b, 1.0)]));
        assert_eq!(accounts[0].balance(), 200.0);
        assert_eq!(accounts[1].balance(), 300.0);
        let mut t = taxes(&[member_a, member_b]);
        draw(&mut accounts, 500.0, at, &mut t);
        assert_eq!(total(&accounts), 0.0);
        assert!(
            (t.us
                .return_for_year(tax::TaxYear(2026))
                .line(tax::lines::US_1040_SCH_D_LONG_TERM)
                .to_f64_lossy()
                - 200.0)
                .abs()
                < 1e-8
        );
        assert!(
            t.us.return_for_year(tax::TaxYear(2026))
                .line(tax::lines::US_1040_SCH_D_SHORT_TERM)
                .to_f64_lossy()
                .abs()
                < 1e-8
        );
    }
    #[test]
    fn rebalance_and_growth_conserve_the_prescribed_portfolio_return() {
        let owner = MemberId::new();
        let mut a = fixture(owner);
        let mut t = taxes(&[owner]);
        let mut counter = 0;
        a.grow(
            0.5,
            0.2,
            -0.1,
            Date::from_ymd(2026, 9, 1).unwrap(),
            &mut t,
            &mut counter,
        );
        assert!((a.balance() - 210.0).abs() < 1e-8);
        let held = a.state.account(&a.id).unwrap();
        assert!((held.equity.value() - 120.0).abs() < 1e-8);
        assert!((held.bond.value() - 90.0).abs() < 1e-8);
    }
}

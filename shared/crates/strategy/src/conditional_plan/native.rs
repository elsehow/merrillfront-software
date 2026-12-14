//! Shared conditional controller inside the native event/accounting runner.
//!
//! USD accounts use explicit dated access assumptions. Prepared housing uses
//! the funded home/loan ledger and explicitly approved ownership assumptions.
//! Joint recommendation publication remains gated. The observed mode rebuilds future
//! cashflows and unpaid taxes from native state. Distinct-life branches require
//! fingerprinted sources with verified common pre-fork histories.
//! The current budget is always native, including withholding and observed shocks.
//! Forecast income is NEVER posted as cash and the controller's scalar simulated
//! ending wealth is NEVER used to overwrite actual account balances or lot basis.
use std::cell::RefCell;
pub mod archive;

// Native continuation persistence uses this same residence history and its
// checked archive; it must not reconstruct a fresh basis from current value.
pub use super::native_residence::{
    History as ResidenceHistory, archive::Archive as ResidenceArchive,
};

use cashflow::MfnWindow;
use domain::{currency::CurrencyFacet, time::Timestamp};
use events::StrategyId;
use sim::{
    PortfolioState, StrategyView,
    action::{Action, ActionKind},
    strategy::{Strategy, StrategySeams},
};

use super::{
    CurrentBudget, PolicyError,
    detailed::actions_from_step,
    schedule::{Schedule, State},
};

/// Library-only selection seam. This contains observed account state and a
/// clock, never a path seed, sampled suffix, or future external events.
/// A callback returning None preserves the existing selector and anchor.
/// Some(index) selects an explicit catalogue variant for THIS month; callers
/// repeat a commitment on later months and own their full-policy risk check.
pub struct HousingDecision<'a> {
    pub month: usize,
    pub portfolio: &'a PortfolioState,
    /// Last committed catalogue variant; valid within the same source.
    pub current_index: usize,
}
pub type HousingSelector<'a> =
    dyn Fn(HousingDecision<'_>) -> Result<Option<usize>, PolicyError> + Sync + 'a;

pub struct NativePolicy<'a> {
    schedule: Schedule<'a>,
    housing_selector: Option<&'a HousingSelector<'a>>,
    spending: NativeSpending,
    start: Timestamp,
    observed_forecast: bool,
    require_tax_forecast: bool,
    sources: Option<std::sync::Arc<sim::forecast_source::ForecastSources>>,
    funding: sim::portfolio_state::funding::FundingPolicy,
    housing: Vec<Option<&'a NativeHousingSpec>>,
    nominal_credits: std::collections::BTreeMap<domain::id::AccountId, f64>,
    reference: super::reference::Mode,
    account_markets: Option<std::sync::Arc<sim::account_market::AccountMarkets>>,
}

pub struct NativeState {
    policy: State,
    // The decision advances the cursor before its account fold commits. Neither
    // an archive nor a completed reference may export that intermediate state.
    pending_decision: bool,
    housing: Option<PendingHousing>,
    residence: Option<super::native_residence::History>,
}

impl NativeState {
    /// Recover only a complete explicit reference construction. A prematurely
    /// ended path (including early death) cannot masquerade as a full baseline.
    pub fn into_accounted_reference(
        self,
    ) -> Result<super::reference::AccountedReference, PolicyError> {
        if self.pending_decision || self.housing.is_some() {
            return Err(PolicyError(
                "reference capture has an unfolded native decision",
            ));
        }
        self.policy.reference.finish()
    }
}

struct PendingHousing {
    quote: sim::housing_accounting::Month,
    income: f64,
    residence: Option<super::native_residence::History>,
}

impl<'a> NativePolicy<'a> {
    pub fn new(schedule: Schedule<'a>, start: Timestamp) -> Result<Self, PolicyError> {
        if schedule.has_housing() {
            return Err(PolicyError(
                "housing requires PreparedNative with validated contracts",
            ));
        }
        Ok(Self {
            schedule,
            housing_selector: None,
            spending: NativeSpending::default(),
            start,
            observed_forecast: false,
            require_tax_forecast: false,
            sources: None,
            funding: sim::portfolio_state::funding::FundingPolicy::UnrestrictedOnly,
            housing: vec![],
            nominal_credits: Default::default(),
            account_markets: None,
            reference: Default::default(),
        })
    }
    /// Opt-in research integration, not enabled by serialized production trials.
    /// Accounting remains owned by this controller. An unresolved choice is an
    /// error, never an implicit fallback to the first/cheapest home.
    pub fn with_housing_selector<'b>(
        self,
        selector: &'b HousingSelector<'b>,
    ) -> Result<NativePolicy<'b>, PolicyError>
    where
        'a: 'b,
    {
        let mut policy: NativePolicy<'b> = self;
        if !policy.schedule.has_housing() {
            return Err(PolicyError("housing selector requires prepared housing"));
        }
        policy.housing_selector = Some(selector);
        Ok(policy)
    }

    /// Library seam for a separately bound reference-world run. The production
    /// scorer does not enable this from trial input. The binding must include
    /// the engine, policy, accounting and inputs; never use scoring futures.
    pub fn capture_accounted_reference(mut self, binding: String) -> Result<Self, PolicyError> {
        if !self.observed_forecast || !self.require_tax_forecast {
            return Err(PolicyError(
                "accounted reference requires native observed tax forecasts",
            ));
        }
        self.reference = super::reference::Mode::capture(binding, self.schedule.horizon_months())?;
        Ok(self)
    }

    pub fn with_accounted_reference(
        mut self,
        binding: &str,
        reference: super::reference::AccountedReference,
    ) -> Result<Self, PolicyError> {
        if !self.observed_forecast || !self.require_tax_forecast {
            return Err(PolicyError(
                "accounted reference requires native observed tax forecasts",
            ));
        }
        self.reference = super::reference::Mode::accounted(
            binding,
            reference,
            self.schedule.horizon_months(),
            |m| self.schedule.source_index(m),
        )?;
        Ok(self)
    }

    /// Continue an independently admitted original plan in a later monthly
    /// coordinate system. The caller must bind the original receipt, observed
    /// inflation and unchanged policy meaning; this checks the remaining
    /// calendar/source schedule and never uses current wealth as an anchor.
    /// A changed commitment or return model needs an explicit plan revision,
    /// not this transform. The CLI does not yet admit refresh artifacts.
    pub fn with_continued_reference(
        mut self,
        original_binding: &str,
        reference: super::reference::AccountedReference,
        refresh: super::reference::Refresh,
    ) -> Result<Self, PolicyError> {
        if !self.observed_forecast
            || !self.require_tax_forecast
            || refresh.current_month != cashflow::YearMonth::from_date(self.start.date())
        {
            return Err(PolicyError(
                "reference refresh requires matching native date and tax forecasts",
            ));
        }
        self.reference = super::reference::Mode::continued(
            original_binding,
            reference,
            refresh,
            self.schedule.horizon_months(),
            |m| self.schedule.source_index(m),
        )?;
        Ok(self)
    }

    pub fn with_retirement_access(
        mut self,
        dates: std::collections::BTreeMap<domain::id::AccountId, domain::time::Date>,
    ) -> Self {
        // The native runner labels the opening monthly turn on day one even
        // for a mid-month valuation. Access already established at that actual
        // valuation belongs to the opening turn; future access stays dated.
        let opening_month =
            domain::time::Date::from_ymd(self.start.year(), self.start.month(), 1).unwrap();
        let dates = dates
            .into_iter()
            .map(|(id, date)| {
                (
                    id,
                    if date <= self.start.date() {
                        opening_month
                    } else {
                        date
                    },
                )
            })
            .collect();
        self.funding = sim::portfolio_state::funding::FundingPolicy::Continuation {
            dates: std::sync::Arc::new(dates),
            as_of: opening_month,
        };
        self
    }

    /// Library connection for a bound shared fund deck. Native CLI admission
    /// must bind the deck and tax model before enabling this on real inputs.
    pub fn with_account_markets(
        mut self,
        markets: std::sync::Arc<sim::account_market::AccountMarkets>,
    ) -> Self {
        self.account_markets = Some(markets);
        self
    }

    pub fn with_nominal_credits(
        mut self,
        credits: std::collections::BTreeMap<domain::id::AccountId, f64>,
    ) -> Self {
        self.nominal_credits = credits;
        self
    }

    pub fn with_sources(
        mut self,
        sources: Option<std::sync::Arc<sim::forecast_source::ForecastSources>>,
    ) -> Self {
        self.sources = sources;
        self
    }

    /// Rebuild the future budget from observed native streams, preserving the
    /// original expected trajectory. Distinct personal-life sources need their
    /// own projected streams first; refuse to peek at a selected branch.
    pub fn with_observed_forecast(
        mut self,
        require_tax_forecast: bool,
    ) -> Result<Self, PolicyError> {
        if self.sources.is_none() && !self.schedule.supports_native_forecast() {
            return Err(PolicyError(
                "native observed forecasts require one common cashflow source",
            ));
        }
        self.observed_forecast = true;
        self.require_tax_forecast = require_tax_forecast;
        Ok(self)
    }

    fn observed<V: StrategyView>(&self, view: &V, t: Timestamp) -> (super::Forecast, f64) {
        let n = self.schedule.horizon_months();
        let origin = cashflow::YearMonth::from_date(self.start.date());
        let mut forecast = super::Forecast {
            income: vec![0.; n],
            essential: vec![0.; n],
            flexible: vec![0.; n],
        };
        if self.sources.is_some() {
            let source = view
                .tax_forecast()
                .and_then(|f| f.cashflows.as_ref())
                .expect("conditional source forecast missing");
            assert_eq!(
                source.source_index,
                self.schedule.source_index(self.month(t)),
                "wrong conditional source"
            );
            forecast.income.clone_from(&source.income);
            forecast.essential.clone_from(&source.essential);
            forecast.flexible.clone_from(&source.flexible);
        } else {
            view.cashflow().income_essential_flex_by_mfn(
                MfnWindow {
                    start_mfn: 0,
                    len: n,
                    origin,
                },
                &mut forecast.income,
                &mut forecast.essential,
                &mut forecast.flexible,
            );
        }
        let reserve = if let Some(tax) = view.tax_forecast() {
            assert_eq!(tax.as_of, t, "stale native tax forecast");
            super::tax_budget::apply(
                origin,
                self.month(t),
                &tax.years,
                &mut forecast.income,
                &mut forecast.essential,
            )
            .expect("invalid native tax budget")
        } else {
            assert!(
                !self.require_tax_forecast,
                "native conditional policy requires a computed tax forecast"
            );
            0.0
        };
        (
            forecast,
            reserve + view.portfolio().state().unpaid_tax_usd(),
        )
    }

    /// Require a real funding destination, retaining unsupported FX/overlay and
    /// housing gates. Reserved accounts are allowed but cannot fund spending.
    pub fn validate_book(book: &PortfolioState) -> Result<(), PolicyError> {
        if !book
            .accounts()
            .any(|(_, a)| a.account_type.is_unrestricted_funding() && !a.overlay_managed)
        {
            return Err(PolicyError(
                "native conditional accounting requires an unrestricted funding account",
            ));
        }
        if book.accounts().any(|(id, a)| {
            (a.currency != CurrencyFacet::Usd
                && !(a.account_type == domain::AccountType::Cash
                    && a.currency == CurrencyFacet::Cad
                    && book
                        .cad_cash_book()
                        .is_some_and(|cash| cash.book().custody(*id).is_ok())))
                || (a.overlay_managed && book.cash_buffer().is_none_or(|b| b.account_id != *id))
        }) {
            return Err(PolicyError(
                "native conditional accounting requires USD investments or admitted CAD cash; only the runner-owned cash buffer overlay is supported",
            ));
        }
        if book.housing().is_some() {
            return Err(PolicyError(
                "native conditional accounting cannot value an owned home yet",
            ));
        }
        Ok(())
    }

    fn month(&self, t: Timestamp) -> usize {
        crate::withdrawal::month_offset(self.start, t, self.schedule.horizon_months())
    }

    fn budget<V: StrategyView>(&self, view: &V, t: Timestamp) -> CurrentBudget {
        let window = MfnWindow {
            start_mfn: self.month(t),
            len: 1,
            origin: cashflow::YearMonth::from_date(self.start.date()),
        };
        let (mut income, mut essential, mut flexible) = ([0.0], [0.0], [0.0]);
        view.cashflow().income_essential_flex_by_mfn(
            window,
            &mut income,
            &mut essential,
            &mut flexible,
        );
        CurrentBudget {
            income: income[0],
            essential: essential[0],
            flexible: flexible[0],
        }
    }

    fn housing_actions<V: StrategyView>(
        &self,
        view: &V,
        state: &RefCell<NativeState>,
        t: Timestamp,
    ) -> Vec<Action> {
        use sim::housing_accounting::{Book, World};
        let month = self.month(t);
        let inputs = self.housing[self.schedule.source_index(month)]
            .expect("missing prepared housing source");
        assert!(
            self.observed_forecast,
            "native housing requires observed forecasts"
        );
        let (mut forecast, reserve) = self.observed(view, t);
        let actual = self.budget(view, t);
        let wealth = view.portfolio().state().spendable_balance();
        // Future forecasts contain expected net tax cash. Today's gross ledger
        // remains actual; an uncovered reserve saves pay before consumption.
        forecast.income[month] = (actual.income - (reserve - wealth).max(0.)).max(0.);
        forecast.essential[month] = actual.essential;
        forecast.flexible[month] = actual.flexible;
        let expenses = if self.sources.is_some() {
            view.tax_forecast()
                .and_then(|f| f.cashflows.as_ref())
                .unwrap()
                .housing_expenses
                .clone()
        } else {
            view.housing_expenses(MfnWindow {
                start_mfn: 0,
                len: self.schedule.horizon_months(),
                origin: cashflow::YearMonth::from_date(self.start.date()),
            })
        };
        let portfolio = view.portfolio();
        let opening = portfolio
            .state()
            .housing_book()
            .cloned()
            .unwrap_or_else(Book::default);
        let origin = cashflow::YearMonth::from_date(self.start.date());
        let prices = view.cashflow_valuation(origin.add_months(month)).map(|_| {
            (month..=self.schedule.horizon_months())
                .map(|m| {
                    let date = origin.add_months(m);
                    (
                        date,
                        view.cashflow_valuation(date)
                            .expect("incomplete native housing currency forecast"),
                    )
                })
                .collect::<sim::currency_accounting::OccurrencePrices>()
        });
        let fx = if let Some(prices) = &prices {
            let current = prices[&origin.add_months(month)];
            assert_eq!(
                current.cad_to_usd(),
                portfolio
                    .state()
                    .cad_to_usd()
                    .expect("nominal housing needs current portfolio FX")
                    .rate(),
                "housing currency clock differs from portfolio FX"
            );
            sim::housing_accounting::HousingPrices::from_cashflow(current).cad_to_usd()
        } else {
            portfolio
                .state()
                .cad_to_usd()
                .map(|r| {
                    domain::currency::Currency::<domain::currency::USD>::new(r.rate())
                        .to_f64_lossy()
                })
                .unwrap_or(1.)
        };
        let market = view.market();
        // Decided at the month's opening, before its market is drawn: the
        // house's latest move is the month before's (none before the first),
        // and a mortgage is struck at the government rate the month opens at.
        let current_return =
            |name: &str| market.latest_return_f64(&domain::symbol::Symbol::new(name));
        let opening_rate = |name: &str| {
            let symbol = domain::symbol::Symbol::new(name);
            assert_eq!(
                market.latest_observed_at(&symbol),
                Some(t),
                "nominal housing requires the rate the month opens at: {name}"
            );
            market
                .latest_return_f64(&symbol)
                .expect("invalid opening housing rate")
        };
        let world = World {
            cad_to_usd: fx,
            house_return: if prices.is_some() {
                if inputs.contracts.is_empty() {
                    0.
                } else {
                    current_return("SYNTH_HOUSE_CAPGAIN").unwrap_or(0.)
                }
            } else {
                market
                    .latest_return_f64(&domain::symbol::Symbol::new("SYNTH_HOUSE_CAPGAIN"))
                    .unwrap_or(0.)
            },
            government_annual_rate: if prices.is_some() {
                if inputs.contracts.is_empty() {
                    0.
                } else {
                    opening_rate(sim::global_developed::CA_NOMINAL_GOVERNMENT_RATE)
                }
            } else {
                sim::mortgage::observed_government_rate(&market)
            },
        };
        let selection = self
            .housing_selector
            .map(|select| {
                select(HousingDecision {
                    month,
                    portfolio: portfolio.state(),
                    current_index: state
                        .borrow()
                        .policy
                        .housing
                        .as_ref()
                        .expect("missing housing state")
                        .index,
                })
            })
            .transpose()
            .expect("unresolved housing policy decision")
            .flatten();
        let mut state = state.borrow_mut();
        let chosen = RefCell::new(std::collections::BTreeMap::new());
        let outcome = self
            .schedule
            .step_accounted_housing_choice(
                &mut state.policy,
                month,
                (wealth - reserve).max(0.),
                self.spending.is_planned(),
                selection,
                |engine, index| {
                    let projected = super::native_housing::Context {
                        inputs,
                        engine,
                        opening: &opening,
                        forecast: &forecast,
                        expenses: &expenses,
                        month,
                        start: self.start,
                        world,
                        prices: prices.as_ref(),
                    }
                    .project(index)?;
                    chosen.borrow_mut().insert(index, projected.current);
                    Ok(projected.forecast)
                },
            )
            .expect("invalid accounted housing decision");
        let index = state.policy.housing.as_ref().unwrap().index;
        let mut quote = chosen
            .borrow_mut()
            .remove(&index)
            .expect("missing selected housing quote");
        let income = actual.income + quote.sale_proceeds_usd();
        let residence = state.residence.as_ref().map(|history| {
            let alive = view.household().alive_member_ids().collect();
            let (next, taxes) = history.prepare(month, &quote, &alive);
            quote = quote.clone().with_sale_tax(taxes);
            next
        });
        state.housing = Some(PendingHousing {
            quote,
            income: actual.income,
            residence,
        });
        actions_from_step(outcome.month_result, portfolio.state(), income)
    }
}

// The shared Plan policy owns its expected anchor and spending rule. Runner
// injections for other policy families must not change either behind its back.
impl StrategySeams for NativePolicy<'_> {}
impl Strategy for NativePolicy<'_> {
    type PathState = RefCell<NativeState>;
    fn forecast_sources(&self) -> Option<std::sync::Arc<sim::forecast_source::ForecastSources>> {
        self.sources.clone()
    }

    fn funding_policy(&self) -> sim::portfolio_state::funding::FundingPolicy {
        self.funding.clone()
    }
    fn id(&self) -> StrategyId {
        StrategyId("conditional-plan".into())
    }
    fn emits(&self) -> &[ActionKind] {
        &[ActionKind::Withdrawal, ActionKind::Allocation]
    }
    fn init_path<V: StrategyView>(&self, view: &V, _seed: u64) -> Self::PathState {
        Self::validate_book(view.portfolio().state())
            .expect("unsupported conditional accounting book");
        assert!(
            view.portfolio()
                .state()
                .accounts()
                .all(
                    |(id, account)| account.account_type != domain::AccountType::Ucrp
                        || self.nominal_credits.contains_key(id)
                ),
            "UCRP requires a credited-interest contract"
        );
        if let Some(markets) = &self.account_markets {
            markets
                .validate_book(view.portfolio().state(), &self.nominal_credits)
                .expect("unsupported native account fund routing");
        }
        let mut policy = self.schedule.initial();
        policy.reference = self.reference.clone();
        RefCell::new(NativeState {
            policy,
            pending_decision: false,
            housing: None,
            residence: self
                .housing
                .iter()
                .flatten()
                .any(|h| !h.contracts.is_empty())
                .then(|| {
                    use domain::household::HouseholdRole;
                    let household = view.household();
                    let owners: std::collections::BTreeSet<_> = household
                        .all_member_ids()
                        .filter(|m| {
                            matches!(
                                household.role_of(*m),
                                Some(HouseholdRole::Self_ | HouseholdRole::Partner)
                            )
                        })
                        .collect();
                    assert_eq!(
                        owners.len(),
                        2,
                        "joint-home assumption requires two identified spouses"
                    );
                    assert!(
                        owners
                            .iter()
                            .all(|m| household.surviving_spouse_of(*m).is_some()),
                        "joint-home assumption requires the saved marriage"
                    );
                    super::native_residence::History::new(owners)
                }),
        })
    }
    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        if view.household().n_alive_members() == 0
            && view.household().all_member_ids().next().is_some()
        {
            // The runner still settles the terminal tax liability this turn.
            // No living household remains to choose, buy or consume a home.
            return vec![];
        }
        assert!(
            !state.borrow().pending_decision,
            "native decision has not been folded"
        );
        state.borrow_mut().pending_decision = true;
        if self.schedule.has_housing() {
            return self.housing_actions(view, state, t);
        }
        let book = view.portfolio();
        let budget = self.budget(view, t);
        let outcome = if self.observed_forecast {
            let (forecast, reserve) = self.observed(view, t);
            let wealth = book.state().spendable_balance();
            // If assets cannot cover the reserve, today's pay must replenish
            // it before consumption. Still credit the FULL actual paycheck in
            // the ledger; the withheld decision income is merely saved cash.
            let spendable_budget = CurrentBudget {
                income: (budget.income - (reserve - wealth).max(0.0)).max(0.0),
                ..budget
            };
            self.schedule
                .step_revised(
                    &mut state.borrow_mut().policy,
                    self.month(t),
                    (wealth - reserve).max(0.0),
                    forecast,
                    spendable_budget,
                    self.spending.is_planned(),
                )
                .expect("invalid native conditional forecast revision")
        } else {
            self.schedule
                .step_observed(
                    &mut state.borrow_mut().policy,
                    self.month(t),
                    book.state().spendable_balance(),
                    0.0,
                    0.0,
                    self.spending.is_planned(),
                    Some(budget),
                )
                .expect("invalid conditional policy observation")
                .outcome
        };
        actions_from_step(outcome.month_result, book.state(), budget.income)
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let result = self.fold_native_portfolio(prior, state, actions, view, t);
        state.borrow_mut().pending_decision = false;
        result
    }
}

impl NativePolicy<'_> {
    /// The housing quote decided at the month's opening, with what the month
    /// brought: the house's return over it and the prices it closed at.
    fn month_brought<V: StrategyView>(
        &self,
        quote: sim::housing_accounting::Month,
        view: &V,
        t: Timestamp,
    ) -> sim::housing_accounting::Month {
        let symbol = domain::symbol::Symbol::new("SYNTH_HOUSE_CAPGAIN");
        let market = view.market();
        let house_return = if market.latest_observed_at(&symbol) == Some(t) {
            market
                .latest_return_f64(&symbol)
                .expect("invalid housing market value")
        } else {
            0.
        };
        let closing = quote.valuation().map(|_| {
            let month =
                cashflow::YearMonth::from_date(self.start.date()).add_months(self.month(t) + 1);
            sim::housing_accounting::HousingPrices::from_cashflow(
                view.cashflow_valuation(month)
                    .expect("incomplete native housing currency forecast"),
            )
        });
        quote.with_outcome(house_return, closing)
    }

    fn fold_native_portfolio<V: StrategyView>(
        &self,
        mut prior: PortfolioState,
        state: &RefCell<NativeState>,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        // The month was decided while someone was alive. If its last death
        // has come since, the decided spending is paid from the estate valued
        // by the death seam, which does not grow: the runner applies terminal
        // tax after this fold.
        let estate = view.household().n_alive_members() == 0
            && view.household().all_member_ids().next().is_some();
        prior.set_independent_market_accounts(
            self.nominal_credits
                .keys()
                .copied()
                .chain(
                    self.account_markets
                        .iter()
                        .flat_map(|m| m.independent_accounts()),
                )
                .collect(),
        );
        let pending = state.borrow_mut().housing.take();
        let (housing, income, residence) = match pending {
            Some(PendingHousing {
                quote,
                income,
                residence,
            }) => (
                Some(self.month_brought(quote, view, t)),
                income,
                Some(residence),
            ),
            None => (None, self.budget(view, t).income, None),
        };
        let execution = sim::consumption_accounting::Execution {
            income,
            housing,
            nominal_credits: &self.nominal_credits,
            account_markets: self.account_markets.as_deref(),
        };
        let result = if estate {
            sim::consumption_accounting::settle(prior, actions, t, execution)
        } else {
            sim::consumption_accounting::execute(prior, actions, view, t, execution)
        };
        // Commit policy-side residence history only after the shared accounting
        // transition succeeds. A priced choice is not a funded transaction.
        if let Some(residence) = residence {
            state.borrow_mut().residence = residence;
        }
        result
    }
}

/// Self-contained trial payload: forecasts and the original anchor are bound
/// into the scorer's existing trial/provenance hash. No external mutable file
/// reference and no re-anchoring from a candidate's post-trade balance.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeSpec {
    pub schema_version: u32,
    /// Explicit opt-in: older/frozen trials retain their existing reference.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub accounted_reference: bool,
    #[serde(default, skip_serializing_if = "NativeSpending::is_planned")]
    pub spending: NativeSpending,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub accounting: Option<NativeAccounting>,
    /// Explicit unconditional forecast from the same historical market calendar.
    /// Absent only for older/frozen or independently specified policies.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub market_forecast: Option<sim::market_forecast::GlobalForecast>,
    /// Exact joined deck, resolved before policy construction. Mutually
    /// exclusive with the original whole-calendar forecast. An unresolved
    /// declaration must never fall back to the original calendar.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dated_market_forecast: Option<sim::market_forecast::DatedForecast>,
    pub expected_wealth_usd: f64,
    pub assumptions: super::Assumptions,
    pub own: super::Forecast,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub own_source: Option<NativeSourceRef>,
    pub shared: Vec<NativeStretch>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub housing: Option<NativeHousingSpec>,
}

/// Check compares the planned-spending continuation with the full TPAW
/// allowance. Both use the same native household book and budget decisions.
/// An omitted field preserves the existing planned-spending policy identity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeSpending {
    #[default]
    PlannedSpending,
    Tpaw,
}
impl NativeSpending {
    pub fn is_planned(&self) -> bool {
        matches!(self, Self::PlannedSpending)
    }
}

/// Bound once before generating worlds. Currency, tax table assumptions and
/// source-date nominal accounting form one model policy for every candidate.
#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeAccounting {
    pub schema_version: u32,
    #[serde(
        default,
        skip_serializing_if = "sim::lot_selection::LotSelection::is_proportional"
    )]
    pub lot_selection: sim::lot_selection::LotSelection,
    pub currency: sim::currency_accounting::CurrencyPolicy,
    pub tax_tables: tax::numeraire::AnnualOpeningTableIndex,
}
impl NativeAccounting {
    pub fn validate(self, start: Timestamp) -> Result<(), PolicyError> {
        if self.schema_version != 1
            || !self.currency.valid()
            || self.tax_tables.opening_year != start.year()
            || !self.tax_tables.valid()
        {
            return Err(PolicyError("invalid native currency/tax accounting policy"));
        }
        Ok(())
    }
}

/// Priced catalogue and priority demands from the same prepared Plan source.
/// Housing requires explicit contracts and ownership assumptions; carrying a
/// catalogue never silently means renting.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeHousingSpec {
    pub phases: Vec<super::housing::Phase>,
    pub priority_demands: Vec<super::housing::PriorityDemand>,
    pub cad_to_usd_at_pricing: f64,
    pub contracts: std::collections::BTreeMap<String, NativeHome>,
    #[serde(default)]
    pub ownership_assumption: Option<NativeOwnershipAssumption>,
}

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeOwnershipAssumption {
    EqualSpousalJointPrincipalResidence,
}
impl NativeOwnershipAssumption {
    pub fn label(self) -> &'static str {
        match self {
            Self::EqualSpousalJointPrincipalResidence => {
                "Future homes: equal spousal joint ownership; exclusive principal-residence use; survivor inherits the deceased spouse's half at its date-of-death value. No remarriage, business use, partial sale exclusion or prior unreported exclusion. Closing costs are treated as capitalizable acquisition costs; debt-side foreign-exchange tax is not modeled."
            }
        }
    }
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeHome {
    pub purchase: crate::housing::HomePurchase,
    /// None means the existing price sources cannot value this home's shelter.
    /// It must not be replaced by the generic rent avoided or an invented value.
    pub comparable_rent_cad: Option<f64>,
}
impl NativeHousingSpec {
    fn validate(&self) -> Result<(), PolicyError> {
        let fx = self.cad_to_usd_at_pricing;
        if !fx.is_finite() || fx <= 0. {
            return Err(PolicyError("invalid housing pricing exchange rate"));
        }
        let mut count = 0;
        for phase in &self.phases {
            for (rung, choice) in phase.choices.iter().enumerate() {
                let Some(priced) = &choice.purchase else {
                    continue;
                };
                count += 1;
                let home = self
                    .contracts
                    .get(&format!("{}:r{rung}", phase.id))
                    .ok_or(PolicyError("missing native housing contract"))?;
                let contract = &home.purchase;
                if contract.phase.as_str() != phase.id
                    || usize::from(contract.rung) != rung
                    || contract.term_months == 0
                    || !contract.rate_spread_annual.is_finite()
                    || (contract.price.to_f64_lossy() * fx - priced.price).abs() >= 0.01
                    || (contract.carrying_cost_monthly.to_f64_lossy() * fx - priced.carrying).abs()
                        >= 0.01
                    || contract.down_payment_fraction != priced.down
                    || contract.transaction_cost_fraction != priced.closing
                    || contract.selling_cost_fraction != priced.selling
                    || contract.amortization_months != priced.amortization
                    || home
                        .comparable_rent_cad
                        .is_some_and(|rent| !rent.is_finite() || rent < 0.)
                {
                    return Err(PolicyError(
                        "native contract differs from the priced housing choice",
                    ));
                }
            }
        }
        if count != self.contracts.len() {
            return Err(PolicyError("unmatched native housing contracts"));
        }
        Ok(())
    }
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeSourceRef {
    pub path: std::path::PathBuf,
    pub fingerprint: String,
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeStretch {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<NativeSourceRef>,
    pub until_month: usize,
    pub held_stock: f32,
    pub forecast: super::Forecast,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub housing: Option<NativeHousingSpec>,
}

pub struct PreparedNative {
    spending: NativeSpending,
    own: super::ForecastPolicy,
    housing: Option<PreparedHousing>,
    shared: Vec<PreparedStretch>,
}
struct PreparedStretch {
    until: usize,
    held: f32,
    policy: super::ForecastPolicy,
    housing: Option<PreparedHousing>,
}
struct PreparedHousing {
    engine: super::housing::Engine,
    inputs: NativeHousingSpec,
}
impl PreparedNative {
    /// Input-only description from the same prepared controller used by native
    /// execution. No market draws, tax settlement, or accounted reference run.
    /// Shared stretches need their own policy declaration; callers preparing a
    /// fork catalogue must request each life's independent forecast first.
    pub fn opening_forecast_budget(&self) -> Result<super::OpeningBudget, PolicyError> {
        if !self.shared.is_empty() {
            return Err(PolicyError(
                "opening forecast description requires an independent life",
            ));
        }
        Ok(self
            .housing
            .as_ref()
            .map(|h| h.engine.policy(h.engine.initial))
            .unwrap_or(&self.own)
            .opening_budget(self.own.opening_wealth()))
    }

    pub fn policy(&self, start: Timestamp) -> Result<NativePolicy<'_>, PolicyError> {
        let schedule = self.schedule()?;
        let housing: Vec<_> = (0..=self.shared.len())
            .map(|i| self.housing_inputs(i))
            .collect();
        if !schedule.has_housing() {
            let mut policy = NativePolicy::new(schedule, start)?;
            policy.spending = self.spending;
            return Ok(policy);
        }
        if housing.iter().any(|h| {
            h.is_none()
                || h.is_some_and(|h| {
                    !h.contracts.is_empty()
                        && h.ownership_assumption
                            != Some(NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence)
                })
        }) {
            return Err(PolicyError(
                "owned-home native policy requires explicit ownership/use assumptions",
            ));
        }
        Ok(NativePolicy {
            schedule,
            housing_selector: None,
            spending: self.spending,
            start,
            observed_forecast: false,
            require_tax_forecast: false,
            sources: None,
            funding: sim::portfolio_state::funding::FundingPolicy::UnrestrictedOnly,
            nominal_credits: Default::default(),
            account_markets: None,
            reference: Default::default(),
            housing,
        })
    }
    pub fn new(spec: NativeSpec) -> Result<Self, PolicyError> {
        Self::prepare(spec, None)
    }
    /// Use the same policy implementation with an explicitly resolved dated
    /// deck. This validates observations/forecasts, not fund-source admission.
    pub fn from_dated(
        spec: NativeSpec,
        deck: &sim::dated_market::DatedMarket,
    ) -> Result<Self, PolicyError> {
        Self::prepare(spec, Some(deck))
    }
    /// Scorer admission must check the actual sampler specification as well as
    /// the serialized declaration; equal moments alone do not identify a deck.
    pub fn for_market(spec: NativeSpec, market: &sim::MarketSpec) -> Result<Self, PolicyError> {
        match market {
            sim::MarketSpec::Dated { deck, .. } => Self::from_dated(spec, deck),
            _ => {
                if spec
                    .market_forecast
                    .is_some_and(|f| !f.matches_market(market))
                {
                    return Err(PolicyError(
                        "native forecast differs from the sampled market",
                    ));
                }
                Self::new(spec)
            }
        }
    }
    fn prepare(
        spec: NativeSpec,
        deck: Option<&sim::dated_market::DatedMarket>,
    ) -> Result<Self, PolicyError> {
        if !matches!(
            (spec.schema_version, spec.accounting),
            (1, None) | (2, Some(_))
        ) {
            return Err(PolicyError(
                "native policy schema must bind its accounting implementation",
            ));
        }
        if spec.accounted_reference
            && (spec.accounting.is_none()
                || (spec.market_forecast.is_none() && spec.dated_market_forecast.is_none())
                || spec.own_source.is_none())
        {
            return Err(PolicyError(
                "accounted reference requires bound nominal accounting, market and source inputs",
            ));
        }
        if let Some(accounting) = spec.accounting {
            if accounting.schema_version != 1
                || !accounting.currency.valid()
                || !accounting.tax_tables.valid()
            {
                return Err(PolicyError("invalid native currency/tax accounting policy"));
            }
        }
        let moments = match (&spec.market_forecast, &spec.dated_market_forecast, deck) {
            (Some(market), None, None) => Some(
                if spec.accounting.is_some() {
                    market.opening_moments()
                } else {
                    market.moments()
                }
                .map_err(PolicyError)?,
            ),
            (None, Some(market), Some(deck)) => {
                let moments = if spec.accounting.is_some() {
                    market.opening_moments(deck)
                } else {
                    market.moments(deck)
                }
                .map_err(PolicyError)?;
                if let Some(accounting) = spec.accounting {
                    let declared = accounting.currency;
                    let actual = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
                        declared.initial_cad_to_usd,
                        deck.columns(),
                    )
                    .map_err(PolicyError)?;
                    if (actual.expected_us_inflation_annual - declared.expected_us_inflation_annual)
                        .abs()
                        > 1e-12
                        || (actual.expected_ca_inflation_annual
                            - declared.expected_ca_inflation_annual)
                            .abs()
                            > 1e-12
                    {
                        return Err(PolicyError(
                            "native currency forecast differs from the dated market calendar",
                        ));
                    }
                }
                Some(moments)
            }
            (None, None, None) => None,
            _ => {
                return Err(PolicyError(
                    "native forecast requires exactly its resolved market calendar",
                ));
            }
        };
        if let Some(moments) = moments {
            let a = spec.assumptions;
            if !moments.matches(a.stock_monthly, a.bond_monthly, a.stock_annual_log_variance) {
                return Err(PolicyError(
                    "native forecast differs from its declared market calendar",
                ));
            }
        }
        let prepare = |forecast| {
            super::ForecastPolicy::new(forecast, spec.expected_wealth_usd, spec.assumptions)
        };
        let prepare_housing = |forecast: &super::Forecast, housing: Option<NativeHousingSpec>| {
            housing
                .map(|h| {
                    h.validate()?;
                    let engine = super::housing::Engine::new(
                        forecast,
                        h.phases.clone(),
                        &h.priority_demands,
                        spec.expected_wealth_usd,
                        spec.assumptions,
                    )?;
                    Ok(PreparedHousing { engine, inputs: h })
                })
                .transpose()
        };
        let prepared = Self {
            spending: spec.spending,
            housing: prepare_housing(&spec.own, spec.housing)?,
            own: prepare(spec.own)?,
            shared: spec
                .shared
                .into_iter()
                .map(|s| {
                    Ok(PreparedStretch {
                        until: s.until_month,
                        held: s.held_stock,
                        housing: prepare_housing(&s.forecast, s.housing)?,
                        policy: prepare(s.forecast)?,
                    })
                })
                .collect::<Result<_, PolicyError>>()?,
        };
        prepared.schedule()?;
        Ok(prepared)
    }
    pub fn schedule(&self) -> Result<Schedule<'_>, PolicyError> {
        use super::schedule::{Actor, Stretch};
        Schedule::new(
            Actor {
                policy: &self.own,
                housing: self.housing.as_ref().map(|h| &h.engine),
            },
            self.shared
                .iter()
                .map(|s| Stretch {
                    until: s.until,
                    actor: Actor {
                        policy: &s.policy,
                        housing: s.housing.as_ref().map(|h| &h.engine),
                    },
                    held: Some(s.held),
                })
                .collect(),
        )
    }

    /// Same source-index order as Schedule/ForecastSources; the final index is
    /// the resolved own life. Preserve native contracts alongside decision data.
    pub fn housing_inputs(&self, source_index: usize) -> Option<&NativeHousingSpec> {
        if source_index == self.shared.len() {
            self.housing.as_ref()
        } else {
            self.shared
                .get(source_index)
                .and_then(|s| s.housing.as_ref())
        }
        .map(|h| &h.inputs)
    }
}

#[cfg(test)]
mod housing_input_tests {
    use super::*;
    use crate::{
        conditional_plan::housing::{Choice, Home, Phase, Purchase},
        housing::{HomePurchase, HousingPhase, RateConvention},
    };
    use domain::currency::Currency;
    use std::collections::BTreeMap;

    fn inputs() -> NativeHousingSpec {
        let home = Home {
            beds: 3,
            price_percentile: 50,
            neighbourhood: "fixture".into(),
            property_type: "condo".into(),
        };
        let floor = Choice {
            home: home.clone(),
            priority: 0,
            rent: vec![100.; 24],
            purchase: None,
        };
        let owner = Choice {
            home,
            priority: 1,
            rent: vec![500.; 24],
            purchase: Some(Purchase {
                price: 75_000.,
                carrying: 75.,
                down: 0.2,
                closing: 0.02,
                selling: 0.05,
                amortization: 300,
            }),
        };
        let purchase = HomePurchase {
            phase: HousingPhase::new("family"),
            rung: 1,
            purchase_month_offset: 1,
            sale_month_offset: Some(12),
            selling_cost_fraction: 0.05,
            price: Currency::from_f64(100_000.),
            down_payment_fraction: 0.2,
            amortization_months: 300,
            term_months: 60,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual: 0.015,
            imputed_rent_monthly: Currency::from_f64(100.),
            carrying_cost_monthly: Currency::from_f64(100.),
            transaction_cost_fraction: 0.02,
            purchase_window: None,
        };
        NativeHousingSpec {
            ownership_assumption: Some(
                NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence,
            ),
            phases: vec![
                Phase {
                    id: "family".into(),
                    start: 1,
                    end: 12,
                    choices: vec![floor.clone(), owner],
                },
                Phase {
                    id: "empty_nest".into(),
                    start: 12,
                    end: 24,
                    choices: vec![floor],
                },
            ],
            priority_demands: vec![],
            cad_to_usd_at_pricing: 0.75,
            contracts: BTreeMap::from([(
                "family:r1".into(),
                NativeHome {
                    purchase,
                    comparable_rent_cad: Some(800.),
                },
            )]),
        }
    }

    #[test]
    fn contracts_survive_preparation_and_cannot_disagree_with_decision_prices() {
        let h = inputs();
        h.validate().unwrap();
        let spec = NativeSpec {
            accounted_reference: false,
            spending: NativeSpending::default(),
            accounting: None,
            market_forecast: None,
            dated_market_forecast: None,
            schema_version: 1,
            own_source: None,
            expected_wealth_usd: 500_000.,
            assumptions: super::super::Assumptions {
                gamma: 0.79,
                stock_monthly: 0.004,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.03,
            },
            own: super::super::Forecast {
                income: vec![1000.; 24],
                essential: vec![100.; 24],
                flexible: vec![0.; 24],
            },
            shared: vec![],
            housing: Some(h.clone()),
        };
        assert!(
            serde_json::to_value(&spec)
                .unwrap()
                .get("accounted_reference")
                .is_none()
        );
        let mut unbound = spec.clone();
        unbound.accounted_reference = true;
        assert!(PreparedNative::new(unbound).is_err());
        let prepared = PreparedNative::new(spec).unwrap();
        assert!(prepared.schedule().unwrap().has_housing());
        let saved = &prepared.housing_inputs(0).unwrap().contracts["family:r1"];
        assert_eq!(saved.purchase.term_months, 60);
        assert_eq!(saved.comparable_rent_cad, Some(800.));
        let mut changed = h.clone();
        changed
            .contracts
            .get_mut("family:r1")
            .unwrap()
            .purchase
            .price = Currency::from_f64(200_000.);
        assert!(changed.validate().is_err());
        changed = h;
        changed.contracts.clear();
        assert!(changed.validate().is_err());
    }

    #[test]
    fn native_housing_projection_replaces_rent_and_keeps_actual_sale_debt() {
        use super::super::{Forecast, housing::Engine, native_housing::Context};
        use sim::housing_accounting::{Book, World};
        let inputs = inputs();
        let forecast = Forecast {
            income: vec![1000.; 24],
            essential: vec![150.; 24],
            flexible: vec![50.; 24],
        };
        let engine = Engine::new(
            &forecast,
            inputs.phases.clone(),
            &[],
            500_000.,
            super::super::Assumptions {
                gamma: 0.79,
                stock_monthly: 0.004,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.03,
            },
        )
        .unwrap();
        let expenses = BTreeMap::from([
            ("housing_family".into(), vec![100.; 24]),
            ("housing_family_flex_rent_r1".into(), vec![20.; 24]),
            ("housing_empty_nest".into(), vec![100.; 24]),
        ]);
        // Cancel the configured spread to make conservation transparent.
        let world = World {
            cad_to_usd: 0.75,
            house_return: 0.,
            government_annual_rate: -0.015,
        };
        let opening = Book::default().prepare(0, world, None).settle(0.).0;
        let start = Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap());
        let ctx = Context {
            prices: None,
            inputs: &inputs,
            engine: &engine,
            opening: &opening,
            forecast: &forecast,
            expenses: &expenses,
            month: 1,
            start,
            world,
        };
        let projected = ctx.project(1).unwrap();
        assert_eq!(projected.forecast.essential[1], 16_625.); // down + close + carrying + other
        assert_eq!(projected.forecast.flexible[1], 30.); // premium removed once
        assert!((projected.forecast.essential[2] - 325.).abs() < 0.01);
        let due = projected.current.cash_due_usd();
        // The home loses half its value over month 1, marked at its close
        // with what it brought: month 2 opens, and sells it, at that value.
        let paid_book = projected.current.with_outcome(-0.5, None).settle(due).0;
        let ctx = Context {
            opening: &paid_book,
            month: 2,
            ..ctx
        };
        let sold = ctx.project(0).unwrap();
        assert_eq!(sold.current.sale_proceeds_usd(), 0.);
        assert!((sold.forecast.essential[2] - 24_525.).abs() < 0.01);
        // The controller may project paying the deficit, but the actual quote
        // keeps it when today's accounts cannot fund the projected amount.
        let (_, unpaid) = sold.current.settle(0.);
        assert!((unpaid.mortgage_balance_cad - 32_500.).abs() < 0.01);
        assert!(!unpaid.observation.unwrap().occupancy.unwrap().owned);
    }
}

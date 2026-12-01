//! `SimView` construction glue for act-level / fold-level probes.
//!
//! A `SimView` borrows seven projection states; every act-level test used to
//! hand-roll the same ~15 lines of `MarketState::empty()` / `from_log` +
//! `SimView::new(..)` boilerplate. `ViewParts` owns the states (default-empty,
//! each overridable from a log) and lends out views.

use domain::time::{TimeRange, Timestamp};
use events::EventLog;
use sim::PortfolioState;
use sim::view::SimView;

pub struct ViewParts {
    pub market: market::MarketState,
    pub cashflow: cashflow::CashflowState,
    pub preference: preference::PreferenceSnapshot,
    pub household: sim::HouseholdSnapshot,
    pub tax: sim::TaxState,
    pub horizon: TimeRange,
}

impl ViewParts {
    /// All-empty states over the given horizon — override per fixture with the
    /// `with_*_from` builders.
    pub fn empty(start: Timestamp, horizon_months: u32) -> Self {
        Self {
            market: market::MarketState::empty(),
            cashflow: cashflow::CashflowState::empty(),
            preference: preference::PreferenceSnapshot::default(),
            household: sim::HouseholdSnapshot::empty(),
            tax: sim::TaxState::default(),
            horizon: TimeRange::new(start, horizon_months),
        }
    }

    /// Market + cashflow projected from `log` (the common probe shape: a
    /// hand-built market/cashflow log, no household).
    pub fn from_log(log: &EventLog, start: Timestamp, horizon_months: u32) -> Self {
        Self::empty(start, horizon_months)
            .with_market_from(log)
            .with_cashflow_from(log)
    }

    pub fn with_market_from(mut self, log: &EventLog) -> Self {
        self.market = market::MarketState::from_log(log);
        self
    }

    pub fn with_cashflow_from(mut self, log: &EventLog) -> Self {
        self.cashflow = cashflow::CashflowState::from_log(log);
        self
    }

    pub fn with_household_from(mut self, log: &EventLog) -> Self {
        self.household = sim::HouseholdSnapshot::from_log(log).expect("household projection");
        self
    }

    /// Lend a `SimView` over `log` + `portfolio` and these states.
    pub fn view<'a>(&'a self, log: &'a EventLog, portfolio: &'a PortfolioState) -> SimView<'a> {
        SimView::new(
            log,
            portfolio,
            &self.market,
            &self.cashflow,
            &self.preference,
            &self.household,
            &self.tax,
            &self.horizon,
        )
    }
}

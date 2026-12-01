//! `StrategyView` — the closed read contract strategies program against.
//!
//! Per [ADR 0073](../../../docs/architecture/decisions/0073-dual-backend-execution-strategy-view.md):
//! `Strategy` methods are generic over this trait so a single strategy
//! implementation runs on every execution backend — today the event-sourced
//! `MCRunner` (the *oracle*: semantic spec, forensics, prototyping), later
//! the flat-array kernel (scoring/BO scale).
//!
//! The surface is the 2026-06-11 audit of what the 11 strategy impls
//! actually read: six sub-view accessors plus two declared feature reads
//! that were formerly raw-log walks in [`crate::income_seam`].
//!
//! **Raw `log()` access is deliberately NOT on this trait and must not be
//! added.** A strategy needing history-shaped state declares a named view
//! feature here — a semantic read backed by incremental maintenance and a
//! parity test (the 9q74 `LiveSalaryIndex` pattern) — rather than walking
//! envelopes. That keeps every backend able to satisfy the contract.

use std::collections::BTreeMap;

use domain::currency::{Currency, USD};
use domain::id::MemberId;
use domain::time::{Date, TimeRange};

use crate::household_state::HouseholdSnapshot;
use crate::income_seam::{self, LiveSalaryRead, SalaryStream};
use crate::view::{CashflowView, MarketView, PortfolioView, PreferenceView, SimView};

/// The closed read surface available to `Strategy::init_path` / `act` /
/// `fold_portfolio`. See module docs for the extension rule.
pub trait StrategyView {
    /// The same view with `portfolio` swapped for `portfolio_override` —
    /// the composition masking seam (cad-hedge i7ry: the base strategy
    /// sizes from bucket-free wealth). A GAT because the shadow borrows
    /// from both `self` and the override.
    type Shadowed<'b>: StrategyView
    where
        Self: 'b;
    /// Construct the shadow view. Reads other than `portfolio()` must be
    /// unchanged.
    fn with_portfolio<'b>(
        &'b self,
        portfolio_override: &'b crate::portfolio_state::PortfolioState,
    ) -> Self::Shadowed<'b>;

    /// Live portfolio state (balances, per-account state).
    fn portfolio(&self) -> PortfolioView<'_>;
    /// Latest observed market returns per symbol.
    fn market(&self) -> MarketView<'_>;
    /// Live cashflow aggregates (income / essential / flexible by MFN).
    fn cashflow(&self) -> CashflowView<'_>;
    /// Explicit occurrence-price capability. Unsupported backends return None;
    /// they cannot silently opt in to local-currency nominal accounting.
    fn cashflow_valuation(
        &self,
        _month: cashflow::YearMonth,
    ) -> Option<cashflow::accounting::CashflowValuation> {
        None
    }

    /// Current-month budget after this turn's housing cashflow registrations,
    /// stops and modifications. Pure preview; no future-month totals or live
    /// mutations. Housing is oracle-only until this seam has kernel parity.
    fn preview_housing_cashflow(
        &self,
        _actions: &[crate::action::Action],
        _t: domain::time::Timestamp,
    ) -> (f64, f64, f64) {
        panic!("housing cashflow preview requires the oracle backend")
    }
    /// Oracle-only tax forecast. No fallback tax model on unsupported backends.
    fn tax_forecast(&self) -> Option<&crate::tax_state::TaxForecast> {
        None
    }
    fn housing_expenses(&self, _window: cashflow::MfnWindow) -> BTreeMap<String, Vec<f64>> {
        panic!("native housing expense projection requires the oracle backend")
    }
    /// Elicited household preferences.
    fn preference(&self) -> PreferenceView<'_>;
    /// Live household membership (alive members, ages).
    fn household(&self) -> &HouseholdSnapshot;
    /// The path horizon.
    fn horizon(&self) -> &TimeRange;
    /// Declared feature read: a member's live salary stream state at `now`
    /// (stopped / modified / active, with amounts). Formerly
    /// `income_seam::live_salary_read(view, ..)`.
    fn live_salary(&self, member: MemberId, now: Date) -> Option<LiveSalaryRead>;
    /// Declared feature read: member → salary-stream registration map
    /// (init-time structural discovery). Formerly
    /// `income_seam::member_salary_streams(view)`.
    fn member_salary_streams(&self) -> BTreeMap<MemberId, SalaryStream>;

    /// Declared feature read (ADR 0074 inc6): the current paid level of the
    /// `housing_<phase>` rent stream named `category` as of `at` — the t=0 anchor
    /// overridden by the latest forced-move re-strike. The housing overlay reads
    /// this to mirror the re-struck universal-rent debit with its imputed-rent
    /// dividend (the owner-hedge: the owner nets to zero housing-services and is
    /// immune to the renter's forced-move risk). Default `None` — the log-free
    /// kernel, on which housing is `KernelEligibility::No`, so it never runs the
    /// hazard; `SimView` walks its log.
    fn housing_rent_level(&self, _category: &str, _at: Date) -> Option<Currency<USD>> {
        None
    }

    /// Declared feature read (ADR 0074 Stage B, plural per ADR 0117): the
    /// `RecurringId`s of every stream whose category starts with `prefix` (the
    /// `<phase>_flex_rent_r<i>` rent-rung premiums), so the housing overlay can
    /// `ModifyCashflowStream` them to 0 when it buys the phase's home
    /// (rent/own suppression — owning ⇒ renting none of the rungs). Default
    /// empty (the log-free kernel never runs it).
    fn housing_stream_ids(&self, _prefix: &str) -> Vec<domain::id::RecurringId> {
        Vec::new()
    }
}

impl StrategyView for SimView<'_> {
    fn cashflow_valuation(
        &self,
        month: cashflow::YearMonth,
    ) -> Option<cashflow::accounting::CashflowValuation> {
        SimView::cashflow_valuation(self, month)
    }
    fn housing_expenses(&self, window: cashflow::MfnWindow) -> BTreeMap<String, Vec<f64>> {
        crate::housing_accounting::scheduled_expenses(self.log(), &self.cashflow(), window)
    }
    type Shadowed<'b>
        = SimView<'b>
    where
        Self: 'b;

    fn with_portfolio<'b>(
        &'b self,
        portfolio_override: &'b crate::portfolio_state::PortfolioState,
    ) -> SimView<'b> {
        SimView::with_portfolio(self, portfolio_override)
    }

    fn portfolio(&self) -> PortfolioView<'_> {
        SimView::portfolio(self)
    }

    fn market(&self) -> MarketView<'_> {
        SimView::market(self)
    }

    fn cashflow(&self) -> CashflowView<'_> {
        SimView::cashflow(self)
    }

    fn preview_housing_cashflow(
        &self,
        actions: &[crate::action::Action],
        t: domain::time::Timestamp,
    ) -> (f64, f64, f64) {
        SimView::preview_housing_cashflow(self, actions, t)
    }

    fn tax_forecast(&self) -> Option<&crate::tax_state::TaxForecast> {
        SimView::tax(self).forecast()
    }

    fn preference(&self) -> PreferenceView<'_> {
        SimView::preference(self)
    }

    fn household(&self) -> &HouseholdSnapshot {
        SimView::household(self)
    }

    fn horizon(&self) -> &TimeRange {
        SimView::horizon(self)
    }

    fn live_salary(&self, member: MemberId, now: Date) -> Option<LiveSalaryRead> {
        income_seam::live_salary_read(self, member, now)
    }

    fn member_salary_streams(&self) -> BTreeMap<MemberId, SalaryStream> {
        income_seam::member_salary_streams(self)
    }

    fn housing_rent_level(&self, category: &str, at: Date) -> Option<Currency<USD>> {
        crate::forced_move::housing_rent_level_from_log(SimView::log(self), category, at)
    }

    fn housing_stream_ids(&self, prefix: &str) -> Vec<domain::id::RecurringId> {
        crate::forced_move::housing_stream_ids_from_log(SimView::log(self), prefix)
    }
}

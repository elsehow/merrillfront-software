//! Cashflow events — income and expense streams.
//!
//! Per arch doc §614–714 and Phase 2a design D4–D5. The `CashflowEvent`
//! family captures income / expense / planned / recurring streams; the
//! upcoming projection (Task 4) unfolds those into a `CashflowSchedule`
//! of per-month realized flows.

pub mod accounting;
pub mod codec;
pub mod condition;
pub mod discount_curve;
pub mod event;
pub mod facet;
pub mod projection;
pub mod pv;
pub mod schedule;
pub mod state;
pub mod view;

pub use condition::Condition;
pub use discount_curve::{DiscountCurve, FlatRealRateCurve};
pub use event::{CashflowEvent, Period, RecurringChange, StopReason, TaxJurisdiction, TaxYear};
pub use facet::{
    CategoryFacet, CurrencyFacet, FacetBag, InvestmentIncome, PathDependenceFacet,
    SocialInsuranceFacet, TaxFacet,
};
pub use projection::{apply_change, schedule_from_log};
pub use pv::{AlwaysSurvives, SurvivalProbability, pv_of_cashflows};
pub use schedule::{CashflowSchedule, Direction, RealizedCashflow, YearMonth};
pub use state::CashflowState;
pub use view::{CashflowView, MfnWindow};

/// The codec error is shared across all event families; re-exported here so
/// `cashflow::CodecError` / `crate::CodecError` stay stable.
pub use events::CodecError;

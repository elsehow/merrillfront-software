//! `CashflowSchedule` — per-month realized cashflows; the projection output.
//!
//! `YearMonth` is the bucketing key (cashflow-specific; promote to
//! `crates/domain/` if a second consumer appears). Schedules are dense:
//! months with no flows have an empty `Vec` (or, equivalently, an
//! absent map entry).

use crate::condition::Condition;
use crate::facet::{CategoryFacet, FacetBag};
use domain::currency::{Currency, USD};
use domain::id::{EventId, MemberId};
use std::collections::BTreeMap;

/// Calendar year + 1-indexed month — the canonical `domain::YearMonth`.
pub use domain::YearMonth;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Direction {
    In,
    Out,
}

/// One realized cashflow at a specific month — the projection's atomic
/// output.
///
/// `condition` carries the aliveness precondition attached to this flow.
/// The projection (today) emits every flow with `Condition::Always`; per-
/// condition assignment lands with the cashflow-event amendments that
/// attach a `Condition` to source `CashflowEvent` variants (subsequent
/// task, not in scope of v1.3.2 m7i.6). Strategy-side consumers that
/// build a survival-discounted PV (e.g. GHP target construction) group
/// flows by `condition` so each group is discounted under the joint-
/// survival impl appropriate to its preconditions.
#[derive(Debug, Clone, PartialEq)]
pub struct RealizedCashflow {
    pub source_event: EventId,
    pub member: MemberId,
    pub direction: Direction,
    pub amount: Currency<USD>,
    pub facets: FacetBag,
    pub condition: Condition,
}

impl RealizedCashflow {
    /// `net_income_at_mfn`'s predicate: an inflow that is not a
    /// future-savings reclassification. THE single definition — the state
    /// read-cache (`state::classify`), the view accessors, and the TPAW/SPAW
    /// projection builders all consume these methods, so the predicates can
    /// never drift apart.
    pub fn is_income_not_savings(&self) -> bool {
        self.direction == Direction::In
            && !matches!(self.facets.category, CategoryFacet::FutureSavings | CategoryFacet::TaxObservation)
            // ADR 0098 inc5a: the foreign-withholding carry leg rides on a
            // `CategoryFacet::Income` `IncomeObserved` event (the only event/
            // bucket that threads a `TaxFacet`), but it is NOT spendable income —
            // it moves no money (the cash already left at the inc3 net-vs-gross
            // dividend split) and the four GROSS dividend legs already INCLUDE
            // this withholding (`gross = net + withholding`). The tax projection
            // intercepts it on the `ForeignWithholdingPaid` facet; here we
            // exclude it so no spendable-/forward-income aggregator double-counts
            // it. Byte-identical for every existing run: the facet is new in ADR
            // 0098 inc4 and is only ever emitted by the (default-off) tax-aware
            // GlobalDeveloped dividend layer, which V7 / pre-tax runs never run.
            && self.facets.tax != crate::facet::TaxFacet::ForeignWithholdingPaid
            // Native lot realizations are tax observations. Sale proceeds are
            // already in the portfolio or fund a withdrawal; gains/losses must
            // never be credited/debited a second time as spendable income.
            // Apply this at the shared predicate so opening facts, replayed
            // completed paths, cached reads and forward-income views agree.
            && !matches!(self.facets.tax,
                crate::facet::TaxFacet::RealizedLTCGUS
                | crate::facet::TaxFacet::RealizedSTCGUS
                | crate::facet::TaxFacet::RealizedGainCA)
    }

    /// `essential_per_month`'s predicate.
    pub fn is_essential(&self) -> bool {
        self.facets.has(CategoryFacet::Essential)
    }

    /// `flex_per_month`'s predicate (TPAW vocabulary: "discretionary").
    pub fn is_flex(&self) -> bool {
        self.facets.has(CategoryFacet::Discretionary)
    }

    /// Earned income — employment salary or self-employment net (ADR 0079).
    /// Income-tax withholding is applied to this subset only: the strategy /
    /// NPV / credit read this income net of its estimated tax, while CPP / EI /
    /// pension / investment income passes gross (their tax still settles from
    /// the portfolio). Mirrors the `TaxFacet` earned-income lines.
    pub fn is_earned_income(&self) -> bool {
        self.is_income_not_savings()
            && matches!(
                self.facets.tax,
                crate::facet::TaxFacet::EmploymentSalary
                    | crate::facet::TaxFacet::SelfEmploymentNet
            )
    }
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct CashflowSchedule {
    pub by_month: BTreeMap<YearMonth, Vec<RealizedCashflow>>,
}

impl CashflowSchedule {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn append(&mut self, ym: YearMonth, flow: RealizedCashflow) {
        self.by_month.entry(ym).or_default().push(flow);
    }

    pub fn flows_at(&self, ym: YearMonth) -> &[RealizedCashflow] {
        self.by_month.get(&ym).map(|v| v.as_slice()).unwrap_or(&[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schedule_flows_at_empty_returns_empty_slice() {
        let s = CashflowSchedule::new();
        assert!(s.flows_at(YearMonth::new(2026, 1).unwrap()).is_empty());
    }
}

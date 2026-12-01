//! `SpawCashflowProjection` — SPAW's expected input shape (four f64 arrays)
//! built from a `CashflowView` over the runner's `CashflowState`.
//!
//! Parallel to `tpaw/cashflow.rs`. Uses the same predicate set as TPAW
//! since both strategies consume the same four-bucket shape upstream
//! `PlanParamsProcessed` exposes. The two projection types stay distinct
//! to leave room for SPAW-specific bucket refinements (Phase 2b+).
//!
//! **Vocabulary swap** (see `spaw/mod.rs`): SPAW's `flexible` = upstream
//! `discretionary`; we keep our naming on the strategy side.

use cashflow::{CashflowView, MfnWindow};

/// SPAW's four-bucket cashflow projection. Same shape as
/// `TpawCashflowProjection`; kept as a distinct type so SPAW-specific
/// bucket refinements can land without disturbing TPAW.
#[derive(Debug, Clone, PartialEq)]
pub struct SpawCashflowProjection {
    pub income_by_mfn: Vec<f64>,
    pub essential_expenses_by_mfn: Vec<f64>,
    pub discretionary_expenses_by_mfn: Vec<f64>,
    pub future_savings_by_mfn: Vec<f64>,
}

impl SpawCashflowProjection {
    pub fn from_view(view: &CashflowView<'_>, window: MfnWindow) -> Self {
        Self {
            income_by_mfn: view.sum_by_mfn(window, |f| f.is_income_not_savings()),
            essential_expenses_by_mfn: view.sum_by_mfn(window, |f| f.is_essential()),
            discretionary_expenses_by_mfn: view.sum_by_mfn(window, |f| f.is_flex()),
            future_savings_by_mfn: view.sum_by_mfn(window, |f| f.is_future_savings()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::{
        CashflowEvent, CashflowState, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet,
        YearMonth, codec::encode,
    };
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }
    fn facets(cat: CategoryFacet) -> FacetBag {
        let tax = match cat {
            CategoryFacet::Income => TaxFacet::EmploymentSalary,
            _ => TaxFacet::TaxFree,
        };
        FacetBag {
            category: cat,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        }
    }

    #[test]
    fn empty_view_yields_zeroed_projection() {
        let state = CashflowState::empty();
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 6);
        let p = SpawCashflowProjection::from_view(&view, window);
        assert_eq!(p.income_by_mfn, vec![0.0; 6]);
        assert_eq!(p.essential_expenses_by_mfn, vec![0.0; 6]);
        assert_eq!(p.discretionary_expenses_by_mfn, vec![0.0; 6]);
        assert_eq!(p.future_savings_by_mfn, vec![0.0; 6]);
    }

    #[test]
    fn matches_tpaw_projection_on_same_log() {
        // SPAW + TPAW projections share predicates; assert byte-equality
        // on a non-trivial fixture.
        use crate::tpaw::TpawCashflowProjection;
        let mut log = EventLog::in_memory();
        let m = MemberId::new();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let inc = CashflowEvent::IncomeObserved {
            id: "i".into(),
            category: "w".into(),
            member: m,
            amount: Currency::<USD>::new(Decimal::new(500_000, 2)),
            at: d,
            facets: facets(CategoryFacet::Income),
        };
        let exp = CashflowEvent::ExpenseObserved {
            id: "e".into(),
            category: "h".into(),
            payer: m,
            amount: Currency::<USD>::new(Decimal::new(200_000, 2)),
            at: d,
            facets: facets(CategoryFacet::Essential),
        };
        log.append(encode(&inc, EventId::new(), t, t, actor()))
            .unwrap();
        log.append(encode(&exp, EventId::new(), t, t, actor()))
            .unwrap();

        let state = CashflowState::from_log(&log);
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 3);
        let s = SpawCashflowProjection::from_view(&view, window);
        let tpaw = TpawCashflowProjection::from_view(&view, window);

        assert_eq!(s.income_by_mfn, tpaw.income_by_mfn);
        assert_eq!(s.essential_expenses_by_mfn, tpaw.essential_expenses_by_mfn);
        assert_eq!(
            s.discretionary_expenses_by_mfn,
            tpaw.discretionary_expenses_by_mfn
        );
        assert_eq!(s.future_savings_by_mfn, tpaw.future_savings_by_mfn);
    }
}

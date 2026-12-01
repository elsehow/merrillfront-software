//! `TpawCashflowProjection` — TPAW's expected input shape (four f64 arrays)
//! built from a `CashflowView` over the runner's `CashflowState`.
//!
//! Per Phase 2a design D4: the general `CashflowView` stays
//! strategy-agnostic; each strategy defines its own projection type
//! that consumes the view via `sum_by_mfn` with strategy-specific
//! category predicates. TPAW's four-bucket shape mirrors upstream's
//! `PlanParamsProcessed` arrays.
//!
//! See `docs/plans/2026-05-12-phase-2a-input-layer-plan.md` Task 7.
//!
//! **Vocabulary swap** (load-bearing; see `tpaw/mod.rs` header):
//! TPAW's f64 arrays use *our* names — `flexible` and `discretionary` are
//! swapped from upstream's terminology. This projection populates the
//! same shape upstream produces, with our naming.

use cashflow::{CashflowView, MfnWindow};

/// TPAW's four-bucket cashflow projection. Direct counterpart of
/// upstream's `PlanParamsProcessed.{income,essential_expenses,
/// discretionary_expenses,future_savings}_by_mfn`.
///
/// All four vectors share length `window.len`; index `m` corresponds to
/// MFN `window.start_mfn + m` (year-month `window.origin + m`).
#[derive(Debug, Clone, PartialEq)]
pub struct TpawCashflowProjection {
    /// Income flows (excluding future-savings reclassification per
    /// upstream).
    pub income_by_mfn: Vec<f64>,
    /// Essential expenses — TPAW's must-spend bucket.
    pub essential_expenses_by_mfn: Vec<f64>,
    /// Discretionary/general expenses — upstream calls this `general`,
    /// we call it `discretionary` per our vocabulary swap.
    pub discretionary_expenses_by_mfn: Vec<f64>,
    /// Future-savings stream — pre-retirement saving toward investment.
    pub future_savings_by_mfn: Vec<f64>,
}

impl TpawCashflowProjection {
    /// Build the four arrays by predicate-summing the view's realized
    /// flows over `window`. Each predicate runs in a separate pass over
    /// the schedule (O(window.len × flows_per_month) per pass).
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

    fn dollars(amount: i64) -> Currency<USD> {
        Currency::<USD>::new(Decimal::new(amount * 100, 2))
    }

    fn append_income(
        log: &mut EventLog,
        member: MemberId,
        at: Date,
        amount: i64,
        cat: CategoryFacet,
    ) {
        let ev = CashflowEvent::IncomeObserved {
            id: format!("i{}{}", at.year(), at.month()).into(),
            category: "test".into(),
            member,
            amount: dollars(amount),
            at,
            facets: facets(cat),
        };
        let t = Timestamp::from_date(at);
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
    }

    fn append_expense(
        log: &mut EventLog,
        payer: MemberId,
        at: Date,
        amount: i64,
        cat: CategoryFacet,
    ) {
        let ev = CashflowEvent::ExpenseObserved {
            id: format!("e{}{}", at.year(), at.month()).into(),
            category: "test".into(),
            payer,
            amount: dollars(amount),
            at,
            facets: facets(cat),
        };
        let t = Timestamp::from_date(at);
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
    }

    #[test]
    fn empty_view_yields_zeroed_projection() {
        let state = CashflowState::empty();
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 6);
        let p = TpawCashflowProjection::from_view(&view, window);
        assert_eq!(p.income_by_mfn, vec![0.0; 6]);
        assert_eq!(p.essential_expenses_by_mfn, vec![0.0; 6]);
        assert_eq!(p.discretionary_expenses_by_mfn, vec![0.0; 6]);
        assert_eq!(p.future_savings_by_mfn, vec![0.0; 6]);
    }

    #[test]
    fn income_picked_up_separately_from_future_savings() {
        let mut log = EventLog::in_memory();
        let m = MemberId::new();
        // MFN 0: ordinary income
        append_income(
            &mut log,
            m,
            Date::from_ymd(2026, 1, 1).unwrap(),
            1000,
            CategoryFacet::Income,
        );
        // MFN 1: future-savings flow (still Direction::In, but classified)
        append_income(
            &mut log,
            m,
            Date::from_ymd(2026, 2, 1).unwrap(),
            500,
            CategoryFacet::FutureSavings,
        );

        let state = CashflowState::from_log(&log);
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 3);
        let p = TpawCashflowProjection::from_view(&view, window);

        assert_eq!(p.income_by_mfn, vec![1000.0, 0.0, 0.0]);
        assert_eq!(p.future_savings_by_mfn, vec![0.0, 500.0, 0.0]);
    }

    /// PASS-1 parity lock (v3.0.0 cashflow→score seam): the shared live
    /// accessor `CashflowView::net_income_at_mfn` must produce the EXACT array
    /// the frozen `TpawCashflowProjection.income_by_mfn` does over the same
    /// window, on a hazard-free log. PASS 2 swaps TPAW/SPAW onto the live
    /// accessor; proving byte-for-byte parity here guarantees that swap is
    /// byte-identical on hazard-free paths (the existing goldens). Exercises
    /// recurring income + a one-shot inflow + a future-savings inflow (which
    /// BOTH must exclude) + an expense (a `Direction::Out`, excluded).
    #[test]
    fn net_income_at_mfn_matches_frozen_income_by_mfn_on_hazard_free_log() {
        use cashflow::CashflowEvent;
        use cashflow::event::{Period, RecurringChange};
        use domain::id::RecurringId;

        let mut log = EventLog::in_memory();
        let m = MemberId::new();

        // A recurring salary, Jan–Dec 2026, with a mid-year raise.
        let rid = RecurringId::new();
        let start = Date::from_ymd(2026, 1, 1).unwrap();
        let started = CashflowEvent::RecurringIncomeStarted {
            id: rid,
            category: "salary".into(),
            member: m,
            amount_per_period: dollars(5000),
            period: Period::Monthly,
            start,
            end: Some(Date::from_ymd(2026, 12, 31).unwrap()),
            facets: facets(CategoryFacet::Income),
        };
        let st = Timestamp::from_date(start);
        log.append(encode(&started, EventId::new(), st, st, actor()))
            .unwrap();
        let raise_at = Date::from_ymd(2026, 7, 1).unwrap();
        let modified = CashflowEvent::RecurringIncomeModified {
            id: rid,
            change: RecurringChange::AmountSet(dollars(6000)),
            at: raise_at,
        };
        let mt = Timestamp::from_date(raise_at);
        log.append(encode(&modified, EventId::new(), mt, mt, actor()))
            .unwrap();

        // A one-shot ordinary inflow (must be INCLUDED).
        append_income(
            &mut log,
            m,
            Date::from_ymd(2026, 3, 1).unwrap(),
            2500,
            CategoryFacet::Income,
        );
        // A future-savings inflow (Direction::In but reclassified — must be
        // EXCLUDED by both the frozen projection and the live accessor).
        append_income(
            &mut log,
            m,
            Date::from_ymd(2026, 4, 1).unwrap(),
            900,
            CategoryFacet::FutureSavings,
        );
        // An expense (Direction::Out — never income).
        append_expense(
            &mut log,
            m,
            Date::from_ymd(2026, 5, 1).unwrap(),
            1500,
            CategoryFacet::Essential,
        );

        let state = CashflowState::from_log(&log);
        let view = CashflowView::new(&state);
        // A 14-month window so it spans both segments of the raise and the
        // one-shot/future-savings months, plus a couple of empty tail months.
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 14);

        let frozen = TpawCashflowProjection::from_view(&view, window).income_by_mfn;
        let live = view.net_income_at_mfn(window);

        assert_eq!(
            live, frozen,
            "net_income_at_mfn must equal the frozen income_by_mfn over the same \
             hazard-free window (PASS-2 byte-identity guarantee)"
        );
        // Sanity: the array is non-trivial (raise visible; future-savings and
        // the expense excluded) so the parity check isn't vacuously all-zero.
        // NB: a `RecurringIncomeModified` splits the segment but the new
        // segment INHERITS the declared `end` cap (la2k fix — pre-fix the cap
        // was dropped and the post-raise salary ran to the horizon).
        assert_eq!(live[0], 5000.0, "Jan salary");
        assert_eq!(live[2], 5000.0 + 2500.0, "Mar salary + one-shot inflow");
        assert_eq!(live[3], 5000.0, "Apr salary only — future-savings excluded");
        assert_eq!(live[6], 6000.0, "Jul salary reflects the raise");
        assert_eq!(
            live[11], 6000.0,
            "Dec 2026 — raise runs through the declared end"
        );
        assert_eq!(
            live[12], 0.0,
            "Jan 2027 — post-raise segment inherits the Dec 2026 end cap"
        );
    }

    #[test]
    fn essential_and_discretionary_split_by_facet() {
        let mut log = EventLog::in_memory();
        let m = MemberId::new();
        append_expense(
            &mut log,
            m,
            Date::from_ymd(2026, 1, 1).unwrap(),
            2000,
            CategoryFacet::Essential,
        );
        append_expense(
            &mut log,
            m,
            Date::from_ymd(2026, 1, 1).unwrap(),
            700,
            CategoryFacet::Discretionary,
        );

        let state = CashflowState::from_log(&log);
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2);
        let p = TpawCashflowProjection::from_view(&view, window);

        assert_eq!(p.essential_expenses_by_mfn[0], 2000.0);
        assert_eq!(p.discretionary_expenses_by_mfn[0], 700.0);
        // Cross-bucket isolation:
        assert_eq!(p.income_by_mfn[0], 0.0);
        assert_eq!(p.future_savings_by_mfn[0], 0.0);
    }
}

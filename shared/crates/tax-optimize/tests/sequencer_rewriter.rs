//! Behavioral tests for [`SequencerRewriter`].
//!
//! The smoke tests confirm the adapter compiles, implements
//! [`sim::ActionRewriter`], and constructs over a [`ProportionalSequencer`]
//! (the no-op baseline).
//!
//! The year-to-date folding test (`merrillfront-fke`) verifies that, on an
//! [`Action::Withdrawal`] rewrite, the rewriter folds the path-so-far's
//! `CashflowEvent`s through `tax::projection::TaxReturnProjection` and hands
//! the wrapped sequencer a *real* per-jurisdiction [`AnnualReturn`] — not the
//! v0.1 empty placeholder. A spy sequencer captures the inputs; we assert they
//! match an independent projection of the same log, and that the captured US
//! return carries enough ordinary income for a downstream
//! [`RothConversionSequencer`] to act on (zero headroom when YTD income is
//! already past the target bracket).

use std::collections::BTreeMap;
use std::sync::Mutex;

use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use cashflow::{CashflowEvent, CashflowState};
use domain::currency::{CAD, Currency, USD};
use domain::id::{EventId, MemberId};
use domain::rate::TaxRate;
use domain::time::{TimeRange, Timestamp};
use events::{Actor, EventLog, SamplerId, SystemActor};
use market::MarketState;
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;
use sim::{
    Action, ActionRewriter, HouseholdSnapshot, PortfolioState, SimView, TaxState,
    WithdrawalDecision,
};
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::projection::TaxReturnProjection;
use tax_optimize::SequencerRewriter;
use tax_optimize::roth_conversion::{RothConversionConfig, RothConversionSequencer};
use tax_optimize::sequencing::{ProportionalSequencer, WithdrawalSequencer};

use test_support::ts;
#[test]
fn sequencer_rewriter_implements_action_rewriter() {
    // Trait-object coercion proves the impl exists with the
    // expected signature.
    let mut r = SequencerRewriter::new(ProportionalSequencer, BTreeMap::new());
    let _trait_obj: &mut dyn ActionRewriter = &mut r;
}

// ---------------------------------------------------------------------------
// merrillfront-fke: year-to-date AnnualReturn folding
// ---------------------------------------------------------------------------

/// Records the [`AnnualReturn`]s handed to it so a test can assert on the
/// rewriter's year-to-date folding. Re-emits the decision unchanged (it is a
/// no-op on the attribution, like [`ProportionalSequencer`]).
#[derive(Default)]
struct SpySequencer {
    captured: Mutex<Vec<(AnnualReturn<USD>, AnnualReturn<CAD>)>>,
}

impl WithdrawalSequencer for SpySequencer {
    fn sequence(
        &self,
        decision: WithdrawalDecision,
        _portfolio: &PortfolioState,
        annual_so_far_us: &AnnualReturn<USD>,
        annual_so_far_ca: &AnnualReturn<CAD>,
        _view: &SimView<'_>,
    ) -> WithdrawalDecision {
        self.captured
            .lock()
            .unwrap()
            .push((annual_so_far_us.clone(), annual_so_far_ca.clone()));
        decision
    }
}

fn sampler_actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("test".into())))
}

/// Append an `IncomeObserved` envelope to `log` at `at` with `amount` dollars
/// carrying tax `facet`.
fn append_income(log: &mut EventLog, at: Timestamp, amount: i64, facet: TaxFacet) {
    let event = CashflowEvent::IncomeObserved {
        id: "inc".into(),
        category: "wages".into(),
        member: MemberId::new(),
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        at: at.date(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: facet,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    let env = cashflow::codec::encode(&event, EventId::new(), at, at, sampler_actor());
    log.append(env).unwrap();
}

#[allow(clippy::too_many_arguments)]
fn view<'a>(
    log: &'a EventLog,
    portfolio: &'a PortfolioState,
    market: &'a MarketState,
    cashflow: &'a CashflowState,
    preference: &'a PreferenceSnapshot,
    household: &'a HouseholdSnapshot,
    tax: &'a TaxState,
    horizon: &'a TimeRange,
) -> SimView<'a> {
    SimView::new(
        log, portfolio, market, cashflow, preference, household, tax, horizon,
    )
}

#[test]
fn rewriter_folds_year_to_date_annual_return_from_log() {
    // Path so far. The current turn is the latest-dated event in the log
    // (2027-06): the runner appends this turn's sampler emissions before the
    // rewriter runs, and turns advance monotonically, so the log never holds
    // events dated *after* the current turn. The prior-year event (2026-11)
    // must NOT bleed into the 2027 return; the 2027 events must aggregate by
    // line key.
    let mut log = EventLog::in_memory();
    append_income(&mut log, ts(2026, 11), 40_000, TaxFacet::EmploymentSalary); // prior year
    append_income(&mut log, ts(2027, 1), 50_000, TaxFacet::EmploymentSalary);
    append_income(&mut log, ts(2027, 4), 30_000, TaxFacet::OrdinaryInterest);
    append_income(&mut log, ts(2027, 6), 20_000, TaxFacet::EmploymentSalary); // current turn

    let portfolio = PortfolioState::new(1_000_000.0, 0.6);
    let market = MarketState::empty();
    let cashflow = CashflowState::empty();
    let preference = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2027, 1), 12);

    let spy = SpySequencer::default();
    let mut rewriter = SequencerRewriter::new(spy, BTreeMap::new());

    let actions = vec![Action::Withdrawal(
        WithdrawalDecision::single_account_default(
            Currency::<USD>::new(Decimal::new(10_000, 0)),
            Currency::<USD>::new(Decimal::ZERO),
            Currency::<USD>::new(Decimal::ZERO),
        ),
    )];

    let v = view(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );
    let turn = ts(2027, 6);
    let out = rewriter.rewrite(actions, &v, turn);
    assert_eq!(out.len(), 1, "rewrite preserves the action count");

    // Independent reference: fold the same log up to the current turn.
    let mut ref_us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ref_ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for env in log.iter_until(turn) {
        if let Ok(ev) = cashflow::codec::decode(env) {
            ref_us.observe(&ev);
            ref_ca.observe(&ev);
        }
    }
    let expected_us = ref_us.return_for_year(TaxYear(2027));
    let expected_ca = ref_ca.return_for_year(TaxYear(2027));

    let captured = rewriter.sequencer().captured.lock().unwrap();
    assert_eq!(
        captured.len(),
        1,
        "sequencer is called once for one withdrawal"
    );
    let (got_us, got_ca) = &captured[0];

    // Year derived from the turn timestamp, not hardcoded 2026.
    assert_eq!(got_us.year, TaxYear(2027));
    assert_eq!(got_ca.year, TaxYear(2027));

    // Real, non-empty YTD return matching the independent projection.
    assert_eq!(*got_us, expected_us);
    assert_eq!(*got_ca, expected_ca);
    assert!(
        !got_us.line_items.is_empty(),
        "US YTD return must be non-empty"
    );

    // The 2027 US ordinary-salary line aggregates the in-year salary
    // ($50K + $20K = $70K), excluding the prior-year ($40K) event.
    assert_eq!(
        got_us.line_items.get("us_1040_line_1a").copied(),
        Some(Currency::<USD>::new(Decimal::new(70_000, 0))),
    );
    // Ordinary interest landed on line 2b ($30K).
    assert_eq!(
        got_us.line_items.get("us_1040_line_2b").copied(),
        Some(Currency::<USD>::new(Decimal::new(30_000, 0))),
    );

    // Downstream consumption: a RothConversionSequencer fed the YTD ordinary
    // income ($70K = $50K + $20K) sees real headroom to the 22% bracket ($100,800).
    let ytd_ordinary = got_us
        .line_items
        .get("us_1040_line_1a")
        .copied()
        .unwrap_or_else(Currency::<USD>::zero);
    let roth = RothConversionSequencer::new(RothConversionConfig {
        annual_budget: Currency::<USD>::new(Decimal::new(200_000, 0)),
        target_top_rate: TaxRate::new(Decimal::from_str("0.22").unwrap()),
        filing: tax::us::federal::FilingStatus::MarriedJoint,
    });
    // Bracket data is vendored for 2026 only; the propose-year here is
    // about the downstream consumption check (headroom > 0 given non-empty
    // YTD income), independent of the 2027 projection year proven above.
    let conversion = roth
        .propose(
            ytd_ordinary,
            Currency::<USD>::new(Decimal::new(500_000, 0)),
            2026,
        )
        .unwrap();
    assert!(
        conversion > Currency::zero(),
        "non-empty YTD income leaves bracket headroom for a Roth conversion"
    );
}

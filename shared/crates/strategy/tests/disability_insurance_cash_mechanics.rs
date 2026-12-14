//! DisabilityInsurancePolicy cash-mechanics integration tests (b4su, ADR 0057
//! amendment + 0051; CONFIGURED per-owner product per ADR 0070).
//!
//! Proves the own-occ IDI overlay, now a CONFIGURED product (ADR 0070): the
//! monthly premium is VENDORED (an input, not derived from a benefit-loading
//! factor), and the benefit is an ABSOLUTE monthly amount (not `fraction ×
//! gross`); coverage is on/off (a policy is present or it isn't), not a fraction:
//! - charges the CONFIGURED monthly premium exactly each in-force, not-on-claim
//!   month (non-vacuous — it asserts what production CHARGES, the exact value
//!   `act()` registers; bites if the premium is dropped or misread — the zrxu
//!   12× lesson, reframed against the configured input),
//! - is byte-identical to bare with an EMPTY policy `Vec` (no configured owner),
//! - directional: forcing a disability episode, the `+DI` arm raises wealth /
//!   supports consumption (the benefit replaces lost income) — mutation: drop
//!   the policy (empty `Vec`) → the gap collapses,
//! - residual-rider: a PARTIAL loss WITH the rider pays ∝ residual_loss_fraction,
//!   WITHOUT pays nothing, a sub-20% loss pays nothing, a total loss pays full,
//! - premium-drag: a no-claim arm charges the configured premium every in-force
//!   month (fails if the premium is skipped),
//! - elimination period: no benefit before EP elapses,
//! - waiver-of-premium: the premium stops while on claim,
//! - the benefit is tax-free (self-paid).
//!
//! Method: rather than fight the stochastic `DisabilitySampler`, the disability
//! EFFECTS the policy READS — the salary `RecurringIncomeModified{
//! PercentIncrease(-loss)}` at onset + the `AmountSet` at recovery — are injected
//! into the prior log directly (exactly what the sampler emits, disability.rs).
//! Deterministic + seed-robust by construction.

use cashflow::{CashflowEvent, MfnWindow, Period, RecurringChange, TaxFacet, YearMonth};
use domain::currency::{Currency, USD};
use domain::household::HouseholdRole;
use domain::id::{EventId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::StrategyView;
use sim::action::{Action, AllocationDecision, WithdrawalDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::BTreeMap;
use strategy::disability_insurance::product::DiTerms;
use strategy::disability_insurance::{DisabilityInsurancePolicy, WithDisabilityInsurance};
use testkit::{
    MonthlyIncome, ViewParts, append_birthed, append_founded, append_recurring_income,
    block1_sampler, flat_series, ingest_actor, monthly_turns, own_occ_terms, salary_facets_in,
    sampler_actor, ts, ymd,
};

const HORIZON: usize = 48;
const START: (i32, u32) = (2026, 1);
const SALARY: i64 = 11_250; // ~$135k/yr → $11,250/mo gross
const INITIAL_BALANCE: f64 = 400_000.0;
const ONSET_MONTH: usize = 12; // disability onset
const RECOVERY_MONTH: usize = 30; // recovery (episode = 18 months)
const MEMBER_DOB: (i32, u32, u32) = (1990, 6, 1); // age ~36 at start → benefit-to-65 well past horizon
/// The configured ABSOLUTE monthly benefit (ADR 0070). Equivalent to the legacy
/// 0.60 × $11,250 own-occ anchor (60% of gross), now vendored as an absolute
/// amount — the residual-rider mechanic scales THIS for a partial loss.
const BENEFIT: f64 = 0.60 * SALARY as f64; // $6,750/mo
/// The configured monthly premium (ADR 0070): vendored, not derived. A
/// representative own-occ quote inside the former jvch $80–130/mo band. The
/// tests assert the policy CHARGES exactly this configured value each in-force,
/// not-on-claim month.
const PREMIUM: f64 = 105.0;

fn actor() -> Actor {
    sampler_actor("di-probe")
}

/// A prior log with the founding household (primary member = `Self_`) + one salary stream.
/// `with_disability` injects the onset (`PercentIncrease(-loss)`) at
/// `ONSET_MONTH` and (if `recover`) the recovery (`AmountSet`) at `RECOVERY_MONTH`
/// — the disability EFFECTS the policy reads.
fn prior_log(loss: Option<f64>, recover: bool) -> EventLog {
    prior_log_in(loss, recover, cashflow::CurrencyFacet::Usd)
}

/// As [`prior_log`], but the salary stream is tagged with `currency` (so a CAD
/// earner's stream can be exercised end-to-end through the DI policy).
fn prior_log_in(loss: Option<f64>, recover: bool, currency: cashflow::CurrencyFacet) -> EventLog {
    let mut log = EventLog::in_memory();
    let member_a = MemberId::new();
    let salary_id = RecurringId::new();
    let founding = ts(START.0, START.1);

    // Household: founded + primary member birthed as the Self_ member. (The founding
    // member is assigned `HouseholdRole::Self_` by the projection, plan/state.rs
    // — no explicit role event needed.)
    append_founded(
        &mut log,
        domain::id::HouseholdId::new(),
        member_a,
        founding,
        &ingest_actor(),
    );
    append_birthed(
        &mut log,
        member_a,
        ymd(MEMBER_DOB),
        Sex::Male,
        founding,
        &ingest_actor(),
    );

    // The salary stream (runs the whole horizon).
    append_recurring_income(
        &mut log,
        MonthlyIncome {
            id: salary_id,
            member: member_a,
            amount: SALARY,
            category: "salary",
            start: founding.date(),
            end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
            facets: salary_facets_in(currency),
        },
        founding,
        &actor(),
    );

    if let Some(loss) = loss {
        // Onset: salary reduced by `loss` at ONSET_MONTH (the sampler's draw).
        let onset = monthly_turns(START, ONSET_MONTH + 1)[ONSET_MONTH];
        let modified = CashflowEvent::RecurringIncomeModified {
            id: salary_id,
            change: RecurringChange::PercentIncrease(-loss),
            at: onset.date(),
        };
        log.append(cashflow::codec::encode(
            &modified,
            EventId::new(),
            onset,
            onset,
            actor(),
        ))
        .unwrap();
        if recover {
            // Recovery: salary reset to its pre-disability amount at RECOVERY_MONTH.
            let rec = monthly_turns(START, RECOVERY_MONTH + 1)[RECOVERY_MONTH];
            let restored = CashflowEvent::RecurringIncomeModified {
                id: salary_id,
                change: RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(SALARY, 0))),
                at: rec.date(),
            };
            log.append(cashflow::codec::encode(
                &restored,
                EventId::new(),
                rec,
                rec,
                actor(),
            ))
            .unwrap();
        }
    }
    log
}

fn flat_market(stock_ret: f64) -> BlockBootstrapSampler {
    // (Rate legs are zero and unread here; block1_sampler registers them under
    // the canonical SYNTH_REAL_RATE/SYNTH_INFLATION symbols — the pasted copy's
    // bare REAL_RATE/INFLATION names were inert.)
    block1_sampler(
        flat_series(stock_ret, 0.0, 0.0, 0.0),
        ts(START.0, START.1),
        "di-probe-market",
    )
}

// ----------------------------------------------------------------------------
// Test-double base — reads income ONLY through the shared live accessor, so the
// DI benefit (an `In` registration) reaches wealth strategy-agnostically.
// Mirrors `cashflow_reaches_score::StaticWithdrawalStrategy`.
// ----------------------------------------------------------------------------

struct StaticBase {
    id: StrategyId,
    start_at: Timestamp,
    monthly_withdrawal: f64,
    stock_fraction: f32,
}

impl StaticBase {
    fn new(monthly_withdrawal: f64) -> Self {
        Self {
            id: StrategyId("di-static-base".into()),
            start_at: ts(START.0, START.1),
            monthly_withdrawal,
            stock_fraction: 0.5,
        }
    }
    fn window_at(&self, m: usize) -> MfnWindow {
        MfnWindow {
            start_mfn: m,
            len: 1,
            origin: YearMonth::from_date(self.start_at.date()),
        }
    }
    fn live_income<V: StrategyView>(&self, view: &V, m: usize) -> f64 {
        view.cashflow().net_income_at_mfn(self.window_at(m))[0]
    }
    fn live_essential<V: StrategyView>(&self, view: &V, m: usize) -> f64 {
        view.cashflow().essential_per_month(self.window_at(m))[0]
    }
    fn returns<V: StrategyView>(&self, view: &V) -> (f64, f64) {
        let market = view.market();
        (
            market
                .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
                .unwrap_or(0.0),
            market
                .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
                .unwrap_or(0.0),
        )
    }
}

impl Strategy for StaticBase {
    type PathState = ();
    fn id(&self) -> StrategyId {
        self.id.clone()
    }
    fn init_path<V: StrategyView>(&self, _v: &V, _s: u64) {}
    fn act<V: StrategyView>(&self, view: &V, _s: &(), _t: Timestamp, _seed: u64) -> Vec<Action> {
        let portfolio = view.portfolio();
        let bal = portfolio.balance_f64();
        let w = self.monthly_withdrawal.min(bal.max(0.0));
        let attribution = sim::account_routing::proportional_by_balance(
            portfolio.state(),
            Currency::<USD>::from_f64_retain(w),
        );
        vec![
            Action::Withdrawal(WithdrawalDecision::new(
                Currency::<USD>::from_f64_retain(w),
                Currency::<USD>::from_f64_retain(0.0),
                Currency::<USD>::from_f64_retain(0.0),
                attribution,
            )),
            Action::Allocation(AllocationDecision {
                stock_fraction: self.stock_fraction,
                per_account: BTreeMap::new(),
            }),
        ]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _s: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let m = t.months_since(self.start_at) as usize;
        let income = self.live_income(view, m);
        let (rs, rb) = self.returns(view);
        let withdrawal_total = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => wd.total().amount().to_f64(),
                _ => None,
            })
            .unwrap_or(0.0);
        let sf = self.stock_fraction as f64;
        let empty_pa = BTreeMap::new();
        let empty_attr = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty_attr);
        let grown = prior.total_balance() * (1.0 + sf * rs + (1.0 - sf) * rb);
        let aggregate_ending_balance = grown - withdrawal_total + income;
        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance,
            stock_fraction: self.stock_fraction,
            per_account_stock_fraction: &empty_pa,
            returns_a: rs,
            returns_b: rb,
            withdrawal_total,
            attribution,
            income,
        });
        // Touch the essential accessor so the read path is exercised. Since ojva
        // the premium is NOT an essential expense (it is a runner-applied
        // `ExogenousDebit`), so it does not show up here; this double models only
        // the income-side benefit on wealth, and the runner applies the premium
        // debit post-fold.
        let _ = self.live_essential(view, m);
        next
    }
}

// ----------------------------------------------------------------------------
// Builders / runners (own-occ DiTerms come from testkit::own_occ_terms)
// ----------------------------------------------------------------------------

/// The Self_ member id discovered from a prior log (so the policy + the injected
/// salary modification target the same member).
fn self_member(log: &EventLog) -> MemberId {
    let hh = sim::HouseholdSnapshot::from_log(log).unwrap();
    hh.all_member_ids()
        .find(|id| hh.role_of(*id) == Some(HouseholdRole::Self_))
        .expect("Self_ member")
}

/// Construct a USD-denominated policy for the discovered Self_ member at the
/// configured `terms` + `premium` (ADR 0070: the premium is an INPUT).
fn policy(log: &EventLog, terms: DiTerms, premium: f64) -> DisabilityInsurancePolicy {
    policy_in(log, terms, premium, domain::currency::CurrencyFacet::Usd)
}

/// As [`policy`], but the policy is denominated in `currency` (the insured
/// income's native currency, which the registration is tagged with).
fn policy_in(
    log: &EventLog,
    terms: DiTerms,
    premium: f64,
    currency: domain::currency::CurrencyFacet,
) -> DisabilityInsurancePolicy {
    let member_a = self_member(log);
    DisabilityInsurancePolicy::new(
        member_a,
        ymd(MEMBER_DOB),
        terms,
        premium,
        ts(START.0, START.1),
        currency,
    )
}

fn run_terminal<St: Strategy>(strategy: St, prior: &EventLog, seed: u64) -> f64 {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.003),
        strategy,
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    runner.run_path(prior, seed).portfolio_state.total_balance()
}

/// Count synthesized DI flows in the resulting log, by category prefix +
/// direction, summing their amounts.
struct DiFlows {
    benefit_months: usize,
    benefit_total: f64,
    premium_months: usize,
    premium_total: f64,
    benefit_is_tax_free: bool,
}

fn run_di_flows<St: Strategy>(strategy: St, prior: &EventLog, seed: u64) -> DiFlows {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.003),
        strategy,
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    let log = runner.run_path(prior, seed).log;
    let mut f = DiFlows {
        benefit_months: 0,
        benefit_total: 0.0,
        premium_months: 0,
        premium_total: 0.0,
        benefit_is_tax_free: true,
    };
    for env in log.iter() {
        // BENEFIT: an L1 `RecurringIncomeStarted` (`di_benefit*`).
        if let Ok(CashflowEvent::RecurringIncomeStarted {
            category,
            amount_per_period,
            facets,
            ..
        }) = cashflow::codec::decode(env)
        {
            if category.starts_with("di_benefit") {
                f.benefit_months += 1;
                f.benefit_total += amount_per_period.to_f64_lossy();
                if facets.tax != TaxFacet::TaxFree {
                    f.benefit_is_tax_free = false;
                }
            }
            continue;
        }
        // PREMIUM (ojva): a post-fold `ExogenousDebit{InsurancePremium}`, NOT a
        // cashflow expense — sum the attributed dollars.
        if let Ok(Action::ExogenousDebit {
            per_account_attribution,
            kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
        }) = sim::action::codec::decode(env)
        {
            f.premium_months += 1;
            f.premium_total += per_account_attribution
                .values()
                .map(|c| c.to_f64_lossy())
                .sum::<f64>();
        }
    }
    f
}

// ----------------------------------------------------------------------------
// (0) Configured premium magnitude — NON-vacuous (asserts the CHARGED value
//     equals the CONFIGURED input, ADR 0070: the premium is vendored, not
//     derived).
// ----------------------------------------------------------------------------

/// The policy's CHARGED monthly premium — `monthly_premium_for_test()`, the
/// exact value `act()` registers each in-force month — must equal the CONFIGURED
/// premium (ADR 0070: the premium is an input, not derived from a benefit-size
/// loading). Asserts what PRODUCTION charges (NOT any `/N`), so it bites if the
/// premium is dropped, halved, or misread (the zrxu 12× lesson, reframed against
/// the configured value). `PREMIUM` is a representative own-occ quote (well
/// under $200/mo — the units guard).
#[test]
fn charged_monthly_premium_matches_configured_input() {
    let log = prior_log(None, false);
    // Canonical own-occ + residual policy at the configured $6,750/mo benefit.
    let p = policy(&log, own_occ_terms(BENEFIT), PREMIUM);
    let charged = p.monthly_premium_for_test();
    assert!(
        charged > 0.0,
        "the configured premium must be a non-vacuous positive charge"
    );
    assert!(
        (charged - PREMIUM).abs() < 1e-9,
        "CHARGED ${charged:.2}/mo must equal the CONFIGURED ${PREMIUM:.2}/mo (no /N, no derivation)"
    );
    // Units guard (the zrxu 12x lesson): the charged premium is the configured
    // quote (~$105), NOT a 12x-inflated misread — well under $200/mo.
    assert!(
        charged < 200.0,
        "guard against a units regression: ${charged:.2}/mo must be the \
         configured ~$105 quote, not a 12x-inflated value"
    );
}

/// Mutation bite: a DIFFERENT configured premium changes the CHARGED value
/// one-for-one — the policy passes through exactly what it is configured with
/// (no hidden derivation that would mask the input), so the magnitude pin is
/// non-vacuous.
#[test]
fn charged_premium_tracks_the_configured_input() {
    let log = prior_log(None, false);
    let doubled = policy(&log, own_occ_terms(BENEFIT), 2.0 * PREMIUM).monthly_premium_for_test();
    assert!(
        (doubled - 2.0 * PREMIUM).abs() < 1e-9,
        "a different configured premium must change the charge one-for-one (got ${doubled:.2})"
    );
    // And it must NOT silently collapse back to the first quote (a derivation
    // that ignored the input would).
    assert!(
        (doubled - PREMIUM).abs() > 1.0,
        "the charged premium must track its configured input, not a fixed derivation"
    );
}

// ----------------------------------------------------------------------------
// (1) No configured owner (empty policy Vec) ⇒ byte-identical to bare
// ----------------------------------------------------------------------------

#[test]
fn no_configured_owner_is_byte_identical_to_bare() {
    // A disability episode is present, so the bare base reacts to the income
    // loss; the inert (empty-Vec) DI overlay must reproduce it to the last bit.
    let prior = prior_log(Some(1.0), true);
    let seed = 7;
    let bare = run_terminal(StaticBase::new(3_000.0), &prior, seed);
    let inert = run_terminal(
        WithDisabilityInsurance::new(StaticBase::new(3_000.0), vec![]),
        &prior,
        seed,
    );
    assert_eq!(
        bare.to_bits(),
        inert.to_bits(),
        "inert (empty-Vec) DI overlay must be byte-identical to bare"
    );
}

#[test]
fn no_configured_owner_emits_no_di_flows() {
    let prior = prior_log(Some(1.0), true);
    // The configured-product analogue of the old zero-guard (ADR 0070 deleted
    // di_from_params + the benefit_fraction zero short-circuit): when NO owner is
    // configured the composition wears an EMPTY policy `Vec`, so the realized log
    // must carry NEITHER a benefit NOR a (phantom) premium flow — even on a
    // disability path. This exercises the flow-counting path (which DOES see a
    // phantom premium, unlike the wealth-based byte-identity test, whose double
    // never folds the premium into wealth).
    let overlay = WithDisabilityInsurance::new(StaticBase::new(3_000.0), vec![]);
    let f = run_di_flows(overlay, &prior, 7);
    assert_eq!(
        f.benefit_months, 0,
        "no configured owner registers no benefit"
    );
    assert_eq!(
        f.premium_months, 0,
        "no configured owner registers no premium"
    );
}

// ----------------------------------------------------------------------------
// (2) Directional probe — +DI raises wealth on a disability path (TPAW & SPAW
//     via the shared income accessor); mutation: skip benefit → gap collapses.
// ----------------------------------------------------------------------------

/// A total-loss episode: the `+DI` arm registers the benefit (income), which the
/// shared accessor lands in wealth, so terminal wealth EXCEEDS the bare arm.
/// (StaticBase models a NEW strategy with no DI-specific plumbing → the
/// strategy-agnostic invariant.)
#[test]
fn di_benefit_raises_wealth_on_disability_path() {
    let prior = prior_log(Some(1.0), true); // total loss, recovers at month 30
    let seed = 11;
    // High withdrawal so the portfolio is drawn down — the benefit's income
    // support is then clearly visible in terminal wealth.
    let bare = run_terminal(StaticBase::new(6_000.0), &prior, seed);
    let with_di = run_terminal(
        WithDisabilityInsurance::new(
            StaticBase::new(6_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        seed,
    );
    println!(
        "DI directional: bare={bare:.0} with_di={with_di:.0} delta={:.0}",
        with_di - bare
    );
    assert!(
        with_di > bare,
        "the DI benefit (income) must RAISE wealth on a disability path: \
         bare={bare:.0}, with_di={with_di:.0}"
    );
}

/// Mutation: dropping the policy (an empty `Vec` — no configured owner, so no
/// benefit registered) collapses the gap to ~0 — proving the raise above is the
/// BENEFIT, not an artifact.
#[test]
fn di_directional_collapses_without_benefit() {
    let prior = prior_log(Some(1.0), true);
    let seed = 11;
    let bare = run_terminal(StaticBase::new(6_000.0), &prior, seed);
    // Empty Vec → byte-identical to bare (no benefit, no premium).
    let no_benefit = run_terminal(
        WithDisabilityInsurance::new(StaticBase::new(6_000.0), vec![]),
        &prior,
        seed,
    );
    assert!(
        (no_benefit - bare).abs() < 1e-6,
        "without a benefit the gap must collapse to ~0 (got {:.2})",
        no_benefit - bare
    );
}

// ----------------------------------------------------------------------------
// (3) Residual-rider probe — the whole point. Partial WITH rider ∝ loss;
//     WITHOUT pays nothing; sub-20% nothing; total pays full. Each bites.
// ----------------------------------------------------------------------------

#[test]
fn residual_rider_partial_loss_pays_proportional_with_rider() {
    // Partial loss 0.40 (in the residual band). WITH the residual rider (own_occ)
    // the benefit pays ∝ 0.40; the per-month benefit = $6,750 × 0.40 (the
    // configured absolute benefit scaled by the residual loss).
    let prior = prior_log(Some(0.40), true);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    let expected_per_month = BENEFIT * 0.40;
    assert!(
        f.benefit_months > 0,
        "must pay a partial benefit with the rider"
    );
    let avg = f.benefit_total / f.benefit_months as f64;
    assert!(
        (avg - expected_per_month).abs() < 1.0,
        "partial benefit must be ∝ residual loss: avg={avg:.2} expected={expected_per_month:.2}"
    );
}

#[test]
fn residual_rider_partial_loss_pays_nothing_without_rider() {
    // Same partial loss, but any-occ (own_occ false, no residual rider) → binary
    // → a partial loss pays NOTHING.
    let prior = prior_log(Some(0.40), true);
    let any_occ = DiTerms {
        own_occ: false,
        ..own_occ_terms(BENEFIT)
    };
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, any_occ, PREMIUM)],
        ),
        &prior,
        7,
    );
    assert_eq!(
        f.benefit_months, 0,
        "a binary (no-rider) policy pays NOTHING on a partial loss"
    );
}

#[test]
fn residual_rider_sub_floor_loss_pays_nothing_even_with_rider() {
    // Loss 0.10 < the 20% floor → nothing, even WITH the rider.
    let prior = prior_log(Some(0.10), true);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    assert_eq!(
        f.benefit_months, 0,
        "a sub-20% loss pays nothing even with the residual rider"
    );
}

#[test]
fn total_loss_pays_full_benefit_both_riders() {
    let prior = prior_log(Some(1.0), true);
    let full = BENEFIT;
    for own_occ in [true, false] {
        let terms = DiTerms {
            own_occ,
            ..own_occ_terms(BENEFIT)
        };
        let f = run_di_flows(
            WithDisabilityInsurance::new(
                StaticBase::new(3_000.0),
                vec![policy(&prior, terms, PREMIUM)],
            ),
            &prior,
            7,
        );
        assert!(
            f.benefit_months > 0,
            "total loss must pay (own_occ={own_occ})"
        );
        let avg = f.benefit_total / f.benefit_months as f64;
        assert!(
            (avg - full).abs() < 1.0,
            "total loss pays full benefit (own_occ={own_occ}): avg={avg:.2} full={full:.2}"
        );
    }
}

// ----------------------------------------------------------------------------
// (4) Premium-drag — a no-claim arm debits premiums every in-force month.
// ----------------------------------------------------------------------------

#[test]
fn no_claim_arm_charges_premium_every_month() {
    // No disability → premium charged every horizon month (no waiver). The
    // premium is a post-fold `ExogenousDebit{InsurancePremium}` (ojva) — counted
    // inside run_di_flows from the debit events, not a cashflow expense.
    let prior = prior_log(None, false);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    assert_eq!(f.benefit_months, 0, "no disability → no benefit");
    assert_eq!(
        f.premium_months, HORIZON,
        "premium charged every in-force month (no claim)"
    );
    let charged = policy(&prior, own_occ_terms(BENEFIT), PREMIUM).monthly_premium_for_test();
    assert!(
        (charged - PREMIUM).abs() < 1e-9,
        "the charged premium is the configured input"
    );
    assert!(
        (f.premium_total - charged * HORIZON as f64).abs() < 1.0,
        "cumulative premium = configured premium × months"
    );
}

// ----------------------------------------------------------------------------
// (5) Elimination period — no benefit before EP elapses.
// ----------------------------------------------------------------------------

#[test]
fn no_benefit_during_elimination_period() {
    // EP = 3 months; onset at month 12; episode runs to month 30 (recovers).
    // The benefit pays only from month onset+EP+1 onward → first benefit at
    // month 12+3 = 15 (months_disabled > 3). Months 12,13,14 pay no benefit.
    let prior = prior_log(Some(1.0), true);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    // Episode is 18 months long (12..30); EP eats the first 3 → ≤ 15 benefit
    // months. Assert it's strictly fewer than the full episode (EP withheld).
    assert!(
        f.benefit_months > 0 && f.benefit_months <= 18 - 3,
        "EP must withhold the first 3 months: benefit_months={}",
        f.benefit_months
    );
}

// ----------------------------------------------------------------------------
// (6) Waiver-of-premium — the premium stops while on claim.
// ----------------------------------------------------------------------------

#[test]
fn premium_waived_while_on_claim() {
    // Disabled months past the EP are on-claim → no premium those months. So the
    // premium-month count is strictly fewer than the full horizon (some months
    // are waived), and benefit + premium are mutually exclusive per month.
    let prior = prior_log(Some(1.0), true);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    assert!(
        f.premium_months < HORIZON,
        "waiver-of-premium: some on-claim months must be premium-free \
         (premium_months={} HORIZON={HORIZON})",
        f.premium_months
    );
    // The waived months ≈ the on-claim (benefit) months: premium + benefit
    // months should sum to ~HORIZON (each month is one or the other, except the
    // EP months which charge premium and pay no benefit).
    assert!(
        f.premium_months + f.benefit_months <= HORIZON,
        "premium and benefit months must not double up: prem={} ben={} H={HORIZON}",
        f.premium_months,
        f.benefit_months
    );
}

// ----------------------------------------------------------------------------
// (7) Tax-free benefit (self-paid).
// ----------------------------------------------------------------------------

#[test]
fn benefit_is_tax_free() {
    let prior = prior_log(Some(1.0), true);
    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        7,
    );
    assert!(f.benefit_months > 0);
    assert!(
        f.benefit_is_tax_free,
        "self-paid IDI benefit must be TaxFree (the tax-engine asymmetry is a flag)"
    );
}

// ----------------------------------------------------------------------------
// (djar regression) End-to-end through the PUBLIC `TpawWithDisabilityInsurance`
// ----------------------------------------------------------------------------
//
// The directional tests above compose the DI policy with a fixed-withdrawal
// strategy DOUBLE that folds income into wealth — so they prove the MECHANISM,
// but never the real public composition. `TpawWithDisabilityInsurance` shipped
// wrapping `TpawAllocationWithPlanSchedule`, whose fold reads a FROZEN
// `income_by_month` array and so never sees the benefit (a live-income credit).
// Result: on a disability path the benefit was emitted but reached neither
// wealth nor consumption — DI was pure premium cost. This pins the fix: the
// public composition must wrap an INCOME-RESPONSIVE base (`TpawStrategy`), so a
// disability episode + a positive benefit ends the household BETTER OFF than no
// policy. (Conservation: the benefit is net income IN, so with an
// income-responsive base it must surface as more terminal wealth and/or more
// consumption; on the frozen base the two arms are identical.)

/// The bare base `TpawParams` (γ, tilt, ρ) — the public composition's params are
/// now exactly the base's (ADR 0070: DI carries no `di.*` search dims; the
/// product is CONFIGURED via a `DisabilityInsuranceConfigured` event in the log).
fn tpaw_base_params() -> strategy::tpaw::TpawParams {
    serde_json::from_value(serde_json::json!({
        "gamma": 1.0,
        "additional_spending_tilt": 0.0,
        "time_preference": 0.0,
    }))
    .expect("valid TpawParams")
}

/// Append a `CashflowEvent::DisabilityInsuranceConfigured` event for the log's
/// `Self_` member to `log` (ADR 0070): the configured own-occ product the public
/// `*WithDisabilityInsurance` composition reads via `di_policies_from_log`. The
/// benefit is the absolute `BENEFIT`; the premium is `PREMIUM`; USD.
fn configure_di_for_self(log: &mut EventLog) {
    let member = self_member(log);
    let founding = ts(START.0, START.1);
    let ev = CashflowEvent::DisabilityInsuranceConfigured {
        member,
        monthly_premium: Currency::<USD>::new(Decimal::from_f64_retain(PREMIUM).unwrap()),
        monthly_benefit: Currency::<USD>::new(Decimal::from_f64_retain(BENEFIT).unwrap()),
        elimination_months: 3,
        benefit_to_age: 65,
        own_occ: true,
        benefit_taxable: false,
        currency: cashflow::facet::CurrencyFacet::Usd,
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        founding,
        founding,
        actor(),
    ))
    .unwrap();
}

#[test]
fn tpaw_di_benefit_reaches_the_household_through_public_composition() {
    use sim::optimizable::OptimizableStrategy;

    // A 60%-loss disability episode (months 12–30, recovery at 30).
    let prefs = preference::PreferenceSnapshot::default();

    // +DI: the SAME plan log, but WITH a configured own-occ product (ADR 0070 —
    // DI is engaged by the configured event in the log, not a params fraction).
    let mut log_with = prior_log(Some(0.60), true);
    configure_di_for_self(&mut log_with);
    let with_benefit =
        strategy::TpawWithDisabilityInsurance::from_params(tpaw_base_params(), &log_with, &prefs)
            .expect("build +DI composition");

    // No-policy: NO configured owner ⇒ empty policy Vec ⇒ byte-identical to bare.
    let log_none = prior_log(Some(0.60), true);
    let no_policy =
        strategy::TpawWithDisabilityInsurance::from_params(tpaw_base_params(), &log_none, &prefs)
            .expect("build no-policy composition");

    let w_benefit = run_terminal(with_benefit, &log_with, 7);
    let w_none = run_terminal(no_policy, &log_none, 7);

    assert!(
        w_benefit > w_none,
        "djar: the DI benefit must reach wealth on a disability path through the \
         PUBLIC TpawWithDisabilityInsurance composition (income-responsive base). \
         with-benefit ${w_benefit:.2} must exceed no-policy ${w_none:.2}"
    );
}

// ----------------------------------------------------------------------------
// (pjhu) DI benefit + premium inherit the insured income's currency.
//
// The benefit/premium MAGNITUDES are the CONFIGURED native-currency amounts (ADR
// 0070 — `monthly_benefit` / `monthly_premium` are vendored in the policy's
// native currency); correctness comes from tagging the registration with that
// currency so the read-time CAD→USD conversion (CashflowView, ADR 0054)
// re-prices it per path. NO policy-side FX conversion here (unlike the 7l0y
// annuity, which funds+prices in USD and must convert) — converting would
// double-count.
// ----------------------------------------------------------------------------

/// Drive `policy.act` directly at month `m` over `prior` (no MCRunner synthesis),
/// then what the month's events bring (`events_bring`, where the step starts
/// a benefit), returning the raw emitted actions so registrations + premium
/// debits can be inspected before the runner reads them.
fn act_actions(policy: &DisabilityInsurancePolicy, prior: &EventLog, m: usize) -> Vec<Action> {
    let portfolio = PortfolioState::new(INITIAL_BALANCE, 0.0);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(prior);
    let view = parts.view(prior, &portfolio);
    let state = policy.init_path(&view, 7);
    let turn = monthly_turns(START, m + 1)[m];
    let mut actions = policy.act(&view, &state, turn, 7);
    actions.extend(policy.events_bring(&view, &state, turn, 7));
    actions
}

/// The `RegisterCashflowStream` registrations from `act` at month `m` — so the
/// raw `currency` tag can be inspected before the runner reads it into the
/// segment. The premium is no longer a registration (ojva — it is an
/// `ExogenousDebit`), so this returns only the benefit on an on-claim month.
fn act_registrations(
    policy: &DisabilityInsurancePolicy,
    prior: &EventLog,
    m: usize,
) -> Vec<sim::action::CashflowStreamRegistration> {
    act_actions(policy, prior, m)
        .into_iter()
        .filter_map(|a| match a {
            Action::RegisterCashflowStream(reg) => Some(reg),
            _ => None,
        })
        .collect()
}

/// The total USD charged by the premium `ExogenousDebit{InsurancePremium}`(s) from
/// `act` at month `m` (ojva). `None` if no premium debit was emitted (on claim,
/// out of force, or an empty portfolio).
fn act_premium_debit_usd(
    policy: &DisabilityInsurancePolicy,
    prior: &EventLog,
    m: usize,
) -> Option<f64> {
    let total: f64 = act_actions(policy, prior, m)
        .into_iter()
        .filter_map(|a| match a {
            Action::ExogenousDebit {
                per_account_attribution,
                kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
            } => Some(
                per_account_attribution
                    .values()
                    .map(|c| c.to_f64_lossy())
                    .sum::<f64>(),
            ),
            _ => None,
        })
        .sum();
    (total > 0.0).then_some(total)
}

#[test]
fn cad_income_tags_benefit_and_premium_cad() {
    use sim::action::CashflowDirection;
    // A CAD-tagged salary, total-loss disability onset at month 12 (no recovery).
    let prior = prior_log_in(Some(1.0), false, cashflow::CurrencyFacet::Cad);
    let p = policy_in(
        &prior,
        own_occ_terms(BENEFIT),
        PREMIUM,
        domain::currency::CurrencyFacet::Cad,
    );

    // A pre-onset month (m=0): NOT on claim → a premium debit (ojva: an
    // `ExogenousDebit{InsurancePremium}` in USD, not a cashflow registration). The
    // empty test market carries no `SYNTH_CADUSD` leg, so the documented identity
    // fallback passes the native magnitude through (no FX scaling here).
    let premium_usd = act_premium_debit_usd(&p, &prior, 0).expect("a premium debit pre-onset");
    assert!(
        (premium_usd - PREMIUM).abs() < 1.0,
        "CAD premium debit falls back to the native magnitude {PREMIUM:.2} with no FX leg, got {premium_usd:.2}"
    );
    // The premium is NOT a cashflow registration anymore.
    assert!(
        act_registrations(&p, &prior, 0)
            .iter()
            .all(|r| r.direction != CashflowDirection::Out),
        "the premium must not be an Out cashflow registration (ojva)"
    );

    // An on-claim month (m=20: onset 12 + EP 3 elapsed) → exactly the benefit.
    let on_claim = act_registrations(&p, &prior, 20);
    let benefit = on_claim
        .iter()
        .find(|r| r.direction == CashflowDirection::In)
        .expect("a benefit registration on claim");
    assert_eq!(
        benefit.currency,
        domain::currency::CurrencyFacet::Cad,
        "a CAD-income policy must tag the BENEFIT registration Cad (tag-only, no FX)"
    );

    // Tag-only: the benefit MAGNITUDE is the native (CAD) full configured benefit
    // ($6,750) — NOT FX-scaled. The read-time CAD→USD conversion does the
    // currency work; a policy-side conversion here would double-count.
    let native_full = BENEFIT;
    let got = benefit.nominal_at_purchase.amount().to_f64().unwrap();
    assert!(
        (got - native_full).abs() < 1.0,
        "CAD benefit magnitude must be the unconverted native amount {native_full:.2}, got {got:.2}"
    );
}

#[test]
fn usd_income_tags_benefit_and_premium_usd_byte_identical() {
    use sim::action::CashflowDirection;
    // The default USD path: the benefit registration must tag Usd (byte-identical
    // default); the premium is a USD `ExogenousDebit` of the configured amount.
    let prior = prior_log_in(Some(1.0), false, cashflow::CurrencyFacet::Usd);
    let p = policy_in(
        &prior,
        own_occ_terms(BENEFIT),
        PREMIUM,
        domain::currency::CurrencyFacet::Usd,
    );

    let premium_usd = act_premium_debit_usd(&p, &prior, 0).expect("a premium debit pre-onset");
    assert!(
        (premium_usd - PREMIUM).abs() < 1e-9,
        "USD premium debit is the configured amount, got {premium_usd:.4}"
    );
    assert!(
        act_registrations(&p, &prior, 0)
            .iter()
            .all(|r| r.direction != CashflowDirection::Out),
        "the premium must not be an Out cashflow registration (ojva)"
    );

    let on_claim = act_registrations(&p, &prior, 20);
    let benefit = on_claim
        .iter()
        .find(|r| r.direction == CashflowDirection::In)
        .expect("a benefit registration on claim");
    assert_eq!(benefit.currency, domain::currency::CurrencyFacet::Usd);
}

// ----------------------------------------------------------------------------
// (12) prv4: the claim closes when the recovery lands on a RESTARTED stream.
// ----------------------------------------------------------------------------

/// prv4 regression: an unemployment stop/restart moves the salary to a NEW
/// RecurringId mid-claim. The recovery `AmountSet` then lands on the
/// restarted id — the disabled read must still close the claim (it reads the
/// member-level in-force loss via the shared income seam, not a pinned
/// init-path id). Pre-fix the read filtered by the init-path id, so a
/// recovery on a restarted stream never registered: the claim stayed open to
/// the benefit-end age (phantom benefit + permanently waived premium).
#[test]
fn claim_closes_when_recovery_lands_on_restarted_stream() {
    let mut log = prior_log(Some(1.0), false); // onset at month 12, NO recovery yet
    // Find the original salary id from the log (the prior_log builder mints it).
    let salary_id = log
        .iter()
        .find_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::RecurringIncomeStarted { id, category, .. })
                if category == "salary" =>
            {
                Some(id)
            }
            _ => None,
        })
        .expect("salary stream in prior log");
    let member_a = log
        .iter()
        .find_map(|e| {
            if e.variant == "HouseholdEvent::Founded" {
                if let Ok(plan::HouseholdEvent::Founded {
                    founding_member, ..
                }) = plan::codec::household::decode(e)
                {
                    return Some(founding_member);
                }
            }
            None
        })
        .expect("founding member");

    // Unemployment history mid-claim: stop the original at month 18, restart
    // a scarred stream under a NEW id at month 24, recovery AmountSet on the
    // NEW id at RECOVERY_MONTH (30).
    let turns = monthly_turns(START, HORIZON + 1);
    let new_id = RecurringId::new();
    let stop_t = turns[18];
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeStopped {
            id: salary_id,
            at: stop_t.date(),
            reason: cashflow::StopReason::EmploymentEnded,
        },
        EventId::new(),
        stop_t,
        stop_t,
        actor(),
    ))
    .unwrap();
    let restart_t = turns[24];
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeStarted {
            id: new_id,
            category: "salary".into(),
            member: member_a,
            amount_per_period: Currency::<USD>::new(Decimal::new(SALARY, 0)),
            period: Period::Monthly,
            start: restart_t.date(),
            end: None,
            facets: salary_facets_in(cashflow::CurrencyFacet::Usd),
        },
        EventId::new(),
        restart_t,
        restart_t,
        actor(),
    ))
    .unwrap();
    let rec_t = turns[RECOVERY_MONTH];
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeModified {
            id: new_id,
            change: RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(SALARY, 0))),
            at: rec_t.date(),
        },
        EventId::new(),
        rec_t,
        rec_t,
        actor(),
    ))
    .unwrap();

    let f = run_di_flows(
        WithDisabilityInsurance::new(
            StaticBase::new(3_000.0),
            vec![policy(&log, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &log,
        7,
    );
    assert!(
        f.benefit_months > 0,
        "the claim pays during the disabled stretch"
    );
    // Claim window = onset(12)..recovery(30) minus the 3-month EP → at most
    // 15 benefit months. A stuck claim would pay through the whole horizon
    // (HORIZON − 15 = 33 on-claim months by month 48 — clearly > 15).
    assert!(
        f.benefit_months <= RECOVERY_MONTH - ONSET_MONTH - 3,
        "the claim must CLOSE at the recovery on the restarted id; \
         benefit_months={} (a stuck claim pays past month {RECOVERY_MONTH})",
        f.benefit_months
    );
}

// ----------------------------------------------------------------------------
// (g6cc) Lapse: unpaid premiums end coverage — no benefit on a later claim.
//
// Pre-g6cc the premium `ExogenousDebit` floored at zero on a depleted
// portfolio while the policy stayed in force and benefits paid in full — full
// protection without paying premiums, exactly on the lower-tail paths where
// 5h34/y1yz score the interventions. The policy now counts consecutive unpaid
// premium-months (no positively-funded account at act, or an emitted debit
// with the turn ending at zero balance) and LAPSES after the second.
// ----------------------------------------------------------------------------

/// Drive `policy.act` at month `m` over a portfolio holding `balance`, REUSING
/// `state` (the lapse mechanic is per-path state, so unlike [`act_actions`]
/// the path state must persist across turns).
fn act_with_state(
    policy: &DisabilityInsurancePolicy,
    prior: &EventLog,
    state: &<DisabilityInsurancePolicy as Strategy>::PathState,
    m: usize,
    balance: f64,
) -> Vec<Action> {
    let portfolio = PortfolioState::new(balance, 0.0);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(prior);
    let view = parts.view(prior, &portfolio);
    let turn = monthly_turns(START, m + 1)[m];
    // The month's decision, then what its events bring (the step's benefit).
    let mut actions = policy.act(&view, state, turn, 7);
    actions.extend(policy.events_bring(&view, state, turn, 7));
    actions
}

fn init_state(
    policy: &DisabilityInsurancePolicy,
    prior: &EventLog,
) -> <DisabilityInsurancePolicy as Strategy>::PathState {
    let portfolio = PortfolioState::new(INITIAL_BALANCE, 0.0);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(prior);
    let view = parts.view(prior, &portfolio);
    policy.init_path(&view, 7)
}

#[test]
fn two_unpaid_premium_months_lapse_the_policy_no_benefit_on_later_claim() {
    // Persistent 60% episode at month 12, EP 3 ⇒ on-claim from month 16.
    let prior = prior_log(Some(0.60), false);
    let policy = policy(&prior, own_occ_terms(5_000.0), 300.0);
    let state = init_state(&policy, &prior);

    // Months 0-1 fully depleted: no positively-funded account ⇒ two unpaid
    // premium-months ⇒ LAPSE. No debit may be emitted against a zero account.
    for m in 0..2 {
        let actions = act_with_state(&policy, &prior, &state, m, 0.0);
        assert!(
            actions.is_empty(),
            "depleted month {m}: no premium debit may fire against a zero \
             account (pre-g6cc the tier-3 fallback fired one that floored): {actions:?}"
        );
    }

    // Month 16, wealth restored, insured ON CLAIM: the policy lapsed at month
    // 1 — NO benefit (pre-g6cc the benefit registration fired here: full
    // protection without ever paying a premium).
    let on_claim = act_with_state(&policy, &prior, &state, 16, INITIAL_BALANCE);
    assert!(
        on_claim.is_empty(),
        "lapsed policy must pay no benefit on a later claim: {on_claim:?}"
    );
}

#[test]
fn single_grace_month_then_funded_stays_in_force() {
    let prior = prior_log(Some(0.60), false);
    let policy = policy(&prior, own_occ_terms(5_000.0), 300.0);
    let state = init_state(&policy, &prior);

    // Month 0 depleted: one unpaid month — GRACE, not lapse.
    assert!(act_with_state(&policy, &prior, &state, 0, 0.0).is_empty());
    // Month 1 funded: the premium fires again…
    let m1 = act_with_state(&policy, &prior, &state, 1, INITIAL_BALANCE);
    assert!(
        m1.iter().any(|a| matches!(
            a,
            Action::ExogenousDebit {
                kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
                ..
            }
        )),
        "in-grace policy resumes premiums when funded: {m1:?}"
    );
    // …month 2 still funded: the month-1 premium cleared (nothing reported
    // unpaid) and the counter resets.
    let _ = act_with_state(&policy, &prior, &state, 2, INITIAL_BALANCE);

    // The later claim PAYS: the policy never lapsed.
    let on_claim = act_with_state(&policy, &prior, &state, 16, INITIAL_BALANCE);
    assert!(
        on_claim
            .iter()
            .any(|a| matches!(a, Action::RegisterCashflowStream(_))),
        "in-force policy pays the benefit on claim: {on_claim:?}"
    );
}

#[test]
fn partly_unpaid_debit_then_depleted_month_lapses() {
    let prior = prior_log(Some(0.60), false);
    let policy = policy(&prior, own_occ_terms(5_000.0), 300.0);
    let state = init_state(&policy, &prior);

    // Month 0: $100 < the $300 premium — the debit fires (account is
    // positively funded). The runner pays the $100 the account holds and
    // reports the other $200 unpaid.
    let m0 = act_with_state(&policy, &prior, &state, 0, 100.0);
    let mut portfolio = PortfolioState::new(100.0, 0.0);
    for action in &m0 {
        if let Action::ExogenousDebit {
            per_account_attribution,
            kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
        } = action
        {
            portfolio.pay_premium(
                per_account_attribution,
                domain::time::Date::from_ymd(2030, 1, 1).unwrap(),
            );
        }
    }
    assert!((portfolio.unpaid_premiums_usd() - 200.0).abs() < 1e-9);
    assert_eq!(portfolio.total_balance(), 0.0);
    // Month 1: the month-0 debit is classified UNPAID off that report, and
    // this month's premium is unpayable — two unpaid months ⇒ lapse.
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(&prior);
    let view = parts.view(&prior, &portfolio);
    let _ = policy.act(&view, &state, monthly_turns(START, 2)[1], 7);
    let on_claim = act_with_state(&policy, &prior, &state, 16, INITIAL_BALANCE);
    assert!(
        on_claim.is_empty(),
        "partly-unpaid-then-depleted premiums lapse the policy: {on_claim:?}"
    );
}

// ----------------------------------------------------------------------------
// (mr9h) The DI premium must never fund from the FX-hedge bucket.
// ----------------------------------------------------------------------------

#[test]
fn di_premium_never_funds_from_the_hedge_bucket() {
    // Depleted taxable + a funded CAD hedge bucket (the y1yz composition's
    // depleted disability×FX tail). Pre-mr9h the funding pick's
    // any-type-positive tier landed the premium debit ON the bucket: a USD
    // magnitude subtracted from a native-CAD balance (~37% unit error at
    // realistic FX) and a mutation of the overlay-managed fixed sleeve.
    // Post-mr9h: no eligible account ⇒ no debit (an unpaid month for the
    // g6cc lapse counter instead).
    let prior = prior_log(Some(0.60), false);
    let policy = policy(&prior, own_occ_terms(5_000.0), 300.0);
    let state = init_state(&policy, &prior);

    let mut portfolio = PortfolioState::new(0.0, 0.0);
    // credit_cad_cash_bucket is a NO-OP for the CAD arm without a rate.
    portfolio.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
        rust_decimal::Decimal::new(8, 1),
        ts(START.0, START.1),
    )));
    portfolio.credit_cad_cash_bucket(
        domain::id::AccountId::new(),
        40_000.0,
        cashflow::CurrencyFacet::Cad,
    );
    assert!(
        portfolio.accounts().any(|(_, a)| a.balance() > 0.0),
        "fixture sanity: the bucket must actually exist and be funded"
    );

    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(&prior);
    let view = parts.view(&prior, &portfolio);
    let actions = policy.act(&view, &state, monthly_turns(START, 1)[0], 7);
    assert!(
        actions.is_empty(),
        "premium must not debit the overlay-managed bucket: {actions:?}"
    );
}

// ----------------------------------------------------------------------------
// (mlmh / ADR 0095) The edge-triggered DI benefit:
//   (1) CONSERVATION GUARD — realized benefit cash + tax byte-identical to the
//       per-active-month modeling: only TPAW's forward ANTICIPATION changes.
//   (2) FORWARD-ANTICIPATION — at on-claim onset the benefit is ONE forward
//       stream running to the contract benefit-end age (was a one-month
//       segment), so TPAW's assumed-forward income jumps at onset.
// ----------------------------------------------------------------------------

/// Terminal wealth under a ZERO-returns, ZERO-withdrawal run (so terminal =
/// initial + Σ realized benefit − Σ realized premium): isolates realized cash.
fn run_terminal_zero_returns<St: Strategy>(strategy: St, prior: &EventLog, seed: u64) -> f64 {
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.0), // zero returns
        strategy,
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    runner.run_path(prior, seed).portfolio_state.total_balance()
}

/// CONSERVATION GUARD (mlmh / ADR 0095 §"Migration invariant"). Under ZERO
/// returns the forward-stream-plus-on-schedule-stop modeling must realize the
/// EXACT same benefit CASH the old per-active-month re-registration did — the
/// fix changes only TPAW's forward anticipation, never realized money.
///
/// Method: a PARTIAL-loss (0.40) episode, zero withdrawals. The own-occ (rider)
/// arm PAYS the residual-scaled benefit each on-claim month; an otherwise
/// IDENTICAL any-occ (no-rider) arm pays NOTHING on the same partial loss — but
/// both charge the SAME premium with the SAME waiver timing (the waiver is gated
/// on on-claim status, benefit-independent), so the premium cancels in the
/// difference. The terminal-wealth gap is therefore PURELY the realized benefit
/// cash, which must equal the analytic `benefit_per_month × on_claim_months`
/// (the EXACT sum the per-month modeling credited). No TPAW anticipation enters
/// realized wealth, so the conserved cash is the invariant.
#[test]
fn conservation_guard_realized_benefit_cash_matches_per_month_sum() {
    // Partial loss 0.40 (in the residual band), onset month 12, recovery 30.
    let prior = prior_log(Some(0.40), true);
    let seed = 7;

    // own-occ rider PAYS ∝ 0.40; any-occ (no rider) pays NOTHING on a partial
    // loss — identical premium + identical waiver timing in both arms.
    let with_rider = run_terminal_zero_returns(
        WithDisabilityInsurance::new(
            StaticBase::new(0.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        &prior,
        seed,
    );
    let no_rider_terms = DiTerms {
        own_occ: false,
        ..own_occ_terms(BENEFIT)
    };
    let no_benefit = run_terminal_zero_returns(
        WithDisabilityInsurance::new(
            StaticBase::new(0.0),
            vec![policy(&prior, no_rider_terms, PREMIUM)],
        ),
        &prior,
        seed,
    );

    let realized_benefit_cash = with_rider - no_benefit;

    // Analytic expectation: benefit pays from onset+EP+1 (months_disabled > 3 ⇒
    // m=15) through the last disabled month (recovery at m=30 stops the stream;
    // last paid month is m=29). That is m=15..=29 = 15 on-claim months, each
    // paying BENEFIT × 0.40.
    let claim_months = (RECOVERY_MONTH - 1) - (ONSET_MONTH + 3) + 1; // 15
    let expected = BENEFIT * 0.40 * claim_months as f64;
    assert_eq!(
        claim_months, 15,
        "fixture sanity: a 15-month on-claim window"
    );
    // << one benefit-month tolerance (ADR 0095: realized money may not differ).
    let one_benefit_month = BENEFIT * 0.40;
    assert!(
        (realized_benefit_cash - expected).abs() < 0.01 * one_benefit_month,
        "realized benefit cash {realized_benefit_cash:.2} must equal the \
         per-month sum {expected:.2} (15 mo × ${:.2}); the forward stream + stop \
         changes only TPAW anticipation, never realized cash",
        one_benefit_month
    );
}

/// TAX leg of the conservation guard: the benefit is `TaxFree` and these
/// StaticBase paths attach no tax-settlement rewriter, so the realized log
/// carries NO `TaxPaid` event in either arm — the per-year tax is byte-identical
/// (trivially zero) old-vs-new. Pins that the forward-stream re-shape did not
/// introduce a taxable line item where the per-month modeling had none.
#[test]
fn conservation_guard_benefit_emits_no_tax_paid() {
    let prior = prior_log(Some(1.0), true);
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.0),
        WithDisabilityInsurance::new(
            StaticBase::new(0.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    let log = runner.run_path(&prior, 7).log;
    let tax_paid_events = log
        .iter()
        .filter(|env| {
            matches!(
                cashflow::codec::decode(env),
                Ok(CashflowEvent::TaxPaid { .. })
            )
        })
        .count();
    assert_eq!(
        tax_paid_events, 0,
        "the TaxFree DI benefit must emit no TaxPaid (per-year tax unchanged)"
    );
}

/// FORWARD-ANTICIPATION (mlmh / ADR 0095). At the on-claim ONSET turn the policy
/// registers ONE FORWARD `RecurringIncomeStarted` running to the contract
/// benefit-end age (was a per-active-month one-month segment). So TPAW's
/// assumed-forward income — read off the live schedule MANY months ahead of the
/// onset turn — JUMPS at onset, where the old per-month modeling left it flat
/// (the realized benefit was never a forward stream).
///
/// Drives `policy.act` directly at the first on-claim month and asserts the
/// emitted registration is forward (its `payout_months` reaches far past the
/// claim, to the benefit-end age) and carries a stop handle; then projects that
/// registration into a schedule and confirms it realizes benefit income for many
/// FUTURE months from the single onset turn (forward anticipation).
#[test]
fn forward_anticipation_onset_registers_one_forward_stream() {
    use cashflow::schedule_from_log;
    let prior = prior_log(Some(1.0), false); // total loss, NO recovery
    let p = policy(&prior, own_occ_terms(BENEFIT), PREMIUM);

    // First on-claim month: onset 12 + EP 3 elapsed ⇒ months_disabled > 3 at
    // m=16 (months_disabled = 16-12+1 = 5 > 3). Drive act there.
    let onset_claim_m = ONSET_MONTH + 4; // 16
    let regs = act_registrations(&p, &prior, onset_claim_m);
    let benefit = regs
        .iter()
        .find(|r| r.direction == sim::action::CashflowDirection::In)
        .expect("a forward benefit registration at on-claim onset");

    // (a) FORWARD, not one-month: it runs to the benefit-end age — far past the
    //     claim — so TPAW capitalizes the whole benefit. The old per-month
    //     modeling registered `payout_months == 1`.
    assert!(
        benefit.payout_months > 12,
        "the benefit must be a FORWARD stream (to benefit-end age), not a \
         one-month segment: payout_months={}",
        benefit.payout_months
    );
    // (b) It carries a stop handle (so the recovery stop can name it) — ADR 0095.
    assert!(
        benefit.stream_id.is_some(),
        "the forward benefit must carry a stream_id handle for the on-schedule stop"
    );

    // (c) Forward anticipation: project the onset registration's synthesized
    //     stream into a schedule and confirm it realizes benefit income for many
    //     FUTURE months from the single onset turn (was current-month-only).
    let turns = monthly_turns(START, HORIZON);
    let runner = MCRunner::with_strategy_and_portfolio(
        flat_market(0.0),
        WithDisabilityInsurance::new(
            StaticBase::new(0.0),
            vec![policy(&prior, own_occ_terms(BENEFIT), PREMIUM)],
        ),
        turns,
        PortfolioState::new(INITIAL_BALANCE, 0.0),
    );
    let log = runner.run_path(&prior, 7).log;
    let schedule = schedule_from_log(&log, ymd((2060, 1, 1)));
    // The single onset registration realizes income across the WHOLE remaining
    // horizon (no recovery): count distinct future months carrying a positive
    // inflow that is the di_benefit (the only In stream besides the salary, which
    // is fully lost here — residual 0). A forward stream shows MANY such months
    // from one onset turn; the old one-month modeling would have required one
    // registration per month.
    let benefit_pm = BENEFIT; // total loss ⇒ full benefit
    let future_benefit_months = schedule
        .by_month
        .iter()
        .filter(|(ym, _)| {
            let onset_ym =
                YearMonth::from_date(monthly_turns(START, onset_claim_m + 1)[onset_claim_m].date());
            **ym > onset_ym
        })
        .filter(|(_, flows)| {
            flows.iter().any(|fl| {
                fl.direction == cashflow::Direction::In
                    && (fl.amount.to_f64_lossy() - benefit_pm).abs() < 1.0
            })
        })
        .count();
    assert!(
        future_benefit_months > 12,
        "the forward stream must anticipate benefit income across many future \
         months from the single onset turn (forward anticipation): \
         future_benefit_months={future_benefit_months}"
    );
}

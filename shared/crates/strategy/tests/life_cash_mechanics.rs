//! Directional + magnitude validation probes for the life-insurance cash
//! mechanics (zrxu, ADR 0058 / 0051). Correctness is proven by seed-robust
//! economic DIRECTION + a non-tautological premium-magnitude pin, NOT golden
//! means.
//!
//! Life insurance = a hedge on early death: a recurring premium leaves the
//! estate, and a tax-free death benefit enters it at the insured's death (Term:
//! only within the term; Permanent: at the eventual death). So:
//!
//! - **coverage == 0 ⇒ byte-identical to the bare base** (the inert-overlay
//!   invariant): no premium debit, no proceeds credit → identical path.
//! - **EARLY death (within the term) ⇒ the `+life` arm's BEQUEST is HIGHER by
//!   ≈ the coverage** (the proceeds land in the estate), under TPAW, SPAW, AND
//!   DasDp.
//! - **SURVIVAL past the term ⇒ Term pays nothing** (premiums spent, no
//!   proceeds → bequest LOWER than bare by the cumulative premiums) while
//!   **Permanent still pays** at the eventual death (bequest higher).
//! - **Insure-whom:** a Permanent policy on `Self_` vs `Partner` lands its
//!   proceeds at a DIFFERENT death turn → different terminal estate (the ADR
//!   0046 death-order asymmetry).
//!
//! Mortality is FORCED by a `ForcedDeathSampler` (mirrors the annuity probe).
//! Forcing death via the SAMPLER — not a prior-log inject — is load-bearing:
//! `HouseholdSnapshot::from_log` does not date-gate `MemberDeceased`, so a
//! prior-log death would mark the member dead from path init. A flat, positive
//! market keeps the arithmetic clean.

use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId};
use domain::sex::Sex;
use domain::time::Date;
use events::{Actor, EventLog};
use plan::HouseholdEvent;
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner, PortfolioState};
use strategy::life::WithLifeInsurance;
use strategy::life::policy::{InsuredMember, LifeInsurancePolicy};
use strategy::life::product::LifeProduct;
use testkit::{
    ForcedDeathSampler, MarketPlusDeath, MonthlyExpense, PERM_LIFE_FACTOR, TERM_LIFE_FACTOR,
    ViewParts, append_birthed, append_founded, append_marriage, append_partner_added,
    append_recurring_expense, block1_sampler, essential_usd_facets, flat_series, ingest_actor,
    pricing_mortality_sampler, spaw_with, tpaw_with, ts, ymd,
};

const HORIZON: usize = 360; // 30y
const START: (i32, u32) = (2026, 1);
const INITIAL_BALANCE: f64 = 1_000_000.0;
const COVERAGE: f64 = 1_000_000.0;
// Primary: 1990 male (age 36 at 2026 start); Partner: 1992 female (age 34).
const PRIMARY_DOB: (i32, u32, u32) = (1990, 1, 1);
const PARTNER_DOB: (i32, u32, u32) = (1992, 1, 1);
// Model bootstrap-mean nominal discount (real 2.19% + inflation 0.18%); the
// calibration was fit at this rate. The probe prices at the same rate.
// (Deliberately NOT testkit's PRICING_R_NOM = 0.0 — the npq0 quote bands below
// pin the premium at the calibration rate.)
const R_NOM: f64 = 0.0237;

fn actor() -> Actor {
    ingest_actor()
}

/// A two-member household (Primary + Partner) with a shared essential expense.
/// Both alive at start; death forced during the run.
fn household_log() -> (EventLog, HouseholdId, MemberId, MemberId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let primary = MemberId::new();
    let partner = MemberId::new();
    let founding = ts(START.0, START.1);
    append_founded(&mut log, hh, primary, founding, &actor());
    append_birthed(
        &mut log,
        primary,
        ymd(PRIMARY_DOB),
        Sex::Male,
        founding,
        &actor(),
    );
    append_birthed(
        &mut log,
        partner,
        ymd(PARTNER_DOB),
        Sex::Female,
        founding,
        &actor(),
    );
    // Partner joins as Partner (projection registers members from Founded /
    // MemberAdded, not PersonEvent::Birthed). Marriage recorded so the runner's
    // spousal-rollover path resolves a surviving spouse at the first death.
    append_partner_added(&mut log, hh, partner, founding, &actor());
    append_marriage(&mut log, hh, (primary, partner), founding, &actor());
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: primary,
            amount: 3_000,
            category: "essential",
            start: founding.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        founding,
        &actor(),
    );
    (log, hh, primary, partner)
}

/// A SINGLE-member household (Primary only) + a shared essential expense. Used by
/// the bequest / term-vs-permanent directional probes: with one member the
/// insured's death is the LAST death, so the path ENDS there (runner step 6) and
/// terminal wealth == the death-turn estate (proceeds INCLUDED, before any
/// further withdrawal can drain them). A two-member household would let TPAW/SPAW
/// consume the proceeds over the survivor's remaining decades, masking the
/// directional signal (the bequest-by-coverage assertion is about the estate AT
/// death, which is what the scorer reads for a single-survivor path).
fn household_log_single() -> (EventLog, HouseholdId, MemberId) {
    let (mut log, hh, primary) = household_log_single_no_expense();
    let founding = ts(START.0, START.1);
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: primary,
            amount: 3_000,
            category: "essential",
            start: founding.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        founding,
        &actor(),
    );
    (log, hh, primary)
}

/// A single-member household with NO expense stream — used by the premium-drag
/// probe with a NON-consuming strategy so the portfolio is preserved (initial +
/// growth − premiums) and the ~$13.7k premium drag is cleanly visible in the
/// positive terminal wealth, not masked by TPAW's full decumulation to ~$0.
fn household_log_single_no_expense() -> (EventLog, HouseholdId, MemberId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let primary = MemberId::new();
    let founding = ts(START.0, START.1);
    append_founded(&mut log, hh, primary, founding, &actor());
    append_birthed(
        &mut log,
        primary,
        ymd(PRIMARY_DOB),
        Sex::Male,
        founding,
        &actor(),
    );
    (log, hh, primary)
}

/// A NON-consuming TPAW base: `withdrawal_start_month` past the horizon ⇒ no
/// withdrawal ever fires, so (with a no-expense household) wealth is preserved
/// and the premium drag is the ONLY effect on terminal wealth. Mirrors
/// `tpaw_base` otherwise.
fn tpaw_base_non_consuming() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "probe-tpaw-noconsume",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: HORIZON, // never starts within the horizon
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],
        vec![0.0; HORIZON], // no essential target (no expense household)
        vec![0.0; HORIZON],
    )
}

/// Flat market: small positive stock + bond returns, zero inflation (real ==
/// nominal → clean directional arithmetic).
fn flat_market() -> BlockBootstrapSampler {
    block1_sampler(
        flat_series(0.004, 0.002, 0.0, 0.0),
        ts(START.0, START.1),
        "life-probe-market",
    )
}

/// Build a life policy on `insured` over the probe `HORIZON` (360mo). Used by
/// the directional probes (which run the 30y sim). NOTE: Permanent priced over
/// only 360mo undershoots its lifetime NSP — fine for DIRECTION (the proceeds
/// still pay), but the MAGNITUDE test uses [`life_policy_over_lifetime`].
fn life_policy(
    insured: MemberId,
    dob: (i32, u32, u32),
    sex: Sex,
    product: LifeProduct,
    coverage: f64,
) -> LifeInsurancePolicy {
    life_policy_over(insured, dob, sex, product, coverage, HORIZON as u32)
}

/// As [`life_policy`] but pricing over a production-realistic full-lifetime
/// horizon (`MAX_MODELED_AGE_YEARS`-based), so a Permanent policy's NSP is its
/// true whole-life value — what `horizon_from_log` gives production and what the
/// permanent factor was calibrated against. The magnitude test uses this so it
/// pins the ACTUAL production-charged premium (the probe `HORIZON` of 360mo
/// would truncate the permanent NSP and undershoot the quote).
fn life_policy_over_lifetime(
    insured: MemberId,
    dob: (i32, u32, u32),
    sex: Sex,
    product: LifeProduct,
    coverage: f64,
) -> LifeInsurancePolicy {
    // Primary is age 36 at start; production prices to age MAX_MODELED_AGE_YEARS
    // (111) → (111-36)*12 = 900 months. Survival → 0 well before then, so any
    // cover ≥ ~900mo gives the same (whole-life) NSP.
    let lifetime_months = (sim::horizon::MAX_MODELED_AGE_YEARS - 36) * 12;
    life_policy_over(insured, dob, sex, product, coverage, lifetime_months)
}

fn life_policy_over(
    insured: MemberId,
    dob: (i32, u32, u32),
    sex: Sex,
    product: LifeProduct,
    coverage: f64,
    horizon_months: u32,
) -> LifeInsurancePolicy {
    let m = pricing_mortality_sampler();
    let mult = m.household_select_multiplier();
    let factor = match product {
        LifeProduct::Term { .. } => TERM_LIFE_FACTOR,
        LifeProduct::Permanent { .. } => PERM_LIFE_FACTOR,
    };
    LifeInsurancePolicy::new(
        InsuredMember {
            id: insured,
            sex,
            dob: ymd(dob),
            multiplier: mult,
        },
        coverage,
        product,
        factor,
        R_NOM,
        m,
        ts(START.0, START.1),
        horizon_months,
    )
}

// ---- TPAW / SPAW / DasDp consuming bases ------------------------------------

fn tpaw_base() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "probe-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

fn spaw_base() -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "probe-spaw",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![0.5_f32; HORIZON],
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

// ---- Run helper -------------------------------------------------------------

struct Outcome {
    terminal_wealth: f64,
    n_premium_debits: usize,
    n_proceeds_credits: usize,
}

fn run<St: Strategy>(
    strategy: St,
    prior: &EventLog,
    hh: HouseholdId,
    dying_member: MemberId,
    death_month: Option<usize>,
    seed: u64,
) -> Outcome {
    run_with_balance(
        strategy,
        prior,
        hh,
        dying_member,
        death_month,
        seed,
        INITIAL_BALANCE,
    )
}

/// As [`run`] but with a custom starting portfolio balance — used by the premium
/// -drag probe, which needs a portfolio large enough relative to spending that
/// it does NOT deplete to zero (so the ~$13.7k premium drag is visible in the
/// positive terminal wealth, not masked by a both-arms-hit-zero floor).
fn run_with_balance<St: Strategy>(
    strategy: St,
    prior: &EventLog,
    hh: HouseholdId,
    dying_member: MemberId,
    death_month: Option<usize>,
    seed: u64,
    initial_balance: f64,
) -> Outcome {
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: hh,
            member: dying_member,
            death_month,
        },
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        monthly_turns(START, HORIZON),
        PortfolioState::new(initial_balance, 0.5),
    );
    let result = runner.run_path(prior, seed);
    let n_premium_debits = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ExogenousDebit")
        .filter(|e| {
            matches!(
                sim::action::codec::decode(e),
                Ok(sim::action::Action::ExogenousDebit {
                    kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
                    ..
                })
            )
        })
        .count();
    let n_proceeds_credits = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ExogenousCredit")
        .count();
    Outcome {
        terminal_wealth: result.portfolio_state.total_balance(),
        n_premium_debits,
        n_proceeds_credits,
    }
}

// ----------------------------------------------------------------------------
// (0) Pinned premium magnitude — NON-tautological (vs npq0 cited quotes)
// ----------------------------------------------------------------------------

/// The policy's ACTUAL CHARGED monthly premium — `monthly_premium_for_test()`,
/// the exact value `policy.rs` debits each in-force month — must land in the
/// npq0 Canadian quote bands. This asserts the value PRODUCTION charges (NOT
/// `solve_level_premium/12`, which nothing charges and which concealed a 12×
/// over-pricing bug), so it FAILS under any factor/wiring perturbation. Built
/// from real `life_policy(...)` instances, which carry the calibrated factors.
#[test]
fn charged_monthly_premiums_match_npq0_quote_bands() {
    let primary = MemberId::new();
    // Price over the production-realistic full lifetime (not the 360mo probe
    // horizon) so Permanent's NSP is its true whole-life value — what production
    // charges and what the permanent factor was calibrated against.
    let charged = |product| {
        life_policy_over_lifetime(primary, PRIMARY_DOB, Sex::Male, product, COVERAGE)
            .monthly_premium_for_test()
    };

    // Term 20-yr ($1M): npq0 ~$50–65/mo. THIS is the charged monthly value.
    let term20_mo = charged(LifeProduct::Term { years: 20 });
    assert!(
        (50.0..=65.0).contains(&term20_mo),
        "term-20yr CHARGED ${term20_mo:.2}/mo must be in the npq0 $50-65/mo band"
    );

    // Term 30-yr ($1M): npq0 ~$79/mo (band around the point quote; the SAME
    // factor must hit both tenors — the single-factor validation).
    let term30_mo = charged(LifeProduct::Term { years: 30 });
    assert!(
        (70.0..=88.0).contains(&term30_mo),
        "term-30yr CHARGED ${term30_mo:.2}/mo must bracket the npq0 ~$79/mo quote"
    );

    // Permanent ($1M): npq0 ~$13–17k/yr. The policy charges a MONTHLY premium;
    // annualize to compare to the yearly quote.
    let perm_yr = charged(LifeProduct::Permanent { cash_value: false }) * 12.0;
    assert!(
        (13_000.0..=17_000.0).contains(&perm_yr),
        "permanent CHARGED ${perm_yr:.0}/yr must be in the npq0 $13-17k/yr band"
    );

    // Sanity vs the historical bug: the charged term-20 premium must be ~$57/mo,
    // NOT ~$685/mo (the 12×-overpriced value the old /12 test let through).
    assert!(
        term20_mo < 100.0,
        "guard against the 12x-overpricing regression: charged ${term20_mo:.2}/mo \
         must be near the ~$57 quote, not the ~$685 over-priced value"
    );
}

// ----------------------------------------------------------------------------
// (1) coverage == 0 ⇒ byte-identical to bare base
// ----------------------------------------------------------------------------

#[test]
fn coverage_zero_tpaw_is_byte_identical_to_bare() {
    let (log, hh, primary, _partner) = household_log();
    let seed = 7;
    // Long-life (no death) so the whole path is exercised. The `coverage == 0`
    // short-circuit in `from_params` produces exactly this `None`.
    let bare = run(tpaw_base(), &log, hh, primary, None, seed);
    let inert = run(
        WithLifeInsurance::new(tpaw_base(), None),
        &log,
        hh,
        primary,
        None,
        seed,
    );
    assert_eq!(
        bare.terminal_wealth.to_bits(),
        inert.terminal_wealth.to_bits(),
        "inert (None) life overlay must be byte-identical to bare TPAW"
    );
    assert_eq!(inert.n_premium_debits, 0);
    assert_eq!(inert.n_proceeds_credits, 0);
}

#[test]
fn coverage_zero_emits_no_life_actions() {
    let (log, hh, primary, _partner) = household_log();
    let inert = run(
        WithLifeInsurance::new(spaw_base(), None),
        &log,
        hh,
        primary,
        Some(60),
        7,
    );
    assert_eq!(inert.n_premium_debits, 0, "inert overlay emits no premium");
    assert_eq!(
        inert.n_proceeds_credits, 0,
        "inert overlay emits no proceeds"
    );
}

// ----------------------------------------------------------------------------
// (2) the policy FIRES: premium debits each in-force turn; proceeds at death
// ----------------------------------------------------------------------------

#[test]
fn term_fires_premiums_and_proceeds_on_early_death() {
    let (log, hh, primary, _partner) = household_log();
    // Death at month 60 (year 5, within the 20-yr term).
    let out = run(
        WithLifeInsurance::new(
            tpaw_base(),
            Some(life_policy(
                primary,
                PRIMARY_DOB,
                Sex::Male,
                LifeProduct::Term { years: 20 },
                COVERAGE,
            )),
        ),
        &log,
        hh,
        primary,
        Some(60),
        7,
    );
    // Premiums every month from 0..=60 (alive + in force when each month is
    // decided, the death month included: its premium is due as it opens,
    // before the death), then the proceeds the step pays at the death in 60.
    assert_eq!(
        out.n_premium_debits, 61,
        "premium each in-force month before death (got {})",
        out.n_premium_debits
    );
    assert_eq!(
        out.n_proceeds_credits, 1,
        "exactly one proceeds credit at the insured's death"
    );
}

// ----------------------------------------------------------------------------
// (3) directional: EARLY death ⇒ +life bequest HIGHER by ≈ coverage (TPAW/SPAW/DasDp)
// ----------------------------------------------------------------------------

fn early_death_raises_bequest_by_coverage<
    St: Strategy,
    F: Fn(Option<LifeInsurancePolicy>) -> St,
>(
    make: F,
    label: &str,
) {
    // Single-member household → the insured's death is the LAST death, so the
    // path ends there and terminal wealth captures the proceeds (a 2-member
    // household would drain them over the survivor's remaining horizon).
    let (log, hh, primary) = household_log_single();
    let seed = 11;
    let death_month = Some(60); // year 5, within term
    let bare = run(make(None), &log, hh, primary, death_month, seed);
    let with_life = run(
        make(Some(life_policy(
            primary,
            PRIMARY_DOB,
            Sex::Male,
            LifeProduct::Term { years: 20 },
            COVERAGE,
        ))),
        &log,
        hh,
        primary,
        death_month,
        seed,
    );
    // The +life arm's bequest is HIGHER. The gain is ≈ coverage minus the few
    // years of premiums paid (and minus any return the bare arm earned on the
    // un-spent premiums) — so we assert a STRONG lower bound: at least 80% of
    // coverage of extra bequest (proceeds dominate the modest premium drag).
    let delta = with_life.terminal_wealth - bare.terminal_wealth;
    assert!(
        delta > 0.8 * COVERAGE,
        "{label}: +life bequest must exceed bare by ~coverage on early death; \
         delta={delta:.0} (bare={:.0} life={:.0})",
        bare.terminal_wealth,
        with_life.terminal_wealth
    );
    // And not absurdly more than coverage (proceeds are exactly the coverage).
    assert!(
        delta < 1.2 * COVERAGE,
        "{label}: delta {delta:.0} should be ~coverage, not wildly more"
    );
}

#[test]
fn early_death_raises_bequest_tpaw() {
    early_death_raises_bequest_by_coverage(
        |life| WithLifeInsurance::new(tpaw_base(), life),
        "TPAW",
    );
}

#[test]
fn early_death_raises_bequest_spaw() {
    early_death_raises_bequest_by_coverage(
        |life| WithLifeInsurance::new(spaw_base(), life),
        "SPAW",
    );
}

#[test]
fn early_death_raises_bequest_dasdp() {
    // The DasDp+life clean-composition claim (the principled asymmetry vs the
    // annuity): a pure L3 overlay raises the bequest by ~coverage on the DasDp
    // lattice too.
    early_death_raises_bequest_by_coverage(
        |life| WithLifeInsurance::new(das_dp_base(), life),
        "DasDp",
    );
}

// ----------------------------------------------------------------------------
// (4) Term vs Permanent past the term: Term pays nothing; Permanent still pays
// ----------------------------------------------------------------------------

#[test]
fn term_lapses_after_term_permanent_still_pays() {
    // Single-member household → death is the last death; terminal wealth captures
    // the (Permanent) proceeds at the death turn.
    let (log, hh, primary) = household_log_single();
    let seed = 13;
    // Death at month 300 (year 25) — PAST the 20-yr term but within the 30y
    // horizon. Term has lapsed; Permanent still covers.
    let death_month = Some(300);

    let term = run(
        WithLifeInsurance::new(
            tpaw_base(),
            Some(life_policy(
                primary,
                PRIMARY_DOB,
                Sex::Male,
                LifeProduct::Term { years: 20 },
                COVERAGE,
            )),
        ),
        &log,
        hh,
        primary,
        death_month,
        seed,
    );
    let perm = run(
        WithLifeInsurance::new(
            tpaw_base(),
            Some(life_policy(
                primary,
                PRIMARY_DOB,
                Sex::Male,
                LifeProduct::Permanent { cash_value: false },
                COVERAGE,
            )),
        ),
        &log,
        hh,
        primary,
        death_month,
        seed,
    );
    // Term: premiums only for the in-force window (0..240), NO proceeds (lapsed).
    assert_eq!(
        term.n_premium_debits, 240,
        "term charges only its 20-yr window"
    );
    assert_eq!(term.n_proceeds_credits, 0, "lapsed term pays nothing");
    // Permanent: premiums for the whole pre-death window, AND a proceeds credit.
    assert_eq!(
        perm.n_proceeds_credits, 1,
        "permanent pays at the eventual death"
    );
    assert!(
        perm.n_premium_debits > term.n_premium_debits,
        "permanent charges past the term (perm={}, term={})",
        perm.n_premium_debits,
        term.n_premium_debits
    );
    // Permanent's terminal estate is far higher (proceeds land; term's lapsed).
    assert!(
        perm.terminal_wealth > term.terminal_wealth + 0.8 * COVERAGE,
        "permanent estate must exceed lapsed-term estate by ~coverage \
         (perm={:.0}, term={:.0})",
        perm.terminal_wealth,
        term.terminal_wealth
    );
}

// ----------------------------------------------------------------------------
// (4b) premium DRAG: a Term arm that SURVIVES past the term ends LOWER than bare
//      by ≈ the cumulative premiums paid (no proceeds — pure premium effect).
//      This isolates the PREMIUM debit (it FAILS if the premium is skipped).
// ----------------------------------------------------------------------------

#[test]
fn surviving_term_arm_is_lower_than_bare_by_cumulative_premiums() {
    // Single-member household that SURVIVES the whole horizon (no death): the
    // Term policy charges its 20-yr (240-month) premium window then lapses,
    // paying NOTHING. So the +life arm's only effect on the estate is the
    // premium drag — its terminal wealth must be LOWER than the bare arm by ≈ the
    // cumulative premiums (a bit MORE, since the bare arm also compounds the
    // un-spent premiums). This test FAILS if the premium `ExogenousDebit` is
    // skipped (then the arms are byte-identical, gap ≈ 0).
    // No-expense household + a NON-consuming TPAW (withdrawal never starts) so
    // wealth is PRESERVED: terminal = initial + growth − premiums. This keeps
    // terminal well positive (no decumulation-to-zero floor) so the premium drag
    // is directly visible. Modest $1M start.
    let (log, hh, primary) = household_log_single_no_expense();
    let seed = 23;
    let start_balance = 1_000_000.0;
    // No death → survives to horizon; Term lapses at 20yr, pays nothing.
    let bare = run_with_balance(
        WithLifeInsurance::new(tpaw_base_non_consuming(), None),
        &log,
        hh,
        primary,
        None,
        seed,
        start_balance,
    );
    let term_policy = life_policy(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Term { years: 20 },
        COVERAGE,
    );
    // The per-month premium is fixed at construction; derive the expected
    // cumulative drag (240 months) for a band (independent of the run).
    let monthly_premium = term_policy.monthly_premium_for_test();
    let cumulative_premiums = monthly_premium * 240.0;
    assert!(
        cumulative_premiums > 10_000.0,
        "sanity: ~$57/mo × 240 ≈ $13.7k cumulative premium (got {cumulative_premiums:.0})"
    );
    let with_term = run_with_balance(
        WithLifeInsurance::new(tpaw_base_non_consuming(), Some(term_policy)),
        &log,
        hh,
        primary,
        None,
        seed,
        start_balance,
    );
    assert!(
        bare.terminal_wealth > start_balance,
        "bare (non-consuming) arm must GROW above the start so the drag is visible \
         (got {})",
        bare.terminal_wealth
    );
    assert_eq!(
        with_term.n_proceeds_credits, 0,
        "a surviving Term arm pays NO proceeds (lapsed)"
    );
    assert_eq!(
        with_term.n_premium_debits, 240,
        "the Term arm charges exactly its 20-yr premium window"
    );
    // The +life arm is LOWER, by ≈ the cumulative premiums (MORE than the raw
    // sum, since the bare arm also COMPOUNDS the un-spent premiums over the
    // horizon — the premiums are debited monthly, then forgone growth accrues).
    // Lower bound: at least the un-compounded cumulative premiums. Upper bound:
    // a generous compounding allowance (3× the raw sum). This FAILS if the
    // premium debit is skipped (then both arms are identical, drag ≈ 0).
    let drag = bare.terminal_wealth - with_term.terminal_wealth;
    assert!(
        drag > cumulative_premiums,
        "surviving Term arm must be LOWER than bare by ≳ the cumulative premiums: \
         bare={:.0} term={:.0} drag={drag:.0} (expected ≳ {cumulative_premiums:.0})",
        bare.terminal_wealth,
        with_term.terminal_wealth,
    );
    assert!(
        drag < 3.0 * cumulative_premiums,
        "drag {drag:.0} should be ~the cumulative premiums (+ compounding), not wildly more"
    );
}

// ----------------------------------------------------------------------------
// (5) insure-whom: which member you insure changes WHERE the proceeds land
// ----------------------------------------------------------------------------

#[test]
fn insure_whom_changes_whether_proceeds_materialize() {
    // Insure-whom isolates the PROCEEDS — whether the death benefit materializes
    // at all depends on whether the INSURED member is the one who dies, which is
    // exactly the lever "whom do you insure" controls. To isolate the proceeds
    // from the premium confound, we hold the policy + the insured + the
    // (near-)death-timing FIXED and vary only whether the insured DIES vs
    // SURVIVES, capturing terminal wealth at ~the same time in both arms:
    //   - Arm SURVIVES: the insured lives to the horizon → NO death benefit
    //     (you insured someone who didn't die). Premiums paid 0..horizon.
    //   - Arm DIES: the same insured dies at month 359 (≈ horizon) → the benefit
    //     pays into the captured estate. Premiums paid 0..359.
    // The premium streams are near-identical (360 vs 359 months ≈ $57 apart) and
    // the capture times coincide (horizon vs 359), so the ONLY material
    // difference is the ≈$1M death benefit in the DIES arm. The gap is therefore
    // PROCEEDS-sized (≈ coverage) and VANISHES under neutered proceeds (then both
    // arms differ only by ~1 premium + 1 month, ≪ coverage) — the acceptance bar.
    //
    // (The deeper ADR 0046 asymmetry — insure-Primary vs insure-Partner interacting
    // with the deemed-disposition loss bank at the LAST death — is a tax-engine
    // effect; this cash-mechanics probe isolates the prerequisite: the benefit
    // only lands if the insured is the decedent.)
    let (log, hh, primary) = household_log_single();
    let seed = 17;
    let policy = |c| {
        life_policy(
            primary,
            PRIMARY_DOB,
            Sex::Male,
            LifeProduct::Permanent { cash_value: false },
            c,
        )
    };

    // Arm SURVIVES: insured lives to horizon (no death) → no proceeds.
    let survives = run(
        WithLifeInsurance::new(tpaw_base(), Some(policy(COVERAGE))),
        &log,
        hh,
        primary,
        None,
        seed,
    );
    // Arm DIES: same insured dies at month 359 (≈ horizon) → proceeds pay.
    let dies = run(
        WithLifeInsurance::new(tpaw_base(), Some(policy(COVERAGE))),
        &log,
        hh,
        primary,
        Some(359),
        seed,
    );
    assert_eq!(
        survives.n_proceeds_credits, 0,
        "insuring a member who SURVIVES pays no benefit"
    );
    assert_eq!(
        dies.n_proceeds_credits, 1,
        "insuring a member who DIES pays the benefit once"
    );
    // The DIES arm's captured estate is higher by ≈ coverage (the benefit lands
    // and the path ends ~immediately, undrawn). The premium difference (~1 month)
    // is negligible. Bar: a PROCEEDS-sized gap that disappears under neutering.
    let gap = dies.terminal_wealth - survives.terminal_wealth;
    assert!(
        gap > 0.8 * COVERAGE,
        "insure-a-decedent vs insure-a-survivor must differ by ≈ coverage \
         (the materialized benefit): dies={:.0} survives={:.0} gap={gap:.0}",
        dies.terminal_wealth,
        survives.terminal_wealth
    );
}

// ============================================================================
// 7iky — whole-life cash-value accumulation (spec §3 / §4)
// ============================================================================

use domain::id::AccountId;
use portfolio::{Account, AccountHoldings, Holdings};
use std::collections::{BTreeMap, BTreeSet};

const CV_PERM_HORIZON_MONTHS: u32 = 900; // lifetime (age 36 → 111): full whole-life NSP.

/// A two-account portfolio: a taxable FUNDING account (`funding_balance`) plus a
/// zero-balance `InsuranceCashValue` account. The CV account is what the overlay
/// locates + credits/debits; the taxable account funds the full premium. Returns
/// the state + the CV account id (so a test can read its final balance).
fn portfolio_with_cv(funding_balance: f64, insured: MemberId) -> (PortfolioState, AccountId) {
    use domain::tax_attribution::TaxAttribution;
    let funding_id = AccountId::new();
    let cv_id = AccountId::new();
    let opened = Date::from_ymd(START.0, START.1, 1).unwrap();

    let mut per_account = BTreeMap::new();
    per_account.insert(
        funding_id,
        AccountHoldings {
            cash: Currency::<USD>::from_f64(funding_balance),
            lots: vec![],
        },
    );
    per_account.insert(
        cv_id,
        AccountHoldings {
            cash: Currency::<USD>::from_f64(0.0),
            lots: vec![],
        },
    );
    let holdings = Holdings { per_account };

    let acct = |id, account_type| Account {
        id,
        legal_owners: BTreeSet::from([insured]),
        tax_attribution: TaxAttribution::SoleOwner(insured),
        account_type,
        brokerage: None,
        opened_at: opened,
        closed_at: None,
        currency: cashflow::CurrencyFacet::Usd,
    };
    let mut accounts_map = BTreeMap::new();
    accounts_map.insert(funding_id, acct(funding_id, AccountType::Taxable));
    accounts_map.insert(cv_id, acct(cv_id, AccountType::InsuranceCashValue));

    let state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts_map);
    (state, cv_id)
}

use domain::account_type::AccountType;

use test_support::monthly_turns;
/// The signed CV delta of an `ExogenousCredit{CashValueAccretion}` (+) or
/// `ExogenousDebit{CashValueDraw}` (−) envelope; `None` for any other action.
fn cv_signed_delta(env: &events::EventEnvelope) -> Option<f64> {
    use rust_decimal::prelude::ToPrimitive;
    use sim::action::{Action, ExogenousCreditKind, ExogenousDebitKind};
    match sim::action::codec::decode(env).ok()? {
        Action::ExogenousCredit {
            per_account_attribution,
            kind: ExogenousCreditKind::CashValueAccretion,
        } => Some(
            per_account_attribution
                .values()
                .filter_map(|c| c.amount().to_f64())
                .sum(),
        ),
        Action::ExogenousDebit {
            per_account_attribution,
            kind: ExogenousDebitKind::CashValueDraw,
        } => Some(
            -per_account_attribution
                .values()
                .filter_map(|c| c.amount().to_f64())
                .sum::<f64>(),
        ),
        _ => None,
    }
}

struct CvOutcome {
    cv_final_balance: f64,
    cv_deltas: Vec<f64>, // signed, in log order (credit +, draw −)
    n_proceeds_credits: usize,
    n_premium_debits: usize,
}

/// Run a path with a CV-equipped two-account portfolio and a NON-consuming base
/// (no withdrawals → the CV balance is driven purely by the overlay's deltas).
fn run_with_cv(
    product: LifeProduct,
    insured: MemberId,
    log: &EventLog,
    hh: HouseholdId,
    death_month: Option<usize>,
    seed: u64,
) -> CvOutcome {
    let policy = life_policy_over(
        insured,
        PRIMARY_DOB,
        Sex::Male,
        product,
        COVERAGE,
        CV_PERM_HORIZON_MONTHS,
    );
    let strategy = WithLifeInsurance::new(tpaw_base_non_consuming(), Some(policy));
    let (state, cv_id) = portfolio_with_cv(2_000_000.0, insured);
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: hh,
            member: insured,
            death_month,
        },
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        monthly_turns(START, HORIZON),
        state,
    );
    let result = runner.run_path(log, seed);
    let cv_deltas: Vec<f64> = result.log.iter().filter_map(cv_signed_delta).collect();
    let n_proceeds_credits = result
        .log
        .iter()
        .filter(|e| {
            matches!(
                sim::action::codec::decode(e),
                Ok(sim::action::Action::ExogenousCredit {
                    kind: sim::action::ExogenousCreditKind::InsuranceProceeds,
                    ..
                })
            )
        })
        .count();
    let n_premium_debits = result
        .log
        .iter()
        .filter(|e| {
            matches!(
                sim::action::codec::decode(e),
                Ok(sim::action::Action::ExogenousDebit {
                    kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
                    ..
                })
            )
        })
        .count();
    let cv_final_balance = result
        .portfolio_state
        .account(&cv_id)
        .map(|a| a.balance())
        .unwrap_or(0.0);
    CvOutcome {
        cv_final_balance,
        cv_deltas,
        n_proceeds_credits,
        n_premium_debits,
    }
}

// ---- (1) premium split: full premium debit + a CV delta == premium − coi_0 --

#[test]
fn cv_premium_split_month_zero_credits_savings() {
    // A `Permanent { cash_value: true }` policy, insured alive + in force, with a
    // CV account present → exactly one full-premium InsurancePremium debit AND a
    // CV accretion credit of `premium − coi_0` (interest 0 on the empty CV at m=0).
    let (log, hh, primary) = household_log_single_no_expense();
    let policy = life_policy_over(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Permanent { cash_value: true },
        COVERAGE,
        CV_PERM_HORIZON_MONTHS,
    );
    let monthly_premium = policy.monthly_premium_for_test();
    let coi_0 = policy.coi_monthly_for_test(0);
    let expected_net_0 = monthly_premium - coi_0;
    assert!(
        expected_net_0 > 0.0,
        "sanity: early-life premium exceeds COI (savings > 0); got {expected_net_0}"
    );

    let out = run_with_cv(
        LifeProduct::Permanent { cash_value: true },
        primary,
        &log,
        hh,
        None, // survives → exercise the in-force premium-split path
        7,
    );
    // The FIRST CV delta (month 0) is the savings portion, interest == 0 (empty CV).
    assert!(
        !out.cv_deltas.is_empty(),
        "perm-cv must emit CV deltas while in force"
    );
    let first = out.cv_deltas[0];
    assert!(
        (first - expected_net_0).abs() < 1.0,
        "month-0 CV delta must equal premium − coi_0 (={expected_net_0:.4}); got {first:.4}"
    );
    // The premium debit is UNCHANGED: a full-premium InsurancePremium each month.
    assert_eq!(
        out.n_premium_debits, HORIZON,
        "perm-cv charges the full premium every in-force (survived) month"
    );
}

// ---- (2) accumulation: CV grows ≈ Σ(savings_k + balance_{k-1}·credited) ------

#[test]
fn cv_accumulates_savings_plus_credited_interest() {
    // Replay the emitted CV deltas against a running balance and assert the final
    // balance matches the runner's CV account balance to the cent — i.e. the
    // accumulation == Σ deltas, each delta == savings_k + balance·credited.
    let (log, hh, primary) = household_log_single_no_expense();
    let out = run_with_cv(
        LifeProduct::Permanent { cash_value: true },
        primary,
        &log,
        hh,
        None,
        11,
    );
    // The CV grows over the survived horizon.
    let summed: f64 = out.cv_deltas.iter().sum();
    assert!(
        out.cv_final_balance > 0.0,
        "CV must accumulate a positive balance over the horizon; got {}",
        out.cv_final_balance
    );
    // Conservation: the final CV balance == the sum of the emitted deltas (the
    // overlay is the ONLY driver of the non-market CV account — grow_sleeves is
    // skipped for InsuranceCashValue).
    assert!(
        (out.cv_final_balance - summed).abs() < 1.0,
        "CV final balance ({:.2}) must equal Σ(emitted CV deltas) ({:.2})",
        out.cv_final_balance,
        summed,
    );
    // Independently reconstruct Σ(savings_k + balance_{k-1}·credited) from the
    // policy math and assert it matches the realized trajectory.
    let policy = life_policy_over(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Permanent { cash_value: true },
        COVERAGE,
        CV_PERM_HORIZON_MONTHS,
    );
    let premium = policy.monthly_premium_for_test();
    let credited = policy.credited_monthly_for_test();
    let mut bal = 0.0;
    for m in 0..out.cv_deltas.len() as u32 {
        let savings = premium - policy.coi_monthly_for_test(m);
        let interest = bal * credited;
        bal += savings + interest;
    }
    assert!(
        (bal - out.cv_final_balance).abs() < 1.0,
        "reconstructed CV ({bal:.2}) must match the runner CV balance ({:.2})",
        out.cv_final_balance,
    );
}

// ---- (3) drain at death: face proceeds credit + CV drained to zero -----------

#[test]
fn cv_drained_to_zero_at_death_estate_carries_face_only() {
    // With a positive CV built up, the insured dies → the face proceeds credit
    // fires (== coverage) AND a CV-draining debit removes the full CV balance.
    // After the drain the CV account is zero (the estate carries the face, not
    // face + CV).
    let (log, hh, primary) = household_log_single_no_expense();
    let out = run_with_cv(
        LifeProduct::Permanent { cash_value: true },
        primary,
        &log,
        hh,
        Some(120), // year 10: enough CV built up, well before horizon
        13,
    );
    assert_eq!(
        out.n_proceeds_credits, 1,
        "the face proceeds credit fires once at death"
    );
    // The CV account is drained to zero at death (absorbed).
    assert!(
        out.cv_final_balance.abs() < 1.0,
        "CV must be drained to ~zero at death (absorbed); got {}",
        out.cv_final_balance
    );
    // The trajectory ends with a DRAW (negative delta) that zeroes the balance:
    // Σ all deltas (accretions − the absorption draw) ≈ 0.
    let summed: f64 = out.cv_deltas.iter().sum();
    assert!(
        summed.abs() < 1.0,
        "Σ CV deltas (accretions + absorption draw) must net to ~zero; got {summed:.2}"
    );
    let last = *out.cv_deltas.last().expect("at least the absorption draw");
    assert!(
        last < 0.0,
        "the final CV delta at death must be the absorption DRAW (negative); got {last:.2}"
    );
}

// ---- (4) inert: cash_value:false (or no CV account) emits NO CV delta ---------

#[test]
fn cv_disabled_permanent_emits_no_cv_delta() {
    // `Permanent { cash_value: false }` with a CV account PRESENT emits NO CV
    // delta — identical to pre-7iky behavior (only premium + proceeds).
    let (log, hh, primary) = household_log_single_no_expense();
    let out = run_with_cv(
        LifeProduct::Permanent { cash_value: false },
        primary,
        &log,
        hh,
        None,
        7,
    );
    assert!(
        out.cv_deltas.is_empty(),
        "cash_value:false must emit NO CV delta even with a CV account present; got {:?}",
        out.cv_deltas
    );
}

#[test]
fn cv_enabled_but_no_cv_account_emits_no_cv_delta() {
    // `Permanent { cash_value: true }` but NO CV account in the portfolio →
    // graceful degrade: NO CV delta, behaves as the cash-only permanent.
    let (log, hh, primary) = household_log_single_no_expense();
    let policy = life_policy_over(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Permanent { cash_value: true },
        COVERAGE,
        CV_PERM_HORIZON_MONTHS,
    );
    let strategy = WithLifeInsurance::new(tpaw_base_non_consuming(), Some(policy));
    // A single-account portfolio with NO CV account.
    let runner = MCRunner::with_strategy_and_portfolio(
        MarketPlusDeath {
            market: flat_market(),
            death: ForcedDeathSampler {
                household: hh,
                member: primary,
                death_month: None,
            },
        },
        strategy,
        monthly_turns(START, HORIZON),
        PortfolioState::new(2_000_000.0, 0.5),
    );
    let result = runner.run_path(&log, 7);
    let cv_deltas: Vec<f64> = result.log.iter().filter_map(cv_signed_delta).collect();
    assert!(
        cv_deltas.is_empty(),
        "perm-cv with no CV account present must emit NO CV delta (graceful degrade); got {cv_deltas:?}"
    );
}

// ---- (5) ε-band: a month whose `net` is sub-cent emits NO CV delta -----------

#[test]
fn cv_net_inside_epsilon_band_emits_no_delta() {
    // At the crossover where `net = (premium − coi) + balance·credited` passes
    // through zero, the overlay must emit NO CV delta (neither a zero-amount
    // accretion credit nor a sub-cent draw debit) — so a count-based per-kind log
    // audit never tallies a spurious no-op movement. Mirrors the death-drain
    // zero-guard. We pick a CV balance that drives `net` into the ε band at a
    // late month (where coi > premium), without relying on the natural trajectory
    // reaching the crossover inside the sim horizon.
    let policy = life_policy_over(
        MemberId::new(),
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Permanent { cash_value: true },
        COVERAGE,
        CV_PERM_HORIZON_MONTHS,
    );
    let premium = policy.monthly_premium_for_test();
    let credited = policy.credited_monthly_for_test();

    // Find a late month where coi > premium (so a POSITIVE balance can zero net:
    // balance = (coi − premium) / credited > 0).
    let m = (0u32..CV_PERM_HORIZON_MONTHS)
        .find(|&m| policy.coi_monthly_for_test(m) > premium)
        .expect("a late month where COI exceeds the level premium must exist");
    let coi = policy.coi_monthly_for_test(m);
    let zero_net_balance = (coi - premium) / credited;
    assert!(
        zero_net_balance > 0.0,
        "the zeroing balance must be positive (coi {coi:.4} > premium {premium:.4})"
    );

    // Exactly-zeroing balance → net ≈ 0 → inside the band → NO delta.
    assert_eq!(
        policy.cv_delta_amount_for_test(zero_net_balance, m),
        None,
        "a month whose net lands in the ε band must emit NO CV delta"
    );

    // A balance perturbed so that |net| just EXCEEDS ε → a delta IS emitted
    // (guards the band isn't swallowing real movement). Push net to ≈ +2ε by
    // raising the balance by (2ε / credited).
    let above = zero_net_balance + (2.0 * 0.005) / credited;
    let delta_above = policy.cv_delta_amount_for_test(above, m);
    assert!(
        matches!(delta_above, Some(d) if d.abs() >= 0.005),
        "a net just outside the ε band must still emit a delta; got {delta_above:?}"
    );
}

// End-to-end account projection with an independently invented household.
// Its taxable position has a hand-specified nonzero gain; the policy-value
// account starts empty and the life overlay alone credits it.
fn experimental_household_path() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/cash_value_spike_household.yaml")
}

#[test]
fn experimental_household_has_exactly_one_empty_cv_account() {
    // Part B guard: the fixture declares EXACTLY one InsuranceCashValue account,
    // seeded at balance 0 (the overlay is its only driver). This is the
    // structural precondition that makes the perm-cv variant reachable while
    // every canonical-household golden stays byte-identical (no CV account there).
    let schema = plan_loader::load_plan_schema(experimental_household_path())
        .expect("experimental household deserializes");
    let accounts = schema.accounts.expect("household declares accounts");
    let cv: Vec<_> = accounts
        .iter()
        .filter(|a| a.account_type == plan_loader::schema::AccountTypeYaml::InsuranceCashValue)
        .collect();
    assert_eq!(
        cv.len(),
        1,
        "experimental household must declare exactly one InsuranceCashValue account"
    );
    assert_eq!(
        cv[0].balance,
        Some(0.0),
        "the CV account must start empty (overlay-driven, non-market)"
    );

    // A 2,400-share invented position is worth $240,000 at $100/share,
    // with $180,000 basis. The loader must preserve its $60,000 gain.
    use rust_decimal::prelude::ToPrimitive;
    let compiled = plan_loader::load_plan(experimental_household_path())
        .expect("experimental household loads");
    let holdings = portfolio::project_holdings(&compiled.log).expect("project holdings");
    let (mut total_market, mut total_basis) = (0.0_f64, 0.0_f64);
    for acct in holdings.per_account.values() {
        for lot in &acct.lots {
            let qty = lot.quantity.amount().to_f64().unwrap_or(0.0);
            total_market += qty * lot.market_unit_price.to_f64_lossy();
            total_basis += lot.us_basis.to_f64_lossy();
        }
    }
    let embedded_gain = total_market - total_basis;
    assert!(
        (embedded_gain - 60_000.0).abs() < 1e-6,
        "invented taxable gain must be $60,000: market {total_market}, basis {total_basis}"
    );
}

#[test]
fn perm_cv_composition_accumulates_cash_value_on_experimental_household() {
    use sim::optimizable::OptimizableStrategy;
    use strategy::life::build::{InsureWhom, LifeParams, life_from_params};
    use strategy::tpaw::optimizable::TpawParams;
    use strategy::tpaw_allocation_with_plan_schedule::TpawAllocationWithPlanSchedule;

    // Load the experimental household into a compiled plan log. `load_plan`
    // synthesizes the per-account opening events (including the empty CV
    // account) that `with_strategy_from_log` projects into the portfolio.
    let compiled = plan_loader::load_plan(experimental_household_path())
        .expect("experimental household loads");
    let plan_log = compiled.log;
    let prefs = preference::PreferenceSnapshot::default();

    // Build the Permanent-with-CV composition directly on the KEPT
    // WithLifeInsurance combinator (the deleted TpawPermCvLifeSelf arm was a thin
    // newtype over this exact construction). coverage > 0 ⇒ a genuine
    // Permanent { cash_value: true } policy on the Self_ member — exercises the CV
    // accretion machinery end-to-end via the production projection seam.
    let tpaw_params: TpawParams = serde_json::from_value(serde_json::json!({
        "gamma": 1.0,
        "additional_spending_tilt": 0.0,
        "time_preference": 0.0,
    }))
    .expect("TpawParams deserialize");
    let base = TpawAllocationWithPlanSchedule::from_params(tpaw_params, &plan_log, &prefs)
        .expect("tpaw base from_params");
    let life = life_from_params(
        LifeProduct::Permanent { cash_value: true },
        InsureWhom::SelfMember,
        LifeParams {
            coverage: 1_000_000.0,
        },
        &plan_log,
    )
    .expect("perm-cv life policy");
    let strategy = WithLifeInsurance::new(base, life);

    // ~13 monthly turns (just over a year) on a flat, no-death market — long
    // enough for the overlay to credit savings into the CV account.
    let turns = monthly_turns(START, 13);
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: compiled.household,
            member: compiled.primary,
            death_month: None, // survives → exercise the in-force CV-accretion path
        },
    };
    let runner = MCRunner::with_strategy_from_log(chain, strategy, turns, &plan_log)
        .expect("runner from log");
    let result = runner.run_path(&plan_log, 7);

    // Locate the CV account by type in the final portfolio and assert it
    // accumulated a positive balance (savings credited each in-force month).
    let cv_balance: f64 = result
        .portfolio_state
        .accounts()
        .find(|(_, a)| a.account_type == AccountType::InsuranceCashValue)
        .map(|(_, a)| a.balance())
        .expect("a CV account must be present in the projected portfolio");
    assert!(
        cv_balance > 0.0,
        "perm-cv composition must accumulate a positive CV balance after ~a year \
         on the experimental household; got {cv_balance}"
    );
}

fn das_dp_base() -> strategy::das_dp_with_plan_schedule::DasDpWithPlanSchedule {
    // A minimal Das DP base is awkward to hand-construct; reuse the public
    // `from_params` path against the probe household so the lattice builds from
    // the same plan the runner uses. Defined here (not at module top) to keep the
    // TPAW/SPAW probes independent of the heavier DasDp construction.
    use sim::optimizable::OptimizableStrategy;
    use strategy::das_dp::DasDpParams;
    let (log, _hh, _primary, _partner) = household_log();
    let params = DasDpParams {
        tier_weight_1: 1.0,
        tier_weight_2: 1.0,
        tier_weight_3: 1.0,
        initial_wealth: INITIAL_BALANCE,
        tier_threshold_g1: 0.5,
        tier_threshold_g2: 1.0,
        tier_threshold_g3: 1.5,
    };
    let prefs = preference::PreferenceSnapshot::default();
    strategy::das_dp_with_plan_schedule::DasDpWithPlanSchedule::from_params(params, &log, &prefs)
        .expect("das_dp base construction")
}

// ----------------------------------------------------------------------------
// (g6cc) Lapse: unpaid premiums end coverage — no death benefit after lapse.
//
// Pre-g6cc the premium `ExogenousDebit` floored at zero on a depleted estate
// (the `pick_account` tier-3 fallback fired it against an empty account —
// contradicting its own "(proceeds only)" comment) while the policy stayed in
// force and the death benefit paid in full. The policy now counts consecutive
// unpaid premium-months and lapses after the second; a lapsed policy pays no
// proceeds.
// ----------------------------------------------------------------------------

/// Act-level driver: run `policy.act` at month `m` over a portfolio holding
/// `balance`, reusing `state`, against an alive- or dead-insured household
/// snapshot. (The runner-level probes above can't hold wealth at zero for a
/// chosen window; the lapse mechanic is act-level path state.)
fn life_act_with_state(
    policy: &LifeInsurancePolicy,
    log: &EventLog,
    state: &<LifeInsurancePolicy as Strategy>::PathState,
    m: usize,
    balance: f64,
) -> Vec<sim::action::Action> {
    let portfolio = PortfolioState::new(balance, 0.0);
    let parts = ViewParts::empty(ts(2026, 1), HORIZON as u32).with_household_from(log);
    let view = parts.view(log, &portfolio);
    policy.act(&view, state, monthly_turns(START, m + 1)[m], 7)
}

/// Init the policy's path state off a default view over `log`.
fn life_init_state(
    policy: &LifeInsurancePolicy,
    log: &EventLog,
) -> <LifeInsurancePolicy as Strategy>::PathState {
    let portfolio = PortfolioState::new(0.0, 0.0);
    let parts = ViewParts::empty(ts(2026, 1), HORIZON as u32).with_household_from(log);
    let view = parts.view(log, &portfolio);
    policy.init_path(&view, 7)
}

/// Append a `MemberDeceased` for `member` (HouseholdSnapshot::from_log does
/// not date-gate, so any view built afterwards sees the insured dead).
fn append_death(log: &mut EventLog, hh: HouseholdId, member: MemberId) {
    log.append(plan::build_event(
        &HouseholdEvent::MemberDeceased {
            household: hh,
            member,
            wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::ZERO),
        },
        EventId::new(),
        ts(2026, 4),
        actor(),
    ))
    .unwrap();
}

/// A month in which the insured dies: decided at its opening, the insured
/// alive (`act`), then the death drawn and what it brings asked of the policy
/// (`events_bring`), as the step does. Returns both, in that order.
fn life_month_of_death(
    policy: &LifeInsurancePolicy,
    log: &mut EventLog,
    (hh, insured): (HouseholdId, MemberId),
    state: &<LifeInsurancePolicy as Strategy>::PathState,
    m: usize,
    portfolio: &PortfolioState,
) -> Vec<sim::action::Action> {
    let mut actions = life_act_with_portfolio(policy, log, state, m, portfolio);
    append_death(log, hh, insured);
    let parts = ViewParts::empty(ts(2026, 1), HORIZON as u32).with_household_from(log);
    let view = parts.view(log, portfolio);
    actions.extend(policy.events_bring(&view, state, monthly_turns(START, m + 1)[m], 7));
    actions
}

#[test]
fn lapsed_life_policy_pays_no_death_benefit() {
    let (mut log, hh, primary) = household_log_single();
    let policy = life_policy(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Term { years: 20 },
        1_000_000.0,
    );
    let state = life_init_state(&policy, &log);

    // Months 0-1 fully depleted: no positively-funded account ⇒ two unpaid
    // premium-months ⇒ lapse. No debit may fire against the empty estate.
    for m in 0..2 {
        let actions = life_act_with_state(&policy, &log, &state, m, 0.0);
        assert!(
            actions.is_empty(),
            "depleted month {m}: no premium debit against an empty estate \
             (pre-g6cc tier-3 fired one that floored): {actions:?}"
        );
    }

    // Month 3: the insured dies. The policy lapsed at month 1 — NO proceeds
    // (pre-g6cc the full $1M credit fired here).
    let at_death = life_month_of_death(
        &policy,
        &mut log,
        (hh, primary),
        &state,
        3,
        &PortfolioState::new(0.0, 0.0),
    );
    assert!(
        !at_death
            .iter()
            .any(|a| matches!(a, sim::action::Action::ExogenousCredit { .. })),
        "lapsed policy must pay no death benefit: {at_death:?}"
    );
}

#[test]
fn death_during_the_grace_month_still_pays() {
    let (mut log, hh, primary) = household_log_single();
    let policy = life_policy(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Term { years: 20 },
        1_000_000.0,
    );
    let state = life_init_state(&policy, &log);

    // Month 0 is depleted: its premium, due as the month opens, goes unpaid,
    // and the month is the grace month; coverage continues. The insured dies
    // in it, after its opening: the proceeds still pay. (A death in month 1
    // would follow month 1's unpaid premium, the second, which lapses the
    // policy first.)
    let at_death = life_month_of_death(
        &policy,
        &mut log,
        (hh, primary),
        &state,
        0,
        &PortfolioState::new(0.0, 0.0),
    );
    assert!(
        at_death
            .iter()
            .any(|a| matches!(a, sim::action::Action::ExogenousCredit { .. })),
        "death during the grace month pays the benefit: {at_death:?}"
    );
}

// ----------------------------------------------------------------------------
// (mr9h) Life premium/proceeds must never touch the FX-hedge bucket.
// ----------------------------------------------------------------------------

/// As [`life_act_with_state`] but over an explicit portfolio (so a hedge
/// bucket can be present).
fn life_act_with_portfolio(
    policy: &LifeInsurancePolicy,
    log: &EventLog,
    state: &<LifeInsurancePolicy as Strategy>::PathState,
    m: usize,
    portfolio: &PortfolioState,
) -> Vec<sim::action::Action> {
    let parts = ViewParts::empty(ts(2026, 1), HORIZON as u32).with_household_from(log);
    let view = parts.view(log, portfolio);
    policy.act(&view, state, monthly_turns(START, m + 1)[m], 7)
}

fn bucket_only_portfolio() -> PortfolioState {
    let mut ps = PortfolioState::new(0.0, 0.0);
    // credit_cad_cash_bucket is a NO-OP for the CAD arm without a rate.
    ps.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
        rust_decimal::Decimal::new(8, 1),
        ts(2026, 1),
    )));
    ps.credit_cad_cash_bucket(
        domain::id::AccountId::new(),
        40_000.0,
        cashflow::CurrencyFacet::Cad,
    );
    assert!(
        ps.accounts().any(|(_, a)| a.balance() > 0.0),
        "fixture sanity: the bucket must actually exist and be funded"
    );
    ps
}

#[test]
fn life_premium_never_funds_from_the_hedge_bucket() {
    let (log, _hh, primary) = household_log_single();
    let policy = life_policy(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Term { years: 20 },
        1_000_000.0,
    );
    let state = life_init_state(&policy, &log);
    let portfolio = bucket_only_portfolio();
    let actions = life_act_with_portfolio(&policy, &log, &state, 0, &portfolio);
    assert!(
        !actions
            .iter()
            .any(|a| matches!(a, sim::action::Action::ExogenousDebit { .. })),
        "premium must not debit the overlay-managed bucket: {actions:?}"
    );
}

#[test]
fn death_proceeds_never_land_on_the_hedge_bucket() {
    let (mut log, hh, primary) = household_log_single();
    let policy = life_policy(
        primary,
        PRIMARY_DOB,
        Sex::Male,
        LifeProduct::Term { years: 20 },
        1_000_000.0,
    );
    let state = life_init_state(&policy, &log);

    // Depleted taxable + funded bucket: the proceeds must land on the
    // (drained) taxable — pre-mr9h the any-type tier could pick the larger
    // bucket, crediting USD magnitude into a native-CAD fixed sleeve.
    let mut portfolio = PortfolioState::new(0.0, 0.0);
    let taxable = *portfolio.account_ids().next().unwrap();
    portfolio.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
        rust_decimal::Decimal::new(8, 1),
        ts(2026, 1),
    )));
    portfolio.credit_cad_cash_bucket(
        domain::id::AccountId::new(),
        40_000.0,
        cashflow::CurrencyFacet::Cad,
    );
    assert!(portfolio.account_ids().count() == 2, "bucket exists");
    let actions = life_month_of_death(&policy, &mut log, (hh, primary), &state, 1, &portfolio);
    let credited: Vec<_> = actions
        .iter()
        .filter_map(|a| match a {
            sim::action::Action::ExogenousCredit {
                per_account_attribution,
                ..
            } => Some(per_account_attribution.keys().copied().collect::<Vec<_>>()),
            _ => None,
        })
        .flatten()
        .collect();
    assert_eq!(
        credited,
        vec![taxable],
        "proceeds land on the drained taxable, never the bucket"
    );
}

//! CAD-denomination CORE for the SPIA annuity (merrillfront-7l0y, ADR 0068 §5).
//!
//! The denomination CORE makes the annuity payout CAD-denominable using the
//! "native magnitude + currency facet" pattern (ADR 0054): the contract stores
//! the amount MAGNITUDE and tags the settlement currency on the registration;
//! the view converts CAD→USD at the realized path FX rate (`SYNTH_CADUSD`) at the
//! read boundary. This isolates the conversion so a CAD-denominated payout stops
//! importing phantom FX risk via a USD-fixed magnitude.
//!
//! This probe drives the policy's `act` on a `SimView` whose `SYNTH_CADUSD` leg
//! sits at a NON-PARITY level, for an otherwise-identical USD and CAD policy, and
//! asserts:
//!   (a) the USD policy emits a `currency: Usd` registration (byte-identical
//!       default), and the CAD policy emits a `currency: Cad` registration; and
//!   (b) the CAD policy's `nominal_at_purchase` / `investment_in_contract`
//!       MAGNITUDES equal the USD policy's values divided by the realized t* rate
//!       (USD→CAD at `SYNTH_CADUSD`), i.e. differ from the USD case by exactly the
//!       FX factor.
//!
//! SCOPE (7l0y): denomination only. Pricing stayed on the interim USD
//! `path_nominal_rate`; the CAD-curve price + foreign-annuity treaty tax were
//! gated to follow-on beads.
//!
//! **The CAD-curve price landed (ADR 0126)** — see
//! `cad_policy_prices_off_the_canadian_real_rate_leg` below. A `Cad` contract
//! now discounts at `SYNTH_CA_RATE` (realized real >10yr GoC yield) rather than
//! the US `SYNTH_REAL_RATE`, the same correction ADR 0098 inc5b made for the
//! CAD mortgage. Foreign-annuity treaty tax remains out of scope.

use domain::currency::{CurrencyFacet, ExchangeRate};
use domain::id::MemberId;
use domain::sex::Sex;
use events::{Actor, EventLog};
use rust_decimal::Decimal;
use sim::PortfolioState;
use sim::action::{Action, CashflowDirection};
use sim::strategy::Strategy;
use strategy::annuity::policy::{AnnuitantMember, AnnuityPolicy};
use strategy::annuity::product::SpiaProduct;
use testkit::{
    ViewParts, append_birthed, append_founded, append_returns_observed, pricing_mortality_sampler,
    sampler_actor, ts, ymd,
};

const START: (i32, u32) = (2026, 1);
const HORIZON: u32 = 360;
const PURCHASE_OFFSET: u32 = 0; // buy at start so a single `act` at t* fires
const DOB: (i32, u32, u32) = (1961, 1, 1); // age 65 at start
const FRACTION: f64 = 0.5;
// SYNTH_CADUSD LEVEL = USD/CAD (the value of one USD in CAD). 1.40 ≠ parity and
// ≠ the pinned 1/0.73 ≈ 1.37, so the conversion is unambiguously exercised.
const CADUSD_LEVEL: f64 = 1.40;
const REAL_RATE: f64 = 0.02;
/// Realized real >10yr GoC yield (`SYNTH_CA_RATE`). 4% vs the US leg's 2%: a
/// spread no plausible tolerance absorbs, so the two curves cannot be confused.
const CA_RATE: f64 = 0.04;
const INFLATION_MONTHLY: f64 = 0.0; // flat: keeps the USD price clean

fn actor() -> Actor {
    sampler_actor("cad-annuity-probe")
}

/// A market log carrying the three legs the policy reads at `t*`: the two rate
/// legs (`SYNTH_REAL_RATE` annual, `SYNTH_INFLATION` monthly) for pricing, and
/// the `SYNTH_CADUSD` level for the denomination conversion.
///
/// Deliberately carries NO `SYNTH_CA_RATE`: that is the V7 / fixture shape, and
/// every assertion built on this log therefore also pins the ADR 0126 fallback
/// (absent Canadian leg ⇒ the US leg ⇒ unchanged behaviour).
fn market_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let at = ts(START.0, START.1);
    append_returns_observed(&mut log, "SYNTH_REAL_RATE", REAL_RATE, at, &actor());
    append_returns_observed(&mut log, "SYNTH_INFLATION", INFLATION_MONTHLY, at, &actor());
    append_returns_observed(&mut log, "SYNTH_CADUSD", CADUSD_LEVEL, at, &actor());
    log
}

/// The global deck's shape: [`market_log`] plus the realized Canadian real
/// long-rate leg. `CA_RATE` is deliberately far from `REAL_RATE` so a price
/// computed off the wrong curve is unmistakable.
fn market_log_with_ca_rate() -> EventLog {
    let mut log = market_log();
    append_returns_observed(
        &mut log,
        "SYNTH_CA_RATE",
        CA_RATE,
        ts(START.0, START.1),
        &actor(),
    );
    log
}

/// A single-life nominal SPIA in the given settlement `currency`.
fn annuity(member: MemberId, currency: CurrencyFacet) -> AnnuityPolicy {
    let m = AnnuitantMember {
        id: member,
        sex: Sex::Male,
        dob: ymd(DOB),
        multiplier: 1.0,
    };
    AnnuityPolicy::new(
        vec![m],
        FRACTION,
        PURCHASE_OFFSET,
        SpiaProduct::Nominal,
        0.06, // λ
        0.04, // r̄_nom fallback (unused — the path carries rate legs)
        0.0,  // π̄
        pricing_mortality_sampler(),
        ts(START.0, START.1),
        HORIZON,
        currency,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// Run `policy.act` at `t*` on a view with the non-parity FX market + a fundable
/// taxable portfolio, returning the emitted `RegisterCashflowStream` payload.
/// The annuitant `member` must be a LIVING household member (zk8k: act guards
/// on annuitant aliveness, and an empty snapshot reads as "dead").
fn emit_registration(
    policy: &AnnuityPolicy,
    member: MemberId,
) -> sim::action::CashflowStreamRegistration {
    emit_registration_on(policy, member, market_log())
}

/// [`emit_registration`] over a caller-supplied market log — lets a test swap in
/// the global deck's `SYNTH_CA_RATE` shape without touching the default path.
fn emit_registration_on(
    policy: &AnnuityPolicy,
    member: MemberId,
    log: EventLog,
) -> sim::action::CashflowStreamRegistration {
    let mut log = log;
    let at = ts(START.0, START.1);
    append_founded(
        &mut log,
        domain::id::HouseholdId::new(),
        member,
        at,
        &actor(),
    );
    append_birthed(&mut log, member, ymd(DOB), Sex::Male, at, &actor());
    let portfolio = PortfolioState::new(1_000_000.0, 0.6);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON)
        .with_market_from(&log)
        .with_household_from(&log);
    let view = parts.view(&log, &portfolio);
    let state = policy.init_path(&view, 7);
    let actions = policy.act(&view, &state, ts(START.0, START.1), 7);
    actions
        .into_iter()
        .find_map(|a| match a {
            Action::RegisterCashflowStream(reg) => Some(reg),
            _ => None,
        })
        .expect("the annuity policy emits exactly one registration at t*")
}

#[test]
fn usd_policy_emits_usd_registration() {
    let member = MemberId::new();
    let reg = emit_registration(&annuity(member, CurrencyFacet::Usd), member);
    assert_eq!(
        reg.currency,
        CurrencyFacet::Usd,
        "the default USD policy must tag the registration Usd (byte-identical default)"
    );
    assert_eq!(reg.direction, CashflowDirection::In);
}

#[test]
fn cad_policy_tags_registration_cad_and_converts_magnitudes_at_t_star_rate() {
    let member = MemberId::new();
    // Same annuitant, same market, same fraction — differ ONLY in currency, so
    // any magnitude difference is purely the FX denomination conversion.
    let usd_reg = emit_registration(&annuity(member, CurrencyFacet::Usd), member);
    let cad_reg = emit_registration(&annuity(member, CurrencyFacet::Cad), member);

    // (a) the CAD policy tags the registration Cad.
    assert_eq!(
        cad_reg.currency,
        CurrencyFacet::Cad,
        "a CAD-denominated policy must tag its registration Cad"
    );

    // The realized CAD→USD rate at t* from the SYNTH_CADUSD level 1.40 (≈0.714).
    let rate: ExchangeRate<domain::currency::CAD, domain::currency::USD> =
        tax::fx::cad_to_usd_rate_from_level(Decimal::from_f64_retain(CADUSD_LEVEL).unwrap());

    // (b) the CAD magnitudes equal the USD magnitudes converted USD→CAD at t*.
    // The policy stores magnitudes via the f64 accounting boundary
    // (`from_f64_retain`), so compare at f64-precision tolerance rather than
    // exact Decimal equality (the only divergence is the f64↔Decimal crossing).
    let expect_cad_nominal = tax::fx::usd_to_cad_at(usd_reg.nominal_at_purchase, rate).amount();
    let expect_cad_funded = tax::fx::usd_to_cad_at(usd_reg.investment_in_contract, rate).amount();
    let tol = Decimal::from_f64_retain(1e-6).unwrap();

    assert!(
        (cad_reg.nominal_at_purchase.amount() - expect_cad_nominal).abs() < tol,
        "CAD nominal payout magnitude must be the USD payout converted USD→CAD at t*: \
         got {} expected {}",
        cad_reg.nominal_at_purchase.amount(),
        expect_cad_nominal
    );
    assert!(
        (cad_reg.investment_in_contract.amount() - expect_cad_funded).abs() < tol,
        "CAD investment-in-contract magnitude must be the USD premium converted USD→CAD at t*: \
         got {} expected {}",
        cad_reg.investment_in_contract.amount(),
        expect_cad_funded
    );

    // The CAD magnitudes must genuinely DIFFER from the USD ones by the FX factor
    // (level 1.40 ⇒ ≈0.714 CAD→USD ⇒ ≈1.40× more CAD units), so this is not a
    // silent identity (which a parity level or a missing-leg fallback would give).
    assert!(
        cad_reg.nominal_at_purchase.amount() > usd_reg.nominal_at_purchase.amount(),
        "weaker CAD (level 1.40) must yield MORE CAD units than the USD magnitude: \
         cad={} usd={}",
        cad_reg.nominal_at_purchase.amount(),
        usd_reg.nominal_at_purchase.amount()
    );

    // The exclusion fraction (a USD/USD ratio) is scale-invariant — converting
    // both legs by the same FX factor must leave it byte-identical.
    assert_eq!(
        cad_reg.exclusion_fraction, usd_reg.exclusion_fraction,
        "exclusion_fraction is scale-invariant under denomination"
    );
}

// ---- ADR 0126: a CAD contract prices off the Canadian curve ----

/// The defect this fixes: the settlement currency has been selectable since
/// 7l0y, but the discount rate was always built from `SYNTH_REAL_RATE` — the US
/// leg — so a Canadian annuity was priced at American rates while the global
/// deck carried a realized Canadian yield with no consumer.
///
/// A higher discount rate buys MORE lifetime income per premium dollar, so
/// pricing the same contract off the 4% Canadian curve instead of the 2% US one
/// must raise the payout. Asserted as a strict inequality on the CAD magnitude,
/// holding everything else — annuitant, fraction, FX level, λ — fixed.
#[test]
fn cad_policy_prices_off_the_canadian_real_rate_leg() {
    let member = MemberId::new();
    let us_curve = emit_registration_on(
        &annuity(member, CurrencyFacet::Cad),
        member,
        market_log(), // no SYNTH_CA_RATE ⇒ falls back to the US leg
    );
    let ca_curve = emit_registration_on(
        &annuity(member, CurrencyFacet::Cad),
        member,
        market_log_with_ca_rate(),
    );

    assert!(
        ca_curve.nominal_at_purchase.amount() > us_curve.nominal_at_purchase.amount(),
        "a CAD contract must discount at SYNTH_CA_RATE ({CA_RATE}), not SYNTH_REAL_RATE \
         ({REAL_RATE}) — the richer curve must buy more income: got {} vs {}",
        ca_curve.nominal_at_purchase.amount(),
        us_curve.nominal_at_purchase.amount()
    );
}

/// The other half of the change, and the one the goldens depend on: a USD
/// contract must IGNORE the Canadian leg entirely. Without this, adding
/// `SYNTH_CA_RATE` to the global deck would silently reprice every USD annuity.
#[test]
fn usd_policy_ignores_the_canadian_rate_leg() {
    let member = MemberId::new();
    let without = emit_registration_on(&annuity(member, CurrencyFacet::Usd), member, market_log());
    let with = emit_registration_on(
        &annuity(member, CurrencyFacet::Usd),
        member,
        market_log_with_ca_rate(),
    );
    assert_eq!(
        with.nominal_at_purchase.amount(),
        without.nominal_at_purchase.amount(),
        "a USD contract must price identically whether or not the deck carries \
         SYNTH_CA_RATE"
    );
}

/// The fallback ladder's floor: a deck with no Canadian leg leaves a CAD
/// contract exactly where it was before ADR 0126. This is what keeps V7 and
/// every fixture byte-identical.
#[test]
fn a_cad_contract_without_the_leg_is_unchanged() {
    let member = MemberId::new();
    // Same log shape the pre-ADR-0126 code saw; the USD-curve price is the
    // reference. Equality here means the fallback is exact, not approximate.
    let cad = emit_registration_on(&annuity(member, CurrencyFacet::Cad), member, market_log());
    let usd = emit_registration_on(&annuity(member, CurrencyFacet::Usd), member, market_log());
    let rate: ExchangeRate<domain::currency::CAD, domain::currency::USD> =
        tax::fx::cad_to_usd_rate_from_level(Decimal::from_f64_retain(CADUSD_LEVEL).unwrap());
    let expect = tax::fx::usd_to_cad_at(usd.nominal_at_purchase, rate).amount();
    let tol = Decimal::from_f64_retain(1e-6).unwrap();
    assert!(
        (cad.nominal_at_purchase.amount() - expect).abs() < tol,
        "with no SYNTH_CA_RATE the CAD price must still be the USD price converted \
         at t*: got {} expected {expect}",
        cad.nominal_at_purchase.amount()
    );
}

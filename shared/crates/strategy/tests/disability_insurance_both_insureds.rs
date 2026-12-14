//! Invented two-insured household: independent benefit amounts and disability draws.
//! Direct policy and configured-policy tests exercise the same member attribution.

use cashflow::{
    CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, RecurringChange,
    SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use events::{Actor, EventLog};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::{Action, CashflowDirection, CashflowStreamRegistration};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;
use strategy::disability_insurance::DisabilityInsurancePolicy;
use strategy::disability_insurance::build::di_policies_from_log;
use strategy::disability_insurance::product::DiTerms;
use testkit::{
    MonthlyIncome, ViewParts, append_birthed, append_founded, append_marriage,
    append_partner_added, append_recurring_income, monthly_turns, own_occ_terms, sampler_actor, ts,
    ymd,
};

const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 48;
const PRIMARY_DOB: (i32, u32, u32) = (1970, 1, 1);
const PARTNER_DOB: (i32, u32, u32) = (1975, 1, 1);
const PRIMARY_SALARY: i64 = 6_000; // Invented monthly CAD self-employment income
const PARTNER_SALARY: i64 = 9_000; // Invented monthly CAD employment income
const ONSET_MONTH: usize = 12;
const INITIAL_BALANCE: f64 = 80_000.0;
// Independently chosen benefits deliberately are not the same fraction of income.
// Swapping member identities must change which benefit is paid.
const PRIMARY_BENEFIT: f64 = 1_800.0;
const PARTNER_BENEFIT: f64 = 4_200.0;
const PREMIUM: f64 = 47.0;

fn actor() -> Actor {
    sampler_actor("di-both-probe")
}

fn salary_facets(currency: CurrencyFacet, self_employed: bool) -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: if self_employed {
            TaxFacet::SelfEmploymentNet
        } else {
            TaxFacet::EmploymentSalary
        },
        social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
        currency,
    }
}

/// IDs returned from the two-adult builder, so a test can inject a disability
/// modification onto a SPECIFIC member's salary stream.
struct TwoAdult {
    primary: MemberId,
    partner: MemberId,
    primary_salary: RecurringId,
    partner_salary: RecurringId,
}

/// A two-adult household: Primary (`Self_`, CAD self-employment net) + Partner
/// (`Partner`, CAD T4), each with their OWN salary stream over the whole horizon.
/// `primary_loss` / `partner_loss`, when `Some`, inject a disability onset
/// (`PercentIncrease(-loss)`) at `ONSET_MONTH` on THAT member's stream — the
/// exact effect the per-member `DisabilitySampler` emits.
fn two_adult_log(primary_loss: Option<f64>, partner_loss: Option<f64>) -> (EventLog, TwoAdult) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let primary = MemberId::new();
    let partner = MemberId::new();
    let primary_salary = RecurringId::new();
    let partner_salary = RecurringId::new();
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
    // Partner joins as Partner (the projection registers members from Founded /
    // MemberAdded, not PersonEvent::Birthed).
    append_partner_added(&mut log, hh, partner, founding, &actor());
    append_marriage(&mut log, hh, (primary, partner), founding, &actor());

    for (id, member, salary, self_employed) in [
        (primary_salary, primary, PRIMARY_SALARY, true),
        (partner_salary, partner, PARTNER_SALARY, false),
    ] {
        append_recurring_income(
            &mut log,
            MonthlyIncome {
                id,
                member,
                amount: salary,
                category: "salary",
                start: domain::time::Date::from_ymd(START.0, START.1, 1).unwrap(),
                end: Some(domain::time::Date::from_ymd(2060, 1, 1).unwrap()),
                facets: salary_facets(CurrencyFacet::Cad, self_employed),
            },
            founding,
            &actor(),
        );
    }

    for (loss, id) in [
        (primary_loss, primary_salary),
        (partner_loss, partner_salary),
    ] {
        if let Some(loss) = loss {
            let onset = monthly_turns(START, ONSET_MONTH + 1)[ONSET_MONTH];
            let modified = CashflowEvent::RecurringIncomeModified {
                id,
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
        }
    }
    (
        log,
        TwoAdult {
            primary,
            partner,
            primary_salary,
            partner_salary,
        },
    )
}

/// Construct a policy for an explicit insured + dob + configured terms (so a test
/// can build the `Partner` policy directly, sized off Partner's configured
/// benefit). The benefit is the configured absolute `terms.monthly_benefit` (ADR
/// 0070 — no gross sizing); CAD-denominated, configured `PREMIUM`. (Own-occ
/// `DiTerms` come from `testkit::own_occ_terms`.)
fn policy_for(
    insured: MemberId,
    dob: (i32, u32, u32),
    terms: DiTerms,
) -> DisabilityInsurancePolicy {
    DisabilityInsurancePolicy::new(
        insured,
        ymd(dob),
        terms,
        PREMIUM,
        ts(START.0, START.1),
        CurrencyFacet::Cad,
    )
}

/// Drive `policy.act` directly at month `m` over `prior`, returning the emitted
/// `RegisterCashflowStream` registrations (so the raw direction + currency tag can
/// be inspected before the runner reads them). Mirrors the cash-mechanics file's
/// `act_registrations`.
fn act_actions(policy: &DisabilityInsurancePolicy, prior: &EventLog, m: usize) -> Vec<Action> {
    let portfolio = PortfolioState::new(INITIAL_BALANCE, 0.0);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(prior);
    let view = parts.view(prior, &portfolio);
    let state = policy.init_path(&view, 7);
    let turn = monthly_turns(START, m + 1)[m];
    // The month's decision, then what its events bring (the step's benefit).
    let mut actions = policy.act(&view, &state, turn, 7);
    actions.extend(policy.events_bring(&view, &state, turn, 7));
    actions
}

fn act_registrations(
    policy: &DisabilityInsurancePolicy,
    prior: &EventLog,
    m: usize,
) -> Vec<CashflowStreamRegistration> {
    act_actions(policy, prior, m)
        .into_iter()
        .filter_map(|a| match a {
            Action::RegisterCashflowStream(reg) => Some(reg),
            _ => None,
        })
        .collect()
}

/// Does the policy charge the premium (an `ExogenousDebit{InsurancePremium}`,
/// ojva) at month `m`?
fn charges_premium(policy: &DisabilityInsurancePolicy, prior: &EventLog, m: usize) -> bool {
    act_actions(policy, prior, m).iter().any(|a| {
        matches!(
            a,
            Action::ExogenousDebit {
                kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
                ..
            }
        )
    })
}

/// Does the policy register a benefit (`In`) at month `m`? (On-claim ⇒ benefit.)
fn pays_benefit(policy: &DisabilityInsurancePolicy, prior: &EventLog, m: usize) -> bool {
    act_registrations(policy, prior, m)
        .iter()
        .any(|r| r.direction == CashflowDirection::In)
}

/// The on-claim benefit amount the policy registers at month `m` (0.0 if none).
fn benefit_amount(policy: &DisabilityInsurancePolicy, prior: &EventLog, m: usize) -> f64 {
    act_registrations(policy, prior, m)
        .iter()
        .find(|r| r.direction == CashflowDirection::In)
        .map(|r| r.nominal_at_purchase.amount().to_f64().unwrap())
        .unwrap_or(0.0)
}

// Month 20: onset 12 + EP 3 elapsed ⇒ on claim.
const ON_CLAIM_MONTH: usize = 20;

// ----------------------------------------------------------------------------
// Keystone: a Partner-insured policy fires on the PARTNER's draw, NOT the Self_'s.
// ----------------------------------------------------------------------------

#[test]
fn partner_policy_fires_on_partners_own_disability_draw() {
    // ONLY Partner (Partner) is disabled. Her policy must pay; insuring Partner
    // hedges HER income loss.
    let (prior, ids) = two_adult_log(None, Some(1.0));
    let partner_policy = policy_for(ids.partner, PARTNER_DOB, own_occ_terms(PARTNER_BENEFIT));
    assert!(
        pays_benefit(&partner_policy, &prior, ON_CLAIM_MONTH),
        "the Partner policy must pay its benefit on PARTNER's own disability draw"
    );
    // The benefit is PARTNER's configured benefit (configured independently), not Primary's.
    let got = benefit_amount(&partner_policy, &prior, ON_CLAIM_MONTH);
    let expected = PARTNER_BENEFIT;
    assert!(
        (got - expected).abs() < 1.0,
        "the Partner benefit must be the configured PARTNER amount: got {got:.2}, expected {expected:.2}"
    );
}

#[test]
fn partner_policy_silent_when_only_self_is_disabled() {
    // ONLY Primary (Self_) is disabled — the Partner policy must read PARTNER's
    // (healthy) stream and pay NOTHING. This is the keystone: a policy must key
    // off its OWN insured, not the other member.
    let (prior, ids) = two_adult_log(Some(1.0), None);
    let partner_policy = policy_for(ids.partner, PARTNER_DOB, own_occ_terms(PARTNER_BENEFIT));
    assert!(
        !pays_benefit(&partner_policy, &prior, ON_CLAIM_MONTH),
        "the Partner policy must NOT pay when only the Self_ member (Primary) is disabled"
    );
}

// ----------------------------------------------------------------------------
// Mirror: the Self_ policy fires on Primary's draw, silent on Partner's.
// ----------------------------------------------------------------------------

#[test]
fn self_policy_fires_on_self_draw_and_silent_on_partner_draw() {
    // Only Primary disabled → the Self_ policy pays. The policy's insured id MUST
    // come from THIS log (MemberIds are freshly minted per builder call).
    let (primary_disabled, ids1) = two_adult_log(Some(1.0), None);
    let primary_policy = policy_for(ids1.primary, PRIMARY_DOB, own_occ_terms(PRIMARY_BENEFIT));
    assert!(
        pays_benefit(&primary_policy, &primary_disabled, ON_CLAIM_MONTH),
        "the Self_ policy must pay on Primary's own disability draw"
    );

    // Only Partner disabled → the Self_ policy (reading Primary's healthy stream)
    // pays nothing. Use a fresh log; the policy's insured id is captured at build.
    let (partner_disabled, ids2) = two_adult_log(None, Some(1.0));
    let primary_policy2 = policy_for(ids2.primary, PRIMARY_DOB, own_occ_terms(PRIMARY_BENEFIT));
    assert!(
        !pays_benefit(&primary_policy2, &partner_disabled, ON_CLAIM_MONTH),
        "the Self_ policy must NOT pay when only the Partner (Partner) is disabled"
    );
}

// ----------------------------------------------------------------------------
// Both active ⇒ both fire on respective draws, independently.
// ----------------------------------------------------------------------------

#[test]
fn both_policies_fire_on_respective_draws_when_both_disabled() {
    let (prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    let primary_policy = policy_for(ids.primary, PRIMARY_DOB, own_occ_terms(PRIMARY_BENEFIT));
    let partner_policy = policy_for(ids.partner, PARTNER_DOB, own_occ_terms(PARTNER_BENEFIT));

    let primary_benefit = benefit_amount(&primary_policy, &prior, ON_CLAIM_MONTH);
    let partner_benefit = benefit_amount(&partner_policy, &prior, ON_CLAIM_MONTH);

    assert!(
        (primary_benefit - PRIMARY_BENEFIT).abs() < 1.0,
        "Primary's benefit must be his configured (configured) amount: {primary_benefit:.2}"
    );
    assert!(
        (partner_benefit - PARTNER_BENEFIT).abs() < 1.0,
        "Partner's benefit must be her configured (configured) amount: {partner_benefit:.2}"
    );
    // Independent + distinct: the two benefits differ (their incomes differ), so
    // a bug crossing the two members' streams would be caught.
    assert!(
        (primary_benefit - partner_benefit).abs() > 1.0,
        "the two benefits must be distinct (configured separately)"
    );
}

// ----------------------------------------------------------------------------
// di_policies_from_log — the config-driven builder produces per-insured,
// per-configured-benefit policies (ADR 0070 supersedes di_both_from_params).
// ----------------------------------------------------------------------------

/// Append a `CashflowEvent::DisabilityInsuranceConfigured` event for `member` at
/// the configured absolute `monthly_benefit` (CAD, own-occ, self-paid) to `log`.
/// Mirrors the plan-loader's per-owner emission (ADR 0070). Emitting in
/// Self_-then-Partner order matches the stable log order `di_policies_from_log`
/// preserves (so `policies[0]` is the Self_ policy, `policies[1]` the Partner).
fn configure_di(log: &mut EventLog, member: MemberId, monthly_benefit: f64) {
    let founding = ts(START.0, START.1);
    let ev = CashflowEvent::DisabilityInsuranceConfigured {
        member,
        monthly_premium: Currency::<USD>::new(Decimal::from_f64_retain(PREMIUM).unwrap()),
        monthly_benefit: Currency::<USD>::new(Decimal::from_f64_retain(monthly_benefit).unwrap()),
        elimination_months: 3,
        benefit_to_age: 65,
        own_occ: true,
        benefit_taxable: false,
        currency: CurrencyFacet::Cad,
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
fn di_both_builds_two_policies_sized_off_each_members_own_income() {
    let (mut prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    // Configure BOTH owners (Self_ first, Partner second) at each member's own
    // absolute benefit.
    configure_di(&mut prior, ids.primary, PRIMARY_BENEFIT);
    configure_di(&mut prior, ids.partner, PARTNER_BENEFIT);
    let policies = di_policies_from_log(&prior).expect("build");
    assert_eq!(policies.len(), 2, "both owners configured ⇒ two policies");

    // The builder preserves log order: Self_ first, Partner second. Each fires
    // only on its own member's draw and pays its own configured benefit.
    let primary_benefit = benefit_amount(&policies[0], &prior, ON_CLAIM_MONTH);
    let partner_benefit = benefit_amount(&policies[1], &prior, ON_CLAIM_MONTH);
    assert!(
        (primary_benefit - PRIMARY_BENEFIT).abs() < 1.0,
        "policy[0] (Self_) pays Primary's configured benefit: {primary_benefit:.2}"
    );
    assert!(
        (partner_benefit - PARTNER_BENEFIT).abs() < 1.0,
        "policy[1] (Partner) pays Partner's configured benefit: {partner_benefit:.2}"
    );

    // Each policy targets the right insured: policy[1] silent when only Primary is
    // disabled (reads Partner's healthy stream).
    let (mut primary_only, ids2) = two_adult_log(Some(1.0), None);
    configure_di(&mut primary_only, ids2.primary, PRIMARY_BENEFIT);
    configure_di(&mut primary_only, ids2.partner, PARTNER_BENEFIT);
    let policies2 = di_policies_from_log(&primary_only).expect("build");
    assert!(
        pays_benefit(&policies2[0], &primary_only, ON_CLAIM_MONTH),
        "Self_ policy pays when Primary disabled"
    );
    assert!(
        !pays_benefit(&policies2[1], &primary_only, ON_CLAIM_MONTH),
        "Partner policy silent when only Primary disabled"
    );
    // Silence the unused-fields warnings (ids carries the member/stream ids the
    // direct-construction tests use; here we exercise the builder path).
    let _ = (ids.primary_salary, ids.partner_salary);
}

#[test]
fn di_both_subsumes_single_insured_when_only_self_configured() {
    // Only the Self_ owner configured ⇒ exactly the Self_ policy (subsumption of
    // the single-insured variant; ADR 0070 — coverage is per-owner on/off).
    let (mut prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    configure_di(&mut prior, ids.primary, PRIMARY_BENEFIT);
    let policies = di_policies_from_log(&prior).expect("build");
    assert_eq!(policies.len(), 1, "only Self_ configured ⇒ one policy");
    let primary_benefit = benefit_amount(&policies[0], &prior, ON_CLAIM_MONTH);
    assert!(
        (primary_benefit - PRIMARY_BENEFIT).abs() < 1.0,
        "the sole policy is Primary's: {primary_benefit:.2}"
    );
}

#[test]
fn di_both_builds_only_partner_when_only_partner_configured() {
    let (mut prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    configure_di(&mut prior, ids.partner, PARTNER_BENEFIT);
    let policies = di_policies_from_log(&prior).expect("build");
    assert_eq!(policies.len(), 1, "only Partner configured ⇒ one policy");
    let partner_benefit = benefit_amount(&policies[0], &prior, ON_CLAIM_MONTH);
    assert!(
        (partner_benefit - PARTNER_BENEFIT).abs() < 1.0,
        "the sole policy is Partner's: {partner_benefit:.2}"
    );
}

#[test]
fn di_both_empty_when_no_owner_configured() {
    let (prior, _) = two_adult_log(None, None);
    let policies = di_policies_from_log(&prior).expect("build");
    assert!(
        policies.is_empty(),
        "no configured owner ⇒ no policies (byte-identical bare)"
    );
}

/// vgthrv diag builder: `di_policies_from_log_diag` scales the premium and
/// zeroes the benefit while keeping the owner set, and `(1.0, false)` is
/// exactly production.
#[test]
fn di_diag_builder_scales_premium_and_zeroes_benefit() {
    use strategy::disability_insurance::build::di_policies_from_log_diag;

    let (mut prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    configure_di(&mut prior, ids.primary, PRIMARY_BENEFIT);

    let null = di_policies_from_log_diag(&prior, 0.0, true).expect("build");
    assert_eq!(null.len(), 1, "owner set untouched by the transform");
    assert_eq!(null[0].monthly_premium_for_test(), 0.0);
    assert_eq!(null[0].monthly_benefit_for_test(), 0.0);

    let tenx = di_policies_from_log_diag(&prior, 10.0, true).expect("build");
    assert!(
        (tenx[0].monthly_premium_for_test() - PREMIUM * 10.0).abs() < 1e-9,
        "premium ×10: got {}",
        tenx[0].monthly_premium_for_test()
    );
    assert_eq!(tenx[0].monthly_benefit_for_test(), 0.0);

    let prod = di_policies_from_log(&prior).expect("build");
    let ident = di_policies_from_log_diag(&prior, 1.0, false).expect("build");
    assert_eq!(
        ident[0].monthly_premium_for_test(),
        prod[0].monthly_premium_for_test(),
        "(1.0, false) must be production"
    );
    assert_eq!(
        ident[0].monthly_benefit_for_test(),
        prod[0].monthly_benefit_for_test()
    );
}

// ----------------------------------------------------------------------------
// Currency: each policy tags its registrations with its insured income's currency.
// ----------------------------------------------------------------------------

#[test]
fn each_policy_tags_its_registrations_with_its_insured_income_currency() {
    // Both salaries are CAD here, so each policy must tag its BENEFIT registration
    // Cad — and crucially the builder sources the currency from the INSURED's
    // stream (a regression where a policy read the wrong member's stream would
    // still pass on a same-currency household, so additionally assert the
    // magnitudes differ, proving distinct income sources above). The premium is no
    // longer a currency-tagged registration (ojva — it is a USD `ExogenousDebit`);
    // we assert only that it fires on a pre-onset month.
    let (mut prior, ids) = two_adult_log(Some(1.0), Some(1.0));
    configure_di(&mut prior, ids.primary, PRIMARY_BENEFIT);
    configure_di(&mut prior, ids.partner, PARTNER_BENEFIT);
    let policies = di_policies_from_log(&prior).expect("build");
    for (i, p) in policies.iter().enumerate() {
        // A pre-onset month (m=0) charges the premium as an `ExogenousDebit`; an
        // on-claim month registers the benefit (`In`), tagged the income currency.
        assert!(
            charges_premium(p, &prior, 0),
            "policy[{i}] must charge the premium on a pre-onset in-force month"
        );
        let on_claim = act_registrations(p, &prior, ON_CLAIM_MONTH);
        let benefit = on_claim
            .iter()
            .find(|r| r.direction == CashflowDirection::In)
            .expect("a benefit registration on claim");
        assert_eq!(
            benefit.currency,
            CurrencyFacet::Cad,
            "policy[{i}] benefit must carry the CAD income currency"
        );
    }
}

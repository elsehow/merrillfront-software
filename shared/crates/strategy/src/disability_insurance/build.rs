//! Construction of the [`DisabilityInsurancePolicy`] components from the plan
//! log's CONFIGURED products (ADR 0070; supersedes the b4su BO-params /
//! endogenous-pricing builder + the 5h34 per-fraction dims).
//!
//! One own-occ IDI policy per `CashflowEvent::DisabilityInsuranceConfigured`
//! event in the plan log — each emitted by the plan-loader from a per-owner
//! `household.yaml` `disability_insurance:` block (premium + benefit + terms,
//! all vendored, NOT derived). The single config-driven builder
//! ([`di_policies_from_log`]) returns the per-owner `Vec` every
//! `{Tpaw,Spaw}WithDisabilityInsurance` composition wears; an EMPTY `Vec` (no
//! configured owners) is byte-identical to the bare base. DI is engaged by
//! selecting the `…WithDisabilityInsurance` variant (an on/off intervention),
//! not by a BO coverage dim — there are no `di.*` search axes.
//!
//! Sources the inputs the strategy `from_params(plan, prefs)` signature does not
//! pass directly, all FROM THE LOG:
//! - **product**: the configured premium / benefit / EP / benefit-end age /
//!   own-occ / taxability / currency on each event.
//! - **insured**: the event's tagged `member`.
//! - **dob**: looked up from the household projection (for the benefit-end-age
//!   cap). The insured's salary stream (the onset/recovery signal) is discovered
//!   later in `init_path`, not here.

use cashflow::event::CashflowEvent;
use events::EventLog;
use sim::HouseholdSnapshot;
use sim::horizon::horizon_from_log;
use sim::optimizable::StrategyConstructionError;

use super::policy::DisabilityInsurancePolicy;
use super::product::DiTerms;

/// Build the per-owner DI components for a composition from the plan log's
/// configured products (ADR 0070). One `DisabilityInsurancePolicy` per
/// `CashflowEvent::DisabilityInsuranceConfigured` event, in log order (stable —
/// the plan-loader emits them in `BTreeMap` owner order). An owner is SKIPPED
/// (no policy) only in the degenerate case that its tagged member lacks a dob in
/// the household projection. An empty `Vec` (no configured owners) ⇒
/// byte-identical to the bare base.
pub fn di_policies_from_log(
    plan: &EventLog,
) -> Result<Vec<DisabilityInsurancePolicy>, StrategyConstructionError> {
    di_policies_from_log_diag(plan, 1.0, false)
}

/// Diagnostic variant of [`di_policies_from_log`] (vgthrv): the same configured
/// products with the cash amounts transformed — `monthly_premium` multiplied by
/// `premium_scale`, and the benefit zeroed when `zero_benefit`. All TERMS
/// (elimination, benefit-end age, currency, owner set) are untouched, so the
/// component's per-turn control flow is the production policy's; only the
/// dollar magnitudes move. `(1.0, false)` IS production.
///
/// Built for the vgthrv dose-response decomposition of the DI no-claim wealth
/// anomaly: premium_scale ∈ {0, ε, 1, 10} with the benefit zeroed isolates the
/// premium-debit channel from the wrapper/seam and from benefit cash. NOTE the
/// policy's emission gates (`premium > 0`, `benefit > 0`): a `0.0` scale means
/// the component emits NO actions at all — wrapper-presence only.
pub fn di_policies_from_log_diag(
    plan: &EventLog,
    premium_scale: f64,
    zero_benefit: bool,
) -> Result<Vec<DisabilityInsurancePolicy>, StrategyConstructionError> {
    let horizon = horizon_from_log(plan);
    let start_at = horizon.start_at;

    let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
        StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
    })?;

    let mut policies = Vec::new();
    for env in plan.iter() {
        if env.variant != "CashflowEvent::DisabilityInsuranceConfigured" {
            continue;
        }
        let Ok(CashflowEvent::DisabilityInsuranceConfigured {
            member,
            monthly_premium,
            monthly_benefit,
            elimination_months,
            benefit_to_age,
            own_occ,
            benefit_taxable,
            currency,
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        // No dob → cannot anchor the benefit-end-age cap; skip (degenerate).
        let Some(insured_dob) = household.dob_of(member) else {
            continue;
        };
        let terms = DiTerms {
            monthly_benefit: if zero_benefit {
                0.0
            } else {
                monthly_benefit.to_f64_lossy()
            },
            elimination_months,
            benefit_to_age,
            own_occ,
            benefit_taxable,
        };
        let premium = monthly_premium.to_f64_lossy() * premium_scale;
        policies.push(DisabilityInsurancePolicy::new(
            member,
            insured_dob,
            terms,
            premium,
            start_at,
            currency,
        ));
    }
    Ok(policies)
}

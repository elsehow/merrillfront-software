//! `DisabilitySampler` — multi-state morbidity hazard, pre-drawn per member
//! and wired into the joint Monte Carlo.
//!
//! ## Why this is unlike mortality
//!
//! Mortality (see [`crate::mortality`]) is **absorbing**: one sealed
//! death-month per member, after which nothing happens. Disability is
//! **multi-state**: healthy → disabled → {recovered → healthy | dead}.
//! Most disability claims terminate by *recovery*, so the episode
//! **duration** is the key random variable, and a recovered member returns
//! to earning. A single onset rate cannot represent this — the SOA/CIA
//! termination studies split terminations into *recovery* vs *death* by
//! claim duration precisely because that split **is** the duration
//! distribution.
//!
//! ## Sealed-calendar pre-draw (mirrors mortality)
//!
//! Per ADR 0059, `init_path` PRE-DRAWS each living member's disability
//! episode(s) — onset month, duration, recovery-vs-death, and the residual
//! income-loss fraction — from the path seed, exactly as
//! [`crate::mortality::MortalitySampler::init_path`] pre-draws death months.
//! The per-turn `sample` is then a cheap calendar lookup: it emits the
//! onset/recovery cashflow events when the turn matches a pre-drawn
//! boundary. This rejects a per-turn 4-state Markov, which would re-derive
//! the closed-form termination table on the fly and burn RNG every turn ×
//! member × path. Determinism is in `(seed, tables, household)`.
//!
//! The PathState is a per-member `Vec<DisabilityEpisode>`: 3.0.0 draws at
//! most ONE episode per member (single-episode model), but the `Vec` leaves
//! room for recurrence without a PathState change.
//!
//! ## Events emitted (reuses the existing cashflow family)
//!
//! - **Onset** → [`CashflowEvent::RecurringIncomeModified`] with
//!   `PercentIncrease(-residual_loss_fraction)` on the member's *salary*
//!   stream (partial loss falls out for free — a 60%-loss episode multiplies
//!   the stream by 0.4), PLUS a [`CashflowEvent::RecurringExpenseStarted`]
//!   for care, marked [`CategoryFacet::Essential`] so it hits the
//!   essential-CVaR objective. The care is due from the next month: a
//!   month's events come after its spending, which was decided and paid
//!   before the onset.
//! - **Recovery** → restore the salary to its pre-disability amount (an
//!   `AmountSet` back to the recorded pre-loss amount) and
//!   [`CashflowEvent::RecurringExpenseStopped`] the care stream from the
//!   next month (the recovery month's care was due at its opening).
//! - **Offset** → CPP-D as a flat-rate [`CashflowEvent::RecurringIncomeStarted`]
//!   on SEVERE (high-residual-loss) episodes, ending at age 65 (or recovery /
//!   episode end, whichever is first). The BC PWD asset-tested benefit is not
//!   included in this offset implementation (note + skip).
//!
//! ## Death coupling (ADR 0059 §Death-coupling)
//!
//! Disability fires BEFORE mortality in [`crate::joint_mc::JointMCSamplerChain`].
//! On a death-terminating episode the disability pre-draw publishes its
//! `disabled_death_month` (and the disabled *intervals*) into a SHARED
//! [`DisabilityMortalityCoupling`] that the chain threads into mortality's
//! `init_path`. Mortality then (a) elevates its monthly q_x while the member
//! is disabled (disabled-life hazard ratio), and (b) seals the member's death
//! at `min(natural_death_month, disabled_death_month)`. `MortalitySampler`
//! remains the SOLE emitter of the canonical `MemberDeceased` event, so
//! `wealth_at_death` semantics and the "exactly one `MemberDeceased` per
//! member" invariant are preserved. `DisabilitySampler` NEVER emits
//! `MemberDeceased`.
//!
//! Data files: `crates/sim/data/disability/*.toml` (data bead `6pc9`); see
//! that directory's `PROVENANCE.md`. The only judgment constant in this
//! module is the residual-loss mixture (see [`ResidualLossMixture`]), flagged
//! in-code as a calibration input, NOT dressed up as a sourced rate.

use crate::income_seam::{SalaryStream, member_salary_streams};
use crate::sampler::Sampler;
use crate::view::SimView;
use cashflow::event::{CashflowEvent, Period, RecurringChange, StopReason};
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use cashflow::schedule::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use events::{EventEnvelope, SamplerId};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// `category` string on the [`CashflowEvent::RecurringExpenseStarted`] care
/// expense emitted at every disability ONSET. The care emission is
/// unconditional (unlike the salary `Modified`, which is gated on an active
/// salary), so this category is the per-path "a disability episode onset
/// happened" marker in the completed log.
pub const DISABILITY_CARE_CATEGORY: &str = "disability_care";

// =====================================================================
// Errors
// =====================================================================

#[derive(Debug, thiserror::Error)]
pub enum DisabilityError {
    #[error("io error loading disability data: {0}")]
    Io(String),
    #[error("parse error loading disability data: {0}")]
    ParseToml(String),
    /// Physically-invalid disability data caught at load time (a negative
    /// hazard, a mixture whose weights don't sum to ~1, an out-of-[0,1]
    /// loss fraction). Fails loudly at the data seam rather than silently
    /// poisoning the pre-draw.
    #[error("invalid disability data: {0}")]
    InvalidData(String),
}

impl From<crate::data_load::DataLoadError> for DisabilityError {
    fn from(e: crate::data_load::DataLoadError) -> Self {
        match e {
            crate::data_load::DataLoadError::Io(s) => DisabilityError::Io(s),
            crate::data_load::DataLoadError::ParseToml(s) => DisabilityError::ParseToml(s),
        }
    }
}

// =====================================================================
// 1. Incidence (healthy → disabled onset hazard)
// =====================================================================

/// Onset-hazard data deserialized from `incidence.toml`.
///
/// The full age × sex × occupation incidence GRID is proprietary (see the
/// TOML header + `PROVENANCE.md`); what is vendored and verified is the
/// SSA *sanity bound* on annual onset of severe (work-preventing)
/// disability (`per_1000_insured_low`/`high`) plus the occupation-class
/// structure. This module builds its per-member onset hazard from the
/// bound's low end (a top-band white-collar member sits at/below the low
/// end), scaled by the member's `incidence_multiplier` knob. The bound
/// must bracket whatever annual hazard the sampler uses — checked in
/// calibration tests.
#[derive(Debug, Clone)]
pub struct IncidenceTable {
    /// SSA annual-onset bound `[low, high]` as a fraction (e.g.
    /// `[0.0047, 0.0064]`). The verified bracket for a general worker's
    /// severe-disability onset hazard.
    pub annual_bound: [f64; 2],
    /// Planning default `incidence_multiplier` for a top-band (5A/6A)
    /// member, read from the TOML (`0.7`; judgment, not sourced — see the
    /// TOML). The sampler applies a per-member multiplier on top of the
    /// bound's low end; this is its default value.
    pub top_band_multiplier_default: f64,
}

/// Intermediate deserialization shape for `incidence.toml`. Only the
/// fields the sampler reads are pulled; the rich provenance keys are
/// ignored by serde.
#[derive(Debug, Deserialize)]
struct IncidenceDoc {
    bounds: IncidenceBoundsDoc,
    occupation_class: OccupationClassDoc,
}

#[derive(Debug, Deserialize)]
struct IncidenceBoundsDoc {
    ssdi_incidence_rate: SsdiRateDoc,
}

#[derive(Debug, Deserialize)]
struct SsdiRateDoc {
    /// `[low, high]` annual onset fraction. Verified verbatim from SSA.
    as_annual_fraction: [f64; 2],
}

#[derive(Debug, Deserialize)]
struct OccupationClassDoc {
    incidence_multiplier_default: f64,
}

impl IncidenceTable {
    pub fn load_from_file(path: &Path) -> Result<Self, DisabilityError> {
        let doc: IncidenceDoc = crate::data_load::load_toml(path)?;
        let table = IncidenceTable {
            annual_bound: doc.bounds.ssdi_incidence_rate.as_annual_fraction,
            top_band_multiplier_default: doc.occupation_class.incidence_multiplier_default,
        };
        table.validate()?;
        Ok(table)
    }

    fn validate(&self) -> Result<(), DisabilityError> {
        let [lo, hi] = self.annual_bound;
        if !(lo.is_finite() && hi.is_finite()) || lo < 0.0 || hi < lo || hi >= 1.0 {
            return Err(DisabilityError::InvalidData(format!(
                "incidence annual_bound [{lo}, {hi}] must be finite, 0 <= lo <= hi < 1"
            )));
        }
        let m = self.top_band_multiplier_default;
        if !m.is_finite() || m < 0.0 {
            return Err(DisabilityError::InvalidData(format!(
                "incidence top_band_multiplier_default {m} must be finite and >= 0"
            )));
        }
        Ok(())
    }

    /// Annual onset hazard for a member with occupation-class multiplier
    /// `incidence_multiplier`. Anchored at the SSA bound's LOW end (a
    /// top-band white-collar member sits at/below the general worker's
    /// severe-onset rate — see `incidence.toml` `modeling_note`), scaled by
    /// the per-member knob. Clamped into the verified `[low, high]` band so
    /// no multiplier choice can drive the hazard outside the sourced
    /// bracket.
    pub fn annual_onset_hazard(&self, incidence_multiplier: f64) -> f64 {
        let [lo, hi] = self.annual_bound;
        (lo * incidence_multiplier).clamp(0.0, hi)
    }

    /// Monthly onset hazard from the annual via the standard
    /// `q_m = 1 - (1 - q_a)^(1/12)` conversion (same form mortality uses).
    pub fn monthly_onset_hazard(&self, incidence_multiplier: f64) -> f64 {
        let q_a = self.annual_onset_hazard(incidence_multiplier);
        1.0 - (1.0 - q_a).powf(1.0 / 12.0)
    }
}

// =====================================================================
// 2. Termination (disabled → {recovered | dead}) — the duration spine
// =====================================================================

/// One transcribed `(recovery, death)` monthly-hazard pair at a given
/// claim-duration month.
#[derive(Debug, Clone, Copy)]
pub struct TerminationPoint {
    pub duration_month: u32,
    pub recovery: f64,
    pub death: f64,
}

/// Termination data deserialized from `termination.toml`: the representative
/// GLTD Mental & Nervous (male, age-at-disability 42) series, which carries
/// both empirical facts (front-loaded recovery; rising death hazard). This
/// is the most planning-relevant cell for a knowledge worker (cognitive /
/// mental-health is the dominant white-collar disability driver). Monthly
/// recovery + death hazards are read off this series, piecewise-constant
/// between the transcribed duration points (the source tabulates at
/// selected durations).
#[derive(Debug, Clone)]
pub struct TerminationTable {
    /// Ascending by `duration_month`. The competing recovery/death monthly
    /// hazards.
    pub series: Vec<TerminationPoint>,
    /// The own-occ → any-occ structural inflection (≈24 months). Not a
    /// smooth curve there; see `termination.toml` `[change_in_definition]`.
    pub own_occ_to_any_occ_month: u32,
}

/// Intermediate deserialization shape for `termination.toml`.
#[derive(Debug, Deserialize)]
struct TerminationDoc {
    series: TerminationSeriesDoc,
    change_in_definition: ChangeInDefinitionDoc,
}

#[derive(Debug, Deserialize)]
struct TerminationSeriesDoc {
    gltd_mental_nervous_male_age42: GltdSeriesDoc,
}

#[derive(Debug, Deserialize)]
struct GltdSeriesDoc {
    by_duration: BTreeMap<String, RecoveryDeathDoc>,
}

#[derive(Debug, Deserialize)]
struct RecoveryDeathDoc {
    recovery: f64,
    death: f64,
}

#[derive(Debug, Deserialize)]
struct ChangeInDefinitionDoc {
    own_occ_to_any_occ_month: u32,
}

impl TerminationTable {
    /// Independent development observations, never a rescaled actuarial table.
    /// These arbitrary competing hazards exercise recovery and death transitions;
    /// they are unsuitable for household recommendations or calibration claims.
    fn invented_for_development() -> Self {
        Self {
            series: [
                (1, 0.30, 0.001),
                (12, 0.08, 0.002),
                (24, 0.06, 0.003),
                (120, 0.02, 0.004),
                (240, 0.005, 0.005),
            ]
            .into_iter()
            .map(|(duration_month, recovery, death)| TerminationPoint {
                duration_month,
                recovery,
                death,
            })
            .collect(),
            own_occ_to_any_occ_month: 24,
        }
    }

    pub fn load_from_file(path: &Path) -> Result<Self, DisabilityError> {
        let doc: TerminationDoc = crate::data_load::load_toml(path)?;
        let mut series: Vec<TerminationPoint> = doc
            .series
            .gltd_mental_nervous_male_age42
            .by_duration
            .into_iter()
            .map(|(k, v)| {
                let duration_month: u32 = k.parse().map_err(|_| {
                    DisabilityError::ParseToml(format!("duration key {k:?} is not a u32"))
                })?;
                Ok(TerminationPoint {
                    duration_month,
                    recovery: v.recovery,
                    death: v.death,
                })
            })
            .collect::<Result<_, DisabilityError>>()?;
        series.sort_by_key(|p| p.duration_month);
        let table = TerminationTable {
            series,
            own_occ_to_any_occ_month: doc.change_in_definition.own_occ_to_any_occ_month,
        };
        table.validate()?;
        Ok(table)
    }

    fn validate(&self) -> Result<(), DisabilityError> {
        if self.series.is_empty() {
            return Err(DisabilityError::InvalidData(
                "termination series is empty".into(),
            ));
        }
        for p in &self.series {
            if !(p.recovery.is_finite() && p.death.is_finite())
                || p.recovery < 0.0
                || p.death < 0.0
                || p.recovery + p.death > 1.0
            {
                return Err(DisabilityError::InvalidData(format!(
                    "termination point month {} has invalid hazards recovery={} death={} \
                     (each >= 0, sum <= 1)",
                    p.duration_month, p.recovery, p.death
                )));
            }
        }
        Ok(())
    }

    /// Piecewise-constant `(recovery, death)` monthly hazards at claim
    /// duration `month` (1-indexed from onset). Uses the last transcribed
    /// point whose `duration_month <= month` (the source tabulates the
    /// hazard that holds from that duration forward); before the first
    /// point, uses the first point.
    pub fn hazards_at_duration(&self, month: u32) -> (f64, f64) {
        // series is non-empty (validated) and sorted ascending.
        let mut chosen = &self.series[0];
        for p in &self.series {
            if p.duration_month <= month {
                chosen = p;
            } else {
                break;
            }
        }
        (chosen.recovery, chosen.death)
    }
}

// =====================================================================
// 3. CPP-D statutory offset
// =====================================================================

/// CPP-D statutory benefit params deserialized from `cpp_d_2026.toml`.
/// Only the planning-relevant figures are pulled; the rich provenance keys
/// are ignored. The caller determines which configured benefit applies.
#[derive(Debug, Clone)]
pub struct CppDisability {
    pub flat_rate_monthly: f64,
    pub max_monthly: f64,
    pub conversion_age: u32,
}

#[derive(Debug, Deserialize)]
struct CppDDoc {
    benefit: CppDBenefitDoc,
    conversion_at_65: CppDConversionDoc,
}

#[derive(Debug, Deserialize)]
struct CppDBenefitDoc {
    flat_rate_monthly: f64,
    max_monthly: f64,
}

#[derive(Debug, Deserialize)]
struct CppDConversionDoc {
    age: u32,
}

impl CppDisability {
    pub fn load_from_file(path: &Path) -> Result<Self, DisabilityError> {
        let doc: CppDDoc = crate::data_load::load_toml(path)?;
        let cpp = CppDisability {
            flat_rate_monthly: doc.benefit.flat_rate_monthly,
            max_monthly: doc.benefit.max_monthly,
            conversion_age: doc.conversion_at_65.age,
        };
        let cpp_ok = cpp.flat_rate_monthly.is_finite()
            && cpp.flat_rate_monthly >= 0.0
            && cpp.max_monthly.is_finite()
            && cpp.max_monthly >= cpp.flat_rate_monthly;
        if !cpp_ok {
            return Err(DisabilityError::InvalidData(format!(
                "cpp-d flat_rate {} / max {} invalid (finite, 0 <= flat <= max)",
                cpp.flat_rate_monthly, cpp.max_monthly
            )));
        }
        Ok(cpp)
    }
}

// =====================================================================
// 4. Disabled-life mortality hazard ratios (death-coupling overlay)
// =====================================================================

/// Disabled-life mortality elevation deserialized from
/// `disabled_life_mortality.toml`. A multiplier on the base-table q_x for a
/// member WHILE disabled, capturing the documented excess mortality of
/// disabled lives.
///
/// Two anchors, chosen by episode severity:
///  - `all_cause_hr` (2.24) — broad disability meta-analysis; mild/partial.
///  - pensioner HRs (M 3.43 / F 2.78), age-graded `male_youngest_hr` 7.82 →
///    `male_oldest_hr` 2.51 — severe (CPP-D-qualifying) episodes; the
///    relative penalty is larger for younger onset.
///
/// Which anchor + how to grade is a modeling *selection rule* (flagged in
/// the TOML); the HRs and the gradient themselves ARE sourced.
#[derive(Debug, Clone)]
pub struct DisabledLifeMortality {
    pub all_cause_hr: f64,
    pub pensioner_male_hr: f64,
    pub pensioner_female_hr: f64,
    /// Age-at-onset gradient endpoints (male; women parallel, same inverse
    /// direction): HR at the youngest / oldest working-age onset.
    pub age_youngest_hr: f64,
    pub age_oldest_hr: f64,
}

#[derive(Debug, Deserialize)]
struct DisabledLifeMortalityDoc {
    all_cause_hr: AllCauseHrDoc,
    pensioner_hr: PensionerHrDoc,
}

#[derive(Debug, Deserialize)]
struct AllCauseHrDoc {
    value: f64,
}

#[derive(Debug, Deserialize)]
struct PensionerHrDoc {
    male_value: f64,
    female_value: f64,
    age_gradient: PensionerAgeGradientDoc,
}

#[derive(Debug, Deserialize)]
struct PensionerAgeGradientDoc {
    male_youngest_hr: f64,
    male_oldest_hr: f64,
}

impl DisabledLifeMortality {
    pub fn load_from_file(path: &Path) -> Result<Self, DisabilityError> {
        let doc: DisabledLifeMortalityDoc = crate::data_load::load_toml(path)?;
        let dlm = DisabledLifeMortality {
            all_cause_hr: doc.all_cause_hr.value,
            pensioner_male_hr: doc.pensioner_hr.male_value,
            pensioner_female_hr: doc.pensioner_hr.female_value,
            age_youngest_hr: doc.pensioner_hr.age_gradient.male_youngest_hr,
            age_oldest_hr: doc.pensioner_hr.age_gradient.male_oldest_hr,
        };
        dlm.validate()?;
        Ok(dlm)
    }

    fn validate(&self) -> Result<(), DisabilityError> {
        for (name, v) in [
            ("all_cause_hr", self.all_cause_hr),
            ("pensioner_male_hr", self.pensioner_male_hr),
            ("pensioner_female_hr", self.pensioner_female_hr),
            ("age_youngest_hr", self.age_youngest_hr),
            ("age_oldest_hr", self.age_oldest_hr),
        ] {
            if !v.is_finite() || v < 1.0 {
                return Err(DisabilityError::InvalidData(format!(
                    "disabled-life HR {name} = {v} must be finite and >= 1.0 (an elevation)"
                )));
            }
        }
        Ok(())
    }

    /// Hazard-ratio multiplier on base-table q_x for a member of `sex`,
    /// disabled with onset at `age_at_onset`, severity `severe`.
    ///
    /// Selection rule (the judgment piece, documented in the TOML's
    /// MODELING GUIDANCE block; the HRs themselves are sourced):
    ///  - mild / partial / own-occ episode → broad `all_cause_hr` (2.24);
    ///  - severe / CPP-D-qualifying episode → pensioner HR, age-graded by
    ///    age at onset (interpolate youngest→oldest across the working-age
    ///    span 30..65, capped at the cohort average for older onsets).
    pub fn hazard_ratio(&self, sex: Sex, age_at_onset: u32, severe: bool) -> f64 {
        if !severe {
            return self.all_cause_hr;
        }
        // Severe: age-grade the male endpoints (women parallel; we scale the
        // gradient to the female cohort average so the female curve sits
        // proportionally lower). Working-age span 30..=65.
        let cohort = match sex {
            Sex::Male => self.pensioner_male_hr,
            Sex::Female => self.pensioner_female_hr,
        };
        const SPAN_LO: u32 = 30;
        const SPAN_HI: u32 = 65;
        let graded_male = if age_at_onset <= SPAN_LO {
            self.age_youngest_hr
        } else if age_at_onset >= SPAN_HI {
            self.age_oldest_hr
        } else {
            let t = (age_at_onset - SPAN_LO) as f64 / (SPAN_HI - SPAN_LO) as f64;
            self.age_youngest_hr + (self.age_oldest_hr - self.age_youngest_hr) * t
        };
        // Scale the male-gradient shape to this sex's cohort average so the
        // female curve preserves the same inverse age dependence at a lower
        // level. (male graded / male cohort) * sex cohort.
        let shape = graded_male / self.pensioner_male_hr;
        (shape * cohort).max(1.0)
    }
}

// =====================================================================
// 5. Residual-loss mixture — THE flagged calibration judgment input
// =====================================================================

/// Occupation-conditioned distribution of the income loss GIVEN a
/// disability episode (`earnings_loss_given_disabled`). NOT binary: residual
/// / partial loss is the actuarial encoding of "depends on the disability"
/// (residual DI benefits pay proportional to income lost).
///
/// # ⚠️ CALIBRATION JUDGMENT INPUT — NOT A SOURCED RATE ⚠️
///
/// The mixture **weights** below are a JUDGMENT calibration input, flagged
/// per the bead (`34ie`) and ADR 0059. They are NOT a vendored actuarial
/// constant. They are derived from two sourced ingredients plus a modeling
/// choice:
///
/// 1. **The vendored SOA GLTD diagnosis mix + termination shape**
///    (`termination.toml`): cognitive / mental-nervous is the dominant
///    white-collar driver, recovery is strongly front-loaded, and a minority
///    of claims become long-duration "any-occ" severe (the sicker tail that
///    skews toward death). This motivates a three-bucket shape:
///    partial-work-through (small loss), substantial (mid), near-total
///    (severe / cognitive).
/// 2. **The "resilient" occupation assumption** represents remote-capable
///    cognitive work. Most of its mass sits on SMALL/PARTIAL loss
///    (work-through), with a thin tail on near-total for the
///    cognitive/severe case.
///
/// The **partition of probability mass across the three buckets** is the
/// judgment. These are model assumptions, not observed household facts. Tune per member /
/// per household; do NOT cite as a sourced figure.
///
/// Default (resilient cognitive white-collar):
///   - 0.55 → partial loss, drawn around 0.25 (work-through; residual DI
///     ≥20%-loss floor is comfortably cleared but a large share of income is
///     retained)
///   - 0.35 → substantial loss, around 0.55
///   - 0.10 → near-total loss, around 0.90 (severe cognitive / any-occ tail)
///
/// The mean residual loss under this default is
/// `0.55·0.25 + 0.35·0.55 + 0.10·0.90 = 0.42` — i.e. on average a disabled
/// resilient member keeps ~58% of earnings, consistent with own-occ →
/// partial-residual outcomes for knowledge workers.
#[derive(Debug, Clone)]
pub struct ResidualLossMixture {
    /// Each `(weight, loss_center)` — weight is the bucket probability,
    /// `loss_center` the representative residual-loss fraction drawn when the
    /// bucket is selected. Weights sum to ~1 (validated).
    pub buckets: Vec<(f64, f64)>,
    /// A bucket counts as a SEVERE (CPP-D-qualifying, near-total) episode
    /// when its drawn loss is at or above this threshold. Gate for CPP-D
    /// eligibility + the pensioner-HR mortality anchor.
    pub severe_loss_threshold: f64,
}

impl ResidualLossMixture {
    /// The flagged default for a resilient cognitive white-collar member.
    /// See the struct docs for the GLTD grounding + the explicit weights.
    /// FLAGGED: the weights are a calibration judgment, not a sourced rate.
    pub fn resilient_white_collar_default() -> Self {
        // ⚠️ JUDGMENT WEIGHTS (flagged) — grounded in the SOA GLTD diagnosis
        // mix + resilient occupation shape; see struct docs. NOT a vendored
        // constant; requires model validation.
        let mix = Self {
            buckets: vec![
                (0.55, 0.25), // partial loss — work-through, dominant mass
                (0.35, 0.55), // substantial loss
                (0.10, 0.90), // near-total — severe cognitive / any-occ tail
            ],
            // ≥0.80 residual loss ≈ near-total work incapacity → the
            // "severe & prolonged" CPP-D bar (any-occupation). Judgment gate.
            severe_loss_threshold: 0.80,
        };
        debug_assert!(
            mix.validate().is_ok(),
            "the flagged resilient-white-collar mixture default must be valid"
        );
        mix
    }

    /// Reject a physically-invalid mixture (weights must be non-negative and
    /// sum to 1; centers in `[0,1]`). Public so callers constructing a
    /// CUSTOM mixture (a what-if non-resilient member) can fail loudly
    /// rather than silently drawing garbage; the built-in default is
    /// debug-asserted valid at construction.
    pub fn validate(&self) -> Result<(), DisabilityError> {
        if self.buckets.is_empty() {
            return Err(DisabilityError::InvalidData(
                "residual-loss mixture has no buckets".into(),
            ));
        }
        let mut total = 0.0;
        for (w, c) in &self.buckets {
            if !(w.is_finite() && *w >= 0.0) {
                return Err(DisabilityError::InvalidData(format!(
                    "residual-loss bucket weight {w} must be finite and >= 0"
                )));
            }
            if !(c.is_finite() && *c >= 0.0 && *c <= 1.0) {
                return Err(DisabilityError::InvalidData(format!(
                    "residual-loss bucket center {c} must be in [0, 1]"
                )));
            }
            total += w;
        }
        if (total - 1.0).abs() > 1e-6 {
            return Err(DisabilityError::InvalidData(format!(
                "residual-loss mixture weights sum to {total}, must sum to 1.0"
            )));
        }
        Ok(())
    }

    /// Draw a residual-loss fraction from `u ∈ [0, 1)`. Selects a bucket by
    /// cumulative weight and returns that bucket's `loss_center`. (3.0.0
    /// uses the representative center per bucket; widening into a continuous
    /// within-bucket spread is a later fidelity upgrade and would not change
    /// the sealed-calendar contract.)
    pub fn draw(&self, u: f64) -> f64 {
        let mut cum = 0.0;
        for (w, c) in &self.buckets {
            cum += w;
            if u < cum {
                return *c;
            }
        }
        // FP guard: u ~ 1.0 falls through — return the last bucket center.
        self.buckets.last().map(|(_, c)| *c).unwrap_or(0.0)
    }
}

// =====================================================================
// 6. Per-member occupation knobs
// =====================================================================

/// Per-member occupation-conditioned disability knobs. The two knobs the
/// bead specifies: an `incidence_multiplier` (vs a white-collar base) and an
/// `earnings_loss_given_disabled` distribution (the [`ResidualLossMixture`]).
///
/// The resilient default assumes cognitive white-collar work; it is a model
/// assumption, not an inference about the supplied household. The age curve
/// comes from the selected incidence inputs; callers can override each member.
#[derive(Debug, Clone)]
pub struct MemberOccupation {
    /// Multiplier on the SSA bound's low end. < 1.0 for a top-band
    /// (5A/6A) member. Default = the TOML's `incidence_multiplier_default`.
    pub incidence_multiplier: f64,
    /// The income-loss-given-disabled distribution.
    pub residual_loss: ResidualLossMixture,
}

impl MemberOccupation {
    /// The resilient cognitive white-collar profile (both household adults).
    /// `incidence_multiplier` comes from the vendored incidence default;
    /// the residual mixture is the flagged resilient default.
    pub fn resilient_white_collar(incidence_multiplier: f64) -> Self {
        Self {
            incidence_multiplier,
            residual_loss: ResidualLossMixture::resilient_white_collar_default(),
        }
    }
}

// =====================================================================
// 7. Loaded data bundle
// =====================================================================

/// The four vendored disability tables, loaded together. Mirrors
/// `MortalityTable`'s role as the sampler's data dependency.
#[derive(Debug, Clone)]
pub struct DisabilityData {
    pub incidence: IncidenceTable,
    pub termination: TerminationTable,
    pub cpp_d: CppDisability,
    pub disabled_mortality: DisabledLifeMortality,
}

impl DisabilityData {
    /// Load all four tables from a `disability/` data directory.
    pub fn load_from_dir(dir: &Path) -> Result<Self, DisabilityError> {
        Ok(Self {
            incidence: IncidenceTable::load_from_file(&dir.join("incidence.toml"))?,
            termination: if market::SYNTHETIC_DATA {
                TerminationTable::invented_for_development()
            } else {
                TerminationTable::load_from_file(&dir.join("termination.toml"))?
            },
            cpp_d: CppDisability::load_from_file(&dir.join("cpp_d_2026.toml"))?,
            disabled_mortality: DisabledLifeMortality::load_from_file(
                &dir.join("disabled_life_mortality.toml"),
            )?,
        })
    }

    /// Default canonical path to the vendored disability data directory
    /// (`crates/sim/data/disability/`).
    ///
    /// Resolution precedence (mirrors
    /// [`crate::mortality::MortalitySampler::default_table_path`]):
    /// 1. `MERRILLFRONT_DISABILITY_DIR` environment variable (absolute path).
    /// 2. `MERRILLFRONT_APP_ROOT` — explicitly selected installed resources.
    pub fn default_dir() -> Result<PathBuf, DisabilityError> {
        Ok(crate::data_load::resolve_default_data_path(
            "MERRILLFRONT_DISABILITY_DIR",
            "crates/sim/data/disability",
            "disability dir",
        )?)
    }

    pub fn load_default() -> Result<Self, DisabilityError> {
        Self::load_from_dir(&Self::default_dir()?)
    }
}

// =====================================================================
// 8. PathState — pre-drawn episodes (ADR 0059)
// =====================================================================

/// One pre-drawn disability episode (sealed at `init_path`). Months are
/// zero-based offsets from the horizon start, matching mortality's
/// `death_month_offset`.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct DisabilityEpisode {
    /// Month-offset of onset (healthy → disabled).
    pub onset_month: u32,
    /// Episode length in months. The episode terminates at
    /// `onset_month + duration_months` (by recovery OR death).
    pub duration_months: u32,
    /// Whether this episode terminates in DEATH (vs recovery). On `true`,
    /// the disabled-death month (`onset_month + duration_months`) is
    /// published into the [`DisabilityMortalityCoupling`] so mortality seals
    /// the canonical death there (if earlier than the natural draw).
    pub terminates_in_death: bool,
    /// Fraction of earnings lost while disabled, in `[0, 1]`. Drawn from the
    /// member's [`ResidualLossMixture`]. `0.6` ⇒ salary multiplied by 0.4.
    pub residual_loss_fraction: f64,
    /// Age (years) at onset — used for the disabled-life mortality HR
    /// age-grading in the coupling.
    pub age_at_onset: u32,
    /// Member sex — used for the HR anchor in the coupling.
    pub sex: Sex,
}

impl DisabilityEpisode {
    /// Month-offset at which the episode ends (recovery or death).
    pub fn end_month(&self) -> u32 {
        self.onset_month + self.duration_months
    }

    /// Is this a SEVERE episode (near-total loss at/above the mixture's
    /// severe threshold)? Gates CPP-D eligibility + the pensioner mortality
    /// anchor.
    pub fn is_severe(&self, severe_loss_threshold: f64) -> bool {
        self.residual_loss_fraction >= severe_loss_threshold
    }
}

/// Per-path disability state. Sealed at `init_path`.
///
/// `salary_recurring_by_member` is discovered by walking the prior log's
/// `RecurringIncomeStarted` events at `init_path` — the seam the unemployment
/// sampler (`nvf`, sibling) will reuse: both reduce a member's income stream
/// and need to find its `RecurringId`. The discovery helper
/// [`member_salary_streams`] is deliberately generic (it does not mention
/// disability) so `nvf` can call it.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct DisabilityPathState {
    /// Pre-drawn episodes per member (3.0.0: 0 or 1 each; `Vec` for future
    /// recurrence).
    pub episodes_by_member: BTreeMap<MemberId, Vec<DisabilityEpisode>>,
    /// The member's salary stream id + the pre-disability monthly amount,
    /// so onset can reduce it and recovery can restore the exact amount.
    pub salary_by_member: BTreeMap<MemberId, SalaryStream>,
    /// The care-expense stream id emitted at onset, keyed by member, tagged
    /// with the onset month so recovery stops the right stream. Populated by
    /// `sample` at onset; read at recovery. (Per-turn mutable scratch, the
    /// one piece of state that's written during `sample` rather than sealed
    /// at `init_path` — it records the deterministic `RecurringId` the onset
    /// turn minted so the recovery turn can reference it.)
    pub care_stream_by_member: BTreeMap<MemberId, (RecurringId, u32)>,
    /// The CPP-D offset stream id emitted at SEVERE onset, keyed by member,
    /// tagged with the onset month so recovery stops the right stream. Same
    /// per-turn-scratch role as `care_stream_by_member`: the onset turn emits
    /// the CPP-D `RecurringIncomeStarted` with `end` capped ONLY at the
    /// statutory pre-age-65 month (clairvoyance-free — the forward stream
    /// encodes no future recovery date), and the recovery turn fires a
    /// `RecurringIncomeStopped` on-schedule (merrillfront-j8m4).
    pub cpp_d_stream_by_member: BTreeMap<MemberId, (RecurringId, u32)>,
}

// [`SalaryStream`] + [`member_salary_streams`] were relocated to the shared
// `crate::income_seam` module (bead `nvf`) so the disability and unemployment
// samplers share one copy. Both are re-imported at the top of this file.

// =====================================================================
// 9. Death-coupling shared state (ADR 0059 + ADR 0052)
// =====================================================================

/// SHARED death-coupling state published by the disability pre-draw and
/// consumed by mortality's pre-draw. This is the mechanism by which
/// disability influences mortality WITHOUT either sampler emitting a
/// duplicate `MemberDeceased`.
///
/// Built once per path by [`DisabilitySampler::init_coupling`] (called by
/// the chain BEFORE mortality's `init_path`), then handed to
/// [`crate::mortality::MortalitySampler::init_path_with_disability`].
///
/// Two channels per member:
///  - `disabled_death_month_by_member` — for a death-terminating episode,
///    the month-offset the disability model says the member dies. Mortality
///    seals the member's death at `min(natural_draw, this)`.
///  - `disabled_intervals_by_member` — the `[onset, end)` month-offset
///    intervals during which the member is disabled, each tagged with the
///    HR multiplier to apply to base q_x while inside it. Mortality elevates
///    its monthly hazard inside these intervals.
#[derive(Debug, Clone, Default)]
pub struct DisabilityMortalityCoupling {
    pub disabled_death_month_by_member: BTreeMap<MemberId, u32>,
    pub disabled_intervals_by_member: BTreeMap<MemberId, Vec<DisabledInterval>>,
}

/// A `[start_month, end_month)` interval during which a member is disabled,
/// with the q_x hazard-ratio multiplier to apply while inside it.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DisabledInterval {
    pub start_month: u32,
    pub end_month: u32,
    pub hazard_ratio: f64,
}

impl DisabilityMortalityCoupling {
    /// q_x multiplier for `member` at `month_offset`: the hazard ratio of
    /// the disabled interval containing the month, or `1.0` if the member is
    /// healthy then. Intervals never overlap (single-episode model), so the
    /// first containing interval wins.
    pub fn q_mult_at(&self, member: MemberId, month_offset: u32) -> f64 {
        self.disabled_intervals_by_member
            .get(&member)
            .into_iter()
            .flatten()
            .find(|iv| month_offset >= iv.start_month && month_offset < iv.end_month)
            .map(|iv| iv.hazard_ratio)
            .unwrap_or(1.0)
    }

    /// The disability-model death-month cap for `member`, if any episode
    /// terminates in death. Mortality seals death at `min(natural, this)`.
    pub fn death_cap_for(&self, member: MemberId) -> Option<u32> {
        self.disabled_death_month_by_member.get(&member).copied()
    }
}

// Salary-stream discovery (the shared income seam) now lives in
// `crate::income_seam::member_salary_streams` (bead `nvf`), re-imported above.

// =====================================================================
// 11. The sampler
// =====================================================================

/// `DisabilitySampler` — multi-state morbidity hazard. Holds the four
/// vendored data tables + the per-member occupation knobs (default:
/// resilient white-collar for every member). Pre-draws sealed episodes at
/// `init_path`; emits cashflow onset/recovery/offset events per turn.
///
/// Death coupling is orchestrated by the chain via [`Self::init_coupling`]
/// (run before mortality's `init_path`); the sampler itself NEVER emits
/// `MemberDeceased`.
pub struct DisabilitySampler {
    data: DisabilityData,
    sampler_id: SamplerId,
    /// Per-member occupation knobs. Members absent here use
    /// `default_occupation`.
    occupation_by_member: BTreeMap<MemberId, MemberOccupation>,
    default_occupation: MemberOccupation,
}

/// Domain-separation constants for the per-draw seeds inside the disability
/// sampler. Independent golden-ratio-derived odd constants, mixed into the
/// member-loop seed so the onset / duration / residual / termination draws
/// don't alias each other or other samplers' streams.
const ONSET_MIX: u64 = 0xD1B5_4A32_D192_ED03; // √2-derived odd constant
const DURATION_MIX: u64 = 0xCA5A_8259_8A28_9C71;
const RESIDUAL_MIX: u64 = 0x9E37_79B1_85EB_CA87;

impl DisabilitySampler {
    /// Build a sampler from loaded data. Every member defaults to the
    /// resilient white-collar occupation (both household adults are
    /// confirmed resilient cognitive white-collar). The default
    /// `incidence_multiplier` is the vendored `incidence_multiplier_default`
    /// (top-band 5A/6A), so nothing here is a naked constant.
    pub fn new(data: DisabilityData, sampler_id: SamplerId) -> Self {
        let default_occupation =
            MemberOccupation::resilient_white_collar(data.incidence.top_band_multiplier_default);
        Self {
            data,
            sampler_id,
            occupation_by_member: BTreeMap::new(),
            default_occupation,
        }
    }

    /// Build the canonical sampler from the default vendored data directory.
    pub fn load_default(sampler_id: SamplerId) -> Result<Self, DisabilityError> {
        Ok(Self::new(DisabilityData::load_default()?, sampler_id))
    }

    /// Override the default occupation applied to every member without a
    /// per-member entry (config seam). A what-if can disable disability
    /// entirely by passing an occupation with `incidence_multiplier: 0.0`
    /// (zero onset hazard ⇒ no episodes are ever drawn).
    pub fn set_default_occupation(&mut self, occupation: MemberOccupation) {
        self.default_occupation = occupation;
    }

    /// Override one member's occupation knobs (config seam; e.g. a
    /// non-resilient earner in a what-if).
    pub fn with_member_occupation(
        mut self,
        member: MemberId,
        occupation: MemberOccupation,
    ) -> Self {
        self.occupation_by_member.insert(member, occupation);
        self
    }

    fn occupation_for(&self, member: MemberId) -> &MemberOccupation {
        self.occupation_by_member
            .get(&member)
            .unwrap_or(&self.default_occupation)
    }

    /// Borrow the loaded data (for the chain's coupling construction +
    /// tests).
    pub fn data(&self) -> &DisabilityData {
        &self.data
    }

    /// Pre-draw episodes for every living member from the path seed.
    /// Pure given `(view, seed)`. Shared by `Sampler::init_path` and the
    /// chain's [`Self::init_coupling`] so both see identical draws.
    fn predraw_episodes(
        &self,
        view: &SimView,
        seed: u64,
    ) -> BTreeMap<MemberId, Vec<DisabilityEpisode>> {
        use rand::Rng;
        let mut episodes_by_member: BTreeMap<MemberId, Vec<DisabilityEpisode>> = BTreeMap::new();

        let household = view.household();
        let horizon = view.horizon();
        let start_date: Date = horizon.start_at.date();
        let len_months = horizon.len_months();

        // Deterministic member order (canonical `sorted_alive_member_ids`):
        // one RNG per draw-kind, seeded once from domain-mixed `seed`, advanced
        // NATURALLY across the sorted member loop — exactly mortality's
        // single-RNG pattern, generalized to three independent streams so
        // onset/duration/residual don't alias each other.
        let members = household.sorted_alive_member_ids();

        let mut onset_rng = ChaCha8Rng::seed_from_u64(seed ^ ONSET_MIX);
        let mut dur_rng = ChaCha8Rng::seed_from_u64(seed ^ DURATION_MIX);
        let mut res_rng = ChaCha8Rng::seed_from_u64(seed ^ RESIDUAL_MIX);

        for member in members {
            let (sex, start_age) = match (
                household.sex_of(member),
                household.age_at(member, start_date),
            ) {
                (Some(s), Some(a)) => (s, a),
                _ => {
                    episodes_by_member.insert(member, Vec::new());
                    continue;
                }
            };
            let occ = self.occupation_for(member);

            // --- Onset: month-by-month Bernoulli on the monthly onset hazard
            // (mirrors mortality's realized-death pre-draw). 3.0.0: stop at
            // the first onset (single episode). Residual + duration are drawn
            // ONLY on onset, from their own streams, so a member who never
            // onsets consumes only onset-stream draws. ---
            let monthly_onset = self
                .data
                .incidence
                .monthly_onset_hazard(occ.incidence_multiplier);
            let mut episodes = Vec::new();
            for month_offset in 0..len_months {
                let u: f64 = onset_rng.r#gen();
                if u < monthly_onset {
                    // Onset at this month. Draw the residual loss from the
                    // member's mixture, then the duration + recovery-vs-death
                    // by walking the competing termination hazards.
                    let age_at_onset = start_age + month_offset / 12;
                    let residual = occ.residual_loss.draw(res_rng.r#gen());
                    let (duration_months, terminates_in_death) =
                        self.draw_duration_and_termination(&mut dur_rng, len_months - month_offset);
                    episodes.push(DisabilityEpisode {
                        onset_month: month_offset,
                        duration_months,
                        terminates_in_death,
                        residual_loss_fraction: residual,
                        age_at_onset,
                        sex,
                    });
                    break; // single-episode model for 3.0.0
                }
            }
            episodes_by_member.insert(member, episodes);
        }
        episodes_by_member
    }

    /// Walk the competing recovery/death monthly hazards from the
    /// termination table to draw an episode duration + whether it ends in
    /// death. Capped at `max_remaining` months (the horizon tail): an
    /// episode still ongoing at the horizon end is recorded as a recovery at
    /// the cap (it never terminated within the horizon, so it does not
    /// publish a death to mortality).
    fn draw_duration_and_termination(
        &self,
        rng: &mut ChaCha8Rng,
        max_remaining: u32,
    ) -> (u32, bool) {
        use rand::Rng;
        // Duration month 1 is the first full month of the episode.
        for dur in 1..=max_remaining {
            let (rec, dth) = self.data.termination.hazards_at_duration(dur);
            // Two independent competing hazards this month. Draw death
            // first, then recovery, each on its own uniform so the split is
            // the table's split.
            let u_death: f64 = rng.r#gen();
            if u_death < dth {
                return (dur, true);
            }
            let u_rec: f64 = rng.r#gen();
            if u_rec < rec {
                return (dur, false);
            }
        }
        // Still disabled at the horizon end — treat as ongoing (recovery at
        // the cap; no death published).
        (max_remaining, false)
    }

    /// Test-only: draw a single episode's `terminates_in_death` flag from a
    /// seed over `max_remaining` months, exercising the competing
    /// recovery/death termination walk. Used by the calibration integration
    /// test to assert recovery dominates terminations (the SOA/CIA fact)
    /// without reaching the private draw method.
    #[doc(hidden)]
    pub fn draw_episode_terminates_in_death_for_test(&self, seed: u64, max_remaining: u32) -> bool {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let (_dur, dies) = self.draw_duration_and_termination(&mut rng, max_remaining);
        dies
    }

    /// Build the [`DisabilityMortalityCoupling`] for this path: the disabled
    /// intervals (with HR multipliers) + the death caps from any
    /// death-terminating episodes. Called by the chain BEFORE mortality's
    /// `init_path`. Deterministic in `(view, seed)` — re-derives the same
    /// pre-draw `Sampler::init_path` uses.
    pub fn init_coupling(&self, view: &SimView, seed: u64) -> DisabilityMortalityCoupling {
        self.coupling_from_episodes(&self.predraw_episodes(view, seed))
    }

    /// Draw the disability episodes ONCE and derive BOTH the path state and the
    /// mortality coupling from them. The chain (`JointMCSamplerChain::init_path`)
    /// calls this instead of `init_path` + `init_coupling` separately, which
    /// re-ran `predraw_episodes` over the same seed twice. ADR 0052 chose pure
    /// re-derivation; this keeps the identical episodes (byte-identical) while
    /// halving the init-time draw work — and the saving compounds as more
    /// pre-draw samplers join the chain.
    pub fn init_path_and_coupling(
        &self,
        view: &SimView,
        seed: u64,
    ) -> (DisabilityPathState, DisabilityMortalityCoupling) {
        let episodes_by_member = self.predraw_episodes(view, seed);
        let coupling = self.coupling_from_episodes(&episodes_by_member);
        let path_state = self.path_state_from_episodes(view, episodes_by_member);
        (path_state, coupling)
    }

    /// Assemble the `DisabilityPathState` from already-drawn episodes (no RNG).
    fn path_state_from_episodes(
        &self,
        view: &SimView,
        episodes_by_member: BTreeMap<MemberId, Vec<DisabilityEpisode>>,
    ) -> DisabilityPathState {
        let salary_by_member = member_salary_streams(view);
        DisabilityPathState {
            episodes_by_member,
            salary_by_member,
            care_stream_by_member: BTreeMap::new(),
            cpp_d_stream_by_member: BTreeMap::new(),
        }
    }

    /// Build the disability→mortality coupling from already-drawn episodes
    /// (no RNG): disabled intervals (with their q_x hazard ratios) and, for
    /// death-terminating episodes, the published death cap.
    fn coupling_from_episodes(
        &self,
        episodes_by_member: &BTreeMap<MemberId, Vec<DisabilityEpisode>>,
    ) -> DisabilityMortalityCoupling {
        let mut coupling = DisabilityMortalityCoupling::default();
        for (member, episodes) in episodes_by_member {
            let occ = self.occupation_for(*member);
            let member_severe_threshold = occ.residual_loss.severe_loss_threshold;
            for ep in episodes {
                let severe = ep.is_severe(member_severe_threshold);
                let hr = self
                    .data
                    .disabled_mortality
                    .hazard_ratio(ep.sex, ep.age_at_onset, severe);
                coupling
                    .disabled_intervals_by_member
                    .entry(*member)
                    .or_default()
                    .push(DisabledInterval {
                        start_month: ep.onset_month,
                        end_month: ep.end_month(),
                        hazard_ratio: hr,
                    });
                if ep.terminates_in_death {
                    // Publish the disabled-death month. If multiple episodes
                    // ever terminate in death (future recurrence), keep the
                    // earliest.
                    let entry = coupling
                        .disabled_death_month_by_member
                        .entry(*member)
                        .or_insert(ep.end_month());
                    *entry = (*entry).min(ep.end_month());
                }
            }
        }
        coupling
    }
}

/// The first-of-month `Date` for path month-offset `m` (months since the
/// horizon start) — the `at` a sampler emission dated at offset `m` carries.
/// Used to re-derive an episode's ONSET date at recovery time so the
/// recovery gate mirrors the onset gate (la2k).
fn month_offset_first(view: &SimView, m: u32) -> Date {
    let start_ym = YearMonth::from_date(view.horizon().start_at.date());
    let ym = start_ym.add_months(m as usize);
    Date::from_ymd(ym.year(), ym.month(), 1).expect("year-month is always a valid first-of-month")
}

/// The essential care-expense facet bag. `Essential` so it hits the
/// essential-CVaR objective; `Independent` path-dependence (the episode is
/// pre-drawn/sealed, so the cashflow itself is unconditional once emitted —
/// the gating lives in the sampler, not the facet). Care is a personal
/// outflow with no tax character of its own.
fn care_facets(currency: cashflow::CurrencyFacet) -> FacetBag {
    FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        // b3kq: care is sized off the member's NATIVE salary magnitude
        // (`care_expense_monthly`), so it carries the SOURCE salary's
        // currency — by signature, so an emitter cannot forget. A member
        // with no discovered salary falls back to the USD floor
        // placeholder (the floor constant is a planning placeholder, not
        // a sourced CAD figure).
        currency,
    }
}

/// CPP-D income facet bag: it IS income (T4-like government benefit). Taxable
/// in CA as ordinary employment-type income; the gross pre-tax offset ships
/// now (CPP-D taxability refinement defers to the tax engine per the bead's
/// scope boundary).
fn cpp_d_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: SocialInsuranceFacet::None,
        // b3kq: CPP-D's magnitude is the statutory `max_monthly` from
        // `cpp_d_2026.toml`, which declares `currency = "CAD"` — so the
        // stream is CAD UNCONDITIONALLY, independent of the salary's
        // denomination. Pre-fix this hardcoded Usd (~37% over-valuation
        // at read time).
        currency: cashflow::CurrencyFacet::Cad,
    }
}

impl Sampler for DisabilitySampler {
    type PathState = DisabilityPathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        self.path_state_from_episodes(view, self.predraw_episodes(view, seed))
    }

    fn sample(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let mut emitted = Vec::new();
        let m_target = t.months_since(view.horizon().start_at);
        let at = crate::sampler_util::first_of_month(t);
        // A month's own events come after its spending (the step's order), so
        // a care cost the onset creates is due from the next month, and the
        // month a recovery ends it still pays it: it was due at the opening.
        let next_month = {
            let ym = YearMonth::from_date(at).next();
            Date::from_ymd(ym.year(), ym.month(), 1).expect("a valid first-of-month")
        };

        // Stable member iteration for deterministic emission order.
        for (member, episodes) in state.episodes_by_member.iter() {
            let salary = state.salary_by_member.get(member).copied();
            // prv4: the LIVE salary (current id + amounts), projected from
            // the path log — follows unemployment stop/restart id changes
            // and in-force reductions, so emissions land on the stream that
            // is actually paying. The pinned `salary` snapshot keeps the
            // IMMUTABLE plan facts (window, facets); the fold supplies the
            // MUTABLE ones. `None` only if the member has no salary at all.
            let live = salary
                .as_ref()
                .and_then(|_| crate::income_seam::live_salary_read(view, *member, at));
            // A disability can only reduce a salary that is ACTIVE at the
            // episode's ONSET month (`start <= onset < end`) — the same gate
            // as the unemployment sampler's separation (la2k). Without it, an
            // onset after the salary's `end_year` emitted a Modified on the
            // ended stream, which (pre-projection-fix) resurrected it as
            // phantom perpetual income.
            //
            // The RECOVERY restore mirrors the ONSET decision — restore iff
            // the onset reduced — NOT salary-activity at recovery time. The
            // DI policy's `disabled_read` treats the restore `AmountSet` as
            // the sole recovery signal (one Modified at onset + one at
            // recovery), so an episode that onsets in-career but recovers
            // after `end_year` must still emit the restore to close the
            // claim; the projection no-ops its ledger effect on the ended
            // stream. Gates ONLY the Modified emissions: the care expense
            // (sized off the recorded salary) and the CPP-D offset are
            // salary-independent and unaffected.
            let salary_active_at = |d: Date| {
                salary
                    .as_ref()
                    .is_some_and(|s| d >= s.start && s.end.is_none_or(|e| d < e))
            };
            let occ = self.occupation_for(*member);
            for ep in episodes {
                // --- ONSET this turn ---
                if ep.onset_month == m_target {
                    if let Some(_s) = salary.filter(|_| salary_active_at(at)) {
                        // Reduce the member's salary by the residual-loss
                        // fraction. PercentIncrease(-loss): partial loss
                        // falls out for free. The Modified targets the LIVE
                        // stream id (prv4): after an unemployment restart
                        // the pinned init-path id is a stopped stream and a
                        // Modified on it is a projection no-op — the income
                        // loss would silently not apply.
                        let live_id = live.map(|l| l.latest_id).unwrap_or(_s.id);
                        emitted.push(crate::sampler_util::emit(
                            &self.sampler_id,
                            &CashflowEvent::RecurringIncomeModified {
                                id: live_id,
                                change: RecurringChange::PercentIncrease(
                                    -ep.residual_loss_fraction,
                                ),
                                at,
                            },
                            t,
                            seed,
                            event_id_counter,
                        ));
                    }
                    // Care expense (essential) — a deterministic per-episode
                    // RecurringId from (seed, counter).
                    let care_id = RecurringId::from_path_local(seed, *event_id_counter);
                    *event_id_counter += 1;
                    let care_amount = care_expense_monthly(
                        // Size care off the LIVE unimpaired wage (includes a
                        // wage scar / raises), not the init-path snapshot.
                        live.map(|l| l.unimpaired_amount)
                            .or(salary.map(|s| s.amount_per_month)),
                    );
                    emitted.push(crate::sampler_util::emit(
                        &self.sampler_id,
                        &CashflowEvent::RecurringExpenseStarted {
                            id: care_id,
                            category: DISABILITY_CARE_CATEGORY.into(),
                            payer: *member,
                            amount_per_period: care_amount,
                            period: Period::Monthly,
                            start: next_month,
                            end: None, // stopped on recovery (or runs to death)
                            facets: care_facets(
                                salary
                                    .map(|s| s.currency)
                                    .unwrap_or(cashflow::CurrencyFacet::Usd),
                            ),
                            // Personal care dies with the disabled member.
                            condition: cashflow::Condition::MemberAlive(*member),
                        },
                        t,
                        seed,
                        event_id_counter,
                    ));
                    // Record the care stream id on the episode-scoped state so
                    // recovery can stop it.
                    state
                        .care_stream_by_member
                        .insert(*member, (care_id, ep.onset_month));

                    // CPP-D offset on SEVERE episodes only (any-occ bar). Flat
                    // statutory amount; ends at age 65 OR recovery. The at-65
                    // cap is the ONLY bound encoded in the stream `end` — the
                    // recovery stop is fired on-schedule from the recovery
                    // branch below (a `RecurringIncomeStopped`), so the forward
                    // stream encodes NO future recovery date and is therefore
                    // clairvoyance-free (merrillfront-j8m4).
                    if ep.is_severe(occ.residual_loss.severe_loss_threshold) {
                        let cpp_id = RecurringId::from_path_local(seed, *event_id_counter);
                        *event_id_counter += 1;
                        let cpp_amount = Currency::<USD>::new(
                            crate::sampler_util::decimal_from_f64(self.data.cpp_d.max_monthly),
                        );
                        // End ONLY at the statutory pre-age-65 month (no
                        // recovery-date bake-in).
                        let cpp_end = cpp_d_end_date(view, *member, self.data.cpp_d.conversion_age);
                        // Record the stream id so the recovery turn can stop it
                        // on-schedule (mirrors `care_stream_by_member`).
                        state
                            .cpp_d_stream_by_member
                            .insert(*member, (cpp_id, ep.onset_month));
                        emitted.push(crate::sampler_util::emit(
                            &self.sampler_id,
                            &CashflowEvent::RecurringIncomeStarted {
                                id: cpp_id,
                                category: "cpp_disability".into(),
                                member: *member,
                                amount_per_period: cpp_amount,
                                period: Period::Monthly,
                                start: at,
                                end: cpp_end,
                                facets: cpp_d_facets(),
                            },
                            t,
                            seed,
                            event_id_counter,
                        ));
                    }
                }

                // --- RECOVERY this turn (only for episodes that do NOT end
                // in death; a death-terminating episode is closed by the
                // MortalitySampler's MemberDeceased, which truncates streams
                // via schedule_from_log). ---
                if !ep.terminates_in_death && ep.end_month() == m_target {
                    // Restore iff the onset reduced (activity at ONSET, not
                    // at recovery) — see the gate comment above.
                    if let Some(s) = salary
                        .filter(|_| salary_active_at(month_offset_first(view, ep.onset_month)))
                    {
                        // Restore the salary to its pre-disability amount.
                        // prv4: the target is the LIVE stream id and the LIVE
                        // unimpaired wage — after an unemployment restart the
                        // restore must land on the restarted stream and must
                        // restore to the SCARRED wage (an AmountSet back to
                        // the init-path snapshot would erase the wage scar).
                        // On hazard-free-interaction paths these equal the
                        // pinned snapshot byte-for-byte.
                        let (live_id, restore_amount) = live
                            .map(|l| (l.latest_id, l.unimpaired_amount))
                            .unwrap_or((s.id, s.amount_per_month));
                        emitted.push(crate::sampler_util::emit(
                            &self.sampler_id,
                            &CashflowEvent::RecurringIncomeModified {
                                id: live_id,
                                change: RecurringChange::AmountSet(restore_amount),
                                at,
                            },
                            t,
                            seed,
                            event_id_counter,
                        ));
                    }
                    // Stop the care stream.
                    if let Some((care_id, onset)) = state.care_stream_by_member.get(member).copied()
                    {
                        if onset == ep.onset_month {
                            emitted.push(crate::sampler_util::emit(
                                &self.sampler_id,
                                &CashflowEvent::RecurringExpenseStopped {
                                    id: care_id,
                                    at: next_month,
                                    reason: StopReason::UserDirected,
                                },
                                t,
                                seed,
                                event_id_counter,
                            ));
                        }
                    }
                    // Stop the CPP-D offset stream on-schedule at recovery. The
                    // onset emission no longer bakes the recovery date into the
                    // stream `end` (it's capped only at age-65), so the stop
                    // must be fired here, mirroring the care-stream stop above
                    // (merrillfront-j8m4).
                    if let Some((cpp_id, onset)) = state.cpp_d_stream_by_member.get(member).copied()
                    {
                        if onset == ep.onset_month {
                            emitted.push(crate::sampler_util::emit(
                                &self.sampler_id,
                                &CashflowEvent::RecurringIncomeStopped {
                                    id: cpp_id,
                                    at,
                                    reason: StopReason::UserDirected,
                                },
                                t,
                                seed,
                                event_id_counter,
                            ));
                        }
                    }
                }
            }
        }
        emitted
    }
}

/// Monthly care expense while disabled. Modeled as a flat fraction of the
/// member's pre-disability monthly salary (a proxy for incremental
/// disability-related care/support costs — attendant care, therapy,
/// adaptive costs), floored so a member without a discovered salary still
/// incurs a baseline. NOT a sourced actuarial figure; a planning placeholder
/// future insurance-product calibration can refine. Kept deliberately
/// modest so it does not dominate the income shock.
fn care_expense_monthly(salary: Option<Currency<USD>>) -> Currency<USD> {
    // 10% of monthly salary, floored at $500/mo. Planning placeholder.
    const CARE_FRACTION_OF_SALARY: f64 = 0.10;
    const CARE_FLOOR_MONTHLY: f64 = 500.0;
    let from_salary = salary
        .map(|s| s.to_f64_lossy() * CARE_FRACTION_OF_SALARY)
        .unwrap_or(0.0);
    Currency::<USD>::new(crate::sampler_util::decimal_from_f64(
        from_salary.max(CARE_FLOOR_MONTHLY),
    ))
}

/// CPP-D end date (INCLUSIVE — the last month CPP-D pays): the month before
/// the member's 65th birthday (CPP-D converts to the retirement pension AT 65,
/// so it pays through the month before). This is the ONLY bound encoded in the
/// stream `end` — the recovery date is deliberately NOT baked in, so the
/// forward stream encodes no future recovery (clairvoyance-free,
/// merrillfront-j8m4). On-schedule recovery is handled by a
/// `RecurringIncomeStopped` fired from the recovery branch. The recurring-stream
/// `end` is inclusive (`expand_recurring_streams` maps it to `end_inclusive`),
/// so the bound is the LAST-PAID month. Returns `None` if the member's DOB is
/// unknown (no statutory cap), leaving the stream open-ended until the recovery
/// stop or a `MemberDeceased` truncates it.
fn cpp_d_end_date(view: &SimView, member: MemberId, conversion_age: u32) -> Option<Date> {
    // Month before the 65th birthday (CPP-D stops AT 65).
    let pre_age65_ym = view.household().dob_of(member).map(|dob| {
        let y = dob.year() + conversion_age as i32;
        // `dob.month()` comes from a valid `Date`, so it is always 1..=12.
        YearMonth::new(y, dob.month())
            .expect("dob month is a valid 1..=12 month")
            .prev()
    })?;
    Date::from_ymd(pre_age65_ym.year(), pre_age65_ym.month(), 1).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::household_state::HouseholdSnapshot;
    use crate::portfolio_state::PortfolioState;
    use crate::tax_state::TaxState;
    use domain::id::{EventId, HouseholdId};
    use domain::time::TimeRange;
    use events::{Actor, EventLog, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use rust_decimal::Decimal;
    use test_support::ts;

    fn data_dir() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/disability")
    }

    fn load_data() -> DisabilityData {
        DisabilityData::load_from_dir(&data_dir()).expect("load vendored disability data")
    }

    // ----- data loading -----

    #[test]
    fn loads_all_vendored_tables() {
        let d = load_data();
        // Incidence bound: SSA verbatim [0.0047, 0.0064].
        assert!((d.incidence.annual_bound[0] - 0.0047).abs() < 1e-12);
        assert!((d.incidence.annual_bound[1] - 0.0064).abs() < 1e-12);
        assert!((d.incidence.top_band_multiplier_default - 0.7).abs() < 1e-12);
        // Termination: representative GLTD M&N series transcribed.
        assert!(!d.termination.series.is_empty());
        assert_eq!(d.termination.own_occ_to_any_occ_month, 24);
        // CPP-D statutory figures.
        assert!((d.cpp_d.flat_rate_monthly - 610.46).abs() < 1e-9);
        assert!((d.cpp_d.max_monthly - 1741.20).abs() < 1e-9);
        assert_eq!(d.cpp_d.conversion_age, 65);
        // Disabled-life HRs.
        assert!((d.disabled_mortality.all_cause_hr - 2.24).abs() < 1e-9);
        assert!((d.disabled_mortality.pensioner_male_hr - 3.43).abs() < 1e-9);
        assert!((d.disabled_mortality.pensioner_female_hr - 2.78).abs() < 1e-9);
        assert!((d.disabled_mortality.age_youngest_hr - 7.82).abs() < 1e-9);
        assert!((d.disabled_mortality.age_oldest_hr - 2.51).abs() < 1e-9);
    }

    // ----- incidence -----

    #[test]
    fn onset_hazard_anchors_at_low_bound_scaled_by_multiplier() {
        let d = load_data();
        // default multiplier 0.7 → annual onset = 0.0047 * 0.7.
        let annual = d.incidence.annual_onset_hazard(0.7);
        assert!((annual - 0.0047 * 0.7).abs() < 1e-12);
        // monthly < annual, positive.
        let monthly = d.incidence.monthly_onset_hazard(0.7);
        assert!(monthly > 0.0 && monthly < annual);
    }

    #[test]
    fn onset_hazard_clamped_into_verified_band() {
        let d = load_data();
        // A multiplier large enough to push lo*mult above hi must clamp at hi.
        let annual = d.incidence.annual_onset_hazard(1000.0);
        assert!((annual - d.incidence.annual_bound[1]).abs() < 1e-12);
    }

    // ----- termination duration distribution (calibration) -----

    #[test]
    fn termination_recovery_is_front_loaded() {
        // Empirical fact (1): monthly recovery hazard is highest early and
        // decays. Assert the table's recovery hazard at month 2 strictly
        // exceeds month 24 exceeds month 240.
        let d = load_data();
        let (rec2, _) = d.termination.hazards_at_duration(2);
        let (rec24, _) = d.termination.hazards_at_duration(24);
        let (rec240, _) = d.termination.hazards_at_duration(240);
        assert!(rec2 > rec24, "recovery front-loaded: {rec2} > {rec24}");
        assert!(rec24 > rec240, "recovery decays: {rec24} > {rec240}");
        // Private calibration and independently invented development observations
        // have separate anchors; both exercise the same sampler above.
        let expected = if market::SYNTHETIC_DATA { 0.30 } else { 0.1663 };
        assert!((rec2 - expected).abs() < 1e-9);
    }

    #[test]
    fn termination_death_hazard_rises_with_duration() {
        // Empirical fact (2): death hazard low early, rises with duration.
        let d = load_data();
        let (_, dth2) = d.termination.hazards_at_duration(2);
        let (_, dth240) = d.termination.hazards_at_duration(240);
        assert!(
            dth240 > dth2,
            "death rises with duration: {dth240} > {dth2}"
        );
    }

    #[test]
    fn duration_distribution_mostly_terminates_by_recovery() {
        // Calibration: SOA/CIA fact — MOST claims terminate by recovery, not
        // death. Draw many episode durations from the termination walk and
        // assert the recovery share dominates (death share is small).
        let d = load_data();
        let sampler = DisabilitySampler::new(d, SamplerId("t".into()));
        let mut deaths = 0usize;
        let n = 4000;
        for s in 0..n {
            let mut rng = ChaCha8Rng::seed_from_u64(s as u64);
            // Long remaining horizon so the episode terminates within it for
            // the vast majority of draws.
            let (_dur, dies) = sampler.draw_duration_and_termination(&mut rng, 600);
            if dies {
                deaths += 1;
            }
        }
        let death_share = deaths as f64 / n as f64;
        // The competing-hazard death share over a long horizon is well under
        // half (recovery dominates); empirically a few percent for the M&N
        // series. Bound generously to stay robust to the discrete walk.
        assert!(
            death_share < 0.30,
            "recovery must dominate terminations; death_share={death_share}"
        );
        assert!(
            death_share > 0.0,
            "some long-duration claims must terminate in death; death_share={death_share}"
        );
    }

    // ----- residual-loss mixture (the flagged judgment input) -----

    #[test]
    fn residual_mixture_default_is_valid_and_sums_to_one() {
        let mix = ResidualLossMixture::resilient_white_collar_default();
        assert!(mix.validate().is_ok());
        let total: f64 = mix.buckets.iter().map(|(w, _)| w).sum();
        assert!((total - 1.0).abs() < 1e-9);
    }

    #[test]
    fn residual_mixture_mean_matches_documented_default() {
        // The struct docs claim mean residual loss = 0.42 for the default.
        let mix = ResidualLossMixture::resilient_white_collar_default();
        let mean: f64 = mix.buckets.iter().map(|(w, c)| w * c).sum();
        assert!((mean - 0.42).abs() < 1e-9, "mean residual loss = {mean}");
    }

    #[test]
    fn residual_mixture_draw_selects_buckets_by_weight() {
        let mix = ResidualLossMixture::resilient_white_collar_default();
        // u in first 55% → bucket 0 center 0.25.
        assert!((mix.draw(0.0) - 0.25).abs() < 1e-12);
        assert!((mix.draw(0.54) - 0.25).abs() < 1e-12);
        // u in next 35% → bucket 1 center 0.55.
        assert!((mix.draw(0.56) - 0.55).abs() < 1e-12);
        assert!((mix.draw(0.89) - 0.55).abs() < 1e-12);
        // u in last 10% → bucket 2 center 0.90 (severe).
        assert!((mix.draw(0.95) - 0.90).abs() < 1e-12);
        assert!((mix.draw(0.999999) - 0.90).abs() < 1e-12);
    }

    #[test]
    fn residual_mixture_rejects_bad_weights() {
        let bad = ResidualLossMixture {
            buckets: vec![(0.5, 0.2), (0.2, 0.6)], // sums to 0.7
            severe_loss_threshold: 0.8,
        };
        assert!(bad.validate().is_err());
    }

    // ----- disabled-life HR age-grading (death-coupling overlay) -----

    #[test]
    fn hr_mild_uses_broad_all_cause() {
        let d = load_data();
        let hr = d.disabled_mortality.hazard_ratio(Sex::Male, 45, false);
        assert!((hr - 2.24).abs() < 1e-9);
    }

    #[test]
    fn hr_severe_is_age_graded_higher_for_younger_onset() {
        let d = load_data();
        let young = d.disabled_mortality.hazard_ratio(Sex::Male, 30, true);
        let old = d.disabled_mortality.hazard_ratio(Sex::Male, 65, true);
        // Younger onset → larger relative mortality penalty.
        assert!(young > old, "younger HR {young} > older HR {old}");
        // Endpoints pinned to the sourced male gradient.
        assert!((young - 7.82).abs() < 1e-6);
        assert!((old - 2.51).abs() < 1e-6);
        // Always an elevation.
        assert!(old >= 1.0);
    }

    #[test]
    fn hr_severe_female_sits_below_male_at_same_onset() {
        let d = load_data();
        let m = d.disabled_mortality.hazard_ratio(Sex::Male, 45, true);
        let f = d.disabled_mortality.hazard_ratio(Sex::Female, 45, true);
        // Female cohort average (2.78) < male (3.43), so the scaled female
        // curve sits proportionally lower at the same onset age.
        assert!(f < m, "female HR {f} < male HR {m} at age 45 severe");
    }

    // ----- household fixtures + episode pre-draw -----

    /// Build a single-member household: `member` aged `age_at_start` at the
    /// horizon start (2026-01), with one salary stream of `salary_yr`/12 per
    /// month tagged `EmploymentSalary`. Returns the log + ids.
    fn household_with_salary(
        age_at_start: u32,
        salary_yr: f64,
        sex: Sex,
    ) -> (EventLog, HouseholdId, MemberId, RecurringId) {
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = ts(2026, 1);
        let hh = HouseholdId::new();
        let member = MemberId::new();
        let salary_id = RecurringId::new();
        let dob = Date::from_ymd(2026 - age_at_start as i32, 1, 1).unwrap();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob,
                citizenship: vec![],
                sex,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        // Salary stream.
        let ev = CashflowEvent::RecurringIncomeStarted {
            id: salary_id,
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::new(crate::sampler_util::decimal_from_f64(
                salary_yr / 12.0,
            )),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2050, 1, 1).unwrap()),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            founding_ts,
            founding_ts,
            actor,
        ))
        .unwrap();
        (log, hh, member, salary_id)
    }

    #[allow(clippy::too_many_arguments)] // mirrors SimView::new's 8-arg shape
    fn view_over<'a>(
        log: &'a EventLog,
        household: &'a HouseholdSnapshot,
        portfolio: &'a PortfolioState,
        market: &'a market::MarketState,
        cashflow: &'a cashflow::CashflowState,
        preference: &'a preference::PreferenceSnapshot,
        tax: &'a TaxState,
        horizon: &'a TimeRange,
    ) -> SimView<'a> {
        SimView::new(
            log, portfolio, market, cashflow, preference, household, tax, horizon,
        )
    }

    #[test]
    fn salary_discovery_finds_earned_stream() {
        let (log, _, member, salary_id) = household_with_salary(40, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 360);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let streams = member_salary_streams(&view);
        assert_eq!(streams.len(), 1);
        let s = streams.get(&member).expect("member salary");
        assert_eq!(s.id, salary_id);
        // Monthly amount = 120k / 12 = 10k.
        assert_eq!(s.amount_per_month.amount(), Decimal::new(10_000, 0));
    }

    #[test]
    fn predraw_is_deterministic_per_seed() {
        // Same seed → identical episode draws. High incidence so onset is
        // likely within the horizon.
        let (log, _, member, _) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 480);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        // Crank incidence up so onset definitely happens (multiplier huge,
        // clamped at the band high end → meaningful monthly hazard).
        let occ = MemberOccupation {
            incidence_multiplier: 1000.0,
            residual_loss: ResidualLossMixture::resilient_white_collar_default(),
        };
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()))
            .with_member_occupation(member, occ);
        // Determinism: same seed → identical draws (the core claim).
        let a = sampler.predraw_episodes(&view, 7);
        let b = sampler.predraw_episodes(&view, 7);
        assert_eq!(a.get(&member), b.get(&member));
        // And onset CAN happen: at least one seed in a small range produces
        // an episode. (Onset is NOT guaranteed even at the cranked
        // multiplier, because the annual hazard is correctly clamped into the
        // SSA-verified band — see `onset_hazard_clamped_into_verified_band`.)
        let any_onset = (0..50u64).any(|s| !sampler.predraw_episodes(&view, s)[&member].is_empty());
        assert!(any_onset, "onset must be reachable across seeds");
    }

    #[test]
    fn predraw_single_episode_only() {
        // 3.0.0 single-episode model: at most one episode per member even at
        // extreme incidence.
        let (log, _, member, _) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 480);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let occ = MemberOccupation {
            incidence_multiplier: 1000.0,
            residual_loss: ResidualLossMixture::resilient_white_collar_default(),
        };
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()))
            .with_member_occupation(member, occ);
        let eps = sampler.predraw_episodes(&view, 1);
        assert!(eps.get(&member).unwrap().len() <= 1);
    }

    // ----- coupling mechanism (death-coupling) -----

    #[test]
    fn coupling_publishes_intervals_and_death_caps() {
        // Force a severe, death-terminating episode by constructing the
        // coupling from a hand-built episode and checking q_mult_at +
        // death_cap_for.
        let mut coupling = DisabilityMortalityCoupling::default();
        let member = MemberId::new();
        coupling.disabled_intervals_by_member.insert(
            member,
            vec![DisabledInterval {
                start_month: 10,
                end_month: 40,
                hazard_ratio: 3.0,
            }],
        );
        coupling.disabled_death_month_by_member.insert(member, 40);
        // Inside the interval → HR; outside → 1.0.
        assert_eq!(coupling.q_mult_at(member, 9), 1.0);
        assert_eq!(coupling.q_mult_at(member, 10), 3.0);
        assert_eq!(coupling.q_mult_at(member, 39), 3.0);
        assert_eq!(coupling.q_mult_at(member, 40), 1.0); // end is exclusive
        assert_eq!(coupling.death_cap_for(member), Some(40));
        // Unknown member → no elevation, no cap.
        let other = MemberId::new();
        assert_eq!(coupling.q_mult_at(other, 20), 1.0);
        assert_eq!(coupling.death_cap_for(other), None);
    }

    #[test]
    fn init_coupling_matches_predraw_episodes() {
        // The coupling must be built from the SAME draws as init_path's
        // episodes (same seed). Verify a death-terminating episode publishes
        // a death cap equal to its end month.
        let (log, _, member, _) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let occ = MemberOccupation {
            incidence_multiplier: 1000.0,
            residual_loss: ResidualLossMixture::resilient_white_collar_default(),
        };
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()))
            .with_member_occupation(member, occ);
        // Find a seed whose episode terminates in death, then check the
        // coupling agrees.
        for seed in 0..200u64 {
            let eps = sampler.predraw_episodes(&view, seed);
            let member_eps = &eps[&member];
            if let Some(ep) = member_eps.first() {
                let coupling = sampler.init_coupling(&view, seed);
                // Interval matches the episode span.
                let ivs = &coupling.disabled_intervals_by_member[&member];
                assert_eq!(ivs.len(), 1);
                assert_eq!(ivs[0].start_month, ep.onset_month);
                assert_eq!(ivs[0].end_month, ep.end_month());
                if ep.terminates_in_death {
                    assert_eq!(coupling.death_cap_for(member), Some(ep.end_month()));
                    return; // found and verified a death-terminating episode
                } else {
                    assert_eq!(coupling.death_cap_for(member), None);
                }
            }
        }
        // If we never hit a death-terminating episode in 200 seeds that's
        // fine for THIS test (the dedicated integration test forces one); the
        // recovery-only branch above was still exercised.
    }

    #[test]
    fn init_path_and_coupling_matches_separate_draws() {
        // Drawing the episodes ONCE via `init_path_and_coupling` must yield
        // exactly what the separate `init_path` + `init_coupling` calls produced
        // from the same seed (the prior double-draw). Byte-identical
        // determinism — the whole point of the draw-once cleanup (bead lxuh).
        let (log, _, member, _) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        // High incidence so most seeds onset (exercises the populated path).
        let occ = MemberOccupation {
            incidence_multiplier: 1000.0,
            residual_loss: ResidualLossMixture::resilient_white_collar_default(),
        };
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()))
            .with_member_occupation(member, occ);

        for seed in 0..64u64 {
            let separate_state = <DisabilitySampler as Sampler>::init_path(&sampler, &view, seed);
            let separate_coupling = sampler.init_coupling(&view, seed);
            let (combined_state, combined_coupling) = sampler.init_path_and_coupling(&view, seed);
            assert_eq!(
                combined_state.episodes_by_member, separate_state.episodes_by_member,
                "episodes diverge at seed {seed}"
            );
            assert_eq!(
                combined_coupling.disabled_intervals_by_member,
                separate_coupling.disabled_intervals_by_member,
                "disabled intervals diverge at seed {seed}"
            );
            assert_eq!(
                combined_coupling.disabled_death_month_by_member,
                separate_coupling.disabled_death_month_by_member,
                "death caps diverge at seed {seed}"
            );
        }
    }

    // ----- onset event wiring (partial income reduction + care + CPP-D) -----

    fn run_one_turn(
        sampler: &DisabilitySampler,
        view: &SimView,
        state: &mut DisabilityPathState,
        y: i32,
        m: u32,
    ) -> Vec<EventEnvelope> {
        let mut counter = 0u64;
        sampler.sample(view, state, ts(y, m), 99, &mut counter)
    }

    #[test]
    fn onset_emits_partial_income_reduction_and_essential_care() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        // Hand-craft a state with a known onset at month 0, partial loss 0.4
        // (substantial, not severe), recovery at month 12.
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.4,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        // Expect: RecurringIncomeModified (income reduction) + care expense
        // start. NOT severe (0.4 < 0.8) → no CPP-D.
        let variants: Vec<&str> = onset.iter().map(|e| e.variant.as_str()).collect();
        assert!(variants.contains(&"CashflowEvent::RecurringIncomeModified"));
        assert!(variants.contains(&"CashflowEvent::RecurringExpenseStarted"));
        assert!(
            !variants.contains(&"CashflowEvent::RecurringIncomeStarted"),
            "non-severe episode must not start CPP-D"
        );
        // Decode the income reduction: PercentIncrease(-0.4) on the salary.
        let modified = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
            .unwrap();
        if let Ok(CashflowEvent::RecurringIncomeModified { id, change, .. }) =
            cashflow::codec::decode(modified)
        {
            assert_eq!(id, salary_id);
            match change {
                RecurringChange::PercentIncrease(p) => assert!((p - (-0.4)).abs() < 1e-9),
                other => panic!("expected PercentIncrease, got {other:?}"),
            }
        } else {
            panic!("could not decode income reduction");
        }
        // Care expense is ESSENTIAL.
        let care = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringExpenseStarted")
            .unwrap();
        if let Ok(CashflowEvent::RecurringExpenseStarted {
            facets,
            payer,
            start,
            ..
        }) = cashflow::codec::decode(care)
        {
            assert_eq!(facets.category, CategoryFacet::Essential);
            assert_eq!(payer, member);
            // The onset comes after the month's spending: care is due from
            // the next month.
            assert_eq!(start, domain::time::Date::from_ymd(2026, 2, 1).unwrap());
        } else {
            panic!("could not decode care expense");
        }
    }

    /// la2k regression: an onset AFTER the salary's declared end must not
    /// emit a salary modification — the member has no salary left to lose.
    /// Pre-fix the sampler had no salary-active gate (unlike unemployment),
    /// and the Modified event resurrected the ended stream as perpetual
    /// phantom income. The care expense is independent of the salary and
    /// still starts.
    #[test]
    fn onset_after_salary_end_skips_salary_modification() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: Some(domain::time::Date::from_ymd(2030, 12, 31).unwrap()),
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Onset at month 72 (2032-01) — after the salary's 2030-12 end.
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 72,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.4,
                age_at_onset: 51,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2032, 1);
        let variants: Vec<&str> = onset.iter().map(|e| e.variant.as_str()).collect();
        assert!(
            !variants.contains(&"CashflowEvent::RecurringIncomeModified"),
            "onset after salary end must not modify the ended salary; got {variants:?}"
        );
        assert!(
            variants.contains(&"CashflowEvent::RecurringExpenseStarted"),
            "care expense is salary-independent and still starts"
        );
    }

    /// la2k + adversarial-review repair: a recovery AFTER the salary's
    /// declared end must STILL emit the restore `AmountSet` when the onset
    /// reduced the salary — the DI policy's `disabled_read` treats that
    /// AmountSet as the sole recovery signal (one Modified at onset + one at
    /// recovery), and suppressing it leaves a phantom DI claim open to
    /// benefit-end age. The restore's ledger effect on the ended stream is a
    /// projection no-op (cap inheritance), so emitting it is safe. The
    /// recovery gate mirrors the ONSET decision, not recovery-time activity.
    #[test]
    fn recovery_after_salary_end_still_restores_when_onset_reduced() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: Some(domain::time::Date::from_ymd(2026, 6, 30).unwrap()),
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Onset at month 0 (salary active), recovery at month 12 (2027-01),
        // after the salary's 2026-06 end.
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.4,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        assert!(
            onset
                .iter()
                .any(|e| e.variant == "CashflowEvent::RecurringIncomeModified"),
            "onset within the salary window still reduces the salary"
        );
        let recovery = run_one_turn(&sampler, &view, &mut state, 2027, 1);
        let variants: Vec<&str> = recovery.iter().map(|e| e.variant.as_str()).collect();
        assert!(
            variants.contains(&"CashflowEvent::RecurringIncomeModified"),
            "recovery must emit the restore AmountSet when the onset reduced \
             the salary (DI disabled_read contract: one Modified at onset + \
             one at recovery); got {variants:?}"
        );
        let restored = recovery
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
            .unwrap();
        if let Ok(CashflowEvent::RecurringIncomeModified { id, change, .. }) =
            cashflow::codec::decode(restored)
        {
            assert_eq!(id, salary_id);
            assert!(
                matches!(change, RecurringChange::AmountSet(_)),
                "restore is an AmountSet, got {change:?}"
            );
        } else {
            panic!("could not decode restore");
        }
        assert!(
            variants.contains(&"CashflowEvent::RecurringExpenseStopped"),
            "care stream still stops on recovery"
        );
    }

    /// la2k pairing: when the ONSET was gated out (salary already ended), the
    /// recovery must not emit a restore either — Modified emissions on the
    /// salary come in onset/recovery PAIRS or not at all, which is the
    /// contract the DI policy's disabled_read depends on.
    #[test]
    fn recovery_skipped_when_onset_was_gated() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: Some(domain::time::Date::from_ymd(2030, 12, 31).unwrap()),
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Onset at month 72 (2032-01, after the salary's 2030-12 end),
        // recovery at month 84 (2033-01).
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 72,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.4,
                age_at_onset: 51,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2032, 1);
        assert!(
            !onset
                .iter()
                .any(|e| e.variant == "CashflowEvent::RecurringIncomeModified"),
            "onset after salary end is gated"
        );
        let recovery = run_one_turn(&sampler, &view, &mut state, 2033, 1);
        let variants: Vec<&str> = recovery.iter().map(|e| e.variant.as_str()).collect();
        assert!(
            !variants.contains(&"CashflowEvent::RecurringIncomeModified"),
            "no restore without a reduction (paired emissions); got {variants:?}"
        );
        assert!(
            variants.contains(&"CashflowEvent::RecurringExpenseStopped"),
            "care stream still stops on recovery"
        );
    }

    /// b3kq regression: disability flows derived from a CAD salary keep their
    /// true denomination — the care expense (sized off the CAD salary) is CAD,
    /// and CPP-D is CAD UNCONDITIONALLY (its magnitude is the statutory
    /// `max_monthly` from `cpp_d_2026.toml`, declared `currency = "CAD"`).
    /// Pre-fix both were hardcoded `CurrencyFacet::Usd`, mis-valuing them
    /// ~37% at read time (ADR 0054 numéraire conversion).
    #[test]
    fn cad_salary_disability_flows_carry_true_currency() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Cad,
            },
        );
        // SEVERE episode (residual loss 0.9 ≥ threshold) so CPP-D fires too.
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 24,
                terminates_in_death: false,
                residual_loss_fraction: 0.9,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        let care = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringExpenseStarted")
            .expect("care expense emitted");
        if let Ok(CashflowEvent::RecurringExpenseStarted { facets, .. }) =
            cashflow::codec::decode(care)
        {
            assert_eq!(
                facets.currency,
                cashflow::CurrencyFacet::Cad,
                "care expense sized off a CAD salary must be CAD"
            );
        } else {
            panic!("could not decode care expense");
        }
        let cpp_d = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeStarted")
            .expect("severe episode starts CPP-D");
        if let Ok(CashflowEvent::RecurringIncomeStarted { facets, .. }) =
            cashflow::codec::decode(cpp_d)
        {
            assert_eq!(
                facets.currency,
                cashflow::CurrencyFacet::Cad,
                "CPP-D is a CAD statutory amount (cpp_d_2026.toml currency=CAD)"
            );
        } else {
            panic!("could not decode CPP-D stream");
        }
    }

    #[test]
    fn severe_onset_starts_cpp_d_offset() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let d = load_data();
        let cpp_max = d.cpp_d.max_monthly;
        let sampler = DisabilitySampler::new(d, SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Severe episode: residual loss 0.90 (>= 0.80 threshold).
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 60,
                terminates_in_death: false,
                residual_loss_fraction: 0.90,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        let cpp = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeStarted")
            .expect("severe episode must start CPP-D");
        if let Ok(CashflowEvent::RecurringIncomeStarted {
            member: m,
            amount_per_period,
            end,
            ..
        }) = cashflow::codec::decode(cpp)
        {
            assert_eq!(m, member);
            // CPP-D pays the statutory max for this high-earner household.
            use rust_decimal::prelude::ToPrimitive;
            let amt = amount_per_period.amount().to_f64().unwrap();
            assert!(
                (amt - cpp_max).abs() < 1e-6,
                "CPP-D amount {amt} = max {cpp_max}"
            );
            // Clairvoyance check (merrillfront-j8m4): the forward stream `end`
            // must NOT encode the pre-drawn recovery month. The episode runs
            // duration_months=60 from onset 2026-01, so the last disabled
            // month is onset+59 = 2030-12. The emitted `end` must be the
            // statutory pre-age-65 cap (member born 1981 → Dec 2045), NEVER
            // the recovery month.
            let recovery_month = Date::from_ymd(2030, 12, 1).unwrap();
            assert_ne!(
                end,
                Some(recovery_month),
                "CPP-D stream `end` is clairvoyant: it bakes in the recovery month"
            );
            assert_eq!(
                end,
                Some(Date::from_ymd(2045, 12, 1).unwrap()),
                "CPP-D stream `end` must be the pre-age-65 statutory cap only"
            );
        } else {
            panic!("could not decode CPP-D stream");
        }
    }

    #[test]
    fn cpp_d_stops_on_schedule_at_recovery() {
        // Mirrors `recovery_restores_income_and_stops_care`: a severe episode
        // starts CPP-D at onset (end capped only at age-65, clairvoyance-free),
        // and the recovery turn fires a `RecurringIncomeStopped` for the CPP-D
        // stream on-schedule (merrillfront-j8m4).
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Severe episode (residual loss 0.90 >= 0.80 threshold): onset month 0,
        // recovery at month 6 (non-death).
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 6,
                terminates_in_death: false,
                residual_loss_fraction: 0.90,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        // Fire onset (records the CPP-D stream id in state).
        let _onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        let (cpp_id, _) = *state
            .cpp_d_stream_by_member
            .get(&member)
            .expect("severe onset records the CPP-D stream id");
        // Fire the recovery turn (month 6 → 2026-07).
        let recovery = run_one_turn(&sampler, &view, &mut state, 2026, 7);
        // A RecurringIncomeStopped for the CPP-D id is emitted on-schedule.
        let stop = recovery
            .iter()
            .filter(|e| e.variant == "CashflowEvent::RecurringIncomeStopped")
            .find_map(|e| match cashflow::codec::decode(e) {
                Ok(CashflowEvent::RecurringIncomeStopped { id, .. }) if id == cpp_id => Some(id),
                _ => None,
            });
        assert_eq!(
            stop,
            Some(cpp_id),
            "recovery must stop the CPP-D stream on-schedule"
        );
    }

    #[test]
    fn recovery_restores_income_and_stops_care() {
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        let salary_amt = Currency::<USD>::new(Decimal::new(10_000, 0));
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: salary_amt,
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Onset at month 0, recovery at month 6 (non-death).
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 6,
                terminates_in_death: false,
                residual_loss_fraction: 0.5,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        // Fire onset (records the care stream id in state).
        let _onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        assert!(state.care_stream_by_member.contains_key(&member));
        // Fire the recovery turn (month 6 → 2026-07).
        let recovery = run_one_turn(&sampler, &view, &mut state, 2026, 7);
        let variants: Vec<&str> = recovery.iter().map(|e| e.variant.as_str()).collect();
        // Income restored via AmountSet back to the pre-disability amount.
        let restore = recovery
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
            .expect("recovery restores income");
        if let Ok(CashflowEvent::RecurringIncomeModified { id, change, .. }) =
            cashflow::codec::decode(restore)
        {
            assert_eq!(id, salary_id);
            match change {
                RecurringChange::AmountSet(c) => assert_eq!(c, salary_amt),
                other => panic!("expected AmountSet on recovery, got {other:?}"),
            }
        }
        // Care stream stopped.
        assert!(variants.contains(&"CashflowEvent::RecurringExpenseStopped"));
    }

    #[test]
    fn death_terminating_episode_emits_no_recovery() {
        // A death-terminating episode must NOT emit a recovery (income
        // restore / care stop) at its end month — the MortalitySampler's
        // MemberDeceased closes the streams. The disability sampler never
        // emits MemberDeceased.
        let (log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 6,
                terminates_in_death: true, // dies at month 6
                residual_loss_fraction: 0.90,
                age_at_onset: 45,
                sex: Sex::Male,
            }],
        );
        let _onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        let at_end = run_one_turn(&sampler, &view, &mut state, 2026, 7);
        // No recovery events, and crucially never a MemberDeceased.
        for env in &at_end {
            assert_ne!(env.variant, plan::codec::household::MEMBER_DECEASED_VARIANT);
        }
        // No income restore at the death month.
        assert!(
            at_end.is_empty()
                || !at_end
                    .iter()
                    .any(|e| e.variant == "CashflowEvent::RecurringExpenseStopped"),
            "death-terminating episode must not emit a recovery"
        );
    }

    #[test]
    fn member_without_salary_still_onsets_care() {
        // A member with no discovered salary stream still gets a care expense
        // at onset (floored), and no income-modification (nothing to modify).
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = ts(2026, 1);
        let hh = HouseholdId::new();
        let member = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(1980, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            actor,
        ))
        .unwrap();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log, &household, &portfolio, &market, &cashflow, &pref, &tax, &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = sampler.init_path(&view, 1);
        // No salary discovered.
        assert!(state.salary_by_member.is_empty());
        // Force an episode.
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 0,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.5,
                age_at_onset: 46,
                sex: Sex::Female,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2026, 1);
        let variants: Vec<&str> = onset.iter().map(|e| e.variant.as_str()).collect();
        assert!(variants.contains(&"CashflowEvent::RecurringExpenseStarted"));
        assert!(!variants.contains(&"CashflowEvent::RecurringIncomeModified"));
    }
    /// prv4 regression: a disability onset AFTER an unemployment
    /// stop/restart must modify the LIVE (restarted) stream — pre-fix the
    /// sampler pinned the init-path id and the Modified landed on the
    /// stopped stream (a projection no-op post-la2k: the income loss
    /// silently did not apply). The restore at recovery must land on the
    /// same live id and restore the SCARRED wage, not the init snapshot.
    #[test]
    fn onset_after_restart_modifies_live_stream() {
        let (mut log, _, member, salary_id) = household_with_salary(45, 120_000.0, Sex::Male);
        let sampler_actor = Actor::System(SystemActor::Sampler(SamplerId("u".into())));
        // Unemployment history: stop the original at 2027-03, restart at a
        // scarred 9_000/mo under a NEW id at 2027-09.
        let restarted_id = RecurringId::new();
        log.append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStopped {
                id: salary_id,
                at: domain::time::Date::from_ymd(2027, 3, 1).unwrap(),
                reason: cashflow::StopReason::EmploymentEnded,
            },
            EventId::new(),
            ts(2027, 3),
            ts(2027, 3),
            sampler_actor.clone(),
        ))
        .unwrap();
        log.append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStarted {
                id: restarted_id,
                category: "salary".into(),
                member,
                amount_per_period: Currency::<USD>::new(Decimal::new(9_000, 0)),
                period: Period::Monthly,
                start: domain::time::Date::from_ymd(2027, 9, 1).unwrap(),
                end: Some(domain::time::Date::from_ymd(2050, 1, 1).unwrap()),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            },
            EventId::new(),
            ts(2027, 9),
            ts(2027, 9),
            sampler_actor,
        ))
        .unwrap();

        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow_st = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = view_over(
            &log,
            &household,
            &portfolio,
            &market,
            &cashflow_st,
            &pref,
            &tax,
            &horizon,
        );
        let sampler = DisabilitySampler::new(load_data(), SamplerId("t".into()));
        let mut state = DisabilityPathState::default();
        // The PINNED init-path snapshot (what init_path would have captured
        // before the unemployment spell): the ORIGINAL id.
        state.salary_by_member.insert(
            member,
            SalaryStream {
                id: salary_id,
                amount_per_month: Currency::<USD>::new(Decimal::new(10_000, 0)),
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                tax: TaxFacet::EmploymentSalary,
                start: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
                end: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        );
        // Onset at month 24 (2028-01, post-restart), recovery at month 36.
        state.episodes_by_member.insert(
            member,
            vec![DisabilityEpisode {
                onset_month: 24,
                duration_months: 12,
                terminates_in_death: false,
                residual_loss_fraction: 0.4,
                age_at_onset: 47,
                sex: Sex::Male,
            }],
        );
        let onset = run_one_turn(&sampler, &view, &mut state, 2028, 1);
        let modified = onset
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
            .expect("onset reduces the salary");
        if let Ok(CashflowEvent::RecurringIncomeModified { id, .. }) =
            cashflow::codec::decode(modified)
        {
            assert_eq!(
                id, restarted_id,
                "onset must modify the LIVE (restarted) stream, not the stopped init-path pin"
            );
        } else {
            panic!("could not decode onset modification");
        }

        // Recovery: restore lands on the live id at the SCARRED wage (9_000),
        // not the init-path snapshot (10_000).
        let recovery = run_one_turn(&sampler, &view, &mut state, 2029, 1);
        let restored = recovery
            .iter()
            .find(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
            .expect("recovery restores the salary");
        if let Ok(CashflowEvent::RecurringIncomeModified { id, change, .. }) =
            cashflow::codec::decode(restored)
        {
            assert_eq!(id, restarted_id, "restore lands on the live id");
            match change {
                RecurringChange::AmountSet(a) => assert_eq!(
                    a.amount(),
                    Decimal::new(9_000, 0),
                    "restore to the SCARRED wage, not the init snapshot"
                ),
                other => panic!("expected AmountSet, got {other:?}"),
            }
        } else {
            panic!("could not decode restore");
        }
    }
}

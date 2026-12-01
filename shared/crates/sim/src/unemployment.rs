//! `UnemploymentSampler` — stochastic, **market-conditioned** income-stream
//! interruption, structured by occupation CLASS × member AGE (not the current
//! employer). Bead `merrillfront-nvf`. ADR 0060.
//!
//! ## Why this is unlike mortality/disability (the crux)
//!
//! Mortality (`f62s`) and disability (`34ie`) pre-draw a sealed calendar at
//! `init_path` because their hazards depend only on facts known then (age,
//! sex, occupation). Unemployment's entry probability depends on the
//! **contemporaneous equity drawdown** — recessions stop paychecks *and* crash
//! portfolios at once — which is not known until the market path unfolds. So
//! this sampler:
//!
//! - Fires **after the market sampler** each turn so it can read the realized
//!   stock return out of `MarketState`.
//! - Carries its OWN [`EquityDrawdownTracker`] per member/path. The
//!   `MarketProjection` keeps only the *latest* return, so peak-to-current
//!   drawdown must be accumulated here. (Per ADR 0060, the read happens at the
//!   *start* of `sample`, so `view.market()` reflects returns through the
//!   PREVIOUS turn — a one-month conditioning lag, accepted.)
//! - Does a **per-turn Bernoulli separation draw**; on separation it FREEZES
//!   the spell — a geometric re-employment duration + a permanent
//!   multiplicative wage scar — drawn from the drawdown, age, and class at the
//!   separation instant.
//!
//! Determinism is preserved exactly as for the pre-drawn samplers: the
//! per-turn draws come from `ChaCha8Rng`s seeded once per path and advanced
//! naturally across a sorted member loop.
//!
//! ## Two coupling axes
//!
//! 1. **Market-conditioned:** `p_sep(t) = class_age_baseline(class, age) ·
//!    market_amplifier(drawdown)` — entry rises with the contemporaneous
//!    drawdown (recession co-occurrence; the income×crash joint tail `kzf4`
//!    needs).
//! 2. **Class + age:** separation hazard, re-employment speed, AND scar depth
//!    all vary by occupation class × the member's CURRENT age, re-evaluated
//!    each turn as age advances.
//!
//! ## Events (shares the income-discovery seam, emits differently)
//!
//! - Separation → [`CashflowEvent::RecurringIncomeStopped`] with the NEW
//!   [`StopReason::EmploymentEnded`], stopping the member's salary at the
//!   separation month. For an EI-eligible member, a taxable EI benefit stream
//!   ([`CashflowEvent::RecurringIncomeStarted`]) starts after the 1-week
//!   waiting period.
//! - Re-employment → a NEW [`CashflowEvent::RecurringIncomeStarted`] at the
//!   **scarred wage** (`schedule_from_log` segments on the new `RecurringId`).
//!   The wage scarred is the **live** wage captured at separation time (read
//!   from the running salary state), NOT a stale `init_path` snapshot, so an
//!   intervening raise is not clobbered.
//!
//! Discovery of each member's income stream reuses the shared
//! [`crate::income_seam::member_salary_streams`] seam (the same one disability
//! uses); the EMISSION half is unique to unemployment (Stopped + restart at a
//! scarred wage, vs disability's PercentIncrease + AmountSet-restore).
//!
//! Chain placement + seed: see [`crate::joint_mc`] and ADR 0060. Fires after
//! market, before mortality; fresh domain-mix seed constant.

use crate::income_seam::{SalaryStream, member_salary_streams};
use crate::sampler::Sampler;
use crate::view::SimView;
use cashflow::event::{CashflowEvent, Period, StopReason};
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use cashflow::schedule::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{EventEnvelope, SamplerId};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

// =====================================================================
// 0. Errors
// =====================================================================

#[derive(Debug, thiserror::Error)]
pub enum UnemploymentError {
    #[error("unemployment data I/O error: {0}")]
    Io(String),
    #[error("unemployment data parse error: {0}")]
    ParseToml(String),
    #[error("invalid unemployment data: {0}")]
    InvalidData(String),
}

impl From<crate::data_load::DataLoadError> for UnemploymentError {
    fn from(e: crate::data_load::DataLoadError) -> Self {
        match e {
            crate::data_load::DataLoadError::Io(s) => UnemploymentError::Io(s),
            crate::data_load::DataLoadError::ParseToml(s) => UnemploymentError::ParseToml(s),
        }
    }
}

// =====================================================================
// 1. Occupation class
// =====================================================================

/// The household occupation classes. Static human-capital attributes — the
/// current employer is just one draw (modeling principle: class + age, not
/// current job).
///
/// - `ResearchTech` — Highly-educated applied-sciences/computing
///   knowledge worker; self-employed / CONTRACT ⇒ **no regular EI**. Low
///   baseline separation + fast re-employment, but income → $0 on a gap.
/// - `TransportationPlanner` — public-sector-leaning urban
///   & land-use planner; employee ⇒ **EI-eligible**.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum OccupationClass {
    ResearchTech,
    TransportationPlanner,
}

// =====================================================================
// 2. Vendored params (params.toml) — aggregate baselines
// =====================================================================

/// The aggregate cited constants from `unemployment/params.toml`. The
/// occupation-class × age structure is a separate overlay
/// ([`ClassAgeOverlay`]); these are the absolute baselines it scales.
#[derive(Debug, Clone)]
pub struct UnemploymentParams {
    /// Baseline (expansion / no-drawdown) involuntary monthly separation
    /// hazard for an established mid-career, average-occupation worker. THE key
    /// calibration knob — a planning default selected for the model, not a measured
    /// statistic (`[separation].involuntary_base_monthly`, 0.003/mo).
    pub involuntary_base_monthly: f64,
    /// Target recession entry multiplier band `[low, high]` — the separation
    /// hazard rises to ~`high`× baseline in a deep drawdown
    /// (`[cyclicality].recession_entry_multiplier`, 2–3×). Calibrates the
    /// market-amplifier saturation.
    pub recession_entry_multiplier: [f64; 2],
    /// All-ages monthly re-employment (job-finding) hazard, geometric model
    /// (`[duration].reemployment_hazard_monthly`, 0.213/mo from the 20.3wk
    /// avg completed spell).
    pub reemployment_hazard_monthly: f64,
    /// Permanent multiplicative wage-drop band for an EXPANSION-timed
    /// separation (`[scarring].base_scar_expansion`, 0.10–0.15).
    pub base_scar_expansion: [f64; 2],
    /// Permanent multiplicative wage-drop band for a RECESSION-timed
    /// separation (`[scarring].recession_scar`, 0.20–0.25).
    pub recession_scar: [f64; 2],
    /// EI statutory parameters (Canada, as-of 2026).
    pub ei: EiStatutory,
}

/// EI statutory parameters (`[ei_statutory]`). Applies to EI-eligible (T4)
/// members; self-employed get no regular EI.
#[derive(Debug, Clone, Copy)]
pub struct EiStatutory {
    /// Replacement rate on insurable earnings (0.55).
    pub replacement_rate: f64,
    /// Maximum insurable earnings, CAD/yr (68_900 in 2026).
    pub max_insurable_earnings: f64,
    /// Maximum weekly benefit, CAD/wk (729 in 2026).
    pub max_weekly_benefit: f64,
    /// Regular-benefit duration band in weeks `[min, max]` (14–45), a function
    /// of the regional unemployment rate (recession-coupling channel).
    pub duration_weeks: [u32; 2],
    /// Waiting period in weeks before benefits are payable (1, modeled
    /// permanent — the 2025–26 temporary waiver is documented but not baked in).
    pub waiting_period_weeks: u32,
}

#[derive(Debug, Deserialize)]
struct ParamsDoc {
    separation: SeparationDoc,
    cyclicality: CyclicalityDoc,
    duration: DurationDoc,
    scarring: ScarringDoc,
    ei_statutory: EiStatutoryDoc,
}
#[derive(Debug, Deserialize)]
struct SeparationDoc {
    involuntary_base_monthly: f64,
}
#[derive(Debug, Deserialize)]
struct CyclicalityDoc {
    recession_entry_multiplier: [f64; 2],
}
#[derive(Debug, Deserialize)]
struct DurationDoc {
    reemployment_hazard_monthly: f64,
}
#[derive(Debug, Deserialize)]
struct ScarringDoc {
    base_scar_expansion: [f64; 2],
    recession_scar: [f64; 2],
}
#[derive(Debug, Deserialize)]
struct EiStatutoryDoc {
    replacement_rate: f64,
    max_insurable_earnings: f64,
    max_weekly_benefit: f64,
    duration_weeks_min: u32,
    duration_weeks_max: u32,
    waiting_period_weeks: u32,
}

impl UnemploymentParams {
    pub fn load_from_file(path: &Path) -> Result<Self, UnemploymentError> {
        let doc: ParamsDoc = crate::data_load::load_toml(path)?;
        let params = UnemploymentParams {
            involuntary_base_monthly: doc.separation.involuntary_base_monthly,
            recession_entry_multiplier: doc.cyclicality.recession_entry_multiplier,
            reemployment_hazard_monthly: doc.duration.reemployment_hazard_monthly,
            base_scar_expansion: doc.scarring.base_scar_expansion,
            recession_scar: doc.scarring.recession_scar,
            ei: EiStatutory {
                replacement_rate: doc.ei_statutory.replacement_rate,
                max_insurable_earnings: doc.ei_statutory.max_insurable_earnings,
                max_weekly_benefit: doc.ei_statutory.max_weekly_benefit,
                duration_weeks: [
                    doc.ei_statutory.duration_weeks_min,
                    doc.ei_statutory.duration_weeks_max,
                ],
                waiting_period_weeks: doc.ei_statutory.waiting_period_weeks,
            },
        };
        params.validate()?;
        Ok(params)
    }

    fn validate(&self) -> Result<(), UnemploymentError> {
        let b = self.involuntary_base_monthly;
        if !(b.is_finite() && (0.0..1.0).contains(&b)) {
            return Err(UnemploymentError::InvalidData(format!(
                "involuntary_base_monthly {b} must be finite in [0, 1)"
            )));
        }
        let [lo, hi] = self.recession_entry_multiplier;
        if !(lo.is_finite() && hi.is_finite()) || lo < 1.0 || hi < lo {
            return Err(UnemploymentError::InvalidData(format!(
                "recession_entry_multiplier [{lo}, {hi}] must be finite, 1 <= lo <= hi"
            )));
        }
        let h = self.reemployment_hazard_monthly;
        if !(h.is_finite() && (0.0..=1.0).contains(&h)) || h <= 0.0 {
            return Err(UnemploymentError::InvalidData(format!(
                "reemployment_hazard_monthly {h} must be finite in (0, 1]"
            )));
        }
        for (name, [a, b]) in [
            ("base_scar_expansion", self.base_scar_expansion),
            ("recession_scar", self.recession_scar),
        ] {
            if !(a.is_finite() && b.is_finite()) || a < 0.0 || b < a || b >= 1.0 {
                return Err(UnemploymentError::InvalidData(format!(
                    "{name} [{a}, {b}] must be finite, 0 <= lo <= hi < 1"
                )));
            }
        }
        let ei = &self.ei;
        if !(ei.replacement_rate.is_finite() && (0.0..=1.0).contains(&ei.replacement_rate)) {
            return Err(UnemploymentError::InvalidData(
                "ei.replacement_rate must be in [0, 1]".into(),
            ));
        }
        if ei.duration_weeks[0] == 0 || ei.duration_weeks[1] < ei.duration_weeks[0] {
            return Err(UnemploymentError::InvalidData(
                "ei.duration_weeks must be a non-empty [min, max] with min >= 1".into(),
            ));
        }
        let mie_ok = ei.max_insurable_earnings.is_finite() && ei.max_insurable_earnings > 0.0;
        let mwb_ok = ei.max_weekly_benefit.is_finite() && ei.max_weekly_benefit > 0.0;
        if !(mie_ok && mwb_ok) {
            return Err(UnemploymentError::InvalidData(
                "ei MIE + max weekly benefit must be finite and positive".into(),
            ));
        }
        Ok(())
    }
}

// =====================================================================
// 3. Vendored class × age overlay (class_age.toml) — pure multipliers
// =====================================================================

/// The occupation-class × age multiplier overlay from
/// `unemployment/class_age.toml`. Pure dimensionless ratios keyed to the
/// [`UnemploymentParams`] aggregate baselines (the `[25-54, average-occupation]`
/// reference cell = 1.0). EXTENDS params.toml; never replaces it.
#[derive(Debug, Clone)]
pub struct ClassAgeOverlay {
    /// Per-class separation multiplier on `involuntary_base_monthly`
    /// (`[class_separation.<class>].separation_multiplier`).
    pub research_tech_separation_mult: f64,
    pub transportation_planner_separation_mult: f64,
    /// Per-class regular-EI eligibility (`[ei_by_class.<class>].regular_ei_eligible`).
    pub research_tech_ei_eligible: bool,
    pub transportation_planner_ei_eligible: bool,
    /// Age ENTRY multipliers (`[age_entry]`): scale the separation hazard by
    /// the member's current age bracket. Reference 25–54 = 1.0.
    pub age_entry: AgeEntryMult,
    /// Age RE-EMPLOYMENT multipliers (`[age_reemployment]`): scale the exit
    /// (job-finding) hazard. Older = slower. Reference 25–54 = 1.0.
    pub age_reemployment: AgeReemploymentMult,
    /// Age SCAR multipliers (`[age_scar]`): scale the permanent wage-drop band.
    /// Older = deeper. Reference 35–44 = 1.0.
    pub age_scar: AgeScarMult,
}

/// Age-bracket entry multipliers (`[age_entry]`).
#[derive(Debug, Clone, Copy)]
pub struct AgeEntryMult {
    pub mult_15_24: f64,
    pub mult_25_54: f64,
    pub mult_55_plus: f64,
}
/// Age-bracket re-employment multipliers (`[age_reemployment]`).
#[derive(Debug, Clone, Copy)]
pub struct AgeReemploymentMult {
    pub mult_15_24: f64,
    pub mult_25_54: f64,
    pub mult_55_plus: f64,
}
/// Age-bracket scar multipliers (`[age_scar]`).
#[derive(Debug, Clone, Copy)]
pub struct AgeScarMult {
    pub mult_15_24: f64,
    pub mult_25_34: f64,
    pub mult_35_44: f64,
    pub mult_45_54: f64,
    pub mult_55_plus: f64,
}

impl AgeEntryMult {
    /// Multiplier for a member of `age` years. Bracket step (not interpolated):
    /// youth < 25, core 25–54, older 55+.
    pub fn at(&self, age: u32) -> f64 {
        if age < 25 {
            self.mult_15_24
        } else if age < 55 {
            self.mult_25_54
        } else {
            self.mult_55_plus
        }
    }
}
impl AgeReemploymentMult {
    pub fn at(&self, age: u32) -> f64 {
        if age < 25 {
            self.mult_15_24
        } else if age < 55 {
            self.mult_25_54
        } else {
            self.mult_55_plus
        }
    }
}
impl AgeScarMult {
    pub fn at(&self, age: u32) -> f64 {
        if age < 25 {
            self.mult_15_24
        } else if age < 35 {
            self.mult_25_34
        } else if age < 45 {
            self.mult_35_44
        } else if age < 55 {
            self.mult_45_54
        } else {
            self.mult_55_plus
        }
    }
}

#[derive(Debug, Deserialize)]
struct ClassAgeDoc {
    class_separation: ClassSeparationDoc,
    age_entry: AgeEntryDoc,
    age_reemployment: AgeReemploymentDoc,
    age_scar: AgeScarDoc,
    ei_by_class: EiByClassDoc,
}
#[derive(Debug, Deserialize)]
struct ClassSeparationDoc {
    research_tech: ClassSepEntryDoc,
    transportation_planner: ClassSepEntryDoc,
}
#[derive(Debug, Deserialize)]
struct ClassSepEntryDoc {
    separation_multiplier: f64,
}
#[derive(Debug, Deserialize)]
struct AgeEntryDoc {
    mult_15_24: f64,
    mult_25_54: f64,
    mult_55_plus: f64,
}
#[derive(Debug, Deserialize)]
struct AgeReemploymentDoc {
    mult_15_24: f64,
    mult_25_54: f64,
    mult_55_plus: f64,
}
#[derive(Debug, Deserialize)]
struct AgeScarDoc {
    mult_15_24: f64,
    mult_25_34: f64,
    mult_35_44: f64,
    mult_45_54: f64,
    mult_55_plus: f64,
}
#[derive(Debug, Deserialize)]
struct EiByClassDoc {
    research_tech: EiClassFlagDoc,
    transportation_planner: EiClassFlagDoc,
}
#[derive(Debug, Deserialize)]
struct EiClassFlagDoc {
    regular_ei_eligible: bool,
}

impl ClassAgeOverlay {
    pub fn load_from_file(path: &Path) -> Result<Self, UnemploymentError> {
        let doc: ClassAgeDoc = crate::data_load::load_toml(path)?;
        let overlay = ClassAgeOverlay {
            research_tech_separation_mult: doc.class_separation.research_tech.separation_multiplier,
            transportation_planner_separation_mult: doc
                .class_separation
                .transportation_planner
                .separation_multiplier,
            research_tech_ei_eligible: doc.ei_by_class.research_tech.regular_ei_eligible,
            transportation_planner_ei_eligible: doc
                .ei_by_class
                .transportation_planner
                .regular_ei_eligible,
            age_entry: AgeEntryMult {
                mult_15_24: doc.age_entry.mult_15_24,
                mult_25_54: doc.age_entry.mult_25_54,
                mult_55_plus: doc.age_entry.mult_55_plus,
            },
            age_reemployment: AgeReemploymentMult {
                mult_15_24: doc.age_reemployment.mult_15_24,
                mult_25_54: doc.age_reemployment.mult_25_54,
                mult_55_plus: doc.age_reemployment.mult_55_plus,
            },
            age_scar: AgeScarMult {
                mult_15_24: doc.age_scar.mult_15_24,
                mult_25_34: doc.age_scar.mult_25_34,
                mult_35_44: doc.age_scar.mult_35_44,
                mult_45_54: doc.age_scar.mult_45_54,
                mult_55_plus: doc.age_scar.mult_55_plus,
            },
        };
        overlay.validate()?;
        Ok(overlay)
    }

    fn validate(&self) -> Result<(), UnemploymentError> {
        let mults = [
            self.research_tech_separation_mult,
            self.transportation_planner_separation_mult,
            self.age_entry.mult_15_24,
            self.age_entry.mult_25_54,
            self.age_entry.mult_55_plus,
            self.age_reemployment.mult_15_24,
            self.age_reemployment.mult_25_54,
            self.age_reemployment.mult_55_plus,
            self.age_scar.mult_15_24,
            self.age_scar.mult_25_34,
            self.age_scar.mult_35_44,
            self.age_scar.mult_45_54,
            self.age_scar.mult_55_plus,
        ];
        for m in mults {
            if !(m.is_finite() && m > 0.0) {
                return Err(UnemploymentError::InvalidData(format!(
                    "class/age multiplier {m} must be finite and > 0"
                )));
            }
        }
        Ok(())
    }

    /// The separation multiplier for a class.
    pub fn separation_mult(&self, class: OccupationClass) -> f64 {
        match class {
            OccupationClass::ResearchTech => self.research_tech_separation_mult,
            OccupationClass::TransportationPlanner => self.transportation_planner_separation_mult,
        }
    }

    /// Whether a class is eligible for regular EI.
    pub fn ei_eligible(&self, class: OccupationClass) -> bool {
        match class {
            OccupationClass::ResearchTech => self.research_tech_ei_eligible,
            OccupationClass::TransportationPlanner => self.transportation_planner_ei_eligible,
        }
    }
}

// =====================================================================
// 4. Loaded data bundle
// =====================================================================

/// The vendored unemployment data: aggregate params + the class × age overlay.
/// Mirrors `DisabilityData`'s role as the sampler's data dependency.
#[derive(Debug, Clone)]
pub struct UnemploymentData {
    pub params: UnemploymentParams,
    pub overlay: ClassAgeOverlay,
}

impl UnemploymentData {
    /// Load both TOMLs from an `unemployment/` data directory.
    pub fn load_from_dir(dir: &Path) -> Result<Self, UnemploymentError> {
        Ok(Self {
            params: UnemploymentParams::load_from_file(&dir.join("params.toml"))?,
            overlay: ClassAgeOverlay::load_from_file(&dir.join("class_age.toml"))?,
        })
    }

    /// Default canonical path to the vendored unemployment data directory
    /// (`crates/sim/data/unemployment/`). Resolution precedence mirrors
    /// [`crate::disability::DisabilityData::default_dir`]:
    /// 1. `MERRILLFRONT_UNEMPLOYMENT_DIR` environment variable (absolute path).
    /// 2. `MERRILLFRONT_APP_ROOT` — explicitly selected installed resources.
    pub fn default_dir() -> Result<PathBuf, UnemploymentError> {
        Ok(crate::data_load::resolve_default_data_path(
            "MERRILLFRONT_UNEMPLOYMENT_DIR",
            "crates/sim/data/unemployment",
            "unemployment dir",
        )?)
    }

    pub fn load_default() -> Result<Self, UnemploymentError> {
        Self::load_from_dir(&Self::default_dir()?)
    }
}

// =====================================================================
// 5. Equity-drawdown tracker (pure) — the per-path running state
// =====================================================================

/// Running peak-to-current equity drawdown, accumulated per path because the
/// read-side `MarketProjection` keeps only the latest return (ADR 0060).
///
/// Tracks cumulative and peak log-equity from a notional unit at path start.
/// `drawdown()` returns `1 - exp(cum - peak) ∈ [0, 1]` — 0 at a new peak,
/// rising toward 1 as equity falls below its running peak.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct EquityDrawdownTracker {
    cum_log_equity: f64,
    peak_log_equity: f64,
}

impl Default for EquityDrawdownTracker {
    fn default() -> Self {
        // Start at a notional unit (log 0); the peak is the starting level.
        Self {
            cum_log_equity: 0.0,
            peak_log_equity: 0.0,
        }
    }
}

impl EquityDrawdownTracker {
    /// Fold one period's simple stock return `r` (e.g. -0.05 = a 5% drop) into
    /// the running log-equity and update the peak. Guards a return ≤ -100%
    /// (log undefined) by flooring the period multiplier at a tiny positive
    /// number — a path cannot lose more than everything.
    pub fn observe(&mut self, r: f64) {
        let mult = (1.0 + r).max(1e-9);
        self.cum_log_equity += mult.ln();
        if self.cum_log_equity > self.peak_log_equity {
            self.peak_log_equity = self.cum_log_equity;
        }
    }

    /// Current peak-to-current drawdown ∈ [0, 1]. 0 at a fresh peak.
    pub fn drawdown(&self) -> f64 {
        let dd = 1.0 - (self.cum_log_equity - self.peak_log_equity).exp();
        dd.clamp(0.0, 1.0)
    }
}

// =====================================================================
// 6. Pure hazard / duration / scar math (the calibrated core)
// =====================================================================

/// The market amplifier `m(D) ≥ 1` applied to the baseline separation hazard,
/// monotone non-decreasing in the drawdown `D ∈ [0,1]`. Calibrated so a deep
/// drawdown reaches the params.toml recession-entry-multiplier high end
/// (~`recession_high`×) while `D=0` gives 1× (the expansion baseline).
///
/// Shape: linear ramp from `1` at `D=0` to `recession_high` at the
/// `deep_drawdown_ref` reference depth, saturating at `recession_high` beyond.
/// `deep_drawdown_ref` is the equity drawdown that counts as a "deep
/// recession" for the amplifier's purposes — set to the historical
/// severe-bear reference of 0.40 (a 40% peak-to-trough equity decline, the
/// rough magnitude of 2008 / 2000–02 / 1973–74 S&P real drawdowns; the
/// amplifier's job is to reach the cited 2–3× by such a depth). Documented as a
/// shape parameter, not a separate vendored statistic — the vendored numbers
/// are the 1× and `recession_high` endpoints; this only fixes where the ramp
/// tops out.
fn market_amplifier(drawdown: f64, recession_high: f64) -> f64 {
    // Reference deep-drawdown depth at which the amplifier saturates at the
    // recession-entry-multiplier high end. See doc above — a shape parameter,
    // anchored to the historical severe-bear ~40% peak-to-trough magnitude.
    const DEEP_DRAWDOWN_REF: f64 = 0.40;
    let d = drawdown.clamp(0.0, 1.0);
    let frac = (d / DEEP_DRAWDOWN_REF).clamp(0.0, 1.0);
    1.0 + frac * (recession_high - 1.0)
}

/// The per-turn separation probability for a member of `class` and `age` at the
/// current `drawdown`:
///
/// `p_sep = involuntary_base_monthly · class_sep_mult(class)
///          · age_entry_mult(age) · market_amplifier(drawdown)`
///
/// Clamped into `[0, 1]` (it never can approach 1 at realistic inputs, but the
/// clamp keeps it a valid probability).
#[allow(clippy::too_many_arguments)]
fn separation_probability(
    drawdown: f64,
    age: u32,
    class: OccupationClass,
    params: &UnemploymentParams,
    overlay: &ClassAgeOverlay,
) -> f64 {
    let base = params.involuntary_base_monthly;
    let class_mult = overlay.separation_mult(class);
    let age_mult = overlay.age_entry.at(age);
    let amp = market_amplifier(drawdown, params.recession_entry_multiplier[1]);
    (base * class_mult * age_mult * amp).clamp(0.0, 1.0)
}

/// The per-turn re-employment (exit) hazard for a member of `age`:
/// `reemployment_hazard_monthly · age_reemployment_mult(age)`. Clamped into
/// `(0, 1]`. Used as the geometric per-month job-finding probability.
fn reemployment_hazard(age: u32, params: &UnemploymentParams, overlay: &ClassAgeOverlay) -> f64 {
    let h = params.reemployment_hazard_monthly * overlay.age_reemployment.at(age);
    h.clamp(1e-6, 1.0)
}

/// Draw the unemployment-spell duration in months from a geometric exit process
/// with per-month hazard `h`: number of months until the first "found a job"
/// success, i.e. `floor(ln(u)/ln(1-h)) + 1` for `u ∈ (0,1)`. Minimum 1 month.
/// Capped at `max_remaining` (the horizon tail).
fn draw_duration_months(u: f64, h: f64, max_remaining: u32) -> u32 {
    if max_remaining == 0 {
        return 0;
    }
    let h = h.clamp(1e-6, 1.0 - 1e-12);
    let u = u.clamp(1e-12, 1.0 - 1e-12);
    // Geometric: P(spell ends exactly at month k) = (1-h)^(k-1) · h.
    // Inverse-CDF: k = floor(ln(1-u)/ln(1-h)) + 1.
    let k = ((1.0 - u).ln() / (1.0 - h).ln()).floor() as i64 + 1;
    (k.clamp(1, max_remaining as i64)) as u32
}

/// The permanent multiplicative wage scar drawn at separation. Returns the
/// fraction of wage RETAINED after the scar (e.g. 0.85 = a 15% permanent
/// step-down). Deeper (smaller retained fraction) for recession-timed and for
/// older separations:
///
/// `scar_drop = lerp(scar_band[lo,hi], u) · age_scar_mult(age)`,
/// retained = `1 - scar_drop`. The band is the recession band when the
/// separation drawdown is at/above the recession threshold, else the expansion
/// band. `u ∈ [0,1]` places the draw within the band.
fn draw_scar_retained(
    u: f64,
    drawdown: f64,
    age: u32,
    params: &UnemploymentParams,
    overlay: &ClassAgeOverlay,
) -> f64 {
    // Recession-timed separation if the drawdown is at/above the depth where
    // the market amplifier has reached its recession high (the same
    // DEEP_DRAWDOWN_REF the amplifier saturates at). We use half that depth as
    // the "recession-timed scar" threshold: a separation in a clear drawdown
    // (≥20%) draws from the recession band. Documented shape parameter.
    const RECESSION_SCAR_DRAWDOWN_THRESHOLD: f64 = 0.20;
    let band = if drawdown >= RECESSION_SCAR_DRAWDOWN_THRESHOLD {
        params.recession_scar
    } else {
        params.base_scar_expansion
    };
    let u = u.clamp(0.0, 1.0);
    let drop_base = band[0] + u * (band[1] - band[0]);
    let drop = (drop_base * overlay.age_scar.at(age)).clamp(0.0, 0.95);
    1.0 - drop
}

/// EI weekly benefit for an insurable annual wage: `min(replacement_rate ·
/// wage/52, max_weekly_benefit)` and also capped via the MIE. Returns CAD/wk.
fn ei_weekly_benefit(annual_insurable_wage: f64, ei: &EiStatutory) -> f64 {
    let insurable = annual_insurable_wage
        .min(ei.max_insurable_earnings)
        .max(0.0);
    let weekly = ei.replacement_rate * insurable / 52.0;
    weekly.min(ei.max_weekly_benefit)
}

/// EI regular-benefit duration in WEEKS as a function of the contemporaneous
/// equity drawdown (a proxy for the regional unemployment rate — the statutory
/// duration rises with regional U, the built-in recession-coupling channel).
/// Ramps from the statutory minimum at `D=0` to the maximum at the deep-
/// drawdown reference, saturating beyond.
fn ei_duration_weeks(drawdown: f64, ei: &EiStatutory) -> u32 {
    const DEEP_DRAWDOWN_REF: f64 = 0.40;
    let d = drawdown.clamp(0.0, 1.0);
    let frac = (d / DEEP_DRAWDOWN_REF).clamp(0.0, 1.0);
    let span = (ei.duration_weeks[1] - ei.duration_weeks[0]) as f64;
    (ei.duration_weeks[0] as f64 + frac * span).round() as u32
}

// =====================================================================
// 7. PathState — per-member running state (NOT a sealed calendar)
// =====================================================================

/// Per-member employment status within a path.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
enum EmploymentStatus {
    /// Currently earning; the running monthly wage (live, reflecting any
    /// applied scar from a prior spell — starts at the discovered init wage).
    Employed { monthly_wage: Currency<USD> },
    /// In an unemployment spell that began at `separated_month` and will end
    /// (re-employment emitted) at `reemploy_month`; the wage to restart at is
    /// the frozen scarred wage.
    Unemployed {
        separated_month: u32,
        reemploy_month: u32,
        scarred_monthly_wage: Currency<USD>,
    },
}

/// Per-member unemployment state for one path. Carries the running drawdown
/// tracker, the salary-stream identity (from the shared seam), the occupation
/// class, and the current employment status.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
struct MemberState {
    class: OccupationClass,
    /// The discovered salary stream (id + init amount + social-insurance facet).
    salary: SalaryStream,
    /// Running peak-to-current equity drawdown for this member's path.
    drawdown: EquityDrawdownTracker,
    status: EmploymentStatus,
}

/// Per-path unemployment state. Unlike the pre-drawn samplers this is NOT a
/// sealed calendar — entry is decided per turn from the running drawdown.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct UnemploymentPathState {
    members: BTreeMap<MemberId, MemberState>,
}

impl UnemploymentPathState {
    pub(crate) fn validate_checkpoint(&self) -> Result<(), &'static str> {
        for state in self.members.values() {
            if !state.drawdown.cum_log_equity.is_finite()
                || !state.drawdown.peak_log_equity.is_finite()
                || state.drawdown.cum_log_equity > state.drawdown.peak_log_equity
            {
                return Err("invalid archived unemployment drawdown");
            }
            if matches!(state.status, EmploymentStatus::Unemployed { separated_month, reemploy_month, .. }
                if reemploy_month < separated_month)
            {
                return Err("invalid archived unemployment interval");
            }
        }
        Ok(())
    }
    /// Number of members with a discovered income stream being tracked (the
    /// earners; members without an earned-income stream are not tracked).
    pub fn tracked_member_count(&self) -> usize {
        self.members.len()
    }
}

// =====================================================================
// 8. The sampler
// =====================================================================

/// Domain-separation constants for the per-draw seeds INSIDE the unemployment
/// sampler. Independent irrational-derived odd constants so the
/// separation / duration / scar draws don't alias each other or other
/// samplers' streams.
const SEP_MIX: u64 = 0xA0761D6478BD642F; // wyhash-derived odd constant
const DUR_MIX: u64 = 0xE7037ED1A0B428DB;
const SCAR_MIX: u64 = 0x8EBC6AF09C88C6E3;

/// `UnemploymentSampler` — market-conditioned, class × age income-stream
/// interruption. Holds the vendored data + the per-member occupation-class
/// assignment. Per-turn (after market): reads the realized drawdown, draws
/// Bernoulli separations, freezes spell duration + the permanent wage scar, and
/// emits the income stop / EI / re-employment cashflow events.
pub struct UnemploymentSampler {
    data: UnemploymentData,
    sampler_id: SamplerId,
    /// Per-member occupation-class OVERRIDE (tests). Members absent here have
    /// their class derived from the salary's social-insurance facet at
    /// `init_path` (see [`Self::class_for`]): T4 → planner (EI), else
    /// research/tech (no EI).
    class_by_member: BTreeMap<MemberId, OccupationClass>,
    /// The equity symbol whose return drives the drawdown tracker.
    stocks_symbol: Symbol,
    /// TEST SEAM (bead rygi): an ABSOLUTE per-turn separation-probability pin.
    /// `None` (the only non-test value) ⇒ the normal market-conditioned hazard.
    /// `Some(p)` ⇒ every employed member's per-turn separation probability is
    /// forced to `p`, short-circuiting the drawdown/class/age computation. See
    /// [`Self::with_separation_probability_pin`].
    separation_pin: Option<f64>,
}

impl UnemploymentSampler {
    /// Build a sampler from loaded data. Each member's occupation class is
    /// derived from its salary's social-insurance facet at `init_path` (T4 →
    /// planner/EI, else research/tech/no-EI) unless an explicit
    /// [`Self::with_member_class`] override is set (tests). The stocks symbol
    /// defaults to `SYNTH_STOCKS` (the block-bootstrap equity leg).
    pub fn new(data: UnemploymentData, sampler_id: SamplerId) -> Self {
        Self {
            data,
            sampler_id,
            class_by_member: BTreeMap::new(),
            stocks_symbol: Symbol::new("SYNTH_STOCKS"),
            separation_pin: None,
        }
    }

    /// Build the canonical sampler from the default vendored data directory.
    pub fn load_default(sampler_id: SamplerId) -> Result<Self, UnemploymentError> {
        Ok(Self::new(UnemploymentData::load_default()?, sampler_id))
    }

    /// Assign a member's occupation class (explicit configuration seam).
    pub fn with_member_class(mut self, member: MemberId, class: OccupationClass) -> Self {
        self.class_by_member.insert(member, class);
        self
    }

    /// TEST SEAM (bead rygi; reused by gr9g). Pin the per-turn separation
    /// probability to an ABSOLUTE constant `p ∈ [0, 1]`, bypassing the
    /// market-conditioned drawdown × class × age computation.
    ///
    /// - `0.0` ⇒ INERT: `u_sep < 0.0` is never true, so no member ever
    ///   separates — the income streams are untouched regardless of the market.
    /// - `1.0` ⇒ FORCED: `u_sep < 1.0` is always true, so each employed member
    ///   separates the first turn it is eligible (`m_target < len_months`),
    ///   deterministically given the seed.
    ///
    /// This is an ABSOLUTE probability, NOT a multiplier on the baseline hazard:
    /// a multiplier would still ride the contemporaneous market drawdown term,
    /// so a "forced" arm and an "inert" arm holding the same market path would
    /// differ by both the separation AND the residual market term. The absolute
    /// pin makes the separation event the ONLY difference between two arms that
    /// share a market path — the clean A/B attribution the v3.0.0 hazard
    /// integration test (P1) and the intervention work (gr9g) require.
    ///
    /// CRUCIAL: even when pinned, the per-turn drawdown fold and the per-member
    /// Bernoulli draw `u_sep` still run unchanged (only the comparison threshold
    /// `p_sep` is replaced), so the per-path RNG stream stays bit-aligned with
    /// an un-pinned run and the market path is genuinely held identical across
    /// arms. Not calling this leaves behavior exactly as before.
    pub fn with_separation_probability_pin(mut self, p: f64) -> Self {
        self.separation_pin = Some(p.clamp(0.0, 1.0));
        self
    }

    /// `&mut` form of [`Self::with_separation_probability_pin`] for the
    /// build-then-force-inert pattern used by the `finplan score`
    /// `--unemployment` what-if toggle (mirrors `DisabilitySampler`'s
    /// `set_default_occupation`): the binary builds the production canonical
    /// chain, then mutates this sampler inert (`0.0`) when the flag is off,
    /// leaving the other three margins bit-identical per seed.
    pub fn set_separation_probability_pin(&mut self, p: f64) {
        self.separation_pin = Some(p.clamp(0.0, 1.0));
    }

    /// Override the equity symbol the drawdown tracker reads (tests use the
    /// same `SYNTH_STOCKS` default as production, so this is rarely needed).
    pub fn with_stocks_symbol(mut self, symbol: Symbol) -> Self {
        self.stocks_symbol = symbol;
        self
    }

    /// Resolve a member's occupation class. An EXPLICIT `with_member_class`
    /// override (tests) wins; otherwise the class is derived from the member's
    /// salary social-insurance facet so production reflects the household's
    /// `employer` field: a CA T4 employee (`CaCppEiEmployee`) is
    /// the `TransportationPlanner` class (EI-eligible), and any self-employed /
    /// non-payroll earner is `ResearchTech` (no regular EI). Without
    /// this, every member fell through to the `ResearchTech` default and eligible employees
    /// never collected their modeled EI.
    fn class_for(&self, member: MemberId, salary: &SalaryStream) -> OccupationClass {
        if let Some(explicit) = self.class_by_member.get(&member).copied() {
            return explicit;
        }
        match salary.social_insurance {
            SocialInsuranceFacet::CaCppEiEmployee => OccupationClass::TransportationPlanner,
            _ => OccupationClass::ResearchTech,
        }
    }

    /// Borrow the loaded data (for tests).
    pub fn data(&self) -> &UnemploymentData {
        &self.data
    }
}

/// EI income facet bag: it IS taxable income (T4E-reported government benefit).
/// Tagged `EmploymentSalary` so the tax engine taxes it as it taxes other
/// salary income (per the params.toml `benefits_taxable` note). Income
/// category; independent path-dependence (once emitted the stream is
/// unconditional — the gating lives in the sampler).
fn ei_facets(currency: cashflow::CurrencyFacet) -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: SocialInsuranceFacet::None,
        // b3kq: the EI magnitude derives from the source salary's NATIVE
        // wage (capped by the CAD statutory MIE), so the benefit carries
        // the SOURCE stream's currency — taken by signature so an emitter
        // cannot forget it. For an EI-eligible (CA-regime) member the
        // source salary is CAD in production, which is also the statutory
        // payment currency.
        currency,
    }
}

/// Read a `Currency<USD>` monthly amount as f64.
fn currency_to_f64(c: Currency<USD>) -> f64 {
    c.to_f64_lossy()
}

impl Sampler for UnemploymentSampler {
    type PathState = UnemploymentPathState;

    fn init_path(&self, view: &SimView, _seed: u64) -> Self::PathState {
        // Discover each member's salary stream via the SHARED income seam.
        let salary_by_member = member_salary_streams(view);
        let mut members: BTreeMap<MemberId, MemberState> = BTreeMap::new();
        for (member, salary) in salary_by_member {
            let class = self.class_for(member, &salary);
            members.insert(
                member,
                MemberState {
                    class,
                    salary,
                    drawdown: EquityDrawdownTracker::default(),
                    status: EmploymentStatus::Employed {
                        monthly_wage: salary.amount_per_month,
                    },
                },
            );
        }
        UnemploymentPathState { members }
    }

    fn sample(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        use rand::Rng;
        let mut emitted = Vec::new();
        let m_target = t.months_since(view.horizon().start_at);
        let at = crate::sampler_util::first_of_month(t);
        let len_months = view.horizon().len_months();

        // The realized stock return through the PREVIOUS turn (the runner folds
        // this turn's market emission only AFTER the whole chain fires — ADR
        // 0053). `None` (no observation yet, e.g. turn 0) folds as 0.0.
        let realized_return = view
            .market()
            .latest_return_f64(&self.stocks_symbol)
            .unwrap_or(0.0);

        let start_date: Date = view.horizon().start_at.date();
        let household = view.household();
        let params = &self.data.params;
        let overlay = &self.data.overlay;

        // One RNG per draw-kind. CRUCIAL difference from the pre-drawn samplers
        // (disability/mortality seed once at init_path and consume the whole
        // stream there): this sampler is called fresh every turn, so the RNG
        // must be seeded with the TURN INDEX mixed in — otherwise every turn
        // would re-draw the same first value and the per-turn Bernoulli would
        // be perfectly correlated across turns (a real bug found in testing).
        // Mixing `m_target` via a multiplicative hash gives each (seed, turn) a
        // distinct, deterministic stream; the sorted-MemberId BTreeMap loop
        // then advances each stream deterministically across members within the
        // turn.
        let turn_mix = (m_target as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut sep_rng = ChaCha8Rng::seed_from_u64(seed ^ SEP_MIX ^ turn_mix);
        let mut dur_rng = ChaCha8Rng::seed_from_u64(seed ^ DUR_MIX ^ turn_mix);
        let mut scar_rng = ChaCha8Rng::seed_from_u64(seed ^ SCAR_MIX ^ turn_mix);

        for (member, ms) in state.members.iter_mut() {
            // Fold the realized return into THIS member's drawdown tracker
            // first (every member shares the same market, but each carries its
            // own tracker for clarity / future per-member regimes).
            ms.drawdown.observe(realized_return);
            let drawdown = ms.drawdown.drawdown();

            // Current age (re-evaluated each turn as age advances). If the
            // household can't supply an age, skip this member this turn.
            let Some(age) = household.age_at(*member, month_offset_to_date(start_date, m_target))
            else {
                // Still consume one draw per kind so the stream stays aligned
                // across processes regardless of age availability.
                let _: f64 = sep_rng.r#gen();
                continue;
            };

            match ms.status {
                EmploymentStatus::Employed { monthly_wage } => {
                    // bead rygi test seam: an absolute pin replaces the
                    // market-conditioned hazard at exactly this threshold.
                    // `u_sep` is still drawn below (stream stays aligned); only
                    // the comparison value changes. `None` ⇒ unchanged.
                    let p_sep = match self.separation_pin {
                        Some(p) => p,
                        None => separation_probability(drawdown, age, ms.class, params, overlay),
                    };
                    let u_sep: f64 = sep_rng.r#gen();
                    // A member can only LOSE a job they currently hold: gate the
                    // separation on the salary being ACTIVE this month (`start <=
                    // now < end`). Without this, a member whose salary starts in
                    // the future (e.g. a child's materialized adult-phase income)
                    // is "employed" from month 0, and a pre-start separation
                    // restarts the stream EARLY — pulling income forward. `u_sep`
                    // is still drawn above unconditionally (stream stays aligned).
                    let salary_active =
                        at >= ms.salary.start && ms.salary.end.is_none_or(|e| at < e);
                    if salary_active && u_sep < p_sep && m_target < len_months {
                        // --- SEPARATION this turn ---
                        // prv4: read the LIVE salary from the path log — the
                        // single source of truth shared with the disability
                        // sampler. `current` carries an in-force disability
                        // reduction; `unimpaired` is the wage absent it. On
                        // disability-free paths both equal `monthly_wage`
                        // byte-for-byte.
                        let live = crate::income_seam::live_salary_read(view, *member, at);
                        let live_id = live.map(|l| l.latest_id).unwrap_or(ms.salary.id);
                        let current_wage = live.map(|l| l.current_amount).unwrap_or(monthly_wage);
                        let unimpaired_wage =
                            live.map(|l| l.unimpaired_amount).unwrap_or(monthly_wage);
                        // Stop the live salary stream at this month with the
                        // employment-ended reason.
                        emitted.push(crate::sampler_util::emit(
                            &self.sampler_id,
                            &CashflowEvent::RecurringIncomeStopped {
                                id: live_id,
                                at,
                                reason: StopReason::EmploymentEnded,
                            },
                            t,
                            seed,
                            event_id_counter,
                        ));

                        // Freeze the spell: geometric re-employment duration +
                        // permanent wage scar, drawn from the drawdown/age/class
                        // AT SEPARATION. The scar multiplies the UNIMPAIRED
                        // live wage: a permanent trajectory effect must not
                        // compound a temporary disability cut (prv4) — the
                        // in-force cut is re-applied at restart instead.
                        let h = reemployment_hazard(age, params, overlay);
                        let u_dur: f64 = dur_rng.r#gen();
                        let max_remaining = len_months - m_target;
                        let duration = draw_duration_months(u_dur, h, max_remaining);
                        let reemploy_month = m_target + duration;

                        let u_scar: f64 = scar_rng.r#gen();
                        let retained = draw_scar_retained(u_scar, drawdown, age, params, overlay);
                        let live_wage_f64 = currency_to_f64(unimpaired_wage);
                        let scarred_wage = Currency::<USD>::new(
                            crate::sampler_util::decimal_from_f64(live_wage_f64 * retained),
                        );

                        // EI for EI-eligible classes (T4). Self-employed
                        // (research/tech) get NO regular EI — income → 0 for the
                        // whole gap.
                        if overlay.ei_eligible(ms.class) {
                            // Statutory EI: starts after the 1-week waiting
                            // period; pays the weekly benefit (55% of insurable
                            // earnings to the MIE cap) for a regional-U-driven
                            // duration. Modeled monthly: weekly benefit ×
                            // (52/12) weeks/month.
                            let ei = &params.ei;
                            // Insurable earnings are the earnings ACTUALLY
                            // being paid — the disability-reduced wage when a
                            // cut is in force (prv4), not the unimpaired one.
                            let annual_insurable = currency_to_f64(current_wage) * 12.0;
                            let weekly = ei_weekly_benefit(annual_insurable, ei);
                            let monthly_ei = weekly * (52.0 / 12.0);
                            let ei_weeks = ei_duration_weeks(drawdown, ei);
                            // Waiting period delays the start; cap the EI run at
                            // the earlier of (benefit weeks elapsed) and
                            // re-employment.
                            let wait_months = weeks_to_whole_months(ei.waiting_period_weeks);
                            let ei_benefit_months = weeks_to_whole_months(ei_weeks).max(1);
                            let ei_start_month = m_target + wait_months;
                            if ei_start_month < reemploy_month && ei_start_month < len_months {
                                let ei_end_month = (ei_start_month + ei_benefit_months - 1)
                                    .min(reemploy_month.saturating_sub(1))
                                    .min(len_months.saturating_sub(1));
                                let ei_id = RecurringId::from_path_local(seed, *event_id_counter);
                                *event_id_counter += 1;
                                emitted.push(crate::sampler_util::emit(
                                    &self.sampler_id,
                                    &CashflowEvent::RecurringIncomeStarted {
                                        id: ei_id,
                                        category: "ei_regular_benefit".into(),
                                        member: *member,
                                        amount_per_period: Currency::<USD>::new(
                                            crate::sampler_util::decimal_from_f64(monthly_ei),
                                        ),
                                        period: Period::Monthly,
                                        start: month_offset_to_date(start_date, ei_start_month),
                                        end: Some(month_offset_to_date(start_date, ei_end_month)),
                                        facets: ei_facets(ms.salary.currency),
                                    },
                                    t,
                                    seed,
                                    event_id_counter,
                                ));
                            }
                        }

                        ms.status = EmploymentStatus::Unemployed {
                            separated_month: m_target,
                            reemploy_month,
                            scarred_monthly_wage: scarred_wage,
                        };
                    }
                }
                EmploymentStatus::Unemployed {
                    reemploy_month,
                    scarred_monthly_wage,
                    ..
                } => {
                    // No separation draw while already unemployed (consume one
                    // sep draw to keep the stream aligned across members).
                    let _: f64 = sep_rng.r#gen();
                    if m_target == reemploy_month && m_target < len_months {
                        // --- RE-EMPLOYMENT this turn --- restart income at the
                        // frozen scarred wage with a NEW RecurringId (the
                        // original stream was stopped; schedule_from_log
                        // segments on the new id). Preserve the original
                        // tax/social-insurance facets so the restarted salary is
                        // taxed identically.
                        let new_id = RecurringId::from_path_local(seed, *event_id_counter);
                        *event_id_counter += 1;
                        // prv4: re-apply an IN-FORCE disability reduction to
                        // the restarted wage — the scar froze the UNIMPAIRED
                        // wage, so without this a mid-disability restart would
                        // silently erase the cut (income overstated until
                        // recovery). Applied via the SAME amount algebra the
                        // cashflow projection uses for the onset Modified
                        // (cashflow::apply_change), so a restart-then-recover
                        // path reconciles byte-for-byte. Disability-free
                        // paths: no-op.
                        let restart_wage =
                            match crate::income_seam::live_salary_read(view, *member, at)
                                .and_then(|l| l.in_force_loss)
                            {
                                Some(loss) => cashflow::apply_change(
                                    scarred_monthly_wage,
                                    &cashflow::RecurringChange::PercentIncrease(-loss),
                                ),
                                None => scarred_monthly_wage,
                            };
                        emitted.push(crate::sampler_util::emit(
                            &self.sampler_id,
                            &CashflowEvent::RecurringIncomeStarted {
                                id: new_id,
                                category: "salary".into(),
                                member: *member,
                                amount_per_period: restart_wage,
                                period: Period::Monthly,
                                start: at,
                                // Restart terminates at the ORIGINAL stream's end
                                // (the plan's `end_year`), NOT open-ended to the
                                // horizon — otherwise a single separation converts
                                // a finite-career salary into one paying decades of
                                // spurious post-retirement income.
                                end: ms.salary.end,
                                facets: salary_facets(
                                    ms.salary.tax,
                                    ms.salary.social_insurance,
                                    ms.salary.currency,
                                ),
                            },
                            t,
                            seed,
                            event_id_counter,
                        ));
                        // Re-employed: the live wage is now the scarred wage,
                        // and the stream identity moves to the new id so a
                        // subsequent separation stops the RIGHT stream.
                        ms.salary = SalaryStream {
                            id: new_id,
                            amount_per_month: scarred_monthly_wage,
                            social_insurance: ms.salary.social_insurance,
                            // Preserve the pre-separation tax character (oyrz)
                            // so a later separation re-stops/re-starts under the
                            // same character.
                            tax: ms.salary.tax,
                            // Preserve the original active window across restarts so
                            // a second spell's restart still terminates correctly.
                            start: ms.salary.start,
                            end: ms.salary.end,
                            // Preserve the original denomination (pjhu). The
                            // re-emitted RecurringIncomeStarted's facet still
                            // routes through `salary_facets` (USD; CAD
                            // re-employment income is a documented deferral
                            // there) — this only keeps the in-memory record
                            // faithful for any later derived-flow consumer.
                            currency: ms.salary.currency,
                        };
                        ms.status = EmploymentStatus::Employed {
                            // The UNIMPAIRED scarred wage; an in-force
                            // disability cut lives in the log (prv4 fold), not
                            // in this bookkeeping snapshot.
                            monthly_wage: scarred_monthly_wage,
                        };
                    }
                }
            }
        }
        emitted
    }
}

/// The restarted-salary facet bag: re-tags the restarted salary stream with
/// the member's PRE-SEPARATION tax character (`tax`) and original social-
/// insurance regime, so the tax engine treats the restarted income identically
/// to the original (bead oyrz).
fn salary_facets(
    tax: TaxFacet,
    social_insurance: SocialInsuranceFacet,
    currency: cashflow::CurrencyFacet,
) -> FacetBag {
    // oyrz: preserve the discovered tax character. A self-employed
    // (research/tech) earner's restarted income stays `SelfEmploymentNet`
    // (T1 line 13500 / Sch C), NOT flattened to `EmploymentSalary` (which would
    // wrongly route it onto the T4 line + CPP-employee base). EI eligibility is
    // unaffected — it rides on the occupation class, not this facet.
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax,
        social_insurance,
        // b3kq: the scarred wage is the live NATIVE wage × retention, so
        // the restarted stream keeps the SOURCE salary's denomination.
        // Pre-fix this hardcoded Usd: one separation permanently
        // re-denominated a CAD salary as USD at face value (~+37% real).
        currency,
    }
}

/// Date at month-offset `m` from `start_date`, first of month. Used for the
/// per-turn age re-evaluation and the EI stream start/end dates.
fn month_offset_to_date(start_date: Date, m: u32) -> Date {
    let start_ym = YearMonth::from_date(start_date);
    let ym = start_ym.add_months(m as usize);
    Date::from_ymd(ym.year(), ym.month(), 1).expect("offset month is a valid first-of-month")
}

/// Whole months spanned by `weeks` (ceil at the 52/12 weeks-per-month rate),
/// for converting statutory week-denominated EI quantities to the monthly
/// model. 1 week → 1 month (a partial month rounds up so the waiting period
/// always delays at least one month).
fn weeks_to_whole_months(weeks: u32) -> u32 {
    let wpm = 52.0 / 12.0;
    (weeks as f64 / wpm).ceil() as u32
}

#[cfg(test)]
mod tests {
    use super::*;

    fn data_dir() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/unemployment")
    }

    fn load_data() -> UnemploymentData {
        UnemploymentData::load_from_dir(&data_dir()).expect("load vendored unemployment data")
    }

    // ----- data loading -----

    #[test]
    fn loads_vendored_params_and_overlay() {
        let d = load_data();
        // params.toml key figures (the cited constants).
        assert!((d.params.involuntary_base_monthly - 0.003).abs() < 1e-12);
        assert_eq!(d.params.recession_entry_multiplier, [2.0, 3.0]);
        assert!((d.params.reemployment_hazard_monthly - 0.213).abs() < 1e-12);
        assert_eq!(d.params.base_scar_expansion, [0.10, 0.15]);
        assert_eq!(d.params.recession_scar, [0.20, 0.25]);
        // EI statutory (as-of 2026).
        assert!((d.params.ei.replacement_rate - 0.55).abs() < 1e-12);
        assert!((d.params.ei.max_insurable_earnings - 68_900.0).abs() < 1e-9);
        assert!((d.params.ei.max_weekly_benefit - 729.0).abs() < 1e-9);
        assert_eq!(d.params.ei.duration_weeks, [14, 45]);
        assert_eq!(d.params.ei.waiting_period_weeks, 1);
        // class_age.toml overlay key figures.
        assert!((d.overlay.separation_mult(OccupationClass::ResearchTech) - 0.46).abs() < 1e-12);
        assert!(
            (d.overlay
                .separation_mult(OccupationClass::TransportationPlanner)
                - 0.34)
                .abs()
                < 1e-12
        );
        // EI eligibility by class — the per-member contractor(no-EI)/employee(EI) split.
        assert!(!d.overlay.ei_eligible(OccupationClass::ResearchTech));
        assert!(
            d.overlay
                .ei_eligible(OccupationClass::TransportationPlanner)
        );
        // Age multipliers (reference cells = 1.0).
        assert!((d.overlay.age_entry.mult_25_54 - 1.0).abs() < 1e-12);
        assert!((d.overlay.age_entry.mult_15_24 - 2.38).abs() < 1e-12);
        assert!((d.overlay.age_entry.mult_55_plus - 0.85).abs() < 1e-12);
        assert!((d.overlay.age_reemployment.mult_25_54 - 1.0).abs() < 1e-12);
        assert!((d.overlay.age_scar.mult_35_44 - 1.0).abs() < 1e-12);
        assert!((d.overlay.age_scar.mult_55_plus - 1.40).abs() < 1e-12);
    }

    // ----- drawdown tracker (peak-to-current logic) -----

    #[test]
    fn drawdown_tracker_zero_at_fresh_peak_and_after_gains() {
        let mut t = EquityDrawdownTracker::default();
        assert!((t.drawdown() - 0.0).abs() < 1e-12, "no obs → no drawdown");
        t.observe(0.05); // +5% → new peak
        assert!((t.drawdown() - 0.0).abs() < 1e-12, "gain sets a new peak");
        t.observe(0.02); // +2% → new peak again
        assert!((t.drawdown() - 0.0).abs() < 1e-12);
    }

    #[test]
    fn drawdown_tracker_tracks_peak_to_current_decline() {
        let mut t = EquityDrawdownTracker::default();
        t.observe(0.10); // peak at +10%
        t.observe(-0.20); // fall 20% from there
        // Drawdown = 1 - (1.10 * 0.80)/1.10 = 1 - 0.80 = 0.20.
        assert!(
            (t.drawdown() - 0.20).abs() < 1e-9,
            "20% decline from peak → 0.20 drawdown, got {}",
            t.drawdown()
        );
    }

    #[test]
    fn drawdown_tracker_recovers_toward_zero_on_rebound() {
        let mut t = EquityDrawdownTracker::default();
        t.observe(-0.30); // down 30% (new running low; peak was the start)
        let deep = t.drawdown();
        assert!(deep > 0.29 && deep < 0.31, "≈30% drawdown, got {deep}");
        // Rebound back above the prior peak → drawdown returns to 0.
        t.observe(0.50); // 0.70 * 1.50 = 1.05 > 1.0 peak
        assert!(
            (t.drawdown() - 0.0).abs() < 1e-12,
            "rebound above peak → 0 drawdown, got {}",
            t.drawdown()
        );
    }

    #[test]
    fn drawdown_tracker_floors_at_total_loss() {
        let mut t = EquityDrawdownTracker::default();
        t.observe(-1.5); // return < -100% guarded
        let dd = t.drawdown();
        assert!(
            (0.0..=1.0).contains(&dd),
            "drawdown stays in [0,1], got {dd}"
        );
        assert!(dd > 0.999, "near-total loss → drawdown ≈ 1, got {dd}");
    }

    // ----- market amplifier monotonic in drawdown -----

    #[test]
    fn market_amplifier_is_one_at_no_drawdown_and_monotone() {
        let high = 3.0;
        assert!(
            (market_amplifier(0.0, high) - 1.0).abs() < 1e-12,
            "no drawdown → 1x"
        );
        // Monotone non-decreasing in drawdown.
        let mut prev = market_amplifier(0.0, high);
        for i in 1..=40 {
            let d = i as f64 / 100.0;
            let amp = market_amplifier(d, high);
            assert!(
                amp >= prev - 1e-12,
                "amplifier must be non-decreasing at d={d}"
            );
            prev = amp;
        }
    }

    #[test]
    fn market_amplifier_reaches_recession_high_at_deep_drawdown() {
        let high = 3.0;
        // At/above the deep-drawdown reference it saturates at the high end.
        assert!((market_amplifier(0.40, high) - high).abs() < 1e-9);
        assert!(
            (market_amplifier(0.80, high) - high).abs() < 1e-9,
            "saturates beyond ref"
        );
        // At a mild drawdown it sits strictly between 1 and the high end.
        let mild = market_amplifier(0.10, high);
        assert!(
            mild > 1.0 && mild < high,
            "mild drawdown is between 1x and 3x: {mild}"
        );
    }

    // ----- separation probability: class × age × market structure -----

    #[test]
    fn separation_probability_rises_with_drawdown() {
        let d = load_data();
        let p0 = separation_probability(
            0.0,
            40,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        let p_deep = separation_probability(
            0.40,
            40,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        assert!(p_deep > p0, "deeper drawdown → higher separation prob");
        // The deep-drawdown prob should be ~3x the expansion prob (the
        // recession-entry-multiplier high end), holding class+age fixed.
        assert!(
            (p_deep / p0 - 3.0).abs() < 1e-6,
            "deep-drawdown amplifier ≈ 3x: {} vs {}",
            p_deep,
            p0
        );
    }

    #[test]
    fn separation_probability_higher_for_young_than_prime_age() {
        let d = load_data();
        let young = separation_probability(
            0.0,
            22,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        let prime = separation_probability(
            0.0,
            40,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        let older = separation_probability(
            0.0,
            60,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        assert!(
            young > prime,
            "youth churn → higher separation than prime age"
        );
        assert!(older < prime, "older → lower separation than prime age");
    }

    #[test]
    fn separation_probability_planner_below_research_tech() {
        // Planner separation multiplier (0.34) < research/tech (0.46), so at
        // equal age + market the planner's separation prob is lower.
        let d = load_data();
        let rt = separation_probability(
            0.10,
            40,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        let tp = separation_probability(
            0.10,
            40,
            OccupationClass::TransportationPlanner,
            &d.params,
            &d.overlay,
        );
        assert!(tp < rt, "planner ({tp}) below research/tech ({rt})");
    }

    #[test]
    fn separation_probability_calibrates_to_lfs_class_age_targets() {
        // The expansion (no-drawdown) prime-age separation prob equals the
        // vendored baseline × class mult × age mult (1.0 at 25–54). This is the
        // calibration anchor: the sampler reproduces params×overlay exactly.
        let d = load_data();
        let p = separation_probability(
            0.0,
            40,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        let expected = 0.003 * 0.46 * 1.0 * 1.0;
        assert!((p - expected).abs() < 1e-12, "got {p}, expected {expected}");
        // Youth research/tech: × 2.38 age-entry multiplier.
        let py = separation_probability(
            0.0,
            20,
            OccupationClass::ResearchTech,
            &d.params,
            &d.overlay,
        );
        assert!((py - 0.003 * 0.46 * 2.38).abs() < 1e-12);
    }

    // ----- re-employment duration distribution -----

    #[test]
    fn reemployment_hazard_declines_with_age() {
        let d = load_data();
        let young = reemployment_hazard(22, &d.params, &d.overlay);
        let prime = reemployment_hazard(40, &d.params, &d.overlay);
        let older = reemployment_hazard(60, &d.params, &d.overlay);
        assert!(young > prime, "youth re-employ faster (higher hazard)");
        assert!(older < prime, "older re-employ slower (lower hazard)");
        // Prime-age hazard equals the vendored all-ages baseline (mult 1.0).
        assert!((prime - 0.213).abs() < 1e-12);
    }

    #[test]
    fn duration_geometric_mean_matches_hazard_inverse() {
        // For a geometric exit with per-month hazard h, the mean spell ≈ 1/h.
        // Draw many durations at the prime-age hazard and check the sample mean
        // lands near 1/h = 1/0.213 ≈ 4.7 months.
        let d = load_data();
        let h = reemployment_hazard(40, &d.params, &d.overlay);
        let n = 20_000u32;
        let mut rng = ChaCha8Rng::seed_from_u64(0xDEADBEEF);
        let mut sum = 0u64;
        for _ in 0..n {
            use rand::Rng;
            let u: f64 = rng.r#gen();
            sum += draw_duration_months(u, h, 600) as u64;
        }
        let mean = sum as f64 / n as f64;
        let expected = 1.0 / h;
        assert!(
            (mean - expected).abs() / expected < 0.05,
            "geometric mean duration {mean} ≈ 1/h {expected}"
        );
    }

    #[test]
    fn duration_longer_when_older() {
        // Older workers have a lower exit hazard → longer mean spell.
        let d = load_data();
        let h_prime = reemployment_hazard(40, &d.params, &d.overlay);
        let h_old = reemployment_hazard(60, &d.params, &d.overlay);
        let mean = |h: f64| {
            let n = 20_000u32;
            let mut rng = ChaCha8Rng::seed_from_u64(7);
            let mut sum = 0u64;
            for _ in 0..n {
                use rand::Rng;
                let u: f64 = rng.r#gen();
                sum += draw_duration_months(u, h, 600) as u64;
            }
            sum as f64 / n as f64
        };
        assert!(
            mean(h_old) > mean(h_prime),
            "older spell longer than prime-age"
        );
    }

    // ----- scar permanence + depth -----

    #[test]
    fn scar_deeper_for_recession_than_expansion() {
        let d = load_data();
        // Same draw position, prime age, expansion vs recession drawdown.
        let retained_expansion = draw_scar_retained(0.5, 0.05, 40, &d.params, &d.overlay);
        let retained_recession = draw_scar_retained(0.5, 0.40, 40, &d.params, &d.overlay);
        assert!(
            retained_recession < retained_expansion,
            "recession scar deeper (less retained): {retained_recession} < {retained_expansion}"
        );
        // Expansion retained ≈ 1 - lerp(0.10,0.15,0.5) = 1 - 0.125 = 0.875.
        assert!((retained_expansion - 0.875).abs() < 1e-9);
        // Recession retained ≈ 1 - lerp(0.20,0.25,0.5) = 1 - 0.225 = 0.775.
        assert!((retained_recession - 0.775).abs() < 1e-9);
    }

    #[test]
    fn scar_deeper_for_older_workers() {
        let d = load_data();
        let retained_prime = draw_scar_retained(0.5, 0.40, 40, &d.params, &d.overlay);
        let retained_old = draw_scar_retained(0.5, 0.40, 60, &d.params, &d.overlay);
        assert!(
            retained_old < retained_prime,
            "older scar deeper (less retained): {retained_old} < {retained_prime}"
        );
    }

    #[test]
    fn scar_is_a_permanent_fraction_in_unit_interval() {
        let d = load_data();
        for u in [0.0, 0.25, 0.5, 0.75, 1.0] {
            for dd in [0.0, 0.2, 0.4, 0.9] {
                for age in [20, 40, 60] {
                    let r = draw_scar_retained(u, dd, age, &d.params, &d.overlay);
                    assert!(
                        (0.05..=1.0).contains(&r),
                        "retained {r} in (0,1] for u={u} dd={dd} age={age}"
                    );
                }
            }
        }
    }

    // ----- EI: contractor no-EI vs employee EI; statutory params -----

    #[test]
    fn ei_weekly_benefit_caps_at_max_and_replacement() {
        let d = load_data();
        let ei = &d.params.ei;
        // Below the MIE: 55% of weekly insurable.
        let low = ei_weekly_benefit(40_000.0, ei);
        assert!((low - 0.55 * 40_000.0 / 52.0).abs() < 1e-9);
        // Above the MIE: the MIE cap binds FIRST (55% × 68900/52 = $728.94/wk),
        // which is already ≤ the $729/wk statutory max — so a high earner gets
        // the MIE-capped benefit, just under the weekly max (params.toml notes
        // this exact consistency). The benefit never exceeds the $729 max.
        let high = ei_weekly_benefit(200_000.0, ei);
        let mie_capped = ei.replacement_rate * ei.max_insurable_earnings / 52.0;
        assert!((high - mie_capped).abs() < 1e-9, "MIE cap binds: {high}");
        assert!(
            high <= ei.max_weekly_benefit + 1e-9,
            "never exceeds $729/wk"
        );
        // 0.55 × 68900/52 = $728.75/wk — just under the $729 statutory max.
        assert!(
            (high - 728.75).abs() < 0.01,
            "≈ $728.75/wk at/above the MIE"
        );
        // The MIE itself yields the same MIE-capped weekly benefit.
        let at_mie = ei_weekly_benefit(68_900.0, ei);
        assert!((at_mie - mie_capped).abs() < 1e-9);
    }

    #[test]
    fn ei_duration_rises_with_drawdown_within_statutory_band() {
        let d = load_data();
        let ei = &d.params.ei;
        let mild = ei_duration_weeks(0.0, ei);
        let deep = ei_duration_weeks(0.40, ei);
        assert_eq!(
            mild, ei.duration_weeks[0],
            "no drawdown → statutory min weeks"
        );
        assert_eq!(
            deep, ei.duration_weeks[1],
            "deep drawdown → statutory max weeks"
        );
        assert!(deep > mild, "duration rises with the recession proxy");
        // Always within the statutory band.
        for i in 0..=100 {
            let w = ei_duration_weeks(i as f64 / 100.0, ei);
            assert!((ei.duration_weeks[0]..=ei.duration_weeks[1]).contains(&w));
        }
    }

    #[test]
    fn per_turn_seed_varies_across_turns_regression() {
        // REGRESSION GUARD (ADR 0060): the per-turn RNG must mix the turn index,
        // or every turn re-draws the same first value and the Bernoulli is
        // perfectly correlated across turns (separations then almost never fire
        // under a sustained drawdown). Reproduce the exact seeding `sample` uses
        // and assert successive turns draw different first values.
        use rand::Rng;
        let seed = 12345u64;
        let first_draw_at = |m_target: u64| -> f64 {
            let turn_mix = m_target.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut rng = ChaCha8Rng::seed_from_u64(seed ^ SEP_MIX ^ turn_mix);
            rng.r#gen()
        };
        let draws: Vec<f64> = (0..10).map(first_draw_at).collect();
        // Successive turns must differ (no two adjacent equal).
        for w in draws.windows(2) {
            assert!(
                (w[0] - w[1]).abs() > 1e-9,
                "per-turn first draw must vary across turns: {:?}",
                draws
            );
        }
        // And the same (seed, turn) is reproducible.
        assert!((first_draw_at(3) - first_draw_at(3)).abs() < 1e-15);
    }

    #[test]
    fn eligibility_split_contractor_no_ei_employee_ei() {
        let d = load_data();
        assert!(
            !d.overlay.ei_eligible(OccupationClass::ResearchTech),
            "Self-employed research/tech → NO regular EI"
        );
        assert!(
            d.overlay
                .ei_eligible(OccupationClass::TransportationPlanner),
            "Public-sector planner → EI-eligible"
        );
    }
    // ----- prv4: cross-sampler live-salary coherence -----

    /// prv4 paired-run regression: with an IN-FORCE disability reduction
    /// (a `PercentIncrease(-0.4)` pre-injected on the salary), a separation
    /// must (a) size EI off the REDUCED earnings actually being paid, and
    /// (b) restart at the scarred UNIMPAIRED wage with the reduction
    /// RE-APPLIED — pre-fix the restart silently erased the cut (and EI was
    /// sized off the unimpaired wage). The control run (same seed, no
    /// reduction) pins the scar draw, so the treatment assertions are exact:
    /// `restart_treated == apply_change(restart_control, -0.4)`.
    #[test]
    fn separation_and_restart_respect_in_force_disability_reduction() {
        use crate::household_state::HouseholdSnapshot;
        use crate::portfolio_state::PortfolioState;
        use crate::sampler::Sampler;
        use crate::tax_state::TaxState;
        use crate::view::SimView;
        use cashflow::event::Period;
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::{EventId, HouseholdId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, SystemActor};
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use rust_decimal::Decimal;

        let ts = |y: i32, m: u32| Timestamp::from_date(Date::from_ymd(y, m, 1).unwrap());

        // Shared ids so control/treatment logs are identical except the onset.
        let hh = HouseholdId::new();
        let member = MemberId::new();
        let salary_id = RecurringId::new();

        let build_log = |with_onset: bool| -> EventLog {
            let mut log = EventLog::in_memory();
            let actor = Actor::System(SystemActor::InitialPlanIngest);
            let founding = ts(2026, 1);
            log.append(build_event(
                &HouseholdEvent::Founded {
                    id: hh,
                    founding_member: member,
                },
                EventId::new(),
                founding,
                actor.clone(),
            ))
            .unwrap();
            log.append(build_person_event(
                &PersonEvent::Birthed {
                    id: member,
                    dob: Date::from_ymd(1981, 1, 1).unwrap(),
                    citizenship: vec![],
                    sex: Sex::Female,
                },
                EventId::new(),
                founding,
                actor.clone(),
            ))
            .unwrap();
            // 8_000/mo so the REDUCED annual (57_600) sits BELOW the EI MIE
            // cap while the unimpaired annual (96_000) saturates it — the two
            // EI sizings are distinguishable.
            let ev = CashflowEvent::RecurringIncomeStarted {
                id: salary_id,
                category: "salary".into(),
                member,
                amount_per_period: Currency::<USD>::new(Decimal::new(8_000, 0)),
                period: Period::Monthly,
                start: Date::from_ymd(2026, 1, 1).unwrap(),
                end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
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
                founding,
                founding,
                actor.clone(),
            ))
            .unwrap();
            if with_onset {
                // Disability onset at 2026-02 (the disability sampler's
                // emission, pre-injected): -40%.
                let onset = CashflowEvent::RecurringIncomeModified {
                    id: salary_id,
                    change: cashflow::RecurringChange::PercentIncrease(-0.4),
                    at: Date::from_ymd(2026, 2, 1).unwrap(),
                };
                log.append(cashflow::codec::encode(
                    &onset,
                    EventId::new(),
                    ts(2026, 2),
                    ts(2026, 2),
                    Actor::System(SystemActor::Sampler(SamplerId("disability".into()))),
                ))
                .unwrap();
            }
            log
        };

        // Drive the sampler over turns with separation pinned to 1.0 at turn
        // 2026-03 and 0.0 afterwards (one spell), collecting emissions.
        let run = |log: &EventLog| -> Vec<EventEnvelope> {
            let household = HouseholdSnapshot::from_log(log).unwrap();
            let portfolio = PortfolioState::new(1_000_000.0, 0.6);
            let market = market::MarketState::empty();
            let cashflow_st = cashflow::CashflowState::empty();
            let pref = preference::PreferenceSnapshot::default();
            let tax = TaxState::default();
            let horizon = TimeRange::new(ts(2026, 1), 240);
            let view = SimView::new(
                log,
                &portfolio,
                &market,
                &cashflow_st,
                &pref,
                &household,
                &tax,
                &horizon,
            );
            let mut sampler = UnemploymentSampler::new(load_data(), SamplerId("u".into()))
                .with_member_class(member, OccupationClass::TransportationPlanner);
            sampler.set_separation_probability_pin(1.0);
            let mut state = <UnemploymentSampler as Sampler>::init_path(&sampler, &view, 7);
            let mut out = Vec::new();
            let mut counter = 0u64;
            for m in 2..120u32 {
                let (y, mo) = (2026 + (m / 12) as i32, 1 + (m % 12));
                let t = ts(y, mo);
                out.extend(sampler.sample(&view, &mut state, t, 7, &mut counter));
                // One spell only: unpin after the separation turn.
                sampler.set_separation_probability_pin(0.0);
                let restarted = out.iter().any(|e| {
                    e.variant == "CashflowEvent::RecurringIncomeStarted"
                        && matches!(
                            cashflow::codec::decode(e),
                            Ok(CashflowEvent::RecurringIncomeStarted { category, .. })
                                if category == "salary"
                        )
                });
                if restarted {
                    break;
                }
            }
            out
        };

        let control = run(&build_log(false));
        let treated = run(&build_log(true));

        let restart_amount = |evs: &[EventEnvelope]| -> Currency<USD> {
            evs.iter()
                .find_map(|e| {
                    if e.variant != "CashflowEvent::RecurringIncomeStarted" {
                        return None;
                    }
                    match cashflow::codec::decode(e) {
                        Ok(CashflowEvent::RecurringIncomeStarted {
                            category,
                            amount_per_period,
                            ..
                        }) if category == "salary" => Some(amount_per_period),
                        _ => None,
                    }
                })
                .expect("a restarted salary")
        };
        let ei_amount = |evs: &[EventEnvelope]| -> Option<Currency<USD>> {
            evs.iter().find_map(|e| {
                if e.variant != "CashflowEvent::RecurringIncomeStarted" {
                    return None;
                }
                match cashflow::codec::decode(e) {
                    Ok(CashflowEvent::RecurringIncomeStarted {
                        category,
                        amount_per_period,
                        ..
                    }) if category == "ei_regular_benefit" => Some(amount_per_period),
                    _ => None,
                }
            })
        };

        // (a) EI sized off the REDUCED earnings: strictly below the control's
        // (cap-saturated) EI.
        let ei_c = ei_amount(&control).expect("control EI");
        let ei_t = ei_amount(&treated).expect("treated EI");
        assert!(
            ei_t.amount() < ei_c.amount(),
            "EI must be sized off the reduced earnings: treated {} !< control {}",
            ei_t.amount(),
            ei_c.amount()
        );

        // (b) restart re-applies the in-force reduction EXACTLY (same seed →
        // same scar draw → control pins the scarred unimpaired wage).
        let r_c = restart_amount(&control);
        let r_t = restart_amount(&treated);
        assert_eq!(
            r_t,
            cashflow::apply_change(r_c, &cashflow::RecurringChange::PercentIncrease(-0.4)),
            "restart must re-apply the in-force disability cut to the scarred wage \
             (pre-prv4 it restarted at the FULL scarred wage, erasing the cut)"
        );
    }
}

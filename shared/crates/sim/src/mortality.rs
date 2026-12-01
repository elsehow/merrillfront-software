//! `MortalitySampler` — per-member pre-drawn ages-of-death from a
//! vendored statcan life-table (per-sex q_x by integer age 0..=110).
//! Emits `HouseholdEvent::MemberDeceased` (schema v2) with
//! `wealth_at_death` populated from the live portfolio state.
//!
//! Sealed-calendar approach: `init_path` pre-draws each living member's
//! death month from the path seed; per-turn `sample` checks if the turn
//! matches a pre-drawn death and emits accordingly. Deterministic in
//! `(seed, table, household)`.
//!
//! Per arch §263 + ADR 0003: stochastic state lives in `PathState`,
//! not in interior mutability.
//!
//! Data files in `crates/sim/data/mortality/`. v1.0 vendored statcan
//! `statcan_life_table_2026.toml` (a 2018-2020 *period* table). Per-member
//! sex is read from `view.household().sex_of(member)` (added in Task 4.5).
//! No mortality_table_id indirection (single table).
//!
//! v3.0.0 (bead f62s) corrects two same-signed biases that understated
//! longevity in the period-table approximation:
//!  - **Cohort projection.** `monthly_hazard_at(sex, age, year, …)` now
//!    honors `year`, projecting the period base table forward/backward via
//!    age-banded mortality-improvement rates (MIRs):
//!    `q(age, year) = q_base(age) · (1 − MIR(age))^(year − base_year)`.
//!    MIRs are loaded from `cpp_mortality_improvement.toml` (CPP AR32
//!    ultimate rates) and hang off [`MortalityTable`] as an optional
//!    [`MortalityImprovement`] overlay. With no overlay, `year` is inert
//!    (factor 1.0) — the period table is reproduced verbatim.
//!  - **Select / idiosyncratic q_x multiplier.** A per-member scalar
//!    applied AFTER projection, BEFORE the monthly conversion. The
//!    configured *select* multiplier (see `cpm_select_factors.toml`)
//!    adjusts the population mortality band; per-member idiosyncratic
//!    overrides (bead 7kc) reuse the same scalar. The scalar is *graded*
//!    by age toward 1.0 (CIA CPM2014 §2.3.3) via [`SelectGrading`].
//!
//! **Non-goal:** correlated spousal mortality ("broken-heart") is deferred
//! (ADR 0031); when done it is a copula at the
//! `AnyMemberAlive`/`AllMembersAlive` boundary, not a new `PathState`.

use crate::sampler::Sampler;
use crate::view::SimView;
use cashflow::SurvivalProbability;
use cashflow::condition::Condition;
use cashflow::pv::AlwaysSurvives;
use cashflow::schedule::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{EventId, MemberId};
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, SamplerId, SystemActor};
use plan::HouseholdEvent;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::{Deserialize, Deserializer};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// TOML deserialization helper: parses a `[q_x.male]` (or `.female`)
/// table whose keys are bare integer-looking TOML keys into a
/// `BTreeMap<u32, f64>`. TOML keys are semantically strings, so we
/// parse them to `u32` here at the boundary rather than carrying
/// string ages through the codebase.
fn deserialize_age_map<'de, D>(deserializer: D) -> Result<BTreeMap<u32, f64>, D::Error>
where
    D: Deserializer<'de>,
{
    use serde::de::Error;
    let raw: BTreeMap<String, f64> = BTreeMap::deserialize(deserializer)?;
    let mut out = BTreeMap::new();
    for (k, v) in raw {
        let age: u32 = k
            .parse()
            .map_err(|_| D::Error::custom(format!("age key {k:?} is not a u32")))?;
        out.insert(age, v);
    }
    Ok(out)
}

/// Loaded mortality table: per-sex per-age annual death probability.
///
/// Deserialized from `crates/sim/data/mortality/*.toml`. The TOML
/// shape is `[metadata]` plus `[q_x.male]` / `[q_x.female]` tables
/// keyed by integer age — see `statcan_life_table_2026.toml`.
///
/// The base table is a *period* table (StatCan 2018-2020). Two optional
/// overlays adjust the period-table approximation:
///  - [`improvement`](Self::improvement): age-banded MIRs that project the
///    period q_x to a cohort basis for a given calendar `year`.
///  - [`select`](Self::select): the graded select/idiosyncratic q_x
///    multiplier rule.
///
/// Both are `#[serde(skip)]` — they live in separate TOML files
/// (`cpp_mortality_improvement.toml`, `cpm_select_factors.toml`) and are
/// attached via [`MortalityTable::with_improvement`] /
/// [`MortalityTable::with_select`] (or the combined
/// [`MortalityTable::load_default_overlays`]). A bare base-table load
/// leaves them `None`, so `monthly_hazard_at` reproduces the period table
/// verbatim — preserving the v1.0 calibration contract.
#[derive(Debug, Clone, Deserialize)]
pub struct MortalityTable {
    pub metadata: MortalityMetadata,
    pub q_x: PerSexQx,
    /// Cohort-projection overlay; `None` ⇒ no projection (period basis).
    #[serde(skip)]
    pub improvement: Option<MortalityImprovement>,
    /// Select-multiplier grading rule; `None` ⇒ any per-member multiplier
    /// is applied flat (ungraded) at every age.
    #[serde(skip)]
    pub select: Option<SelectGrading>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct PerSexQx {
    #[serde(deserialize_with = "deserialize_age_map")]
    pub male: BTreeMap<u32, f64>,
    #[serde(deserialize_with = "deserialize_age_map")]
    pub female: BTreeMap<u32, f64>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct MortalityMetadata {
    pub source_id: String,
    pub source_description: String,
    pub source_csv_path: String,
    pub source_csv_sha256: String,
    pub conversion_date: String,
    pub ages_covered: Vec<u32>,
    pub units_q_x: String,
}

/// Age-banded mortality-improvement overlay — projects the period base
/// table onto a cohort basis for a target calendar year.
///
/// Deserialized from `cpp_mortality_improvement.toml` (CPP AR32 ultimate
/// MIRs; see that file's header for the AR32 §4.2.2 citation and the
/// "Table 41 is a project label, not a real OSFI table" correction).
///
/// Projection (Actuaries-Institute period-vs-cohort identity):
/// `q(age, year) = q_base(age) · (1 − MIR(age))^(year − base_year)`.
/// `year < base_year` ⇒ exponent negative ⇒ q rises (de-projection back
/// to older cohorts); `year == base_year` ⇒ factor 1.0 (period basis).
#[derive(Debug, Clone)]
pub struct MortalityImprovement {
    /// Reference year of the base table the rates project FROM. For the
    /// StatCan 2018-2020 three-year-average table this is its central
    /// year, 2019 (see the TOML's `base_year` comment).
    pub base_year: u32,
    /// Inclusive age bands, each carrying a single annual fractional MIR.
    pub bands: Vec<ImprovementBand>,
}

/// One inclusive `[age_lo, age_hi]` age band with a flat annual MIR
/// (e.g. AR32 ultimate: ages 0-89 → 1.0%/yr).
#[derive(Debug, Clone, Deserialize)]
pub struct ImprovementBand {
    pub age_lo: u32,
    pub age_hi: u32,
    /// Annual fractional reduction in q_x, compounded per year
    /// (`0.010` = 1.0%/yr). Validated at load into `[0.0, 1.0)`.
    pub rate: f64,
}

/// Intermediate deserialization shape for `cpp_mortality_improvement.toml`:
/// `base_year` lives under `[metadata]`, the bands under `[[band]]`.
#[derive(Debug, Deserialize)]
struct MortalityImprovementDoc {
    metadata: ImprovementMetadataDoc,
    #[serde(rename = "band")]
    bands: Vec<ImprovementBand>,
}

#[derive(Debug, Deserialize)]
struct ImprovementMetadataDoc {
    base_year: u32,
}

impl MortalityImprovement {
    /// Load the AR32 ultimate-MIR overlay from a TOML file.
    ///
    /// Validates the parsed bands ([`Self::validate`]) before returning, so
    /// physically-invalid data (a `rate >= 1.0`, an inverted or
    /// gapped/overlapping band) fails loudly at the seam rather than
    /// silently poisoning `projection_factor` with NaN in the hot path.
    pub fn load_from_file(path: &Path) -> Result<Self, MortalityError> {
        let doc: MortalityImprovementDoc = crate::data_load::load_toml(path)?;
        let imp = MortalityImprovement {
            base_year: doc.metadata.base_year,
            bands: doc.bands,
        };
        imp.validate()?;
        Ok(imp)
    }

    /// Reject physically-invalid improvement data. Contract:
    ///  - at least one band;
    ///  - each band `age_lo <= age_hi`;
    ///  - each band `rate ∈ [0.0, 1.0)` — a `rate >= 1.0` makes
    ///    `(1 - mir) <= 0`, and `powf` of a non-positive base with a
    ///    fractional/negative exponent is NaN, which then slips through the
    ///    `[0,1]` clamp in `annual_q_at` as a silent corruption;
    ///  - bands are ordered and *contiguous* (each band starts exactly one
    ///    age above the previous band's `age_hi`) so the age axis is covered
    ///    without gaps or overlaps — the existing AR3x contract (0-89 /
    ///    90-94 / 95-110). A gap would make `mir_at` silently return 0.0 for
    ///    an in-range age; an overlap would make band order load-bearing.
    fn validate(&self) -> Result<(), MortalityError> {
        if self.bands.is_empty() {
            return Err(MortalityError::InvalidData(
                "mortality improvement overlay has no [[band]] entries".into(),
            ));
        }
        for b in &self.bands {
            if b.age_lo > b.age_hi {
                return Err(MortalityError::InvalidData(format!(
                    "band has age_lo {} > age_hi {}",
                    b.age_lo, b.age_hi
                )));
            }
            if !(b.rate >= 0.0 && b.rate < 1.0) {
                return Err(MortalityError::InvalidData(format!(
                    "band rate {} for ages {}-{} is outside [0.0, 1.0); a rate >= 1 \
                     drives (1 - mir) <= 0 and produces NaN via powf",
                    b.rate, b.age_lo, b.age_hi
                )));
            }
        }
        for w in self.bands.windows(2) {
            let (prev, next) = (&w[0], &w[1]);
            if next.age_lo != prev.age_hi + 1 {
                return Err(MortalityError::InvalidData(format!(
                    "bands must be ordered and contiguous: band ending at age {} is \
                     followed by a band starting at age {} (expected {})",
                    prev.age_hi,
                    next.age_lo,
                    prev.age_hi + 1
                )));
            }
        }
        Ok(())
    }

    /// MIR for `age` — the first band whose `[age_lo, age_hi]` contains it.
    /// Ages outside every band return `0.0` (no improvement applied —
    /// e.g. table omega where q_x is already 1.0).
    pub fn mir_at(&self, age: u32) -> f64 {
        self.bands
            .iter()
            .find(|b| age >= b.age_lo && age <= b.age_hi)
            .map(|b| b.rate)
            .unwrap_or(0.0)
    }

    /// Cohort projection factor `(1 − MIR(age))^(year − base_year)` to
    /// multiply onto `q_base(age)`. `year == base_year` ⇒ `1.0`.
    pub fn projection_factor(&self, age: u32, year: u32) -> f64 {
        let mir = self.mir_at(age);
        // exponent is signed: future years (year > base_year) reduce q;
        // past years inflate it. `powf` with an f64 exponent handles both.
        let exponent = year as f64 - self.base_year as f64;
        (1.0 - mir).powf(exponent)
    }
}

/// Select / idiosyncratic q_x multiplier grading rule.
///
/// Deserialized from `cpm_select_factors.toml` (CIA CPM2014 Final Report).
/// A per-member base multiplier (`1.0` = population; the household default
/// `0.75` ≈ CPM-CAN3 top-earner discount) is *graded* toward `1.0` with
/// age per CIA CPM2014 §2.3.3: held flat to `flat_below_age` (85), then
/// linearly interpolated to `ultimate_factor` (1.0) at `grade_to_age`
/// (100), and `ultimate_factor` thereafter. Larger-pension / select lives
/// converge to population mortality at advanced ages.
///
/// `household_select_multiplier` is the documented, cited default the
/// `MortalitySampler` applies to every member absent an idiosyncratic
/// override; bead 7kc layers per-member overrides through the same scalar.
#[derive(Debug, Clone, Deserialize)]
pub struct SelectGrading {
    /// CIA CPM2014-backed household default (top-earner discount).
    /// Lives under `[household] select_multiplier` in the TOML.
    pub household_select_multiplier: f64,
    /// Grading parameters (CPM2014 §2.3.3 linear grade-to-1.0 rule).
    pub grading: GradingParams,
}

/// `[grading]` block: flat below `flat_below_age`, linear to
/// `ultimate_factor` at `grade_to_age`, `ultimate_factor` above.
#[derive(Debug, Clone, Deserialize)]
pub struct GradingParams {
    pub flat_below_age: u32,
    pub grade_to_age: u32,
    pub ultimate_factor: f64,
}

impl SelectGrading {
    /// Load the select-grading rule + household default from a TOML file.
    ///
    /// The TOML nests the default under `[household] select_multiplier`
    /// and the grading params under `[grading]`; an intermediate
    /// deserialization struct maps those onto this flatter shape.
    pub fn load_from_file(path: &Path) -> Result<Self, MortalityError> {
        let doc: SelectGradingDoc = crate::data_load::load_toml(path)?;
        let select = SelectGrading {
            household_select_multiplier: doc.household.select_multiplier,
            grading: doc.grading,
        };
        select.validate()?;
        Ok(select)
    }

    /// Reject physically-invalid select-grading data. Contract:
    ///  - `household_select_multiplier >= 0.0` — a negative q_x multiplier
    ///    would flip the sign of `q` and is meaningless (also the seam bead
    ///    7kc layers per-member idiosyncratic multipliers onto, so the
    ///    non-negativity guard protects those too);
    ///  - `ultimate_factor >= 0.0` — same reason at the graded tail;
    ///  - `flat_below_age <= grade_to_age` — otherwise the linear
    ///    interpolation span `(grade_to_age - flat_below_age)` underflows
    ///    `u32` subtraction (panic) or inverts the grade direction.
    fn validate(&self) -> Result<(), MortalityError> {
        // `is_nan() || < 0.0` rather than `!(>= 0.0)`: rejects both a
        // negative multiplier and a NaN one (NaN slips through a bare
        // `>= 0.0`), and is clippy-clean on the partially-ordered f64.
        let m = self.household_select_multiplier;
        if m.is_nan() || m < 0.0 {
            return Err(MortalityError::InvalidData(format!(
                "household select_multiplier {m} is negative or NaN (a q_x multiplier must be >= 0)"
            )));
        }
        let uf = self.grading.ultimate_factor;
        if uf.is_nan() || uf < 0.0 {
            return Err(MortalityError::InvalidData(format!(
                "grading ultimate_factor {uf} is negative or NaN (a q_x multiplier must be >= 0)"
            )));
        }
        if self.grading.flat_below_age > self.grading.grade_to_age {
            return Err(MortalityError::InvalidData(format!(
                "grading flat_below_age {} > grade_to_age {} (grading span would invert)",
                self.grading.flat_below_age, self.grading.grade_to_age
            )));
        }
        Ok(())
    }

    /// Grade a base multiplier toward `ultimate_factor` by `age`.
    ///
    /// - `age <= flat_below_age` ⇒ `base` unchanged.
    /// - `flat_below_age < age < grade_to_age` ⇒ linear interpolation
    ///   from `base` to `ultimate_factor`.
    /// - `age >= grade_to_age` ⇒ `ultimate_factor`.
    pub fn graded(&self, base: f64, age: u32) -> f64 {
        let g = &self.grading;
        if age <= g.flat_below_age {
            base
        } else if age >= g.grade_to_age {
            g.ultimate_factor
        } else {
            let span = (g.grade_to_age - g.flat_below_age) as f64;
            let t = (age - g.flat_below_age) as f64 / span;
            base + (g.ultimate_factor - base) * t
        }
    }
}

/// Intermediate deserialization shape for `cpm_select_factors.toml`:
/// maps the TOML's `[household]` + `[grading]` blocks onto [`SelectGrading`].
/// Extra TOML keys (metadata, sample tables, gap notes) are ignored.
#[derive(Debug, Deserialize)]
struct SelectGradingDoc {
    household: HouseholdSelectDoc,
    grading: GradingParams,
}

#[derive(Debug, Deserialize)]
struct HouseholdSelectDoc {
    select_multiplier: f64,
}

impl MortalityTable {
    /// Load the base q_x table TOML from disk (no overlays attached).
    pub fn load_from_file(path: &Path) -> Result<Self, MortalityError> {
        let table: MortalityTable = crate::data_load::load_toml(path)?;
        Ok(table)
    }

    /// Attach a cohort-projection overlay (builder style).
    pub fn with_improvement(mut self, improvement: MortalityImprovement) -> Self {
        self.improvement = Some(improvement);
        self
    }

    /// Attach a select-grading rule (builder style).
    pub fn with_select(mut self, select: SelectGrading) -> Self {
        self.select = Some(select);
        self
    }

    /// Load the base table at `base_path` and attach the two default
    /// overlays (`cpp_mortality_improvement.toml`, `cpm_select_factors.toml`)
    /// resolved alongside it in the same directory. This is the v3.0.0
    /// canonical load — period base table projected to a cohort basis with
    /// the household select discount available.
    pub fn load_default_overlays(base_path: &Path) -> Result<Self, MortalityError> {
        let dir = base_path.parent().ok_or_else(|| {
            MortalityError::Io(format!(
                "mortality base table {} has no parent directory for overlay resolution",
                base_path.display()
            ))
        })?;
        let table = Self::load_from_file(base_path)?;
        let improvement =
            MortalityImprovement::load_from_file(&dir.join("cpp_mortality_improvement.toml"))?;
        let select = SelectGrading::load_from_file(&dir.join("cpm_select_factors.toml"))?;
        Ok(table.with_improvement(improvement).with_select(select))
    }

    /// Pick the q_x column for a given sex.
    pub fn q_x_for(&self, sex: Sex) -> &BTreeMap<u32, f64> {
        match sex {
            Sex::Male => &self.q_x.male,
            Sex::Female => &self.q_x.female,
        }
    }

    /// Projected annual death probability `q(age, year)` after the cohort
    /// improvement overlay (if any) and the graded select `multiplier`,
    /// clamped to `[0, 1]`. Out-of-table ages return `1.0` (certain death
    /// within the year). Monthly conversion is applied by
    /// [`monthly_hazard_at`](Self::monthly_hazard_at); this is the annual
    /// quantity the calibration CDF and the projection tests assert against.
    ///
    /// Order of operations (bead f62s design): base q_x → cohort projection
    /// → graded multiplier → clamp. `multiplier == 1.0` with no improvement
    /// overlay reproduces the raw period table.
    pub fn annual_q_at(&self, sex: Sex, age_years: u32, year: u32, multiplier: f64) -> f64 {
        let q_base = self.q_x_for(sex).get(&age_years).copied().unwrap_or(1.0);
        // Cohort projection: q_base · (1 − MIR(age))^(year − base_year).
        let q_projected = match &self.improvement {
            Some(imp) => q_base * imp.projection_factor(age_years, year),
            None => q_base,
        };
        // Graded select/idiosyncratic multiplier, applied AFTER projection.
        // With a grading rule, `multiplier` is the un-graded base; without
        // one it is applied flat at every age.
        let effective_mult = match &self.select {
            Some(sel) => sel.graded(multiplier, age_years),
            None => multiplier,
        };
        (q_projected * effective_mult).clamp(0.0, 1.0)
    }

    /// Monthly hazard for `(sex, age, year)` under per-member `multiplier`.
    ///
    /// `q_m = 1 − (1 − q_a)^(1/12)` where `q_a = annual_q_at(…)` is the
    /// cohort-projected, select-graded annual probability. Honors `year`
    /// through the [`MortalityImprovement`] overlay (when attached);
    /// `multiplier == 1.0` + no overlay is the raw period table — the
    /// v1.0 behavior the calibration tests still pin at `year == base_year`.
    pub fn monthly_hazard_at(&self, sex: Sex, age_years: u32, year: u32, multiplier: f64) -> f64 {
        let q_annual = self.annual_q_at(sex, age_years, year, multiplier);
        // Standard monthly-from-annual hazard: q_m = 1 - (1 - q_a)^(1/12).
        1.0 - (1.0 - q_annual).powf(1.0 / 12.0)
    }
}

#[derive(Debug, thiserror::Error)]
pub enum MortalityError {
    #[error("io error loading mortality table: {0}")]
    Io(String),
    #[error("parse error loading mortality table: {0}")]
    ParseToml(String),
    /// Physically-invalid mortality data caught at load time (e.g. a band
    /// `rate >= 1.0` that would drive `(1 - mir)` ≤ 0 and inject NaN
    /// through `powf`, or a negative q_x multiplier). Fails loudly here at
    /// the data seam rather than silently propagating NaN through the
    /// `monthly_hazard_at` clamp in the hot path. The string names the
    /// offending field and value. See bead f62s code-quality finding #2.
    #[error("invalid mortality data: {0}")]
    InvalidData(String),
}

impl From<crate::data_load::DataLoadError> for MortalityError {
    fn from(e: crate::data_load::DataLoadError) -> Self {
        match e {
            crate::data_load::DataLoadError::Io(s) => MortalityError::Io(s),
            crate::data_load::DataLoadError::ParseToml(s) => MortalityError::ParseToml(s),
        }
    }
}

/// Per-path mortality state. Sealed at `init_path`: each member's
/// death month-offset (zero-based from horizon start) is pre-drawn
/// from the path seed. `None` = member survives the full horizon.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct MortalityPathState {
    pub death_month_offset_by_member: BTreeMap<MemberId, Option<u32>>,
}

/// MortalitySampler. Holds a single shared `MortalityTable`; per-member
/// sex/age are read from the household projection at `init_path` time.
///
/// Carries the **household select multiplier** config knob — the q_x
/// scalar applied to every member in the `init_path` realized-death
/// pre-draw absent an idiosyncratic override (bead 7kc). It defaults to
/// the table's [`SelectGrading::household_select_multiplier`] (CIA
/// CPM-CAN3-backed `0.75`) when a select overlay is attached, else `1.0`
/// (population mortality) so a bare base table is unchanged. Override via
/// [`with_household_select_multiplier`](Self::with_household_select_multiplier).
pub struct MortalitySampler {
    table: MortalityTable,
    sampler_id: SamplerId,
    /// q_x scalar for every member's pre-draw (default = table select
    /// default or 1.0). The grading rule on the table (if any) grades it
    /// toward 1.0 with age inside `monthly_hazard_at`.
    household_select_multiplier: f64,
}

impl MortalitySampler {
    pub fn new(table: MortalityTable, sampler_id: SamplerId) -> Self {
        // Default the household select multiplier to the table's documented
        // CPM-CAN3 default when the select overlay is present; 1.0 (no
        // discount) otherwise. Never a naked constant — the 0.75 lives in
        // `cpm_select_factors.toml` with its CIA citation.
        let household_select_multiplier = table
            .select
            .as_ref()
            .map(|s| s.household_select_multiplier)
            .unwrap_or(1.0);
        Self {
            table,
            sampler_id,
            household_select_multiplier,
        }
    }

    /// Override the household select multiplier (config knob). Use `1.0`
    /// to model population mortality (no top-earner discount).
    pub fn with_household_select_multiplier(mut self, multiplier: f64) -> Self {
        self.household_select_multiplier = multiplier;
        self
    }

    /// The household select multiplier this sampler applies by default.
    pub fn household_select_multiplier(&self) -> f64 {
        self.household_select_multiplier
    }

    /// Default canonical path to the vendored statcan life table
    /// (`crates/sim/data/mortality/statcan_life_table_2026.toml`).
    ///
    /// Resolution precedence:
    /// 1. `MERRILLFRONT_MORTALITY_TABLE` environment variable (absolute path).
    /// 2. `MERRILLFRONT_APP_ROOT` — explicitly selected installed resources;
    ///    joins `crates/sim/data/mortality/statcan_life_table_2026.toml`.
    ///
    /// Used by callers that need a `MortalitySampler` but don't have one
    /// threaded through their construction context (e.g. `OptimizableStrategy`
    /// impls invoked from BO). v1.3.2 simplification — richer construction
    /// contexts can supply an explicit path or a pre-built sampler.
    pub fn default_table_path() -> Result<PathBuf, MortalityError> {
        Ok(crate::data_load::resolve_default_data_path(
            "MERRILLFRONT_MORTALITY_TABLE",
            "crates/sim/data/mortality/statcan_life_table_2026.toml",
            "mortality table",
        )?)
    }

    /// Build the canonical sampler: default base table + both overlays
    /// (cohort improvement + select grading), `sampler_id` stamped on
    /// emitted events. Honors `MERRILLFRONT_MORTALITY_TABLE` (the overlays
    /// resolve alongside whatever base table path that yields). This is the
    /// v3.0.0 default for callers that previously used
    /// `MortalitySampler::new(MortalityTable::load_from_file(default_table_path()?)?, …)`.
    pub fn load_default(sampler_id: SamplerId) -> Result<Self, MortalityError> {
        let base_path = Self::default_table_path()?;
        let table = MortalityTable::load_default_overlays(&base_path)?;
        Ok(Self::new(table, sampler_id))
    }

    /// Expected conditional survival: `P(member alive at target | member alive at at)`.
    ///
    /// Hazard-table based (not pre-sampled). The pre-sampled death-months in
    /// `MortalityPathState` answer "did this realization die before t?";
    /// `conditional_survival` answers "what is the *expected* survival between
    /// two times, integrating over the unrealized future?" — which is what
    /// GHP target construction (Deguest 2015 Eq. 6) needs.
    ///
    /// Chains monthly survival probabilities `(1 - q_m)` from the month of
    /// `at` up to (but not including) the month of `target`. Returns 1.0 if
    /// `target <= at`'s `YearMonth`. `multiplier` is the per-member q_x
    /// scalar (`1.0` = population; graded by the table's select rule);
    /// projection by calendar year flows through `monthly_hazard_at`.
    pub fn conditional_survival(
        &self,
        sex: Sex,
        dob: Date,
        at: Timestamp,
        target: YearMonth,
        multiplier: f64,
    ) -> f64 {
        let at_ym = YearMonth::from_date(at.date());
        if target <= at_ym {
            return 1.0;
        }
        let dob_year = dob.year();
        let dob_month = dob.month() as i32;
        let mut p = 1.0_f64;
        let mut cursor = at_ym;
        while cursor < target {
            let mc = cursor.month() as i32 - dob_month;
            let age_years_i = cursor.year() - dob_year - if mc < 0 { 1 } else { 0 };
            let age_years = age_years_i.max(0) as u32;
            let q_m =
                self.table
                    .monthly_hazard_at(sex, age_years, cursor.year() as u32, multiplier);
            p *= 1.0 - q_m;
            cursor = cursor.next();
        }
        p
    }
}

/// `SurvivalProbability` impl for a single household member. Carries the
/// per-member metadata (sex, dob) needed by the hazard-table chained
/// computation, plus a shared reference to the `MortalitySampler` that
/// owns the table.
///
/// Performance: precomputes a cumulative-survival table from `dob`
/// outward at construction, so `survive(at, target)` is O(1) lookup
/// (`cum[target_offset] / cum[at_offset]`) rather than the O(months)
/// hazard chain in `MortalitySampler::conditional_survival`. A
/// survival-discounted essential-PV pass calls `survive` once per
/// essential flow per turn — without the cache, that's an O(K · H²)
/// inner loop per path. With the cache it's O(K · H). Resolves
/// `merrillfront-p3i`.
pub struct MemberSurvives {
    member_id: MemberId,
    /// Retained because `months_from_dob` converts a target `YearMonth`
    /// into a `cum_survival` index by differencing against `dob`.
    dob: Date,
    /// `cum_survival[i] = P(alive at YearMonth(dob) + i months | alive at dob)`.
    /// Bounded at `MAX_LIFETIME_MONTHS` (130 years); ages past the
    /// mortality table's `ages_covered` saturate via `monthly_hazard_at`.
    ///
    /// `sex` and the `Arc<MortalitySampler>` are consumed at construction
    /// by `precompute_cum_survival` and not retained — see ADR 0031 for
    /// the precomputation strategy.
    cum_survival: Vec<f64>,
}

/// Upper bound on the cumulative-survival table. 130 years × 12 months.
/// Realistic adult horizons are well under this; past the table's
/// `ages_covered`, `monthly_hazard_at` returns 1.0 and cumulative
/// survival saturates at 0.
const MAX_LIFETIME_MONTHS: usize = 130 * 12;

impl MemberSurvives {
    /// Construct a per-member survival impl. `multiplier` is the
    /// per-member q_x scalar (`1.0` = population; household select default
    /// `0.75`; idiosyncratic overrides per bead 7kc). It and `sex`/`year`
    /// flow into the cumulative-survival cache via `monthly_hazard_at`, so
    /// the GHP `survive` cache sees the same cohort projection + select
    /// grading as the realized-death pre-draw in `init_path`.
    pub fn new(
        member_id: MemberId,
        sex: Sex,
        dob: Date,
        multiplier: f64,
        sampler: Arc<MortalitySampler>,
    ) -> Self {
        let cum_survival = Self::precompute_cum_survival(sex, dob, multiplier, &sampler);
        Self {
            member_id,
            dob,
            cum_survival,
        }
    }

    fn precompute_cum_survival(
        sex: Sex,
        dob: Date,
        multiplier: f64,
        sampler: &MortalitySampler,
    ) -> Vec<f64> {
        let mut cum = Vec::with_capacity(MAX_LIFETIME_MONTHS + 1);
        let mut p = 1.0_f64;
        cum.push(p);
        let dob_ym = YearMonth::from_date(dob);
        let dob_year = dob.year();
        let dob_month = dob.month() as i32;
        let mut cursor = dob_ym;
        for _ in 0..MAX_LIFETIME_MONTHS {
            let mc = cursor.month() as i32 - dob_month;
            let age_years_i = cursor.year() - dob_year - if mc < 0 { 1 } else { 0 };
            let age_years = age_years_i.max(0) as u32;
            let q_m =
                sampler
                    .table
                    .monthly_hazard_at(sex, age_years, cursor.year() as u32, multiplier);
            p *= 1.0 - q_m;
            cum.push(p);
            cursor = cursor.next();
        }
        cum
    }

    pub fn member_id(&self) -> MemberId {
        self.member_id
    }

    /// Months from `dob_ym` to `ym`, clamped to `[0, MAX_LIFETIME_MONTHS]`.
    /// Past the table the cumulative survival is 0.0, so the clamp is safe.
    fn months_from_dob(&self, ym: YearMonth) -> usize {
        let dob_ym = YearMonth::from_date(self.dob);
        let dy = ym.year() - dob_ym.year();
        let dm = ym.month() as i32 - dob_ym.month() as i32;
        let total = dy * 12 + dm;
        if total <= 0 {
            0
        } else {
            (total as usize).min(MAX_LIFETIME_MONTHS)
        }
    }
}

impl SurvivalProbability for MemberSurvives {
    fn survive(&self, at: Timestamp, target: YearMonth) -> f64 {
        let at_ym = YearMonth::from_date(at.date());
        if target <= at_ym {
            return 1.0;
        }
        let at_idx = self.months_from_dob(at_ym);
        let target_idx = self.months_from_dob(target);
        let s_at = self.cum_survival[at_idx];
        let s_target = self.cum_survival[target_idx];
        if s_at <= 0.0 { 0.0 } else { s_target / s_at }
    }
}

/// `SurvivalProbability` impl for "at least one of these members alive".
/// Composes per-member `MemberSurvives` impls under an **independence
/// assumption** between members: `P(any alive) = 1 − Π_i (1 − p_i)`.
///
/// Correlated mortality (shared shocks, broken-heart effects) is a
/// deferred concern — see ADR 0031.
pub struct AnyMemberAlive {
    members: Vec<MemberSurvives>,
}

impl AnyMemberAlive {
    pub fn new(members: Vec<MemberSurvives>) -> Self {
        Self { members }
    }
}

impl SurvivalProbability for AnyMemberAlive {
    fn survive(&self, at: Timestamp, target: YearMonth) -> f64 {
        let product: f64 = self
            .members
            .iter()
            .map(|m| 1.0 - m.survive(at, target))
            .product();
        1.0 - product
    }
}

/// `SurvivalProbability` impl for "all of these members alive simultaneously".
/// Composes per-member `MemberSurvives` impls under an **independence
/// assumption** between members: `P(all alive) = Π_i p_i`.
///
/// Correlated mortality (shared shocks, broken-heart effects) is a
/// deferred concern — see ADR 0031.
pub struct AllMembersAlive {
    members: Vec<MemberSurvives>,
}

impl AllMembersAlive {
    pub fn new(members: Vec<MemberSurvives>) -> Self {
        Self { members }
    }
}

impl SurvivalProbability for AllMembersAlive {
    fn survive(&self, at: Timestamp, target: YearMonth) -> f64 {
        self.members.iter().map(|m| m.survive(at, target)).product()
    }
}

/// Per-member mortality metadata the survival machinery needs but the
/// pure-data cashflow [`Condition`] does not carry: the member's `sex` and
/// `dob` (for the hazard-table age walk) and the per-member q_x
/// `multiplier`.
///
/// `multiplier` is the *un-graded* base scalar: `1.0` = population, `0.75`
/// = household select default; the table's [`SelectGrading`] grades it
/// toward `1.0` with age inside `monthly_hazard_at`.
///
/// This is the named replacement for the former bare `(Sex, Date, f64)`
/// closure return tuple (bead f62s code-quality finding #4). It is a struct
/// **with room to grow**: bead 7kc adds idiosyncratic per-member
/// multipliers next, and any further per-member mortality attributes (a
/// healthspan adjustment, a residency-specific table id) land as new fields
/// here without re-threading every call site.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MemberMortalityMeta {
    /// Member sex — selects the q_x column.
    pub sex: Sex,
    /// Member date of birth — anchors the age walk in the hazard table.
    pub dob: Date,
    /// Per-member q_x multiplier (un-graded base; see struct docs).
    pub q_mult: f64,
}

impl MemberMortalityMeta {
    /// Convenience constructor for the common positional case.
    pub fn new(sex: Sex, dob: Date, q_mult: f64) -> Self {
        Self { sex, dob, q_mult }
    }
}

/// Construct the appropriate `SurvivalProbability` impl for a cashflow
/// `Condition`, given a member-metadata lookup.
///
/// `Condition` (in `cashflow::condition`) is pure data — it carries
/// `MemberId`s but not the per-member [`MemberMortalityMeta`] (sex, dob,
/// q_x multiplier) the hazard-table chained computation needs. Callers
/// supply `member_metadata`, a closure over the household's member registry
/// (typically `HouseholdSnapshot::sex_of` + `HouseholdSnapshot::dob_of`,
/// plus the household select multiplier), so this dispatcher stays
/// decoupled from any particular household projection.
///
/// The closure is per-member, so bead 7kc can return an idiosyncratic
/// `q_mult` for each `MemberId` (healthspan calibration) without changing
/// this dispatcher or `MemberSurvives` — they already consume whatever the
/// closure yields.
///
/// Dispatch:
/// - `Condition::Always` → `AlwaysSurvives` (1.0 everywhere)
/// - `Condition::MemberAlive(id)` → `MemberSurvives` over `id`
/// - `Condition::AnyMemberAlive(ids)` → `AnyMemberAlive` over per-member impls
/// - `Condition::AllMembersAlive(ids)` → `AllMembersAlive` over per-member impls
pub fn survival_for_condition(
    condition: &Condition,
    sampler: Arc<MortalitySampler>,
    member_metadata: &dyn Fn(&MemberId) -> MemberMortalityMeta,
) -> Box<dyn SurvivalProbability> {
    match condition {
        Condition::Always => Box::new(AlwaysSurvives),
        Condition::MemberAlive(id) => {
            let meta = member_metadata(id);
            Box::new(MemberSurvives::new(
                *id,
                meta.sex,
                meta.dob,
                meta.q_mult,
                sampler,
            ))
        }
        Condition::AnyMemberAlive(ids) => {
            let members = ids
                .iter()
                .map(|id| {
                    let meta = member_metadata(id);
                    MemberSurvives::new(*id, meta.sex, meta.dob, meta.q_mult, Arc::clone(&sampler))
                })
                .collect();
            Box::new(AnyMemberAlive::new(members))
        }
        Condition::AllMembersAlive(ids) => {
            let members = ids
                .iter()
                .map(|id| {
                    let meta = member_metadata(id);
                    MemberSurvives::new(*id, meta.sex, meta.dob, meta.q_mult, Arc::clone(&sampler))
                })
                .collect();
            Box::new(AllMembersAlive::new(members))
        }
    }
}

impl MortalitySampler {
    /// Core realized-death pre-draw, optionally coupled to disability.
    ///
    /// `coupling` is the disability sampler's published
    /// [`DisabilityMortalityCoupling`] (bead 34ie / ADR 0059 §Death-coupling).
    /// When `Some`, two effects apply per member:
    ///  - **q_x elevation while disabled.** The per-month base hazard is
    ///    multiplied by `coupling.q_mult_at(member, month_offset)` (the
    ///    disabled-life hazard ratio inside a disabled interval, else `1.0`).
    ///  - **death cap.** After the natural draw, the member's death is sealed
    ///    at `min(natural_draw, disabled_death_month)` for a death-terminating
    ///    episode, so the disability model's death wins when it is earlier.
    ///    Mortality remains the SOLE emitter of `MemberDeceased`, so there is
    ///    never a double death event.
    ///
    /// With `coupling == None` (or an empty coupling), `q_mult_at` returns
    /// `1.0` everywhere and `death_cap_for` returns `None`, so the RNG stream
    /// and the resulting draws are **byte-identical** to the uncoupled
    /// pre-draw — the v3.0.0 mortality calibration + golden contract is
    /// preserved when disability is inert.
    fn predraw_deaths(
        &self,
        view: &SimView,
        seed: u64,
        coupling: Option<&crate::disability::DisabilityMortalityCoupling>,
    ) -> MortalityPathState {
        use rand::Rng;
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut death_month_offset_by_member: BTreeMap<MemberId, Option<u32>> = BTreeMap::new();

        let household = view.household();
        let horizon = view.horizon();
        let start_date: Date = horizon.start_at.date();
        let len_months = horizon.len_months();

        // Deterministic member order (canonical `sorted_alive_member_ids`):
        // the RNG advances across members BEFORE the per-member death months
        // land in the (sorted) output BTreeMap, so the iteration order is
        // itself draw-affecting and must not depend on HashMap hash-randomized
        // ordering. Snapshotting into a Vec also keeps the household borrow
        // from outliving each per-member pass.
        let members = household.sorted_alive_member_ids();

        for member in members {
            // Members without a Birthed event (e.g. household-only test
            // fixtures) get None for sex/age and are skipped — they
            // can't die in this path.
            let sex = match household.sex_of(member) {
                Some(s) => s,
                None => {
                    death_month_offset_by_member.insert(member, None);
                    continue;
                }
            };
            let starting_age = match household.age_at(member, start_date) {
                Some(a) => a,
                None => {
                    death_month_offset_by_member.insert(member, None);
                    continue;
                }
            };

            // Per-member q_x multiplier for the realized-death pre-draw.
            // Defaults to the sampler's household select multiplier (CIA
            // CPM-CAN3-backed `0.75`, or `1.0` for a bare base table). This
            // is the seam bead 7kc layers idiosyncratic per-member
            // healthspan multipliers onto — read the override here (e.g.
            // from the household snapshot) instead of the uniform default.
            let multiplier = self.household_select_multiplier;
            let mut death: Option<u32> = None;
            for month_offset in 0..len_months {
                let age = starting_age + month_offset / 12;
                let year = start_date.year() as u32 + month_offset / 12;
                let base_hazard = self.table.monthly_hazard_at(sex, age, year, multiplier);
                // Disabled-life elevation: `1.0` when healthy / no coupling,
                // so the uncoupled draw is byte-identical.
                let q_mult = coupling
                    .map(|c| c.q_mult_at(member, month_offset))
                    .unwrap_or(1.0);
                let hazard = (base_hazard * q_mult).clamp(0.0, 1.0);
                let u: f64 = rng.r#gen::<f64>();
                if u < hazard {
                    death = Some(month_offset);
                    break;
                }
            }

            // Death cap from a death-terminating disability episode. Applied
            // AFTER the draw loop, so the RNG stream is untouched: an
            // uncoupled member (no cap) is byte-identical. The disability
            // model's death wins when it is the earlier of the two.
            if let Some(cap) = coupling.and_then(|c| c.death_cap_for(member)) {
                // Strict `<`: a cap AT `len_months` is the horizon boundary —
                // the draw loop only spans `0..len_months`, so a death there is
                // outside the simulated window. Drop it; the member survives the
                // sim while disability's care still runs to the horizon end
                // (self-consistent). See test
                // `coupling_death_cap_at_horizon_boundary_is_dropped`.
                if cap < len_months {
                    death = Some(match death {
                        Some(d) => d.min(cap),
                        None => cap,
                    });
                }
            }

            death_month_offset_by_member.insert(member, death);
        }

        MortalityPathState {
            death_month_offset_by_member,
        }
    }

    /// Pre-draw deaths COUPLED to a disability model's published
    /// [`DisabilityMortalityCoupling`]. Called by
    /// [`crate::joint_mc::JointMCSamplerChain`] after the disability sampler's
    /// coupling is built, so a disabled member's mortality draw sees the
    /// elevated hazard and the death cap. See [`Self::predraw_deaths`].
    pub fn init_path_with_disability(
        &self,
        view: &SimView,
        seed: u64,
        coupling: &crate::disability::DisabilityMortalityCoupling,
    ) -> MortalityPathState {
        self.predraw_deaths(view, seed, Some(coupling))
    }
}

impl Sampler for MortalitySampler {
    type PathState = MortalityPathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        // Uncoupled pre-draw (no disability): byte-identical to the v3.0.0
        // contract. The chain uses `init_path_with_disability` to couple.
        self.predraw_deaths(view, seed, None)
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

        let household_id = match view.household().id() {
            Some(id) => id,
            None => return emitted, // no household founded in this log — nothing to do
        };

        let m_target = t.months_since(view.horizon().start_at);

        for (member, death) in state.death_month_offset_by_member.iter() {
            if let Some(m) = death {
                if *m == m_target {
                    // wealth_at_death deferred to the death branch: most
                    // turns emit no event, so eager `from_f64_retain` at
                    // turn-entry pays ~600× per path for ~1× use. ADR
                    // 0006 boundary (f64 → Currency<USD>) unchanged.
                    // `from_f64_retain` preserves up to ~15 digits;
                    // non-finite f64 falls back to zero rather than
                    // crashing the path (runner-side invariant violation
                    // logged elsewhere).
                    let wealth = Currency::<USD>::new(crate::sampler_util::decimal_from_f64(
                        view.portfolio().balance_f64(),
                    ));
                    let ev = HouseholdEvent::MemberDeceased {
                        household: household_id,
                        member: *member,
                        wealth_at_death: wealth,
                    };
                    let id = EventId::from_path_local(seed, *event_id_counter);
                    *event_id_counter += 1;
                    let env = plan::codec::household::encode(
                        &ev,
                        id,
                        t,
                        t,
                        Actor::System(SystemActor::Sampler(self.sampler_id.clone())),
                    );
                    emitted.push(env);
                }
            }
        }

        emitted
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tiny_table() -> MortalityTable {
        // Minimal hand-rolled table for structural tests. Real
        // calibration tests live in tests/mortality_calibration.rs
        // and load the vendored statcan TOML.
        let mut male = BTreeMap::new();
        male.insert(60, 0.01);
        male.insert(110, 1.0);
        let mut female = BTreeMap::new();
        female.insert(60, 0.005);
        female.insert(110, 1.0);
        MortalityTable {
            metadata: MortalityMetadata {
                source_id: "tiny-test".into(),
                source_description: "synthetic".into(),
                source_csv_path: "".into(),
                source_csv_sha256: "".into(),
                conversion_date: "2026-05-13".into(),
                ages_covered: vec![60, 110],
                units_q_x: "annual probability".into(),
            },
            q_x: PerSexQx { male, female },
            improvement: None,
            select: None,
        }
    }

    #[test]
    fn loads_vendored_statcan_table() {
        let path = Path::new("data/mortality/statcan_life_table_2026.toml");
        let table = MortalityTable::load_from_file(path).expect("load statcan");
        assert_eq!(table.metadata.source_id, "statcan_life_table_2026");
        // Spot-check a known value: male age 0 = 0.00496 (from CSV).
        assert!((table.q_x.male[&0] - 0.00496).abs() < 1e-9);
        assert!((table.q_x.female[&0] - 0.00423).abs() < 1e-9);
        // Age 110 saturates at 1.0 for both sexes.
        assert_eq!(table.q_x.male[&110], 1.0);
        assert_eq!(table.q_x.female[&110], 1.0);
    }

    #[test]
    fn monthly_hazard_recovers_annual_via_12th_power() {
        let table = tiny_table();
        let m = table.monthly_hazard_at(Sex::Male, 60, 2026, 1.0);
        // Inverting: (1 - q_m)^12 should equal 1 - q_a.
        let survives_year = (1.0 - m).powi(12);
        assert!((survives_year - (1.0 - 0.01)).abs() < 1e-12);
    }

    #[test]
    fn monthly_hazard_caps_at_1_for_ages_above_table() {
        let table = tiny_table();
        // Age 200 is well past `ages_covered`; q_annual falls back to 1.0.
        let m = table.monthly_hazard_at(Sex::Male, 200, 2026, 1.0);
        assert!((m - 1.0).abs() < 1e-12);
    }

    #[test]
    fn unknown_household_id_emits_nothing() {
        // Empty household: sampler.sample should emit no events even
        // when state has pre-drawn deaths (defensive — the state
        // shouldn't be populated against an empty household, but we
        // assert the no-id short-circuit anyway).
        use crate::household_state::HouseholdSnapshot;
        use crate::portfolio_state::PortfolioState;
        use cashflow::CashflowState;
        use domain::time::TimeRange;
        use events::EventLog;
        use market::MarketState;
        use preference::PreferenceSnapshot;
        let s = MortalitySampler::new(tiny_table(), SamplerId("mortality-test".into()));
        let log = EventLog::in_memory();
        let p = PortfolioState::default();
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let h = HouseholdSnapshot::empty();
        let hz = TimeRange::new(
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            12,
        );
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let mut state = MortalityPathState::default();
        let mut counter = 0u64;
        let out = s.sample(&view, &mut state, hz.start_at, 0, &mut counter);
        assert!(out.is_empty());
    }

    /// Build a single-member household with `member` aged 60 at the
    /// horizon start (dob 1966-01-01, start 2026-01-01), then
    /// init_path against a `MortalitySampler` carrying `table`.
    /// Returns the state + the underlying log + horizon for
    /// downstream `sample()` calls.
    fn single_member_init(
        table: MortalityTable,
        seed: u64,
        horizon_months: u32,
    ) -> (
        MortalitySampler,
        MortalityPathState,
        events::EventLog,
        crate::portfolio_state::PortfolioState,
        crate::household_state::HouseholdSnapshot,
        domain::time::TimeRange,
        domain::id::MemberId,
    ) {
        use crate::household_state::HouseholdSnapshot;
        use crate::portfolio_state::PortfolioState;
        use domain::id::{EventId, HouseholdId};
        use domain::time::TimeRange;
        use events::{Actor, EventLog, SystemActor};
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};

        let sampler = MortalitySampler::new(table, SamplerId("mortality-test".into()));
        let hh = HouseholdId::new();
        let member = MemberId::new();
        let mut log = EventLog::in_memory();
        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let actor = Actor::System(SystemActor::InitialPlanIngest);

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
                dob: Date::from_ymd(1966, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            founding_ts,
            actor,
        ))
        .unwrap();

        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let horizon = TimeRange::new(founding_ts, horizon_months);
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &portfolio, &m, &c, &pr, &household, &tax, &horizon);
        let state = sampler.init_path(&view, seed);

        (sampler, state, log, portfolio, household, horizon, member)
    }

    #[test]
    fn init_path_deterministic_per_seed() {
        // Different test runs produce different MemberIds (UUID v7), so
        // compare only the death-month *values* — the deterministic
        // claim is "same seed → same draw sequence", not "same member
        // ids".
        let (_, state_a, ..) = single_member_init(tiny_table(), 42, 600);
        let (_, state_b, ..) = single_member_init(tiny_table(), 42, 600);
        let a: Vec<Option<u32>> = state_a
            .death_month_offset_by_member
            .values()
            .copied()
            .collect();
        let b: Vec<Option<u32>> = state_b
            .death_month_offset_by_member
            .values()
            .copied()
            .collect();
        assert_eq!(a, b, "same seed must produce identical death-month draws");
    }

    #[test]
    fn high_hazard_table_kills_member_within_horizon() {
        // Synthetic table with q_annual = 0.5 at age 60: median
        // remaining life ~ 1 year. Over a 600-month horizon a member
        // aged 60 at start should die with near-certainty.
        let mut male = BTreeMap::new();
        for age in 0..=110 {
            male.insert(age, 0.5_f64);
        }
        let mut female = BTreeMap::new();
        for age in 0..=110 {
            female.insert(age, 0.5_f64);
        }
        let table = MortalityTable {
            metadata: MortalityMetadata {
                source_id: "high-hazard".into(),
                source_description: "synthetic".into(),
                source_csv_path: "".into(),
                source_csv_sha256: "".into(),
                conversion_date: "2026-05-13".into(),
                ages_covered: vec![0, 110],
                units_q_x: "annual probability".into(),
            },
            q_x: PerSexQx { male, female },
            improvement: None,
            select: None,
        };
        let (_, state, .., member) = single_member_init(table, 42, 600);
        let death = state
            .death_month_offset_by_member
            .get(&member)
            .expect("member entry exists");
        assert!(
            death.is_some(),
            "high-hazard table must produce a death within 600 months"
        );
    }

    #[test]
    fn member_survives_lookup_uses_mortality_table() {
        use cashflow::schedule::YearMonth;
        use std::sync::Arc;
        // Custom table with q_a = 0.005 at age 60 so a 1-year survival
        // (0.995) is strictly > 0.99 with room to spare. Mirrors the
        // statcan order of magnitude (real adult q at 60 is well below
        // 1%) while keeping the test self-contained.
        // Constant hazard table covering ages 0..=110. v1.3.2 perf fix
        // precomputes cum_survival from dob forward, so OOB-young ages
        // must be present (saturate-at-q=1.0 from a sparse table would
        // collapse cum_survival to 0 before reaching `from`).
        let sampler = Arc::new(MortalitySampler::new(
            constant_hazard_table(0.005),
            SamplerId("mortality-test".into()),
        ));
        let alice_id = MemberId::new();
        let sex = Sex::Male;
        let dob = Date::from_ymd(1970, 1, 1).unwrap();
        let from = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let to = YearMonth::new(2031, 1).unwrap();
        let sp = MemberSurvives::new(alice_id, sex, dob, 1.0, Arc::clone(&sampler));
        let p = sp.survive(from, to);
        assert!(
            p > 0.0 && p < 1.0,
            "expected probabilistic survival, got {p}"
        );
        // q_a = 0.005 → 1-year conditional survival = 0.995 > 0.99.
        assert!(p > 0.99, "got {p}");
    }

    /// Build a `MortalityTable` with `q_annual` constant at every age 0..=110
    /// for both sexes. Useful for joint-survival tests where we want a
    /// known, non-saturating monthly hazard so both members' survival
    /// probabilities sit strictly between 0 and 1 over the test horizon.
    fn constant_hazard_table(q_annual: f64) -> MortalityTable {
        let mut male = BTreeMap::new();
        let mut female = BTreeMap::new();
        for age in 0..=110u32 {
            male.insert(age, q_annual);
            female.insert(age, q_annual);
        }
        MortalityTable {
            metadata: MortalityMetadata {
                source_id: "constant-hazard".into(),
                source_description: "synthetic".into(),
                source_csv_path: "".into(),
                source_csv_sha256: "".into(),
                conversion_date: "2026-05-20".into(),
                ages_covered: vec![0, 110],
                units_q_x: "annual probability".into(),
            },
            q_x: PerSexQx { male, female },
            improvement: None,
            select: None,
        }
    }

    #[test]
    fn any_member_alive_single_member_equals_member_survives() {
        use cashflow::schedule::YearMonth;
        use std::sync::Arc;
        let sampler = Arc::new(MortalitySampler::new(
            constant_hazard_table(0.005),
            SamplerId("mortality-test".into()),
        ));
        let alice_id = MemberId::new();
        let dob = Date::from_ymd(1970, 1, 1).unwrap();
        let from = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let to = YearMonth::new(2031, 1).unwrap();
        let single = MemberSurvives::new(alice_id, Sex::Male, dob, 1.0, Arc::clone(&sampler));
        let p_single = single.survive(from, to);
        let any = AnyMemberAlive::new(vec![MemberSurvives::new(
            alice_id,
            Sex::Male,
            dob,
            1.0,
            Arc::clone(&sampler),
        )]);
        let p_any = any.survive(from, to);
        assert!(
            (p_any - p_single).abs() < 1e-12,
            "AnyMemberAlive of 1 member must equal MemberSurvives: any={p_any} single={p_single}"
        );
    }

    #[test]
    fn any_member_alive_independence_formula() {
        use cashflow::schedule::YearMonth;
        use std::sync::Arc;
        let sampler = Arc::new(MortalitySampler::new(
            constant_hazard_table(0.02),
            SamplerId("mortality-test".into()),
        ));
        let alice_id = MemberId::new();
        let bob_id = MemberId::new();
        let alice_dob = Date::from_ymd(1955, 1, 1).unwrap();
        let bob_dob = Date::from_ymd(1958, 1, 1).unwrap();
        // ~20-year horizon from 2030 so neither single-member survival
        // saturates near 1.0 (with q_a=0.02, p_20y ≈ 0.98^20 ≈ 0.668).
        let from = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let to = YearMonth::new(2050, 1).unwrap();
        let alice =
            MemberSurvives::new(alice_id, Sex::Female, alice_dob, 1.0, Arc::clone(&sampler));
        let bob = MemberSurvives::new(bob_id, Sex::Male, bob_dob, 1.0, Arc::clone(&sampler));
        let p_a = alice.survive(from, to);
        let p_b = bob.survive(from, to);
        let any = AnyMemberAlive::new(vec![
            MemberSurvives::new(alice_id, Sex::Female, alice_dob, 1.0, Arc::clone(&sampler)),
            MemberSurvives::new(bob_id, Sex::Male, bob_dob, 1.0, Arc::clone(&sampler)),
        ]);
        let p_any = any.survive(from, to);
        let expected = 1.0 - (1.0 - p_a) * (1.0 - p_b);
        assert!(
            (p_any - expected).abs() < 1e-12,
            "independence formula: p_any={p_any} expected={expected} (p_a={p_a}, p_b={p_b})"
        );
        let max_single = p_a.max(p_b);
        assert!(
            p_any > max_single,
            "P(any alive) must exceed max single-member survival: p_any={p_any} max={max_single}"
        );
        // Sanity: neither single-member probability is degenerate near 0 or 1.
        assert!(
            p_a > 0.1 && p_a < 0.9 && p_b > 0.1 && p_b < 0.9,
            "test horizon should keep both single-member survivals away from saturation: p_a={p_a}, p_b={p_b}"
        );
    }

    #[test]
    fn all_members_alive_product_formula() {
        use cashflow::schedule::YearMonth;
        use std::sync::Arc;
        let sampler = Arc::new(MortalitySampler::new(
            constant_hazard_table(0.02),
            SamplerId("mortality-test".into()),
        ));
        let alice_id = MemberId::new();
        let bob_id = MemberId::new();
        let alice_dob = Date::from_ymd(1955, 1, 1).unwrap();
        let bob_dob = Date::from_ymd(1958, 1, 1).unwrap();
        // ~20-year horizon from 2030 so neither single-member survival
        // saturates near 1.0 (with q_a=0.02, p_20y ≈ 0.98^20 ≈ 0.668).
        let from = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let to = YearMonth::new(2050, 1).unwrap();
        let alice =
            MemberSurvives::new(alice_id, Sex::Female, alice_dob, 1.0, Arc::clone(&sampler));
        let bob = MemberSurvives::new(bob_id, Sex::Male, bob_dob, 1.0, Arc::clone(&sampler));
        let p_a = alice.survive(from, to);
        let p_b = bob.survive(from, to);
        let all = AllMembersAlive::new(vec![
            MemberSurvives::new(alice_id, Sex::Female, alice_dob, 1.0, Arc::clone(&sampler)),
            MemberSurvives::new(bob_id, Sex::Male, bob_dob, 1.0, Arc::clone(&sampler)),
        ]);
        let p_all = all.survive(from, to);
        let expected = p_a * p_b;
        assert!(
            (p_all - expected).abs() < 1e-12,
            "product formula: p_all={p_all} expected={expected} (p_a={p_a}, p_b={p_b})"
        );
        let min_single = p_a.min(p_b);
        assert!(
            p_all < min_single,
            "P(all alive) must be strictly less than min single-member survival: p_all={p_all} min={min_single}"
        );
        // Sanity: neither single-member probability is degenerate near 0 or 1.
        assert!(
            p_a > 0.1 && p_a < 0.9 && p_b > 0.1 && p_b < 0.9,
            "test horizon should keep both single-member survivals away from saturation: p_a={p_a}, p_b={p_b}"
        );
    }

    #[test]
    fn survival_for_condition_dispatches_to_appropriate_impl() {
        use cashflow::Condition;
        use cashflow::schedule::YearMonth;
        use std::sync::Arc;

        let sampler = Arc::new(MortalitySampler::new(
            constant_hazard_table(0.02),
            SamplerId("mortality-test".into()),
        ));
        let alice_id = MemberId::new();
        let bob_id = MemberId::new();
        let alice_sex = Sex::Female;
        let bob_sex = Sex::Male;
        let alice_dob = Date::from_ymd(1955, 1, 1).unwrap();
        let bob_dob = Date::from_ymd(1958, 1, 1).unwrap();
        // ~20-year horizon from 2030: with q_a=0.02, single-member 20-yr
        // survival ≈ 0.98^20 ≈ 0.668 — strictly between 0 and 1.
        let from = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
        let to = YearMonth::new(2050, 1).unwrap();

        // Closure providing MemberMortalityMeta per MemberId — the
        // call-site contract. q_mult 1.0 (population) so the dispatch
        // result matches the direct `MemberSurvives::new(.., 1.0, ..)`
        // comparisons below.
        let metadata = |id: &MemberId| -> MemberMortalityMeta {
            if *id == alice_id {
                MemberMortalityMeta::new(alice_sex, alice_dob, 1.0)
            } else if *id == bob_id {
                MemberMortalityMeta::new(bob_sex, bob_dob, 1.0)
            } else {
                panic!("unknown member id in test: {id}")
            }
        };

        // Always: matches AlwaysSurvives (1.0 everywhere).
        let always = survival_for_condition(&Condition::Always, Arc::clone(&sampler), &metadata);
        assert!(
            (always.survive(from, to) - 1.0).abs() < 1e-12,
            "Condition::Always must dispatch to a 1.0-everywhere impl"
        );

        // MemberAlive(alice): matches direct MemberSurvives::new(alice_id, ...).
        let dispatched = survival_for_condition(
            &Condition::MemberAlive(alice_id),
            Arc::clone(&sampler),
            &metadata,
        );
        let direct = MemberSurvives::new(alice_id, alice_sex, alice_dob, 1.0, Arc::clone(&sampler));
        assert!(
            (dispatched.survive(from, to) - direct.survive(from, to)).abs() < 1e-12,
            "Condition::MemberAlive must equal direct MemberSurvives"
        );

        // AllMembersAlive(alice, bob): matches direct AllMembersAlive::new(...).
        let dispatched_all = survival_for_condition(
            &Condition::AllMembersAlive(vec![alice_id, bob_id]),
            Arc::clone(&sampler),
            &metadata,
        );
        let direct_all = AllMembersAlive::new(vec![
            MemberSurvives::new(alice_id, alice_sex, alice_dob, 1.0, Arc::clone(&sampler)),
            MemberSurvives::new(bob_id, bob_sex, bob_dob, 1.0, Arc::clone(&sampler)),
        ]);
        assert!(
            (dispatched_all.survive(from, to) - direct_all.survive(from, to)).abs() < 1e-12,
            "Condition::AllMembersAlive must equal direct AllMembersAlive composition"
        );

        // AnyMemberAlive(alice, bob): matches direct AnyMemberAlive::new(...).
        let dispatched_any = survival_for_condition(
            &Condition::AnyMemberAlive(vec![alice_id, bob_id]),
            Arc::clone(&sampler),
            &metadata,
        );
        let direct_any = AnyMemberAlive::new(vec![
            MemberSurvives::new(alice_id, alice_sex, alice_dob, 1.0, Arc::clone(&sampler)),
            MemberSurvives::new(bob_id, bob_sex, bob_dob, 1.0, Arc::clone(&sampler)),
        ]);
        assert!(
            (dispatched_any.survive(from, to) - direct_any.survive(from, to)).abs() < 1e-12,
            "Condition::AnyMemberAlive must equal direct AnyMemberAlive composition"
        );
    }

    #[test]
    fn sample_emits_member_deceased_at_pre_drawn_month() {
        use crate::portfolio_state::PortfolioState;
        let (sampler, mut state, log, portfolio, household, horizon, member) =
            single_member_init(tiny_table(), 42, 600);
        // Override state: force this member's death to month 6 so we
        // can deterministically assert the sample() emission.
        state.death_month_offset_by_member.insert(member, Some(6));

        // Construct a SimView at month 6.
        let start = horizon.start_at;
        let inner = start.into_inner();
        use chrono::Datelike;
        let total = inner.month() as i32 + 6 - 1;
        let dy = total / 12;
        let m_ = (total % 12) + 1;
        let y = inner.year() + dy;
        let t = Timestamp::from_date(Date::from_ymd(y, m_ as u32, 1).unwrap());

        let p2 = PortfolioState::new(portfolio.balance, portfolio.stock_fraction);
        let mk = market::MarketState::empty();
        let cf = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &p2, &mk, &cf, &pr, &household, &tax, &horizon);

        let mut counter = 0u64;
        let out = sampler.sample(&view, &mut state, t, 42, &mut counter);
        assert_eq!(out.len(), 1, "exactly one MemberDeceased emitted");
        assert_eq!(
            out[0].variant,
            plan::codec::household::MEMBER_DECEASED_VARIANT
        );
        // Verify wealth_at_death == current portfolio balance (500_000).
        let decoded = plan::codec::household::decode(&out[0]).unwrap();
        match decoded {
            HouseholdEvent::MemberDeceased {
                member: m_id,
                wealth_at_death,
                ..
            } => {
                assert_eq!(m_id, member);
                use rust_decimal::prelude::ToPrimitive;
                let w = wealth_at_death.amount().to_f64().unwrap();
                assert!((w - 500_000.0).abs() < 0.01);
            }
            _ => panic!("expected MemberDeceased"),
        }
    }

    // ---- v3.0.0 (bead f62s): cohort projection + select multiplier ----

    fn statcan_base_path() -> &'static Path {
        Path::new("data/mortality/statcan_life_table_2026.toml")
    }

    fn load_improvement() -> MortalityImprovement {
        MortalityImprovement::load_from_file(Path::new(
            "data/mortality/cpp_mortality_improvement.toml",
        ))
        .expect("load improvement overlay")
    }

    fn load_select() -> SelectGrading {
        SelectGrading::load_from_file(Path::new("data/mortality/cpm_select_factors.toml"))
            .expect("load select grading")
    }

    #[test]
    fn improvement_toml_loads_ar32_bands() {
        let imp = load_improvement();
        assert_eq!(imp.base_year, 2019, "StatCan 2018-2020 central year");
        // AR32 ultimate MIRs: 1.0% (0-89), 0.6% (90-94), 0.2% (95+).
        assert!((imp.mir_at(65) - 0.010).abs() < 1e-12, "age 65 → 1.0%");
        assert!((imp.mir_at(89) - 0.010).abs() < 1e-12, "age 89 → 1.0%");
        assert!((imp.mir_at(92) - 0.006).abs() < 1e-12, "age 92 → 0.6%");
        assert!((imp.mir_at(100) - 0.002).abs() < 1e-12, "age 100 → 0.2%");
        // Above the top band → no improvement (0.0).
        assert_eq!(imp.mir_at(200), 0.0, "out-of-band age → no improvement");
    }

    /// Write `contents` to a uniquely-named temp file and return the
    /// handle (kept alive by the caller so the file isn't dropped/deleted
    /// before `load_from_file` reads it). Used by the load-time validation
    /// rejection tests to drive malformed TOML through the real seam.
    fn write_temp_toml(contents: &str) -> tempfile::NamedTempFile {
        use std::io::Write;
        let mut f = tempfile::Builder::new()
            .suffix(".toml")
            .tempfile()
            .expect("create temp toml");
        f.write_all(contents.as_bytes()).expect("write temp toml");
        f.flush().expect("flush temp toml");
        f
    }

    // ---- bead f62s code-quality finding #2: load-time data validation ----

    #[test]
    fn improvement_rejects_rate_ge_one() {
        // A band rate >= 1.0 drives (1 - mir) <= 0 ⇒ NaN via powf. Must be
        // rejected at the seam, not silently propagated.
        let toml = "\
[metadata]
base_year = 2019
[[band]]
age_lo = 0
age_hi = 110
rate = 1.5
";
        let f = write_temp_toml(toml);
        let err =
            MortalityImprovement::load_from_file(f.path()).expect_err("rate=1.5 must be rejected");
        assert!(
            matches!(err, MortalityError::InvalidData(_)),
            "expected InvalidData, got {err:?}"
        );
    }

    #[test]
    fn improvement_rejects_negative_rate() {
        let toml = "\
[metadata]
base_year = 2019
[[band]]
age_lo = 0
age_hi = 110
rate = -0.01
";
        let f = write_temp_toml(toml);
        let err = MortalityImprovement::load_from_file(f.path())
            .expect_err("negative rate must be rejected");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn improvement_rejects_gapped_bands() {
        // Gap between 89 and 91 (age 90 uncovered) ⇒ mir_at(90) would
        // silently return 0.0. Contract requires contiguous bands.
        let toml = "\
[metadata]
base_year = 2019
[[band]]
age_lo = 0
age_hi = 89
rate = 0.010
[[band]]
age_lo = 91
age_hi = 110
rate = 0.002
";
        let f = write_temp_toml(toml);
        let err = MortalityImprovement::load_from_file(f.path())
            .expect_err("gapped bands must be rejected");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn improvement_rejects_inverted_band() {
        let toml = "\
[metadata]
base_year = 2019
[[band]]
age_lo = 50
age_hi = 10
rate = 0.010
";
        let f = write_temp_toml(toml);
        let err = MortalityImprovement::load_from_file(f.path())
            .expect_err("age_lo > age_hi must be rejected");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn select_rejects_negative_multiplier() {
        // A negative q_x multiplier would flip the sign of q. Must reject.
        let toml = "\
[household]
select_multiplier = -0.5
[grading]
flat_below_age = 85
grade_to_age = 100
ultimate_factor = 1.0
";
        let f = write_temp_toml(toml);
        let err =
            SelectGrading::load_from_file(f.path()).expect_err("negative multiplier must reject");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn select_rejects_negative_ultimate_factor() {
        let toml = "\
[household]
select_multiplier = 0.75
[grading]
flat_below_age = 85
grade_to_age = 100
ultimate_factor = -1.0
";
        let f = write_temp_toml(toml);
        let err = SelectGrading::load_from_file(f.path())
            .expect_err("negative ultimate_factor must reject");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn select_rejects_inverted_grading_span() {
        // flat_below_age > grade_to_age underflows the u32 span subtraction
        // (panic) inside `graded` — reject at load instead.
        let toml = "\
[household]
select_multiplier = 0.75
[grading]
flat_below_age = 100
grade_to_age = 85
ultimate_factor = 1.0
";
        let f = write_temp_toml(toml);
        let err = SelectGrading::load_from_file(f.path())
            .expect_err("flat_below_age > grade_to_age must reject");
        assert!(matches!(err, MortalityError::InvalidData(_)), "got {err:?}");
    }

    #[test]
    fn valid_overlays_still_load() {
        // Regression guard: the real vendored AR32 + select files must
        // pass validation (loaded by the helpers above without panicking).
        let _imp = load_improvement();
        let _sel = load_select();
    }

    #[test]
    fn projection_factor_is_identity_at_base_year() {
        let imp = load_improvement();
        // year == base_year ⇒ (1-MIR)^0 == 1.0 for every age.
        assert!((imp.projection_factor(65, 2019) - 1.0).abs() < 1e-12);
        assert!((imp.projection_factor(92, 2019) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn projection_factor_reduces_q_for_future_and_inflates_for_past() {
        let imp = load_improvement();
        // 20 years forward at age 65: (1 - 0.010)^20 ≈ 0.8179.
        let fwd = imp.projection_factor(65, 2039);
        let expected_fwd = (1.0_f64 - 0.010).powi(20);
        assert!((fwd - expected_fwd).abs() < 1e-12, "got {fwd}");
        assert!(fwd < 1.0, "future projection must reduce q_x");
        // 20 years back: (1 - 0.010)^-20 ≈ 1.2224 > 1.
        let back = imp.projection_factor(65, 1999);
        assert!(back > 1.0, "past de-projection must inflate q_x: {back}");
    }

    #[test]
    fn select_toml_loads_household_default_and_grading() {
        let sel = load_select();
        // CIA CPM-CAN3-backed household default.
        assert!(
            (sel.household_select_multiplier - 0.75).abs() < 1e-12,
            "household select default = 0.75"
        );
        // CPM2014 §2.3.3: flat to 85, linear to 1.0 at 100.
        assert_eq!(sel.grading.flat_below_age, 85);
        assert_eq!(sel.grading.grade_to_age, 100);
        assert!((sel.grading.ultimate_factor - 1.0).abs() < 1e-12);
    }

    #[test]
    fn select_grading_flat_then_linear_then_ultimate() {
        let sel = load_select();
        let base = 0.75;
        // Flat below/at 85.
        assert!((sel.graded(base, 65) - base).abs() < 1e-12);
        assert!((sel.graded(base, 85) - base).abs() < 1e-12);
        // Ultimate (1.0) at/above 100.
        assert!((sel.graded(base, 100) - 1.0).abs() < 1e-12);
        assert!((sel.graded(base, 110) - 1.0).abs() < 1e-12);
        // Linear midpoint: age 92.5 → halfway, but integer age 92 →
        // t = (92-85)/(100-85) = 7/15. factor = 0.75 + (1-0.75)*7/15.
        let t = 7.0 / 15.0;
        let expected = base + (1.0 - base) * t;
        assert!(
            (sel.graded(base, 92) - expected).abs() < 1e-12,
            "linear grade at 92: got {} want {expected}",
            sel.graded(base, 92)
        );
        // Monotone non-decreasing toward 1.0 across the grading band.
        assert!(sel.graded(base, 90) < sel.graded(base, 95));
    }

    #[test]
    fn annual_q_applies_projection_then_graded_multiplier() {
        // Base table + both overlays.
        let table = MortalityTable::load_default_overlays(statcan_base_path())
            .expect("load table + overlays");
        let age = 65;
        let q_base = table.q_x.male[&age]; // 0.01130
        // At base year, multiplier 1.0 ⇒ exactly q_base (projection
        // identity, grading flat at 65, multiplier 1.0).
        let q_id = table.annual_q_at(Sex::Male, age, 2019, 1.0);
        assert!((q_id - q_base).abs() < 1e-12, "base-year/pop ⇒ q_base");
        // Future year + select discount ⇒ strictly below q_base (both
        // corrections reduce q in the same direction).
        let q_proj_sel = table.annual_q_at(Sex::Male, age, 2039, 0.75);
        let expected = q_base * (1.0_f64 - 0.010).powi(20) * 0.75;
        assert!(
            (q_proj_sel - expected).abs() < 1e-12,
            "projection×select: got {q_proj_sel} want {expected}"
        );
        assert!(q_proj_sel < q_base, "corrections must lower q_x");
    }

    #[test]
    fn monthly_hazard_honors_year_through_improvement() {
        let table = MortalityTable::load_default_overlays(statcan_base_path())
            .expect("load table + overlays");
        // Same age, multiplier 1.0, different years: future year has lower
        // monthly hazard (cohort improvement). This is the core
        // acceptance: `year` now drives the hazard.
        let h_2019 = table.monthly_hazard_at(Sex::Female, 70, 2019, 1.0);
        let h_2049 = table.monthly_hazard_at(Sex::Female, 70, 2049, 1.0);
        assert!(
            h_2049 < h_2019,
            "later cohort must have lower hazard: 2019={h_2019} 2049={h_2049}"
        );
    }

    #[test]
    fn bare_table_ignores_year_and_multiplier_is_flat() {
        // No overlays attached ⇒ year inert, multiplier applied flat.
        let table = MortalityTable::load_from_file(statcan_base_path()).expect("load bare");
        let h_a = table.monthly_hazard_at(Sex::Male, 60, 2019, 1.0);
        let h_b = table.monthly_hazard_at(Sex::Male, 60, 2099, 1.0);
        assert!(
            (h_a - h_b).abs() < 1e-15,
            "bare table must ignore year (no improvement overlay)"
        );
        // Multiplier applied flat (no grading): half the q ⇒ check via
        // annual_q.
        let q_full = table.annual_q_at(Sex::Male, 60, 2019, 1.0);
        let q_half = table.annual_q_at(Sex::Male, 60, 2019, 0.5);
        assert!((q_half - 0.5 * q_full).abs() < 1e-12, "flat multiplier");
    }

    #[test]
    fn sampler_defaults_household_select_from_overlay() {
        // With select overlay → sampler default multiplier is 0.75.
        let table = MortalityTable::load_default_overlays(statcan_base_path())
            .expect("load table + overlays");
        let sampler = MortalitySampler::new(table, SamplerId("sel-default-test".into()));
        assert!(
            (sampler.household_select_multiplier() - 0.75).abs() < 1e-12,
            "select overlay ⇒ 0.75 default"
        );
        // Bare table → 1.0 (population), preserving v1.0 behavior.
        let bare = MortalityTable::load_from_file(statcan_base_path()).expect("bare");
        let bare_sampler = MortalitySampler::new(bare, SamplerId("bare-default-test".into()));
        assert!((bare_sampler.household_select_multiplier() - 1.0).abs() < 1e-12);
        // Config knob override.
        let overridden = MortalitySampler::new(
            MortalityTable::load_default_overlays(statcan_base_path()).unwrap(),
            SamplerId("override-test".into()),
        )
        .with_household_select_multiplier(0.9);
        assert!((overridden.household_select_multiplier() - 0.9).abs() < 1e-12);
    }

    #[test]
    fn per_member_multiplier_changes_survive_cache() {
        // The multiplier must flow through `precompute_cum_survival` (the
        // GHP `survive` cache), not just the pre-draw. Lower multiplier ⇒
        // lower q ⇒ HIGHER survival probability over the same window.
        let sampler = Arc::new(MortalitySampler::new(
            MortalityTable::load_default_overlays(statcan_base_path()).unwrap(),
            SamplerId("per-member-mult-test".into()),
        ));
        let id = MemberId::new();
        let dob = Date::from_ymd(1960, 1, 1).unwrap(); // age ~65 at 2025
        let at = Timestamp::from_date(Date::from_ymd(2025, 1, 1).unwrap());
        let target = YearMonth::new(2045, 1).unwrap(); // 20-year window
        let pop = MemberSurvives::new(id, Sex::Male, dob, 1.0, Arc::clone(&sampler));
        let select = MemberSurvives::new(id, Sex::Male, dob, 0.75, Arc::clone(&sampler));
        let p_pop = pop.survive(at, target);
        let p_select = select.survive(at, target);
        assert!(
            p_select > p_pop,
            "select discount must raise survival in the cache: select={p_select} pop={p_pop}"
        );
        // Both are genuine probabilities strictly inside (0,1).
        assert!(p_pop > 0.0 && p_pop < 1.0 && p_select > 0.0 && p_select < 1.0);
    }

    #[test]
    fn init_path_select_multiplier_extends_lifespans() {
        // End-to-end through the realized-death pre-draw: a population
        // sampler vs a select sampler over a moderate-hazard synthetic
        // table. The select multiplier (0.5 here, applied flat since the
        // synthetic table has no grading overlay) must push deaths later
        // on average for a fixed seed sweep.
        fn mean_death_month(multiplier: f64) -> f64 {
            let table = constant_hazard_table(0.05); // ~5%/yr → deaths in-horizon
            let sampler = MortalitySampler::new(table, SamplerId("init-mult-test".into()))
                .with_household_select_multiplier(multiplier);
            // Reuse the single_member_init scaffolding by constructing the
            // view inline over many seeds.
            use crate::household_state::HouseholdSnapshot;
            use crate::portfolio_state::PortfolioState;
            use domain::id::{EventId, HouseholdId};
            use domain::time::TimeRange;
            use events::{Actor, EventLog, SystemActor};
            use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
            let hh = HouseholdId::new();
            let member = MemberId::new();
            let mut log = EventLog::in_memory();
            let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
            let actor = Actor::System(SystemActor::InitialPlanIngest);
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
                    dob: Date::from_ymd(1966, 1, 1).unwrap(),
                    citizenship: vec![],
                    sex: Sex::Male,
                },
                EventId::new(),
                founding_ts,
                actor,
            ))
            .unwrap();
            let household = HouseholdSnapshot::from_log(&log).unwrap();
            let portfolio = PortfolioState::new(500_000.0, 0.6);
            let horizon = TimeRange::new(founding_ts, 600);
            let mk = market::MarketState::empty();
            let cf = cashflow::CashflowState::empty();
            let pr = preference::PreferenceSnapshot::default();
            let tax = crate::tax_state::TaxState::default();
            let view = SimView::new(&log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon);
            let mut total = 0u64;
            let mut count = 0u64;
            for seed in 0..200u64 {
                let st = sampler.init_path(&view, seed);
                if let Some(Some(m)) = st.death_month_offset_by_member.get(&member) {
                    total += *m as u64;
                    count += 1;
                }
            }
            // Enough deaths in-horizon for a stable mean (the 0.5-multiplier
            // run survives more often: 0.975^50 ≈ 0.28 survive ⇒ ~72% die).
            assert!(
                count > 100,
                "expected a solid majority to die in-horizon, got {count}/200"
            );
            total as f64 / count as f64
        }
        let mean_pop = mean_death_month(1.0);
        let mean_select = mean_death_month(0.5);
        assert!(
            mean_select > mean_pop,
            "select discount must push realized deaths later: select={mean_select} pop={mean_pop}"
        );
    }

    // ----- disability coupling (bead 34ie) -----

    /// An EMPTY disability coupling produces byte-identical death draws to the
    /// uncoupled pre-draw — the v3.0.0 mortality contract is preserved when
    /// disability is inert. (Proves the no-disability path is unchanged.)
    #[test]
    fn empty_coupling_is_byte_identical_to_uncoupled() {
        use crate::disability::DisabilityMortalityCoupling;
        let (sampler, _state, log, portfolio, household, horizon, _member) =
            single_member_init(constant_hazard_table(0.02), 0, 600);
        let mk = market::MarketState::empty();
        let cf = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon);
        let empty = DisabilityMortalityCoupling::default();
        for seed in 0..64u64 {
            let uncoupled = sampler.predraw_deaths(&view, seed, None);
            let coupled_empty = sampler.predraw_deaths(&view, seed, Some(&empty));
            assert_eq!(
                uncoupled.death_month_offset_by_member, coupled_empty.death_month_offset_by_member,
                "empty coupling must reproduce the uncoupled draw byte-for-byte (seed {seed})"
            );
        }
    }

    /// A disability death cap EARLIER than the natural draw seals the member's
    /// death at the cap. (The disability model's death wins when earlier.)
    #[test]
    fn coupling_death_cap_seals_earlier_death() {
        use crate::disability::{DisabilityMortalityCoupling, DisabledInterval};
        // Very low natural hazard so the natural death is almost always late
        // (or None) within the horizon; the cap at month 50 must then win.
        let (sampler, _state, log, portfolio, household, horizon, member) =
            single_member_init(constant_hazard_table(0.0001), 7, 600);
        let mk = market::MarketState::empty();
        let cf = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon);

        let mut coupling = DisabilityMortalityCoupling::default();
        coupling.disabled_death_month_by_member.insert(member, 50);
        coupling.disabled_intervals_by_member.insert(
            member,
            vec![DisabledInterval {
                start_month: 20,
                end_month: 50,
                hazard_ratio: 1.0, // keep hazard unchanged so only the cap acts
            }],
        );
        for seed in 0..32u64 {
            let coupled = sampler.predraw_deaths(&view, seed, Some(&coupling));
            let death = coupled.death_month_offset_by_member.get(&member).unwrap();
            // The death is sealed at the cap (50) or earlier (if the tiny
            // natural hazard happened to fire before 50) — never later.
            assert!(
                matches!(death, Some(d) if *d <= 50),
                "death must be sealed at or before the cap of 50, got {death:?} (seed {seed})"
            );
        }
    }

    /// A death-terminating disability episode whose `end_month()` lands exactly
    /// at the horizon length is NOT capped into a death: the `cap < len_months`
    /// guard in `predraw_deaths` drops it. The draw loop only ranges
    /// `0..len_months`, so month `len_months` is the boundary — outside the
    /// simulated window. A cap there means the member effectively survives the
    /// sim (while disability's care expense still runs to the horizon end),
    /// which is self-consistent. A cap one month inside the horizon DOES seal
    /// the death. Pins that boundary (bead lxuh / 34ie Low #2).
    #[test]
    fn coupling_death_cap_at_horizon_boundary_is_dropped() {
        use crate::disability::{DisabilityMortalityCoupling, DisabledInterval};
        // Zero natural hazard: the draw never produces a death, so the death
        // month is decided purely by the cap guard (no seed dependence).
        let horizon_months = 600u32;
        let (sampler, _state, log, portfolio, household, horizon, member) =
            single_member_init(constant_hazard_table(0.0), 7, horizon_months);
        let mk = market::MarketState::empty();
        let cf = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let tax = crate::tax_state::TaxState::default();
        let view = SimView::new(&log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon);
        let len_months = horizon.len_months();
        assert_eq!(len_months, horizon_months);

        let coupling_with_cap = |cap: u32| {
            let mut c = DisabilityMortalityCoupling::default();
            c.disabled_death_month_by_member.insert(member, cap);
            c.disabled_intervals_by_member.insert(
                member,
                vec![DisabledInterval {
                    start_month: cap.saturating_sub(10),
                    end_month: cap,
                    hazard_ratio: 1.0,
                }],
            );
            c
        };

        // Cap AT the horizon boundary (== len_months): dropped → survives.
        let at_boundary = coupling_with_cap(len_months);
        let deaths = sampler.predraw_deaths(&view, 1, Some(&at_boundary));
        assert_eq!(
            deaths.death_month_offset_by_member.get(&member),
            Some(&None),
            "a death cap == len_months is outside the sim window and must be dropped",
        );

        // Cap one month INSIDE the horizon (== len_months - 1): sealed.
        let inside = coupling_with_cap(len_months - 1);
        let deaths = sampler.predraw_deaths(&view, 1, Some(&inside));
        assert_eq!(
            deaths.death_month_offset_by_member.get(&member),
            Some(&Some(len_months - 1)),
            "a death cap one month inside the horizon must seal the death",
        );
    }

    /// An elevated hazard ratio inside a disabled interval raises the death
    /// rate while disabled: averaged over seeds, a high HR pulls realized
    /// deaths earlier than no elevation. (Proves the q_x overlay bites.)
    #[test]
    fn coupling_hazard_ratio_elevates_disabled_mortality() {
        // Moderate base hazard so deaths land within the horizon and there is
        // room for elevation to matter.
        fn mean_death(elevate: bool) -> f64 {
            use crate::disability::{DisabilityMortalityCoupling as Cpl, DisabledInterval as Iv};
            let (sampler, _s, log, portfolio, household, horizon, member) =
                single_member_init(constant_hazard_table(0.01), 0, 600);
            let mk = market::MarketState::empty();
            let cf = cashflow::CashflowState::empty();
            let pr = preference::PreferenceSnapshot::default();
            let tax = crate::tax_state::TaxState::default();
            let view = SimView::new(&log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon);
            let coupling = if elevate {
                let mut c = Cpl::default();
                // Disabled for the whole horizon at a strong HR.
                c.disabled_intervals_by_member.insert(
                    member,
                    vec![Iv {
                        start_month: 0,
                        end_month: 600,
                        hazard_ratio: 5.0,
                    }],
                );
                Some(c)
            } else {
                None
            };
            let mut total = 0u64;
            let mut count = 0u64;
            for seed in 0..400u64 {
                let st = sampler.predraw_deaths(&view, seed, coupling.as_ref());
                if let Some(Some(m)) = st.death_month_offset_by_member.get(&member) {
                    total += *m as u64;
                    count += 1;
                }
            }
            assert!(count > 0, "some deaths expected");
            total as f64 / count as f64
        }
        let mean_base = mean_death(false);
        let mean_elevated = mean_death(true);
        assert!(
            mean_elevated < mean_base,
            "elevated disabled-life hazard must pull deaths earlier: \
             elevated={mean_elevated} base={mean_base}"
        );
    }
}

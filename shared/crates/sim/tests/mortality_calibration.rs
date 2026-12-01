//! Mortality sampler calibration vs the vendored statcan source
//! distribution.
//!
//! Acceptance bar: Kolmogorov–Smirnov statistic `D < 0.05` at
//! `N = 10_000` Monte Carlo samples of remaining-life-months, computed
//! against the theoretical CDF derived directly from the same q_x table.
//! Tested at eight (sex × starting-age) combos so calibration drift is
//! caught wherever it lives. Plus a `source_csv_sha256` integrity check
//! that fails loudly if the TOML drifts from the CSV it was generated
//! from.
//!
//! Per docs/plans/2026-05-13-phase-3-plan.md §Task 7.

use domain::sex::Sex;
use sim::mortality::{MortalityImprovement, MortalityTable};
use std::path::PathBuf;

const N_SAMPLES: usize = 10_000;
const KS_THRESHOLD: f64 = 0.05;
/// Base year of the StatCan 2018-2020 period table (its central year);
/// see `cpp_mortality_improvement.toml`'s `base_year`. At this year the
/// cohort-projection factor is 1.0, so the base-table KS calibration is
/// unchanged regardless of whether an improvement overlay is attached.
const BASE_YEAR: u32 = 2019;

fn statcan_toml_path() -> PathBuf {
    // Tests run from `crates/sim`. Reach the vendored TOML alongside
    // the source CSV regardless of where cargo invokes us from.
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/mortality/statcan_life_table_2026.toml")
}

fn statcan_csv_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/statcan_life_table_2026.csv")
}

fn load_statcan() -> MortalityTable {
    MortalityTable::load_from_file(&statcan_toml_path()).expect("load statcan life-table TOML")
}

/// One sample: walk month-by-month from `starting_age`, draw a
/// `Bernoulli(monthly_hazard)` per step, return the month-of-death
/// (or `max_months` if the member outlives the bound).
fn sample_one_remaining_life(
    table: &MortalityTable,
    sex: Sex,
    starting_age: u32,
    max_months: u32,
    seed: u64,
) -> u32 {
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha8Rng;
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let mut months: u32 = 0;
    while months < max_months {
        let age = starting_age + months / 12;
        // Base-table calibration: this loads a BARE table (no improvement
        // overlay), so `year` is inert; we pass the base year for clarity
        // and multiplier 1.0 (population — no select discount). The KS bar
        // therefore still pins the raw StatCan period table, preserving the
        // v1.0 calibration contract (PROVENANCE.md §v1.1 step 4).
        let hazard = table.monthly_hazard_at(sex, age, BASE_YEAR, 1.0);
        let u: f64 = rng.r#gen::<f64>();
        if u < hazard {
            return months;
        }
        months += 1;
    }
    max_months
}

/// Empirical CDF support: `samples[i] = month-of-death` for sample `i`,
/// sorted ascending. Returned vec has length `n`.
fn empirical_samples(
    table: &MortalityTable,
    sex: Sex,
    starting_age: u32,
    max_months: u32,
    n: usize,
) -> Vec<u32> {
    let mut samples: Vec<u32> = (0..n as u64)
        .map(|seed| sample_one_remaining_life(table, sex, starting_age, max_months, seed))
        .collect();
    samples.sort();
    samples
}

/// Theoretical CDF computed directly from q_x: `cdf[m] = P(died by
/// month m | alive at start)`. Same monthly-hazard math the sampler
/// uses, but evaluated deterministically rather than sampled.
fn theoretical_cdf(
    table: &MortalityTable,
    sex: Sex,
    starting_age: u32,
    max_months: u32,
) -> Vec<f64> {
    let mut cdf = Vec::with_capacity(max_months as usize);
    let mut p_survive = 1.0_f64;
    for m in 0..max_months {
        let age = starting_age + m / 12;
        let hazard = table.monthly_hazard_at(sex, age, BASE_YEAR, 1.0);
        p_survive *= 1.0 - hazard;
        cdf.push(1.0 - p_survive);
    }
    cdf
}

/// One-sample Kolmogorov–Smirnov statistic: max over the sample
/// support of `|F_n(m) - F(m)|`, where `F_n` is the empirical CDF
/// and `F` is the theoretical CDF.
fn ks_statistic(sorted_samples: &[u32], theoretical: &[f64]) -> f64 {
    let n = sorted_samples.len() as f64;
    let mut max_diff = 0.0_f64;
    for (i, &m) in sorted_samples.iter().enumerate() {
        let empirical = (i + 1) as f64 / n;
        let theory = theoretical.get(m as usize).copied().unwrap_or(1.0);
        let d = (empirical - theory).abs();
        if d > max_diff {
            max_diff = d;
        }
    }
    max_diff
}

fn assert_ks_match(sex: Sex, starting_age: u32, max_horizon_years: u32) {
    let table = load_statcan();
    let max_months = max_horizon_years * 12;
    let samples = empirical_samples(&table, sex, starting_age, max_months, N_SAMPLES);
    let theory = theoretical_cdf(&table, sex, starting_age, max_months);
    let d = ks_statistic(&samples, &theory);
    assert!(
        d < KS_THRESHOLD,
        "KS statistic {d} >= threshold {KS_THRESHOLD} at sex={sex:?} starting_age={starting_age}"
    );
}

#[test]
fn ks_match_male_age_30() {
    assert_ks_match(Sex::Male, 30, 100);
}

#[test]
fn ks_match_male_age_50() {
    assert_ks_match(Sex::Male, 50, 80);
}

#[test]
fn ks_match_male_age_65() {
    assert_ks_match(Sex::Male, 65, 65);
}

#[test]
fn ks_match_male_age_80() {
    assert_ks_match(Sex::Male, 80, 50);
}

#[test]
fn ks_match_female_age_30() {
    assert_ks_match(Sex::Female, 30, 100);
}

#[test]
fn ks_match_female_age_50() {
    assert_ks_match(Sex::Female, 50, 80);
}

#[test]
fn ks_match_female_age_65() {
    assert_ks_match(Sex::Female, 65, 65);
}

#[test]
fn ks_match_female_age_80() {
    assert_ks_match(Sex::Female, 80, 50);
}

/// Integrity check: the SHA-256 stored in the TOML metadata must
/// match the actual source CSV bytes. Fails loudly if the CSV was
/// edited without re-running the conversion that produced the TOML.
///
/// Vacuous if the CSV isn't checked out in this environment (CI
/// against a sparse checkout, etc); the asserted-mismatch case is
/// what we want to catch on local + full-checkout CI.
#[test]
fn source_csv_sha256_matches_provenance() {
    let csv_path = statcan_csv_path();
    if !csv_path.exists() {
        eprintln!(
            "statcan CSV not at {} — skipping SHA integrity check",
            csv_path.display()
        );
        return;
    }

    use sha2::{Digest, Sha256};
    let bytes = std::fs::read(&csv_path).expect("read statcan CSV");
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    let computed = format!("{:x}", hasher.finalize());

    let table = load_statcan();
    assert_eq!(
        table.metadata.source_csv_sha256, computed,
        "statcan TOML's source_csv_sha256 does not match the CSV bytes. \
         Did you edit the CSV without re-running the conversion?"
    );
}

// ---- v3.0.0 (bead f62s): cohort-projection life-expectancy regression ----

fn improvement_toml_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/mortality/cpp_mortality_improvement.toml")
}

fn load_improvement() -> MortalityImprovement {
    MortalityImprovement::load_from_file(&improvement_toml_path())
        .expect("load improvement overlay")
}

/// Curtate life expectancy at `start_age` from an annual survival
/// function `p(age, year)` that returns the one-year survival probability
/// of a life aged `age` in calendar `year`:
///   e_x = Σ_{k≥1} ∏_{j=0}^{k-1} p(start_age+j, base_year + diag_offset·j)
/// where `diag_offset` is 1 for a cohort walk (calendar year advances with
/// age along the diagonal) and 0 for a period snapshot (calendar year held
/// at base year). Standard actuarial curtate-expectation sum.
fn life_expectancy<P: Fn(u32, u32) -> f64>(start_age: u32, diag_offset: u32, p: P) -> f64 {
    let mut e = 0.0_f64;
    let mut surv = 1.0_f64;
    // Walk to the table omega (age 110 has q=1.0, so survival terminates).
    for k in 0..(111 - start_age) {
        let age = start_age + k;
        let year = BASE_YEAR + diag_offset * k;
        surv *= p(age, year);
        e += surv;
        if surv <= 0.0 {
            break;
        }
    }
    e
}

/// **Acceptance test (bead f62s): `year` drives projection — cohort life
/// expectancy exceeds period.** The two life expectancies below differ
/// ONLY because the cohort walk advances the calendar `year` with age
/// (projection); the period walk holds it at the base year. A positive,
/// material gap is the proof that `monthly_hazard_at` honors `year`.
///
/// **On the headline "~2-3 years at 65".** The research note (§1) and the
/// bead cite a ~2.9–3.9yr period→cohort gap; that figure assumes the full
/// CPM-B-style 2-D scale with higher *near-term* MIRs in the transition
/// window. The closed data bead vendors the **AR32 flat-ultimate** scale
/// (1.0%/yr <90; 32nd CPP Actuarial Report, valuation 31 Dec 2024), which
/// its own header documents as "mildly conservative for longevity" — the
/// full 2-D grid that would reach ~2–3yr AT 65 is a documented deferred
/// upgrade (data file UPGRADE PATH). Under flat 1.0%/yr the period→cohort
/// gap is *age-dependent* — it compounds over remaining lifetime, so it is
/// larger for younger cohorts (more years to improve) than at 65. The
/// numbers below are the ACTUAL measured AR32 output on the vendored
/// StatCan 2018–2020 male table: gap ≈ 0.97yr at 65, ≈ 2.47yr at the
/// working-age cohort (45). (AR31's lower 0.8%/yr produced ≈ 0.79yr / ≈
/// 1.99yr; AR32's higher rate widens both gaps, as expected.) We assert
/// BOTH: (a) a material positive gap at 65, and (b) the ~2–3yr gap at 45
/// where the chosen MIRs produce it.
#[test]
fn cohort_life_expectancy_exceeds_period_via_year_projection() {
    let table = load_statcan().with_improvement(load_improvement());
    // Annual survival p(age, year) = 1 - q(age, year). Multiplier 1.0
    // (population) so the gap is attributable to projection alone, not the
    // select discount.
    let p = |age: u32, year: u32| 1.0 - table.annual_q_at(Sex::Male, age, year, 1.0);

    // Period (diag 0): calendar year held at base_year — identical to the
    // un-projected v1.0 table (projection factor 1.0 at base_year).
    // Cohort (diag 1): calendar year advances with age along the diagonal.
    let period_e65 = life_expectancy(65, 0, p);
    let cohort_e65 = life_expectancy(65, 1, p);
    let gap65 = cohort_e65 - period_e65;
    let period_e45 = life_expectancy(45, 0, p);
    let cohort_e45 = life_expectancy(45, 1, p);
    let gap45 = cohort_e45 - period_e45;
    eprintln!(
        "male e_x: e65 period={period_e65:.3} cohort={cohort_e65:.3} gap={gap65:.3} | \
         e45 period={period_e45:.3} cohort={cohort_e45:.3} gap={gap45:.3}"
    );

    // (a) Core deliverable: projection extends life at 65 by a material,
    // non-trivial amount (AR32 flat-ultimate 1.0%/yr ⇒ measured ~0.97yr at
    // 65). Band centered on the measured value with tolerance for the
    // table arithmetic.
    assert!(
        cohort_e65 > period_e65,
        "cohort e65 must exceed period e65 (projection extends life): \
         period={period_e65:.3} cohort={cohort_e65:.3}"
    );
    assert!(
        (0.8..=1.2).contains(&gap65),
        "cohort-vs-period e65 gap under AR32 flat-ultimate should be ~0.97yr \
         (got {gap65:.3}); outside this band suggests wrong MIR bands or base_year"
    );

    // (b) The ~2-3yr period→cohort gap, at the working-age cohort (45)
    // where flat-1.0%/yr compounding produces it (measured ~2.47yr).
    assert!(
        (2.2..=2.7).contains(&gap45),
        "cohort-vs-period e45 gap should be ~2.5yr under AR32 flat-ultimate \
         (got {gap45:.3})"
    );

    // Sanity floor: period e65 for a 2018-2020 male is ~18-20 years
    // (unchanged by the MIR swap — the period walk holds year at base_year).
    assert!(
        (16.0..=22.0).contains(&period_e65),
        "period e65 out of plausible range: {period_e65:.3}"
    );
}

/// Projection at the base year is an exact identity (factor 1.0), so a
/// projected table at `BASE_YEAR` reproduces the bare table's CDF
/// byte-for-byte — confirming the v1.0 calibration contract is preserved
/// when an improvement overlay is present (PROVENANCE.md §v1.1 step 4).
#[test]
fn projection_at_base_year_is_identity() {
    let bare = load_statcan();
    let projected = load_statcan().with_improvement(load_improvement());
    for age in [30u32, 50, 65, 80, 95] {
        let q_bare = bare.annual_q_at(Sex::Female, age, BASE_YEAR, 1.0);
        let q_proj = projected.annual_q_at(Sex::Female, age, BASE_YEAR, 1.0);
        assert!(
            (q_bare - q_proj).abs() < 1e-15,
            "base-year projection must equal bare q at age {age}: bare={q_bare} proj={q_proj}"
        );
    }
}

/// A later cohort always has lower mortality at every adult age (positive
/// MIRs), so projecting forward strictly lowers q_x — the direction that
/// extends lifespan. Guards against a sign error in the exponent.
#[test]
fn forward_projection_lowers_mortality_monotonically() {
    let table = load_statcan().with_improvement(load_improvement());
    for age in [40u32, 65, 85] {
        let q_2019 = table.annual_q_at(Sex::Male, age, 2019, 1.0);
        let q_2039 = table.annual_q_at(Sex::Male, age, 2039, 1.0);
        let q_2059 = table.annual_q_at(Sex::Male, age, 2059, 1.0);
        assert!(
            q_2059 < q_2039 && q_2039 < q_2019,
            "forward projection must monotonically lower q at age {age}: \
             2019={q_2019} 2039={q_2039} 2059={q_2059}"
        );
    }
}

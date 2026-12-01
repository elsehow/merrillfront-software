//! `HousingPanel` — the global-developed housing return process, loaded from the
//! Jordà–Schularick–Taylor Macrohistory derived panel (ADR 0074 inc2a, tk m3ptr5).
//!
//! This module is **data-loading only**, the housing analogue of
//! [`crate::historical::global_panel`]. It parses the committed, derived CSV
//! `data/calibration/housing/jst_developed_housing.csv` (see that file's sibling
//! `PROVENANCE.toml`) into per-country **annual** series of:
//! - **`real_capgain`** — local-real house-price capital gain (a *flow*; the
//!   JST nominal `housing_capgain` deflated by each country's CPI), and
//! - **`rental_yield`** — gross rent/price yield (a *level/state*; `housing_rent_yd`
//!   verbatim).
//!
//! It pools the **16 developed countries** that carry JST's housing decomposition
//! (AUS BEL CHE DEU DNK ESP FIN FRA GBR ITA **JPN** NLD NOR PRT SWE USA). Canada is
//! deliberately absent (JST has Canadian house *prices* but not the rent/yield
//! decomposition) — Vancouver enters the v4 model only as the t=0 *levels* via
//! `home-cost`; these are the *dynamics*. Pooling the developed set (incl. Japan)
//! makes the process **survivorship-correct**: it can draw a sustained real housing
//! bust (Japan 1991–2005, ≈ −37% real) that a Canada- or US-only series cannot.
//!
//! ## Why annual, and why not a calendar here
//!
//! JST is an annual academic series (1870+); the GFD equity panel is monthly. The
//! **annual→monthly bridge and the GDP-weighted basket composition live in the sim
//! crate** (`global_developed`), alongside the equity composition, so this module
//! stays a faithful loader with no modeling choices baked in. It exposes the raw
//! per-(country, year) values plus [`HousingPanel::last_year`] (the bound the
//! housing-inclusive deck trims the shared calendar to — you can only resample a
//! month whose full cross-section, *including* housing, was observed).

use super::global_panel::Iso3;
use crate::vendored::VendoredDataError;
use std::collections::BTreeMap;
use std::sync::LazyLock;

/// The derived global-developed housing panel, embedded at compile time (the
/// repo's vendored-data convention, cf. `observations.rs`). Columns:
/// `iso,year,real_capgain,rental_yield`.
const HOUSING_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/jst_developed_housing.csv"));
const HOUSING_FILE: &str = "data/calibration/housing/jst_developed_housing.csv";

/// The loaded global-developed housing panel (ADR 0074 inc2a).
///
/// All three `Vec` fields are indexed by `country_idx` into [`Self::countries`]
/// (sorted ascending by ISO3 for determinism). Per country, the maps are keyed by
/// calendar year; a country is simply absent from a year it lacks (e.g. JPN starts
/// 1960, DEU 1963, BEL 1967 — late starts, never interior holes).
#[derive(Debug, Clone)]
pub struct HousingPanel {
    /// The 16 housing countries, ascending by ISO3.
    pub countries: Vec<Iso3>,
    /// `real_capgain[ci][year]` — local-real annual house-price capital gain (flow).
    pub real_capgain: Vec<BTreeMap<i32, f64>>,
    /// `rental_yield[ci][year]` — gross annual rent/price yield (level/state).
    pub rental_yield: Vec<BTreeMap<i32, f64>>,
}

impl HousingPanel {
    /// Local-real capital gain for country `ci` in `year`, if present.
    pub fn capgain(&self, ci: usize, year: i32) -> Option<f64> {
        self.real_capgain[ci].get(&year).copied()
    }

    /// Gross rental yield for country `ci` in `year`, if present.
    pub fn rental_yield_at(&self, ci: usize, year: i32) -> Option<f64> {
        self.rental_yield[ci].get(&year).copied()
    }

    /// Position of `iso` in [`Self::countries`], if present.
    pub fn country_idx(&self, iso: Iso3) -> Option<usize> {
        self.countries.iter().position(|c| *c == iso)
    }

    /// The latest year any country has data — the bound the housing-inclusive
    /// deck trims the shared (equity) calendar to. `None` only on an empty panel.
    pub fn last_year(&self) -> Option<i32> {
        self.real_capgain
            .iter()
            .filter_map(|m| m.keys().next_back().copied())
            .max()
    }

    /// The earliest year any country has data. `None` only on an empty panel.
    pub fn first_year(&self) -> Option<i32> {
        self.real_capgain
            .iter()
            .filter_map(|m| m.keys().next().copied())
            .min()
    }
}

/// Parse the embedded derived CSV into a [`HousingPanel`]. Pure over the embedded
/// string (no I/O at call time). A malformed row is a build/derivation bug — the
/// CSV is a derived, committed fixture — so this top-level entry `.expect()`s and
/// still fails loud at first use (mirrors `global_panel::load_global_panel`).
pub fn load_housing_panel() -> HousingPanel {
    parse_housing_csv(HOUSING_CSV, HOUSING_FILE)
        .expect("vendored calibration data: JST developed housing panel")
}

fn parse_housing_csv(csv: &str, file: &'static str) -> Result<HousingPanel, VendoredDataError> {
    let err = |msg: String| VendoredDataError::new(file, msg);
    // iso -> (year->capgain, year->yield). BTreeMap key keeps countries sorted.
    type Series = (BTreeMap<i32, f64>, BTreeMap<i32, f64>);
    let mut by_iso: BTreeMap<String, Series> = BTreeMap::new();
    for line in csv.lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut f = line.split(',');
        let iso = f
            .next()
            .ok_or_else(|| err(format!("housing CSV row missing iso: {line:?}")))?
            .trim();
        let year: i32 = f
            .next()
            .ok_or_else(|| err(format!("housing CSV row missing year: {line:?}")))?
            .trim()
            .parse()
            .map_err(|_| err(format!("housing CSV year not i32: {line:?}")))?;
        let capgain: f64 = f
            .next()
            .ok_or_else(|| err(format!("housing CSV row missing real_capgain: {line:?}")))?
            .trim()
            .parse()
            .map_err(|_| err(format!("housing CSV real_capgain not f64: {line:?}")))?;
        let yield_: f64 = f
            .next()
            .ok_or_else(|| err(format!("housing CSV row missing rental_yield: {line:?}")))?
            .trim()
            .parse()
            .map_err(|_| err(format!("housing CSV rental_yield not f64: {line:?}")))?;
        if iso.len() != 3 {
            return Err(err(format!(
                "housing CSV iso must be 3 letters: {iso:?} ({line:?})"
            )));
        }
        let e = by_iso.entry(iso.to_string()).or_default();
        // Last write wins on a duplicate (iso, year) — deterministic for the file.
        e.0.insert(year, capgain);
        e.1.insert(year, yield_);
    }
    let mut countries = Vec::with_capacity(by_iso.len());
    let mut real_capgain = Vec::with_capacity(by_iso.len());
    let mut rental_yield = Vec::with_capacity(by_iso.len());
    for (iso, (cg, yld)) in by_iso {
        countries.push(Iso3::new(&iso));
        real_capgain.push(cg);
        rental_yield.push(yld);
    }
    Ok(HousingPanel {
        countries,
        real_capgain,
        rental_yield,
    })
}

/// The process-wide housing panel, parsed once. Construction is pure over the
/// embedded CSV; the `LazyLock` only avoids re-parsing on repeated access.
pub static HOUSING_PANEL: LazyLock<HousingPanel> = LazyLock::new(load_housing_panel);

#[cfg(test)]
mod tests {
    use super::*;

    fn iso(s: &str) -> Iso3 {
        Iso3::new(s)
    }

    #[test]
    fn loads_the_sixteen_developed_countries_sorted() {
        let p = load_housing_panel();
        let got: Vec<&str> = p.countries.iter().map(|c| c.as_str()).collect();
        assert_eq!(
            got,
            [
                "AUS", "BEL", "CHE", "DEU", "DNK", "ESP", "FIN", "FRA", "GBR", "ITA", "JPN", "NLD",
                "NOR", "PRT", "SWE", "USA"
            ],
            "the 16 JST developed housing countries, ascending by ISO3"
        );
        // Canada is deliberately absent (no JST rent/yield decomposition).
        assert!(p.country_idx(iso("CAN")).is_none());
    }

    #[test]
    fn dimensions_consistent_and_nonempty() {
        let p = load_housing_panel();
        assert_eq!(p.countries.len(), p.real_capgain.len());
        assert_eq!(p.countries.len(), p.rental_yield.len());
        for (ci, _) in p.countries.iter().enumerate() {
            assert!(!p.real_capgain[ci].is_empty());
            assert!(!p.rental_yield[ci].is_empty());
            // Every capgain year has a paired yield year (JST decomposition).
            assert_eq!(
                p.real_capgain[ci].keys().collect::<Vec<_>>(),
                p.rental_yield[ci].keys().collect::<Vec<_>>(),
                "{} capgain/yield years must be paired",
                p.countries[ci]
            );
        }
    }

    #[test]
    fn panel_spans_1871_to_2020() {
        let p = load_housing_panel();
        assert_eq!(p.first_year(), Some(1871));
        assert_eq!(p.last_year(), Some(2020));
    }

    #[test]
    fn all_values_finite_and_yields_positive() {
        let p = load_housing_panel();
        for ci in 0..p.countries.len() {
            for (&y, &cg) in &p.real_capgain[ci] {
                assert!(cg.is_finite(), "{} {y} capgain not finite", p.countries[ci]);
                // A single-year real capgain never approaches −100% (would break
                // the geometric monthly bridge downstream).
                assert!(
                    cg > -0.9,
                    "{} {y} capgain {cg} implausible",
                    p.countries[ci]
                );
            }
            for (&y, &yld) in &p.rental_yield[ci] {
                assert!(
                    yld.is_finite() && yld > 0.0 && yld < 0.30,
                    "{} {y} yield {yld} out of (0, 0.30)",
                    p.countries[ci]
                );
            }
        }
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn japan_sustained_real_bust_is_drawable() {
        // Survivorship correctness: the pool carries Japan's 1991–2005 housing
        // bust, a sustained multi-year real decline a Canada/US-only series can't
        // produce. Assert the cumulative real capgain over the window is deeply
        // negative (the "Japanification" draw the equity deck also enables).
        let p = load_housing_panel();
        let jpn = p.country_idx(iso("JPN")).expect("JPN present");
        let mut cum = 1.0_f64;
        let mut n = 0;
        for y in 1991..=2005 {
            if let Some(cg) = p.capgain(jpn, y) {
                cum *= 1.0 + cg;
                n += 1;
            }
        }
        assert!(n >= 14, "expected ~15 Japan years 1991–2005, got {n}");
        let cumulative = cum - 1.0;
        assert!(
            cumulative < -0.25,
            "Japan 1991–2005 cumulative real capgain {cumulative:.3} not the expected deep bust"
        );
    }

    #[test]
    fn pooled_modern_capgain_and_yield_are_economically_sane() {
        // 1956+ pooled (unweighted) means: ~2–3%/yr real appreciation, ~4–6% yield
        // (cf. "No Price Like Home"). Loose bands — this is a unit-sanity guard,
        // not a calibration target.
        let p = load_housing_panel();
        let mut cg = Vec::new();
        let mut yld = Vec::new();
        for ci in 0..p.countries.len() {
            for (&y, &v) in &p.real_capgain[ci] {
                if y >= 1956 {
                    cg.push(v);
                }
            }
            for (&y, &v) in &p.rental_yield[ci] {
                if y >= 1956 {
                    yld.push(v);
                }
            }
        }
        let mean = |v: &[f64]| v.iter().sum::<f64>() / v.len() as f64;
        let cg_mean = mean(&cg);
        let yld_mean = mean(&yld);
        assert!(
            (0.005..0.05).contains(&cg_mean),
            "pooled 1956+ real capgain mean {cg_mean:.4} out of sane band"
        );
        assert!(
            (0.02..0.08).contains(&yld_mean),
            "pooled 1956+ yield mean {yld_mean:.4} out of sane band"
        );
    }
}

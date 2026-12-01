//! Per-country foreign-equity dividend tax profile (ADR 0098 §1).
//!
//! A static, citation-bearing table keyed by source country (ISO-3166 alpha-3,
//! reusing [`market::historical::global_panel::Iso3`] so the inc2 panel join is
//! type-safe). Each row carries the **two independent tax axes** that govern a
//! foreign dividend in the supported **US-citizen, CA-resident** model for a
//! filer holding a US-domiciled total-international fund (ADR 0098 §5, no PFIC):
//!
//!   - `dividend_withholding_rate` — the portfolio-dividend withholding rate
//!     under the source country's treaty with the **US** (ADR 0098 §1/§2: the
//!     basket is held through a US-domiciled fund, so the US-resident fund is the
//!     recipient of record and the source country withholds at the source↔US
//!     portfolio rate). For every panel country this **coincides** with the
//!     source↔Canada portfolio rate (15%, Turkey 20%), so the number is robust to
//!     the direct-vs-fund holding question. This is the foreign tax actually
//!     withheld at source; it is FTC-eligible against both returns (US Form
//!     1116 / CA T2209).
//!   - `us_qualified_eligible` — whether the source-country corporation is a
//!     **qualified foreign corporation** under **IRC §1(h)(11)(C)** (eligible
//!     for benefits of a comprehensive US income-tax treaty with an
//!     information-exchange program, per IRS Notice 2011-64 as amplified and
//!     superseded by Notice 2024-11). Qualified ⇒ US line 3a (LTCG rates);
//!     non-qualified ⇒ US line 3b (ordinary). This axis is set by the source
//!     country's treaty with the **US**, NOT with Canada — the two axes are
//!     genuinely independent and the table must not conflate them.
//!
//! ## Coverage — 36 foreign rows; USA and CAN handled off-table
//!
//! The `MarketSpec::GlobalDeveloped` panel (ADR 0090) has **38** members. Two
//! are handled by the supported domestic paths and carry no foreign-dividend
//! profile; they are handled by existing domestic paths and are deliberately
//! excluded from the table (see [`HOME_MARKET`] / [`RESIDENCE_MARKET`]):
//!
//!   - **USA** ([`HOME_MARKET`]) — US-source dividends are *domestic* qualified
//!     dividends (IRC §1(h)(11)(B)) at LTCG rates via the existing
//!     `QualifiedDividendUS` facet; **zero foreign withholding** (a US person
//!     receiving US-source income).
//!   - **CAN** ([`RESIDENCE_MARKET`]) — Canadian-corp dividends are eligible
//!     dividends via the existing CA gross-up + DTC path
//!     (ITA §82(1)(b)(ii) / §121(2); see [`crate::ca::dividends`]); as
//!     residence-country income they bear **zero *foreign* withholding**.
//!
//! So the foreign table covers the **other 36**. Boot-time validation
//! ([`load_foreign_equity_tax_table`]) asserts exactly this partition: every
//! panel member is either a foreign-table row or one of {USA, CAN}, with no
//! gaps, no extras, and no duplicates; and every rate is in `[0, 1]`.
//!
//! ## Rate provenance
//!
//! Rates are the statutory portfolio-dividend treaty caps (typically 15%; the
//! lone exception is Turkey at 20%). Each row cites its Canada-treaty Article 10
//! basis and its IRC §1(h)(11) US-eligibility basis in an inline comment. The
//! rates were researched and adversarially verified (2026-06-25); none of the
//! shipped rows carries a residual verification disagreement (no `FLAGGED`
//! rows). The reduced *direct-dividend* tiers (5%/10% for substantial corporate
//! holdings) are irrelevant here — a diversified fund holds portfolio stakes, so
//! the "all other cases" portfolio rate always applies.
//!
//! NOTE: This module is **the table only** (ADR 0098 inc1). It does not emit,
//! decompose, or wire the FTC path — that is inc2+ and out of scope here.

use domain::rate::TaxRate;
use market::historical::global_panel::Iso3;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::sync::LazyLock;

/// The two-axis tax profile of a foreign source country's portfolio dividend,
/// for this US-citizen / CA-resident household (ADR 0098 §1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignEquityTaxProfile {
    /// Portfolio-dividend withholding rate under the source country's treaty
    /// with the **US** (the US-domiciled fund is the recipient of record,
    /// ADR 0098 §1/§2); coincides with the source↔Canada portfolio rate for
    /// every panel country. The foreign tax withheld at source; FTC-eligible.
    /// In `[0, 1]`.
    pub dividend_withholding_rate: TaxRate,
    /// Whether the source-country corporation is a **qualified foreign
    /// corporation** under IRC §1(h)(11)(C) (US-treaty test). `true` ⇒ US
    /// line 3a (LTCG rates); `false` ⇒ US line 3b (ordinary).
    pub us_qualified_eligible: bool,
}

/// The loaded, validated foreign-equity tax table (ADR 0098 §1). Keyed by the
/// panel's `Iso3` source-country code; covers the 36 foreign panel members.
#[derive(Debug, Clone)]
pub struct ForeignEquityTaxTable {
    profiles: BTreeMap<Iso3, ForeignEquityTaxProfile>,
}

impl ForeignEquityTaxTable {
    /// Look up a source country's foreign-dividend profile. Returns `None` for
    /// USA / CAN (handled off-table) and for any non-panel code.
    pub fn get(&self, iso: Iso3) -> Option<&ForeignEquityTaxProfile> {
        self.profiles.get(&iso)
    }

    /// Number of foreign rows (must be 36 after validation).
    pub fn len(&self) -> usize {
        self.profiles.len()
    }

    /// Always `false` post-validation; present to satisfy the `len`/`is_empty`
    /// clippy pairing.
    pub fn is_empty(&self) -> bool {
        self.profiles.is_empty()
    }

    /// Iterate the (country, profile) rows in ISO-code order.
    pub fn iter(&self) -> impl Iterator<Item = (&Iso3, &ForeignEquityTaxProfile)> {
        self.profiles.iter()
    }
}

/// USA — the household's US-source home market. US-source dividends are
/// *domestic* qualified dividends (IRC §1(h)(11)(B)), taxed at LTCG rates via
/// the existing `QualifiedDividendUS` facet; **zero foreign withholding**. Not a
/// foreign-table row — excluded from the table by construction.
pub const HOME_MARKET: Iso3 = Iso3::new("USA");

/// CAN — the household's residence jurisdiction. Canadian-corp dividends are
/// eligible dividends via the existing CA gross-up + DTC path
/// (ITA §82(1)(b)(ii) / §121(2); see [`crate::ca::dividends`]); as
/// residence-country income they bear **zero *foreign* withholding**. Not a
/// foreign-table row.
pub const RESIDENCE_MARKET: Iso3 = Iso3::new("CAN");

/// A raw, pre-validation table row. The source-data representation: an integer
/// whole-percent withholding rate (converted to a [`TaxRate`] domain type at
/// load), the US qualified flag, and the ISO code (wrapped into [`Iso3`] at
/// load). Citations live in the inline comment on each entry.
struct RawRow {
    iso: &'static str,
    /// Source↔US portfolio-dividend withholding rate, in whole percent (it
    /// coincides with the source↔Canada portfolio rate for every panel country).
    withholding_pct: u8,
    us_qualified_eligible: bool,
}

const fn row(iso: &'static str, withholding_pct: u8, us_qualified_eligible: bool) -> RawRow {
    RawRow {
        iso,
        withholding_pct,
        us_qualified_eligible,
    }
}

/// The 36 foreign source-country rows (ADR 0098 §1). Each entry cites its
/// Canada-treaty Article 10 portfolio-rate basis and its IRC §1(h)(11)(C)
/// US-qualified-eligibility basis. Researched + adversarially verified
/// 2026-06-25; no row carries a residual verification disagreement.
const FOREIGN_ROWS: &[RawRow] = &[
    // CA: Canada-Argentina Convention (in force 1994) Art. 10 — 10% for a company
    // holding >=25% of capital, 15% all other (portfolio) cases (PwC '10/15').
    // US: no comprehensive US-Argentina income-tax treaty; absent from IRS
    // Notice 2024-11 §1(h)(11)(C) list ⇒ not a qualified foreign corporation.
    row("ARG", 15, false),
    // CA: Canada-Australia Art. 10 — 5% substantial / 15% portfolio (PwC '5/15').
    // US: on the IRS Notice 2024-11 §1(h)(11)(C) qualifying-treaty list.
    row("AUS", 15, true),
    // CA: Canada-Austria Art. 10 — 5% / 15% portfolio (PwC '5/15').
    // US: on the IRS Notice 2024-11 §1(h)(11)(C) qualifying list.
    row("AUT", 15, true),
    // CA: Canada-Belgium Art. 10 — 5% / 15% portfolio (PwC '5/15').
    // US: comprehensive 2006 US-Belgium treaty; on the Notice 2024-11 list.
    row("BEL", 15, true),
    // CA: Canada-Switzerland Art. 10 — 5% / 15% portfolio (PwC '5/15').
    // US: on the IRS Notice 2024-11 §1(h)(11)(C) qualifying list.
    row("CHE", 15, true),
    // CA: Canada-Chile Art. 10 — 10% substantial / 15% portfolio (PwC '10/15').
    // US: US-Chile treaty in force 2023-12-19; Notice 2024-11 ADDED Chile to the
    // §1(h)(11)(C) list, effective for dividends paid on/after that date.
    row("CHL", 15, true),
    // CA: Canada-Colombia Convention (in force 2012) Art. 10(2) — 5% for a
    // company controlling >=10% of voting power, 15% all other (portfolio) cases.
    // US: no comprehensive US-Colombia income-tax treaty (only a TIEA); absent
    // from Notice 2024-11 ⇒ not qualified.
    row("COL", 15, false),
    // CA: Canada-Czech Republic Art. 10 — 5% (>=10% holding) / 15% portfolio.
    // US: comprehensive 1993 treaty; on the Notice 2024-11 list.
    row("CZE", 15, true),
    // CA: Canada-Germany (in force 2002) Art. 10 — 5% (>=10% voting) / 15% portfolio.
    // US: on the IRS Notice 2024-11 §1(h)(11)(C) qualifying list.
    row("DEU", 15, true),
    // CA: Canada-Denmark Art. 10(2) — 5% (>=25% capital), special 10% NRO tier,
    // 15% all other (portfolio) cases. US: on the Notice 2024-11 list.
    row("DNK", 15, true),
    // CA: Canada-Spain (2014 Protocol, in force 2015) Art. 10 — 5% (>=10% capital)
    // / 15% portfolio. US: on the Notice 2024-11 list.
    row("ESP", 15, true),
    // CA: Canada-Finland (in force 2007) Art. 10 — reduced (>=10% voting) / 15%
    // portfolio. US: on the Notice 2024-11 list.
    row("FIN", 15, true),
    // CA: Canada-France Convention Art. 10(2) — 15% portfolio; 5% for a company
    // controlling >=10%. US: France on the IRS Notice 2024-11 §1(h)(11)(C) list.
    row("FRA", 15, true),
    // CA: Canada-UK Convention Art. 10(2) — 15% portfolio; 5% for >=10% voting.
    // US: United Kingdom on the Notice 2024-11 list.
    row("GBR", 15, true),
    // CA: Canada-Greece (in force 2010) Art. 10(2) — 15% all other (portfolio)
    // cases; 5% for >=25% capital. US: Greece on the Notice 2024-11 list.
    row("GRC", 15, true),
    // CA: Canada-Hungary (1992/1994) Art. 10 — 15% portfolio; 5% substantial.
    // US: US-Hungary treaty TERMINATED (Notice 2024-11 REMOVED Hungary from the
    // §1(h)(11)(C) list; no withholding effect from 2024-01-01) ⇒ not qualified.
    row("HUN", 15, false),
    // CA: Canada-Ireland (in force 2005) Art. 10 — 15% all other; 5% for >=10%
    // voting. US: Ireland on the Notice 2024-11 list.
    row("IRL", 15, true),
    // CA: Canada-Iceland (1997) Art. 10 — 15% all other; 5% for >=10% voting.
    // US: Iceland on the Notice 2024-11 list.
    row("ISL", 15, true),
    // CA: Canada-Israel (effective 2017) Art. 10 — 5% (>=25% capital) / 15% all
    // other (portfolio) cases. US: Israel on the Notice 2024-11 list.
    row("ISR", 15, true),
    // CA: Canada-Italy (2002) Art. 10 — 5% (>=10% voting) / 15% all other.
    // US: Italy on the Notice 2024-11 list.
    row("ITA", 15, true),
    // CA: Canada-Japan Art. 10 — 15% general/portfolio; 5% for >=10% voting.
    // US: Japan on the Notice 2024-11 list.
    row("JPN", 15, true),
    // CA: Canada-Korea Art. 10 — 5% substantial / 15% all other (portfolio).
    // US: Korea on the Notice 2024-11 list.
    row("KOR", 15, true),
    // CA: Canada-Lithuania (in force 1998) Art. 10 — 5% (>=10% voting) / 15% all
    // other (portfolio) cases (PwC 0/5/15). US: Lithuania on the Notice 2024-11 list.
    row("LTU", 15, true),
    // CA: Canada-Luxembourg Art. 10 — 5% (>=10% voting) / 15% all other; 10% NRO
    // special tier. US: Luxembourg on the Notice 2024-11 list.
    row("LUX", 15, true),
    // CA: Canada-Latvia (1995) Art. 10(2) — 5% (>=25% voting) / 15% all other
    // (portfolio) cases. US: Latvia on the Notice 2024-11 list.
    row("LVA", 15, true),
    // CA: Canada-Mexico (2006) Art. 10(2) — 5% (>=10% voting) / 15% all other
    // (portfolio) cases. US: Mexico on the Notice 2024-11 list.
    row("MEX", 15, true),
    // CA: Canada-Netherlands (1986, am. 1993/1997) Art. 10 — 5% (>=25% capital or
    // >=10% voting) / 15% all other. US: Netherlands (mainland) on the Notice
    // 2024-11 list (the Netherlands Antilles treaty does NOT qualify).
    row("NLD", 15, true),
    // CA: Canada-Norway (2002) Art. 10 — 5% (>=10% voting) / 15% all other.
    // US: Norway on the Notice 2024-11 list.
    row("NOR", 15, true),
    // CA: Canada-New Zealand (in force 2015) Art. 10 — 5% (affiliated >=10%) /
    // 15% all other (portfolio). US: New Zealand on the Notice 2024-11 list.
    row("NZL", 15, true),
    // CA: Canada-Poland (in force 2013) Art. 10 — 5% (>=10% capital) / 15% all
    // other (portfolio). US: Poland on the Notice 2024-11 list.
    row("POL", 15, true),
    // CA: Canada-Portugal (1999) Art. 10(2) — 10% (>=25% direct) / 15% all other
    // (portfolio). US: Portugal on the Notice 2024-11 list.
    row("PRT", 15, true),
    // CA: Canada-Singapore Convention Art. 10 — 15% portfolio cap.
    // US: no comprehensive US-Singapore income-tax treaty; absent from Notice
    // 2024-11 ⇒ not qualified via the treaty test.
    row("SGP", 15, false),
    // CA: Canada-Slovak Republic (2001) Art. 10 — 5% (>=10% voting) / 15% all
    // other (portfolio). US: Slovak Republic on the Notice 2024-11 list.
    row("SVK", 15, true),
    // CA: Canada-Slovenia (signed 2000) Art. 10 — 5% (>=25% direct) / 15% all
    // other (portfolio). US: Slovenia on the Notice 2024-11 list.
    row("SVN", 15, true),
    // CA: Canada-Sweden Art. 10 — 5% (>=10% voting) / 15% all other (portfolio).
    // US: Sweden on the Notice 2024-11 list.
    row("SWE", 15, true),
    // CA: Canada-Turkey (in force 2011) Art. 10 — 15% (>=10% voting) / 20% all
    // other (portfolio) cases — the lone non-15% portfolio rate in the table.
    // US: Turkey on the Notice 2024-11 §1(h)(11)(C) list.
    row("TUR", 20, true),
];

/// A foreign-equity table validation failure, surfaced at load (boot) time per
/// the facet-pattern convention — pointing at the offending row, not a hot-path
/// panic.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum ForeignEquityTableError {
    /// A row's withholding rate is outside `[0, 1]`.
    #[error("withholding rate for {iso} is {rate} — outside [0, 1]")]
    RateOutOfRange { iso: String, rate: Decimal },
    /// The same ISO code appears twice in the raw table.
    #[error("duplicate row for {0}")]
    DuplicateRow(String),
    /// A panel member is neither a foreign row nor USA/CAN.
    #[error("panel country {0} is absent from the foreign table and is not USA/CAN")]
    MissingPanelCountry(String),
    /// A foreign row's ISO code is not a (foreign) panel member.
    #[error("foreign row {0} is not a foreign panel member (USA/CAN, or not in the panel)")]
    ExtraneousRow(String),
}

/// Build and validate a foreign-equity tax table from explicit `rows` against an
/// explicit `panel` roster (ADR 0098 §1; the testable seam). Boot-time validation
/// per the facet-pattern convention:
///
///   1. each withholding rate is in `[0, 1]`;
///   2. no duplicate rows;
///   3. every panel member is either a foreign row or one of {USA, CAN}
///      (no gaps);
///   4. no foreign row is USA/CAN or a non-panel code (no extras).
///
/// Taking `rows` + `panel` as parameters lets each [`ForeignEquityTableError`]
/// variant be driven by a real negative test (rather than re-checking the
/// invariant by hand). Returns the offending row in a [`ForeignEquityTableError`]
/// on failure.
fn build_table(
    rows: &[RawRow],
    panel: &[Iso3],
) -> Result<ForeignEquityTaxTable, ForeignEquityTableError> {
    let mut profiles: BTreeMap<Iso3, ForeignEquityTaxProfile> = BTreeMap::new();

    for raw in rows {
        // whole-percent → fraction: 15 → 0.15, 20 → 0.20 (mantissa/scale, exact).
        let rate = Decimal::new(raw.withholding_pct as i64, 2);
        if rate < Decimal::ZERO || rate > Decimal::ONE {
            return Err(ForeignEquityTableError::RateOutOfRange {
                iso: raw.iso.to_string(),
                rate,
            });
        }
        let iso = Iso3::new(raw.iso);
        let profile = ForeignEquityTaxProfile {
            dividend_withholding_rate: TaxRate::new(rate),
            us_qualified_eligible: raw.us_qualified_eligible,
        };
        if profiles.insert(iso, profile).is_some() {
            return Err(ForeignEquityTableError::DuplicateRow(raw.iso.to_string()));
        }
    }

    // (4) no extraneous rows: every foreign row is a panel member and not USA/CAN.
    for iso in profiles.keys() {
        if *iso == HOME_MARKET || *iso == RESIDENCE_MARKET || !panel.contains(iso) {
            return Err(ForeignEquityTableError::ExtraneousRow(iso.to_string()));
        }
    }

    // (3) no gaps: every panel member is covered (foreign row, or USA/CAN).
    for code in panel {
        let is_home = *code == HOME_MARKET || *code == RESIDENCE_MARKET;
        if !is_home && !profiles.contains_key(code) {
            return Err(ForeignEquityTableError::MissingPanelCountry(
                code.to_string(),
            ));
        }
    }

    Ok(ForeignEquityTaxTable { profiles })
}

/// Build and validate the shipped foreign-equity tax table: [`FOREIGN_ROWS`]
/// against the live panel roster ([`market::historical::global_panel::panel_iso3`]).
/// Consuming the live roster (not a hand-copied duplicate) means a panel change
/// can't silently drift past this table's partition check (ADR 0098 inc2
/// hardening). Returns the offending row in a [`ForeignEquityTableError`] on
/// failure.
pub fn load_foreign_equity_tax_table() -> Result<ForeignEquityTaxTable, ForeignEquityTableError> {
    build_table(FOREIGN_ROWS, market::historical::global_panel::panel_iso3())
}

/// The process-wide, validated foreign-equity tax table. Validation runs once
/// on first access; a malformed vendored table is a boot-time panic (the data
/// is a compile-time constant, so a failure is a developer error, not a runtime
/// input error).
pub static FOREIGN_EQUITY_TAX_TABLE: LazyLock<ForeignEquityTaxTable> =
    LazyLock::new(|| load_foreign_equity_tax_table().expect("foreign-equity tax table is valid"));

#[cfg(test)]
mod tests {
    use super::*;

    fn table() -> ForeignEquityTaxTable {
        load_foreign_equity_tax_table().expect("table validates")
    }

    /// A withholding percent as an exact `[0,1]` fraction (15 → 0.15).
    fn pct(p: i64) -> TaxRate {
        TaxRate::new(Decimal::new(p, 2))
    }

    #[test]
    fn loads_and_validates() {
        let t = table();
        assert_eq!(
            t.len(),
            36,
            "foreign table covers exactly the 36 foreign panel members"
        );
        assert!(!t.is_empty());
    }

    #[test]
    fn lazy_static_validates() {
        // Forcing the LazyLock must not panic.
        assert_eq!(FOREIGN_EQUITY_TAX_TABLE.len(), 36);
    }

    #[test]
    fn france_is_fifteen_percent_and_qualified() {
        let p = table().get(Iso3::new("FRA")).expect("FRA present").clone();
        assert_eq!(p.dividend_withholding_rate, pct(15));
        assert!(p.us_qualified_eligible);
    }

    #[test]
    fn argentina_is_fifteen_percent_and_not_qualified() {
        let p = table().get(Iso3::new("ARG")).expect("ARG present").clone();
        assert_eq!(p.dividend_withholding_rate, pct(15));
        assert!(
            !p.us_qualified_eligible,
            "no comprehensive US-Argentina treaty"
        );
    }

    #[test]
    fn turkey_is_the_twenty_percent_outlier_and_qualified() {
        let p = table().get(Iso3::new("TUR")).expect("TUR present").clone();
        assert_eq!(p.dividend_withholding_rate, pct(20));
        assert!(p.us_qualified_eligible);
    }

    #[test]
    fn singapore_and_hungary_are_not_qualified() {
        let t = table();
        // Singapore — no comprehensive US treaty.
        assert!(!t.get(Iso3::new("SGP")).expect("SGP").us_qualified_eligible);
        // Hungary — US treaty terminated; removed by Notice 2024-11.
        assert!(!t.get(Iso3::new("HUN")).expect("HUN").us_qualified_eligible);
        // Both still 15% to Canada.
        assert_eq!(
            t.get(Iso3::new("SGP")).unwrap().dividend_withholding_rate,
            pct(15)
        );
        assert_eq!(
            t.get(Iso3::new("HUN")).unwrap().dividend_withholding_rate,
            pct(15)
        );
    }

    #[test]
    fn usa_and_can_are_off_table() {
        let t = table();
        assert!(
            t.get(HOME_MARKET).is_none(),
            "USA handled as domestic-qualified, not foreign"
        );
        assert!(
            t.get(RESIDENCE_MARKET).is_none(),
            "CAN handled via CA DTC path, not foreign withholding"
        );
        assert_eq!(HOME_MARKET.as_str(), "USA");
        assert_eq!(RESIDENCE_MARKET.as_str(), "CAN");
    }

    #[test]
    fn every_rate_is_in_unit_interval() {
        for (_iso, p) in table().iter() {
            let r = p.dividend_withholding_rate.value();
            assert!(r >= Decimal::ZERO && r <= Decimal::ONE);
        }
    }

    #[test]
    fn foreign_table_plus_home_markets_partition_the_live_panel() {
        let t = table();
        // Every member of the LIVE panel roster is exactly one of: foreign row,
        // USA, CAN — asserted against `panel_iso3()`, not a hand-copied list, so a
        // panel change that this table didn't track would fail here (or in the
        // loader's gap/extra checks).
        let panel = market::historical::global_panel::panel_iso3();
        for iso in panel {
            let in_foreign = t.get(*iso).is_some();
            let is_home = *iso == HOME_MARKET || *iso == RESIDENCE_MARKET;
            assert!(
                in_foreign ^ is_home,
                "{iso} must be foreign XOR home/residence"
            );
        }
        assert_eq!(panel.len(), 38);
        assert_eq!(t.len() + 2, panel.len(), "36 foreign + USA + CAN = 38");
    }

    // ---- Negative tests: each error variant driven through `build_table` ----
    //
    // These call the REAL loader path (not a hand-rolled re-check), so they fail
    // if the loader's validation is removed or weakened (ADR 0098 inc2 hardening).

    /// A minimal valid (rows, panel) pair: one foreign row + the home markets.
    fn minimal_ok() -> (Vec<RawRow>, Vec<Iso3>) {
        (
            vec![row("FRA", 15, true)],
            vec![Iso3::new("FRA"), HOME_MARKET, RESIDENCE_MARKET],
        )
    }

    #[test]
    fn build_table_accepts_a_minimal_valid_pair() {
        let (rows, panel) = minimal_ok();
        let t = build_table(&rows, &panel).expect("minimal table validates");
        assert_eq!(t.len(), 1);
    }

    #[test]
    fn rate_out_of_range_is_rejected() {
        // 150% withholding is outside [0, 1].
        let (mut rows, panel) = minimal_ok();
        rows.push(row("DEU", 150, true));
        let panel = [panel, vec![Iso3::new("DEU")]].concat();
        match build_table(&rows, &panel) {
            Err(ForeignEquityTableError::RateOutOfRange { iso, rate }) => {
                assert_eq!(iso, "DEU");
                assert_eq!(rate, Decimal::new(150, 2));
            }
            other => panic!("expected RateOutOfRange, got {other:?}"),
        }
    }

    #[test]
    fn duplicate_row_is_rejected() {
        let (mut rows, panel) = minimal_ok();
        rows.push(row("FRA", 15, true)); // FRA twice
        match build_table(&rows, &panel) {
            Err(ForeignEquityTableError::DuplicateRow(iso)) => assert_eq!(iso, "FRA"),
            other => panic!("expected DuplicateRow, got {other:?}"),
        }
    }

    #[test]
    fn extraneous_row_is_rejected() {
        // A foreign row whose code is not a (foreign) panel member.
        let (mut rows, panel) = minimal_ok();
        rows.push(row("XYZ", 15, true));
        match build_table(&rows, &panel) {
            Err(ForeignEquityTableError::ExtraneousRow(iso)) => assert_eq!(iso, "XYZ"),
            other => panic!("expected ExtraneousRow, got {other:?}"),
        }
    }

    #[test]
    fn home_market_as_a_foreign_row_is_extraneous() {
        // USA must never be a foreign-table row even though it IS a panel member.
        let (mut rows, panel) = minimal_ok();
        rows.push(row("USA", 15, true));
        match build_table(&rows, &panel) {
            Err(ForeignEquityTableError::ExtraneousRow(iso)) => assert_eq!(iso, "USA"),
            other => panic!("expected ExtraneousRow for USA, got {other:?}"),
        }
    }

    #[test]
    fn missing_panel_country_is_rejected() {
        // The panel contains a foreign member with no covering row.
        let rows = vec![row("FRA", 15, true)];
        let panel = vec![
            Iso3::new("FRA"),
            Iso3::new("DEU"), // uncovered foreign member
            HOME_MARKET,
            RESIDENCE_MARKET,
        ];
        match build_table(&rows, &panel) {
            Err(ForeignEquityTableError::MissingPanelCountry(iso)) => assert_eq!(iso, "DEU"),
            other => panic!("expected MissingPanelCountry, got {other:?}"),
        }
    }
}

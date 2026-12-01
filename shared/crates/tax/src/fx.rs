//! CAD/USD exchange rate at the tax seam (ADR 0045 §2). Conversion appears
//! ONLY at the two jurisdiction boundaries: income entry (USD→CAD for the
//! CA/BC return) and the treaty/FTC seam (CA→USD before the FTC).
//!
//! **v2.0.0:** a single pinned constant (1 CAD = 0.73 USD).
//! **v3.0.0 (bead 1th / ADR 0054):** FX is a stochastic risk factor — the
//! `SYNTH_CADUSD` bootstrap leg. The tax seam consumes the PATH-realized
//! rate so US/CA realized-amount divergence flows into the loss banks
//! (ADR 0044/0047) at truer rates. The path-rate-aware variants
//! (`cad_to_usd_at` / `usd_to_cad_at`) take an explicit
//! [`ExchangeRate<CAD, USD>`]; the constant-rate variants
//! (`cad_to_usd` / `usd_to_cad`) remain as the pinned default for callers that
//! don't (yet) thread a path rate, so they stay byte-identical to v2.0.0.
//!
//! All `ExchangeRate<CAD, USD>` values used at this seam are built HERE (via
//! [`pinned_cad_usd`] / [`cad_to_usd_rate_from_level`]) so the sentinel
//! `observed_at` (see [`fx_seam_observed_at`]) is centralized.
use domain::currency::{CAD, Currency, ExchangeRate, USD, convert};
use domain::time::{Date, Timestamp};
use rust_decimal::Decimal;
use std::sync::LazyLock;

/// Calibrated 1 CAD = 0.73 USD (PROVENANCE: data/tax/PROVENANCE.toml; update
/// alongside the bracket-year refresh). A constant, not a forecast. Used as
/// the default when no path FX rate is threaded (preserves v2.0.0 behavior).
/// Private: the public surface exposes only the typed [`ExchangeRate`]
/// ([`pinned_cad_usd`]); this raw value also backs the zero-fallback in
/// [`usd_to_cad_at`] and [`cad_to_usd_rate_from_level`].
const PINNED_CAD_USD_VALUE: Decimal = domain::currency::REFERENCE_CAD_USD;

/// The `observed_at` stamp every tax-seam [`ExchangeRate<CAD, USD>`] carries.
///
/// `ExchangeRate` models a MARKET QUOTE (a rate observed at an instant), but
/// the tax-seam rate is a pinned calibration constant or a PATH-realized
/// conversion factor — there is no natural market instant. `observed_at` NEVER
/// enters any arithmetic (`domain::currency::convert` and every conversion here
/// use only `.rate()`), so a fixed sentinel preserves exact byte-identity; it
/// exists only because `ExchangeRate` is the domain type for "a tagged
/// conversion rate" and requires one.
///
/// Computed once (it is a constant): the default tax hot path builds a
/// `pinned_cad_usd()` `ExchangeRate` per settlement turn, so the sentinel
/// `Timestamp` is memoized in a `LazyLock` rather than re-decomposed each call.
static FX_SEAM_OBSERVED_AT: LazyLock<Timestamp> = LazyLock::new(|| {
    Timestamp::from_date(Date::from_ymd(2026, 1, 1).expect("valid sentinel date"))
});

fn fx_seam_observed_at() -> Timestamp {
    *FX_SEAM_OBSERVED_AT
}

/// The pinned CAD→USD rate (1 CAD = 0.73 USD) as a typed
/// [`ExchangeRate<CAD, USD>`]. The default used when no path FX rate is
/// threaded (preserves v2.0.0 behavior). The `observed_at` is the fixed seam
/// sentinel — see [`fx_seam_observed_at`].
pub fn pinned_cad_usd() -> ExchangeRate<CAD, USD> {
    ExchangeRate::new(PINNED_CAD_USD_VALUE, fx_seam_observed_at())
}

/// The CAD→USD rate implied by a `SYNTH_CADUSD` **level** (USD/CAD — the
/// value of one USD in CAD, ≈1.37). CAD→USD is its reciprocal. Returns the
/// pinned default if the level is zero/degenerate (never from the vendored
/// series; kept total). This is the single place the path level → tax-rate
/// inversion lives, so the spending-seam (`CashflowView::with_fx`) and the
/// tax-seam agree on the direction convention (bead 1th / ADR 0054).
///
/// `cad_usd_level` is a dimensionless SYNTH level (not money / not an FX rate),
/// so it stays a raw `Decimal`; the RESULT is the typed CAD→USD rate.
pub fn cad_to_usd_rate_from_level(cad_usd_level: Decimal) -> ExchangeRate<CAD, USD> {
    let rate = if cad_usd_level.is_zero() {
        PINNED_CAD_USD_VALUE
    } else {
        Decimal::ONE / cad_usd_level
    };
    ExchangeRate::new(rate, fx_seam_observed_at())
}

/// Convert a CAD amount to USD at the pinned rate (v2.0.0 default).
pub fn cad_to_usd(amount: Currency<CAD>) -> Currency<USD> {
    cad_to_usd_at(amount, pinned_cad_usd())
}

/// Convert a USD amount to CAD at the pinned rate (v2.0.0 default, inverse).
pub fn usd_to_cad(amount: Currency<USD>) -> Currency<CAD> {
    usd_to_cad_at(amount, pinned_cad_usd())
}

/// Convert a CAD amount to USD at an explicit CAD→USD `rate` (bead 1th).
/// `rate` is CAD→USD (multiply), i.e. `cad_to_usd_rate_from_level(level)`.
pub fn cad_to_usd_at(amount: Currency<CAD>, rate: ExchangeRate<CAD, USD>) -> Currency<USD> {
    convert(amount, rate)
}

/// Convert a USD amount to CAD at an explicit CAD→USD `rate` (bead 1th),
/// inverse direction. Dividing by the CAD→USD rate yields CAD, exactly as
/// `usd_to_cad` divides by the pinned constant. A zero `rate` falls back to the
/// pinned value (kept total; never occurs from the vendored series).
pub fn usd_to_cad_at(amount: Currency<USD>, rate: ExchangeRate<CAD, USD>) -> Currency<CAD> {
    let r = if rate.rate().is_zero() {
        PINNED_CAD_USD_VALUE
    } else {
        rate.rate()
    };
    Currency::new(amount.amount() / r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{CAD, Currency, USD};
    use rust_decimal::Decimal;

    #[test]
    fn pinned_rate_converts_cad_to_usd_and_back_consistently() {
        let cad = Currency::<CAD>::new(Decimal::new(1000, 0));
        let usd = cad_to_usd(cad);
        // Pinned rate 1 CAD = 0.73 USD (pinned_cad_usd()).
        assert_eq!(usd.amount(), Decimal::new(73000, 2)); // 730.00
        // Round-trip back to CAD divides by the same rate.
        let back = usd_to_cad(usd);
        assert!((back.amount() - Decimal::new(1000, 0)).abs() < Decimal::new(1, 2)); // < 0.01
    }

    #[test]
    fn currency_scales_by_decimal_rate() {
        let c = Currency::<USD>::new(Decimal::new(200, 0));
        assert_eq!((c * Decimal::new(5, 1)).amount(), Decimal::new(100, 0)); // 200 * 0.5 = 100
    }

    // ---- path-rate FX (bead 1th / ADR 0054) -------------------------------

    #[test]
    fn level_to_cad_usd_rate_is_reciprocal() {
        // SYNTH_CADUSD level 1.25 (USD/CAD) → CAD→USD rate 0.8.
        let rate = cad_to_usd_rate_from_level(Decimal::new(125, 2));
        assert_eq!(rate.rate(), Decimal::new(8, 1)); // 0.80
    }

    #[test]
    fn level_to_rate_falls_back_to_pinned_on_zero() {
        assert_eq!(
            cad_to_usd_rate_from_level(Decimal::ZERO).rate(),
            pinned_cad_usd().rate()
        );
    }

    #[test]
    fn pinned_default_matches_explicit_pinned_rate() {
        // The constant-rate variants must equal the explicit-rate variants
        // called with pinned_cad_usd() — the byte-identity guarantee for
        // callers that don't thread a path rate.
        let cad = Currency::<CAD>::new(Decimal::new(1000, 0));
        assert_eq!(cad_to_usd(cad), cad_to_usd_at(cad, pinned_cad_usd()));
        let usd = Currency::<USD>::new(Decimal::new(1000, 0));
        assert_eq!(usd_to_cad(usd), usd_to_cad_at(usd, pinned_cad_usd()));
    }

    #[test]
    fn path_rate_diverges_from_pinned() {
        // At a path level of 1.40 (weaker CAD than the pinned 1/0.73≈1.37),
        // CAD→USD rate ≈ 0.714 < 0.73, so a CAD amount buys fewer USD than
        // the pinned assumption — the divergence the loss banks now see.
        let cad = Currency::<CAD>::new(Decimal::new(1000, 0));
        let rate = cad_to_usd_rate_from_level(Decimal::new(140, 2)); // ≈0.714
        let path_usd = cad_to_usd_at(cad, rate).amount();
        let pinned_usd = cad_to_usd(cad).amount();
        assert!(
            path_usd < pinned_usd,
            "weaker CAD (level 1.40) must yield fewer USD than pinned: \
             path={path_usd} pinned={pinned_usd}"
        );
    }

    #[test]
    fn usd_to_cad_at_round_trips_with_cad_to_usd_at() {
        // Convert USD→CAD→USD at the same path rate → identity (within
        // Decimal precision).
        let rate = cad_to_usd_rate_from_level(Decimal::new(132, 2)); // level 1.32
        let usd = Currency::<USD>::new(Decimal::new(5000, 0));
        let back = cad_to_usd_at(usd_to_cad_at(usd, rate), rate);
        assert!((back.amount() - usd.amount()).abs() < Decimal::new(1, 6));
    }

    // ---- ADR 0068 §6: held-instrument disposition feeds this tax seam -------

    #[test]
    fn cad_disposition_feeds_tax_seam_at_the_asset_valuation_rate() {
        // ADR 0068 §6: when a CAD-denominated held instrument is disposed, its
        // realized proceeds enter the CA loss bank (ADR 0044) / US §1212
        // carryover (ADR 0047) as a USD amount via `cad_to_usd_at` at the
        // path-realized rate (`cad_to_usd_rate_from_level`). That MUST be the
        // SAME conversion the portfolio asset seam
        // (`sim::PortfolioState::balance_in_numeraire`) uses to value the same
        // holding — both call `domain::currency::convert` with the same
        // CAD→USD `ExchangeRate`. This test pins that the two seams agree, so a
        // CAD holding valued at $X in net worth realizes at $X for tax (no
        // valuation-vs-realization FX divergence). The loss banks need no
        // rework — they consume whatever realized USD this produces.
        let level = Decimal::new(125, 2); // SYNTH_CADUSD 1.25 → CAD→USD 0.80
        let rate = cad_to_usd_rate_from_level(level);
        let proceeds_cad = Currency::<CAD>::new(Decimal::new(100_000, 0));

        // Tax seam: the USD figure the loss-bank / §1212 carryover consume.
        let tax_usd = cad_to_usd_at(proceeds_cad, rate).amount();
        // Asset seam: the primitive `balance_in_numeraire` uses to value it.
        let asset_usd = domain::currency::convert(proceeds_cad, rate).amount();

        assert_eq!(
            tax_usd, asset_usd,
            "tax disposition and asset valuation must use the same CAD→USD rate"
        );
        assert_eq!(tax_usd, Decimal::new(80_000, 0)); // 100k CAD × 0.80
    }
}

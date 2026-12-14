//! `RothConversionSequencer` — proposes annual Roth-conversion amounts
//! sized to fill bracket headroom up to a target marginal rate.
//!
//! Conversions are taxed as ordinary income in the conversion year
//! (IRC § 408A(d)(3)). Optimal sizing: maximize tax-deferred → Roth
//! transfers during low-income years (gap between earned-income end
//! and SS / RRIF / RMD start) when the marginal rate is low.
//!
//! This is *middleware*, not a `WithdrawalSequencer` — a Roth conversion
//! is a Traditional-IRA / 401k / 457b → Roth-IRA transfer, not a
//! distribution to fund spending. It emits an additional event sized to
//! `min(headroom_to_target_rate, annual_budget, available_deferred)`.

use domain::currency::{Currency, USD};
use domain::rate::TaxRate;
use tax::us::federal::FilingStatus;

/// Configuration for `RothConversionSequencer`.
///
/// `target_top_rate` names a bracket — conversion fills headroom up
/// to (but not into) the first bracket whose marginal rate is `>=`
/// this value. E.g. `target_top_rate = 0.22` with the 2026 MFJ
/// schedule (22% bracket starts at $100,800) fills income up to
/// $100,800 — the converted dollars stay in the 12% bracket and
/// below; none cross into 22%.
#[derive(Debug, Clone)]
pub struct RothConversionConfig {
    /// Hard annual cap on conversion amount (nominal USD). E.g. $50_000.
    pub annual_budget: Currency<USD>,
    /// The "stop" rate — fill bracket headroom up to (but not into)
    /// the first bracket whose marginal rate is `>=` this value.
    /// E.g. `0.22` means "fill up to the 22% threshold, but pay no
    /// 22% tax on the conversion."
    pub target_top_rate: TaxRate,
    /// Filing status — drives which bracket schedule to apply.
    pub filing: FilingStatus,
}

/// Errors produced by `RothConversionSequencer::propose`.
#[derive(Debug, thiserror::Error)]
pub enum RothConversionError {
    /// The proved engine's figures for the year could not be read.
    #[error("bracket data unavailable for year {year}: {source}")]
    NoBracketData {
        year: i32,
        #[source]
        source: tax::engine::EngineError,
    },
    /// `target_top_rate` is strictly above every marginal rate in the
    /// bracket table — there is no bracket to cap against, so the
    /// policy is ill-defined.
    #[error("target_top_rate {} is above the top marginal rate in the schedule", .0.value())]
    TargetAboveTop(TaxRate),
}

/// Middleware that proposes a Roth-conversion amount each year.
///
/// See module docs for the algorithm and statutory references.
#[derive(Debug, Clone)]
pub struct RothConversionSequencer {
    config: RothConversionConfig,
}

impl RothConversionSequencer {
    /// Construct a new sequencer from `config`.
    pub fn new(config: RothConversionConfig) -> Self {
        Self { config }
    }

    /// Borrow the underlying config.
    pub fn config(&self) -> &RothConversionConfig {
        &self.config
    }

    /// Propose a Roth-conversion amount for `tax_year`, given the
    /// household's `current_taxable_income` (pre-conversion) and the
    /// `available_deferred` balance (sum of Traditional / 401k / 457b).
    ///
    /// Returns `Currency::zero()` if the household is already at or above
    /// the bracket whose marginal rate exceeds `target_top_rate` — no
    /// headroom to fill.
    pub fn propose(
        &self,
        current_taxable_income: Currency<USD>,
        available_deferred: Currency<USD>,
        tax_year: i32,
    ) -> Result<Currency<USD>, RothConversionError> {
        // The year's §1 schedule as the proved engine reads it (its
        // figures), so the sequencer fills headroom under the same law the
        // year is settled by.
        let figures = tax::engine::figures::us_figures(tax_year, rust_decimal::Decimal::ONE)
            .map_err(|source| RothConversionError::NoBracketData {
                year: tax_year,
                source,
            })?;
        let schedule = match self.config.filing {
            FilingStatus::MarriedJoint | FilingStatus::QualifyingSurvivingSpouse => {
                &figures.ordinary.joint
            }
            FilingStatus::MarriedSeparate => &figures.ordinary.separate,
            FilingStatus::Single | FilingStatus::HeadOfHousehold => &figures.ordinary.other,
        };
        // Find the threshold of the first band whose rate is `>=`
        // target_top_rate. Conversion fills headroom up to this threshold
        // but no further: converted dollars stay strictly below this rate.
        let target = self.config.target_top_rate.value() * rust_decimal::Decimal::from(1_000_000);
        let mut from = 0u128;
        let mut threshold = None;
        for band in &schedule.bands {
            if rust_decimal::Decimal::from(band.rate) >= target {
                threshold = Some(from);
                break;
            }
            from += band.width;
        }
        if threshold.is_none() && rust_decimal::Decimal::from(schedule.top) >= target {
            threshold = Some(from);
        }
        let target_threshold =
            Currency::<USD>::new(tax::engine::figures::dollars(threshold.ok_or(
                RothConversionError::TargetAboveTop(self.config.target_top_rate),
            )?));

        let headroom = std::cmp::max(target_threshold - current_taxable_income, Currency::zero());
        let conversion = std::cmp::min(
            std::cmp::min(headroom, self.config.annual_budget),
            available_deferred,
        );
        Ok(conversion)
    }
}

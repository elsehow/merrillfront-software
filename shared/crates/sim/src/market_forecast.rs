//! Unconditional one-month beliefs from the very same calendar as the bootstrap.
//! These are historical model moments, not a valuation forecast or sampled future.
//! Tax settlement remains in the household engine; no flat tax drag is applied.
use crate::{Column, MarketSpec, global_developed::*};
use rust_decimal::prelude::ToPrimitive;

/// Retain precisely the source months eligible for an observed-opening FX
/// bootstrap. The FX values here remain historical levels; this function
/// selects source rows, not realized paths or forward FX forecasts.
pub fn opening_columns(columns: &[Column]) -> Result<Vec<Column>, &'static str> {
    let fx = columns
        .iter()
        .find_map(|column| match column {
            Column::Sampled { symbol, series } if symbol.as_str() == "SYNTH_CADUSD" => Some(series),
            _ => None,
        })
        .ok_or("opening calendar lacks historical FX levels")?;
    let rows = crate::block_bootstrap::level_change_rows(fx)?;
    columns
        .iter()
        .map(|column| match column {
            Column::Sampled { symbol, series } if series.len() == rows.end => Ok(Column::Sampled {
                symbol: symbol.clone(),
                series: series[rows.clone()].to_vec(),
            }),
            _ => Err("opening forecast requires aligned sampled market columns"),
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GlobalForecast {
    pub housing_calendar: bool,
    pub equity: GlobalEquity,
    pub safe_asset: GlobalSafeAsset,
}

/// A forecast bound to exact joined observations, including the explicit
/// window and fund legs. Source and account admission remain separate. The
/// analytical spending policy retains its stock/bill benchmark; this does not
/// reinterpret a risky bond fund as the policy's risk-free asset.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DatedForecast {
    pub base: GlobalForecast,
    pub observations_sha256: String,
}
impl DatedForecast {
    pub fn bind(deck: &crate::dated_market::DatedMarket) -> Result<Self, &'static str> {
        let base = deck
            .origin()
            .ok_or("dated forecast requires a declared native base market")?;
        deck.moments("SYNTH_STOCKS", "SYNTH_BONDS")?;
        Ok(Self {
            base,
            observations_sha256: deck.receipt().observations_sha256,
        })
    }
    pub fn opening_moments(
        &self,
        deck: &crate::dated_market::DatedMarket,
    ) -> Result<Moments, &'static str> {
        self.moments(deck)?; // Validate the exact source deck identity first.
        moments(&opening_columns(deck.columns())?)
    }
    pub fn moments(
        &self,
        deck: &crate::dated_market::DatedMarket,
    ) -> Result<Moments, &'static str> {
        if deck.origin() != Some(self.base)
            || self.observations_sha256 != deck.receipt().observations_sha256
        {
            return Err("dated forecast differs from the sampled observations");
        }
        deck.moments("SYNTH_STOCKS", "SYNTH_BONDS")
    }
}

#[derive(Clone, Copy, Debug, serde::Serialize)]
pub struct Moments {
    pub stock_monthly: f64,
    pub bond_monthly: f64,
    pub stock_annual_log_variance: f64,
}
impl Moments {
    pub fn matches(self, stock: f64, bond: f64, variance: f64) -> bool {
        [
            (self.stock_monthly, stock),
            (self.bond_monthly, bond),
            (self.stock_annual_log_variance, variance),
        ]
        .iter()
        .all(|(a, b)| b.is_finite() && (a - b).abs() <= 1e-12)
    }
}
impl GlobalForecast {
    /// Dates of the actual panel used by columns(), including the same housing
    /// cutoff. Fund histories must join these dates before sharing its sampler.
    pub fn calendar(self) -> Vec<domain::YearMonth> {
        use market::historical::{
            global_panel::{GLOBAL_PANEL, trim_panel_to_end_year},
            housing_panel::HOUSING_PANEL,
        };
        if self.housing_calendar {
            trim_panel_to_end_year(&GLOBAL_PANEL, HOUSING_PANEL.last_year().unwrap()).calendar
        } else {
            GLOBAL_PANEL.calendar.clone()
        }
    }
    pub fn household() -> Self {
        Self {
            housing_calendar: true,
            equity: GlobalEquity::CapWeight,
            safe_asset: GlobalSafeAsset::NominalBill,
        }
    }
    pub fn matches_market(self, market: &MarketSpec) -> bool {
        match market {
            MarketSpec::GlobalDeveloped {
                equity, safe_asset, ..
            } => !self.housing_calendar && self.equity == *equity && self.safe_asset == *safe_asset,
            MarketSpec::GlobalDevelopedWithHousing {
                equity, safe_asset, ..
            } => self.housing_calendar && self.equity == *equity && self.safe_asset == *safe_asset,
            _ => false,
        }
    }
    pub fn columns(self) -> Vec<Column> {
        if self.housing_calendar {
            global_developed_columns_with_housing(self.equity, self.safe_asset)
        } else {
            global_developed_columns(self.equity, self.safe_asset)
        }
    }
    pub fn moments(self) -> Result<Moments, &'static str> {
        moments(&self.columns())
    }
    pub fn opening_moments(self) -> Result<Moments, &'static str> {
        moments(&opening_columns(&self.columns())?)
    }
}

fn moments(columns: &[Column]) -> Result<Moments, &'static str> {
    moments_for(columns, "SYNTH_STOCKS", "SYNTH_BONDS")
}

/// One implementation for both the original deck and an explicitly restricted
/// calendar with a named fund leg. Callers must pass the actual sampled deck.
pub(crate) fn moments_for(
    columns: &[Column],
    stock_symbol: &str,
    bond_symbol: &str,
) -> Result<Moments, &'static str> {
    let series = |name: &str| -> Result<Vec<f64>, &'static str> {
        let values = columns
            .iter()
            .find_map(|c| match c {
                Column::Sampled { symbol, series } if symbol.as_str() == name => Some(series),
                _ => None,
            })
            .ok_or("missing native forecast market column")?;
        values
            .iter()
            .map(|r| {
                r.value()
                    .to_f64()
                    .filter(|x| x.is_finite() && *x > -1.)
                    .ok_or("invalid native forecast return")
            })
            .collect()
    };
    let stocks = series(stock_symbol)?;
    let bonds = series(bond_symbol)?;
    if stocks.len() < 2 || stocks.len() != bonds.len() {
        return Err("native forecast market calendar is incomplete");
    }
    let n = stocks.len() as f64;
    let log_mean = stocks.iter().map(|x| x.ln_1p()).sum::<f64>() / n;
    Ok(Moments {
        stock_monthly: stocks.iter().sum::<f64>() / n,
        bond_monthly: bonds.iter().sum::<f64>() / n,
        // TPAW's one-period variance parameter, annualized. This does not claim
        // to be the multi-year bootstrap variance (which includes serial risk).
        stock_annual_log_variance: 12.
            * stocks
                .iter()
                .map(|x| (x.ln_1p() - log_mean).powi(2))
                .sum::<f64>()
            / n,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::{rate::ReturnRate, symbol::Symbol};
    fn column(name: &str, values: &[f64]) -> Column {
        Column::Sampled {
            symbol: Symbol::new(name),
            series: values
                .iter()
                .map(|x| ReturnRate::new(rust_decimal::Decimal::from_f64_retain(*x).unwrap()))
                .collect(),
        }
    }
    #[test]
    fn opening_forecasts_exclude_unpaired_month_from_every_leg() {
        let cols = [
            column("SYNTH_STOCKS", &[0.9, 0.1, 0.3]),
            column("SYNTH_BONDS", &[0.8, 0.02, 0.04]),
            column("SYNTH_CADUSD", &[1., 1.2, 1.1]),
            column(crate::inflation::US_CONTRACT, &[0.7, 0.01, 0.03]),
            column(crate::inflation::CA_CONTRACT, &[0.6, 0.02, 0.04]),
        ];
        let sampled = opening_columns(&cols).unwrap();
        let m = moments(&sampled).unwrap();
        assert!((m.stock_monthly - 0.2).abs() < 1e-12);
        assert!((m.bond_monthly - 0.03).abs() < 1e-12);
        let currency =
            crate::currency_accounting::CurrencyPolicy::from_shared_calendar(0.75, &cols).unwrap();
        assert!((currency.expected_us_inflation_annual - (1.02_f64.powi(12) - 1.)).abs() < 1e-12);
        assert!((currency.expected_ca_inflation_annual - (1.03_f64.powi(12) - 1.)).abs() < 1e-12);
        assert!((moments(&cols).unwrap().stock_monthly - m.stock_monthly).abs() > 0.1);
        let mut invalid = cols.to_vec();
        invalid[2] = column("SYNTH_CADUSD", &[1.]);
        assert!(opening_columns(&invalid).is_err());
        invalid[2] = column("SYNTH_CADUSD", &[1., 0., 1.1]);
        assert!(opening_columns(&invalid).is_err());
        invalid[2] = column("SYNTH_CADUSD", &[1., 1.2]);
        assert!(opening_columns(&invalid).is_err());
    }

    #[test]
    fn moments_use_arithmetic_returns_and_unshifted_log_risk() {
        let cols = [
            column("SYNTH_STOCKS", &[0.1, -0.1]),
            column("SYNTH_BONDS", &[0.02, 0.]),
        ];
        let m = moments(&cols).unwrap();
        assert!(m.stock_monthly.abs() < 1e-14);
        assert!((m.bond_monthly - 0.01).abs() < 1e-14);
        let variance = 3. * ((1.1_f64).ln() - (0.9_f64).ln()).powi(2);
        assert!((m.stock_annual_log_variance - variance).abs() < 1e-14);
        assert!(!m.matches(f64::NAN, m.bond_monthly, variance));
        assert!(moments(&cols[..1]).is_err());
        assert!(
            moments(&[
                column("SYNTH_STOCKS", &[0.1, -0.1]),
                column("SYNTH_BONDS", &[0.])
            ])
            .is_err()
        );
    }
    #[test]
    fn calendar_and_safe_asset_are_part_of_the_forecast() {
        let forecast = GlobalForecast::household();
        let spec = |housing, equity, safe_asset| {
            if housing {
                MarketSpec::GlobalDevelopedWithHousing {
                    block_size: 120,
                    equity,
                    safe_asset,
                }
            } else {
                MarketSpec::GlobalDeveloped {
                    block_size: 120,
                    equity,
                    safe_asset,
                }
            }
        };
        assert!(forecast.matches_market(&spec(true, forecast.equity, forecast.safe_asset)));
        assert!(!forecast.matches_market(&spec(false, forecast.equity, forecast.safe_asset)));
        assert!(!forecast.matches_market(&spec(true, GlobalEquity::UsTilt, forecast.safe_asset)));
        assert!(!forecast.matches_market(&spec(true, forecast.equity, GlobalSafeAsset::RealTips)));
        let native = forecast.moments().unwrap();
        let longer = GlobalForecast {
            housing_calendar: false,
            ..forecast
        }
        .moments()
        .unwrap();
        assert!((native.stock_monthly - longer.stock_monthly).abs() > 1e-8);
        assert!(native.stock_annual_log_variance > 0.);
    }
}

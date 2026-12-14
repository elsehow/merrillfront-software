//! Join modeled funds to native market dates before using the existing block
//! bootstrap. An explicit window slices EVERY leg together; no independent
//! fund draw stream, date filling or cross-block bond repricing is introduced.
//! This is a market-data assembly seam, not a calibration/publication gate.
use crate::{Column, market_forecast::GlobalForecast};
use domain::{YearMonth, rate::ReturnRate, symbol::Symbol};
use market::historical::{
    bond_ladder::{IncomeFundMonth, LadderMonth},
    fund_history::{FundMonth, ReinvestedMonth},
};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, thiserror::Error)]
pub enum DatedMarketError {
    #[error("market dates must be nonempty, ordered and contiguous")]
    Calendar,
    #[error("market columns must be unique sampled series on the declared calendar")]
    Columns,
    #[error("requested window is outside the market's actual calendar")]
    Window,
    #[error("invalid or already present fund series name")]
    Name,
    #[error("fund history lacks a usable observation for {0}")]
    Missing(String),
    #[error("fund observation or native inflation is invalid")]
    Observation,
}

/// Required declaration for the unobserved portion of a fund cash history.
/// This is a model limitation, not evidence that historical payouts were zero.
#[derive(Clone, Copy, Debug, serde::Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum IncomePrefixCapital {
    NoCapitalDistributionsModeled,
}

/// Economic cash channels only. This declaration does not certify tax character.
#[derive(Clone, Debug, Serialize)]
pub struct FundLeg {
    pub return_column: String,
    pub cash_columns: Vec<String>,
    pub history_kind: &'static str,
}

/// Explicit total-return proxy; dividend composition remains an approximation
/// from the original deck, not inferred from a total-return series.
#[derive(Clone, Debug, Serialize)]
pub struct EquityProxy {
    pub label: String,
    pub history_kind: &'static str,
    pub dividend_assumption: &'static str,
}

#[derive(Clone, Debug, Serialize)]
pub struct DeckReceipt {
    pub kind: &'static str,
    pub base: Option<GlobalForecast>,
    pub start: YearMonth,
    pub end: YearMonth,
    pub months: usize,
    /// Binds dates, exact decimal observations, column names and fund contracts;
    /// not just moments. Source-document hashes belong in the admission manifest.
    pub observations_sha256: String,
    pub funds: Vec<FundLeg>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub equity_proxy: Option<EquityProxy>,
    pub tax_character_validated: bool,
}

pub struct DatedMarket {
    origin: Option<GlobalForecast>,
    equity_proxy: Option<EquityProxy>,
    funds: Vec<FundLeg>,
    calendar: Vec<YearMonth>,
    columns: Vec<Column>,
}
impl DatedMarket {
    pub fn global(forecast: GlobalForecast) -> Result<Self, DatedMarketError> {
        let mut deck = Self::new(forecast.calendar(), forecast.columns())?;
        deck.origin = Some(forecast);
        Ok(deck)
    }
    pub fn new(calendar: Vec<YearMonth>, columns: Vec<Column>) -> Result<Self, DatedMarketError> {
        if calendar.is_empty() || calendar.windows(2).any(|p| p[0].next() != p[1]) {
            return Err(DatedMarketError::Calendar);
        }
        let mut names = BTreeSet::new();
        if columns.is_empty()
            || columns.iter().any(|c| match c {
                Column::Sampled { symbol, series } => {
                    series.len() != calendar.len() || !names.insert(symbol.as_str())
                }
                Column::Derived { .. } => true,
            })
        {
            return Err(DatedMarketError::Columns);
        }
        Ok(Self {
            origin: None,
            equity_proxy: None,
            funds: Vec::new(),
            calendar,
            columns,
        })
    }
    pub fn calendar(&self) -> &[YearMonth] {
        &self.calendar
    }
    pub fn columns(&self) -> &[Column] {
        &self.columns
    }
    pub(crate) fn origin(&self) -> Option<GlobalForecast> {
        self.origin
    }
    pub(crate) fn funds(&self) -> &[FundLeg] {
        &self.funds
    }
    /// Forecast moments are calculated on exactly the sampled window, with no
    /// second historical lookup or silent fallback to the full global panel.
    pub fn moments(
        &self,
        stock: &str,
        bond: &str,
    ) -> Result<crate::market_forecast::Moments, &'static str> {
        crate::market_forecast::moments_for(&self.columns, stock, bond)
    }
    pub fn receipt(&self) -> DeckReceipt {
        let series: BTreeMap<_, _> = self
            .columns
            .iter()
            .map(|c| {
                let Column::Sampled { symbol, series } = c else {
                    unreachable!("sampled deck")
                };
                (
                    symbol.as_str(),
                    series
                        .iter()
                        .map(|r| r.value().normalize().to_string())
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        // Retain legacy identities when there is no equity override. A proxy
        // binds both its exact observations and its declared approximation.
        let bytes = if let Some(proxy) = &self.equity_proxy {
            serde_json::to_vec(&(&self.calendar, series, &self.funds, proxy))
        } else {
            serde_json::to_vec(&(&self.calendar, series, &self.funds))
        }
        .expect("finite typed deck");
        DeckReceipt {
            kind: "dated_shared_market_deck_v1",
            base: self.origin,
            start: self.calendar[0],
            end: *self.calendar.last().unwrap(),
            months: self.calendar.len(),
            observations_sha256: format!("{:x}", Sha256::digest(bytes)),
            funds: self.funds.clone(),
            equity_proxy: self.equity_proxy.clone(),
            tax_character_validated: false,
        }
    }
    pub fn into_columns(self) -> Vec<Column> {
        self.columns
    }

    /// Callers must declare and bind this window; it is never chosen silently
    /// to make an incomplete fund series fit. All macro/asset legs move together.
    pub fn window(mut self, start: YearMonth, end: YearMonth) -> Result<Self, DatedMarketError> {
        let lo = self
            .calendar
            .binary_search(&start)
            .map_err(|_| DatedMarketError::Window)?;
        let hi = self
            .calendar
            .binary_search(&end)
            .map_err(|_| DatedMarketError::Window)?;
        if lo > hi {
            return Err(DatedMarketError::Window);
        }
        self.calendar = self.calendar[lo..=hi].to_vec();
        for column in &mut self.columns {
            let Column::Sampled { series, .. } = column else {
                unreachable!("validated sampled deck")
            };
            *series = series[lo..=hi].to_vec();
        }
        Ok(self)
    }

    /// Append the total real return and the native cum-distribution cash
    /// fraction. Price and coupon histories were formed before resampling.
    /// Nominal-to-real conversion uses the SAME historical month's US CPI.
    /// The caller still needs source/spec identity and tax-character validation
    /// before these columns can become recommendation-authoritative inputs.
    pub fn with_ladder(
        self,
        name: &str,
        history: &[LadderMonth],
    ) -> Result<Self, DatedMarketError> {
        let rows = history
            .iter()
            .map(|r| MonthlyFund {
                month: r.month,
                total: r.nominal_total_return,
                ex_distribution: r.ex_distribution_return,
                cash: vec![r.distribution_yield],
                usable: !r.initialization_period,
            })
            .collect::<Vec<_>>();
        self.with_fund(
            name,
            "rolling_treasury_ladder_proxy",
            &["DISTRIBUTION"],
            &rows,
        )
    }

    /// Observed fund prices and payments, without guessing tax character or
    /// borrowing pre-inception observations. Capital-gain distributions retain
    /// a separate channel; they must not become ordinary interest by omission.
    pub fn with_observed_fund(
        self,
        name: &str,
        history: &[FundMonth],
    ) -> Result<Self, DatedMarketError> {
        let rows = observed_rows(history)?;
        self.with_fund(
            name,
            "observed_fund",
            &["DISTRIBUTION", "CAPITAL_GAIN_DISTRIBUTION"],
            &rows,
        )
    }

    /// Total-return-only observations for income retained inside deferred
    /// investments. Empty cash columns mean unreported distribution details,
    /// not evidence of zero income. Account routing enforces this restriction.
    pub fn with_reinvested_months(
        self,
        name: &str,
        history: &[ReinvestedMonth],
    ) -> Result<Self, DatedMarketError> {
        self.with_reinvested_kind(name, history, "reinvested_monthly_total_return")
    }

    /// A labeled historical prefix followed by observed reinvested returns.
    /// The manifest binds its component sources, weights and observed boundary.
    /// Sampling and inflation conversion are identical to other dated funds.
    pub fn with_reinvested_proxy_prefix(
        self,
        name: &str,
        history: &[ReinvestedMonth],
    ) -> Result<Self, DatedMarketError> {
        self.with_reinvested_kind(name, history, "reinvested_monthly_proxy_prefix")
    }

    fn with_reinvested_kind(
        self,
        name: &str,
        history: &[ReinvestedMonth],
        kind: &'static str,
    ) -> Result<Self, DatedMarketError> {
        let rows = history
            .iter()
            .map(|r| MonthlyFund {
                month: r.month,
                total: r.nominal_total_return,
                ex_distribution: r.nominal_total_return,
                cash: vec![],
                usable: true,
            })
            .collect::<Vec<_>>();
        self.with_fund(name, kind, &[], &rows)
    }

    /// Replace the equity total-return leg using observed nominal USD monthly
    /// returns, converted with the existing same-month US inflation join.
    /// No new sampler, fitted alpha, dividend inference or calendar truncation.
    /// Caller explicitly accepts retaining the base dividend/withholding legs.
    pub fn with_equity_proxy(
        self,
        label: &str,
        history: &[ReinvestedMonth],
    ) -> Result<Self, DatedMarketError> {
        if label.trim().is_empty() || self.equity_proxy.is_some() || self.origin.is_none() {
            return Err(DatedMarketError::Name);
        }
        let mut deck = self.with_reinvested_months("EQUITY_PROXY", history)?;
        let temporary = deck
            .columns
            .iter()
            .position(|c| {
                matches!(c,
                    Column::Sampled { symbol, .. } if symbol.as_str() == "FUND_EQUITY_PROXY_RETURN"
                )
            })
            .ok_or(DatedMarketError::Columns)?;
        let Column::Sampled { series, .. } = deck.columns.remove(temporary) else {
            unreachable!("validated sampled deck")
        };
        let stock = deck
            .columns
            .iter_mut()
            .find(|c| {
                matches!(c,
                    Column::Sampled { symbol, .. } if symbol.as_str() == "SYNTH_STOCKS"
                )
            })
            .ok_or(DatedMarketError::Columns)?;
        *stock = Column::Sampled {
            symbol: Symbol::new("SYNTH_STOCKS"),
            series,
        };
        deck.funds
            .retain(|f| f.return_column != "FUND_EQUITY_PROXY_RETURN");
        deck.equity_proxy = Some(EquityProxy {
            label: label.to_owned(),
            history_kind: "nominal_usd_reinvested_monthly_total_return",
            dividend_assumption: "retain_base_dividend_and_withholding_legs",
        });
        Ok(deck)
    }

    /// A declared monthly net-investment-income approximation, joined before
    /// the same core bootstrap as every other asset/macro leg. No tax or fund
    /// calibration authority is inferred from this mechanical decomposition.
    pub fn with_income_fund(
        self,
        name: &str,
        history: &[IncomeFundMonth],
    ) -> Result<Self, DatedMarketError> {
        let rows = income_rows(history);
        self.with_fund(
            name,
            "monthly_net_income_treasury_fund_proxy",
            &["DISTRIBUTION"],
            &rows,
        )
    }

    /// Preserve observed returns AND both payout channels exactly. The declared
    /// Treasury income proxy may supply only dates before the first observed
    /// month. Never fill an observed gap, extend its suffix or splice price
    /// levels. All legs still use the same inflation join and block bootstrap.
    pub fn with_observed_income_prefix(
        self,
        name: &str,
        observed: &[FundMonth],
        proxy: &[IncomeFundMonth],
        capital: IncomePrefixCapital,
    ) -> Result<Self, DatedMarketError> {
        let observed = observed_rows(observed)?;
        let mut proxy = income_rows(proxy);
        valid_fund_calendar(&observed)?;
        valid_fund_calendar(&proxy)?;
        let IncomePrefixCapital::NoCapitalDistributionsModeled = capital;
        proxy.retain(|r| r.month < observed[0].month);
        for row in &mut proxy {
            row.cash.push(0.);
        }
        proxy.extend(observed);
        self.with_fund(
            name,
            "observed_fund_with_treasury_income_prefix",
            &["DISTRIBUTION", "CAPITAL_GAIN_DISTRIBUTION"],
            &proxy,
        )
    }

    fn with_fund(
        mut self,
        name: &str,
        history_kind: &'static str,
        cash_names: &[&str],
        history: &[MonthlyFund],
    ) -> Result<Self, DatedMarketError> {
        if name.is_empty()
            || name.len() > 64
            || !name
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        {
            return Err(DatedMarketError::Name);
        }
        let return_name = format!("FUND_{name}_RETURN");
        let cash_names = cash_names
            .iter()
            .map(|c| format!("FUND_{name}_{c}"))
            .collect::<Vec<_>>();
        if self.columns.iter().any(|c| matches!(c, Column::Sampled { symbol, .. } if symbol.as_str() == return_name || cash_names.iter().any(|n| n == symbol.as_str()))) {
            return Err(DatedMarketError::Name);
        }
        valid_fund_calendar(history)?;
        let rows: BTreeMap<_, _> = history.iter().map(|r| (r.month, r)).collect();
        let inflation = self
            .columns
            .iter()
            .find_map(|c| match c {
                Column::Sampled { symbol, series }
                    if symbol.as_str() == crate::inflation::US_CONTRACT =>
                {
                    Some(series)
                }
                _ => None,
            })
            .ok_or(DatedMarketError::Columns)?;
        let mut returns = Vec::new();
        let mut cash = vec![Vec::new(); cash_names.len()];
        let rate = |v| {
            Decimal::from_f64_retain(v)
                .map(ReturnRate::new)
                .ok_or(DatedMarketError::Observation)
        };
        for (m, cpi) in self.calendar.iter().zip(inflation) {
            let row = rows
                .get(m)
                .filter(|r| r.usable)
                .ok_or_else(|| DatedMarketError::Missing(m.as_string()))?;
            let inflation = cpi.value().to_f64().ok_or(DatedMarketError::Observation)?;
            let real = (1. + row.total) / (1. + inflation) - 1.;
            let cash_sum = row.cash.iter().sum::<f64>();
            if !inflation.is_finite()
                || inflation <= -1.
                || !real.is_finite()
                || real <= -1.
                || !row.ex_distribution.is_finite()
                || row.ex_distribution <= -1.
                || row.cash.len() != cash_names.len()
                || row.cash.iter().any(|v| !v.is_finite() || *v < 0.)
                || !cash_sum.is_finite()
                || cash_sum >= 1. + row.total
                || (row.total - row.ex_distribution - cash_sum).abs() > 1e-12
            {
                return Err(DatedMarketError::Observation);
            }
            returns.push(rate(real)?);
            for (channel, amount) in cash.iter_mut().zip(&row.cash) {
                channel.push(rate(amount / (1. + row.total))?);
            }
        }
        self.columns.push(Column::Sampled {
            symbol: Symbol::new(&return_name),
            series: returns,
        });
        for (name, series) in cash_names.iter().zip(cash) {
            self.columns.push(Column::Sampled {
                symbol: Symbol::new(name),
                series,
            });
        }
        self.funds.push(FundLeg {
            return_column: return_name,
            cash_columns: cash_names,
            history_kind,
        });
        self.funds
            .sort_by(|a, b| a.return_column.cmp(&b.return_column));
        Ok(self)
    }
}

struct MonthlyFund {
    month: YearMonth,
    total: f64,
    ex_distribution: f64,
    cash: Vec<f64>,
    usable: bool,
}

fn valid_fund_calendar(history: &[MonthlyFund]) -> Result<(), DatedMarketError> {
    if history.is_empty() || history.windows(2).any(|p| p[0].month.next() != p[1].month) {
        return Err(DatedMarketError::Calendar);
    }
    Ok(())
}

fn observed_rows(history: &[FundMonth]) -> Result<Vec<MonthlyFund>, DatedMarketError> {
    if history
        .iter()
        .any(|r| !r.quoted_price_return.is_finite() || r.quoted_price_return <= -1.)
    {
        return Err(DatedMarketError::Observation);
    }
    Ok(history
        .iter()
        .map(|r| MonthlyFund {
            month: r.month,
            total: r.nominal_total_return,
            ex_distribution: r.ex_distribution_return(),
            cash: vec![r.distribution_yield, r.capital_gain_distribution_yield],
            usable: true,
        })
        .collect())
}

fn income_rows(history: &[IncomeFundMonth]) -> Vec<MonthlyFund> {
    history
        .iter()
        .map(|r| MonthlyFund {
            month: r.month,
            total: r.nominal_total_return,
            ex_distribution: r.ex_distribution_return,
            cash: vec![r.distribution_yield],
            usable: !r.initialization_period,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Sampler, SimView};
    use domain::time::{Date, TimeRange, Timestamp};

    fn income_prefix_fixture() -> (Vec<FundMonth>, Vec<IncomeFundMonth>) {
        let observed = [2, 3]
            .map(|m| FundMonth {
                month: month(m),
                nominal_total_return: -0.04,
                distribution_yield: 0.02,
                capital_gain_distribution_yield: 0.01,
                quoted_price_return: -0.07,
            })
            .to_vec();
        let proxy = (1..=3)
            .map(|m| IncomeFundMonth {
                month: month(m),
                nominal_total_return: 0.08,
                distribution_yield: 0.005,
                ex_distribution_return: 0.075,
                net_investment_income_yield: 0.005,
                economic_realized_gain_yield: 0.03,
                initialization_period: false,
            })
            .collect();
        (observed, proxy)
    }

    #[test]
    fn observed_income_prefix_preserves_both_cash_channels_and_shared_inflation_join() {
        let (observed, proxy) = income_prefix_fixture();
        let combined = deck()
            .with_observed_income_prefix(
                "TEST",
                &observed,
                &proxy,
                IncomePrefixCapital::NoCapitalDistributionsModeled,
            )
            .unwrap();
        let expected = deck()
            .with_observed_fund(
                "TEST",
                &[
                    FundMonth {
                        month: month(1),
                        nominal_total_return: 0.08,
                        distribution_yield: 0.005,
                        capital_gain_distribution_yield: 0.,
                        quoted_price_return: 0.075,
                    },
                    observed[0],
                    observed[1],
                ],
            )
            .unwrap();
        let columns = |d: &DatedMarket| {
            d.columns()
                .iter()
                .map(|c| {
                    let Column::Sampled { symbol, series } = c else {
                        unreachable!()
                    };
                    (symbol.clone(), series.clone())
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(columns(&combined), columns(&expected));
        assert_eq!(combined.calendar(), deck().calendar());
        assert_ne!(
            combined.receipt().observations_sha256,
            expected.receipt().observations_sha256
        );
        assert!(!combined.receipt().tax_character_validated);
        // Windowing must not move the splice or draw a separate fund history.
        let observed_only = deck()
            .window(month(2), month(3))
            .unwrap()
            .with_observed_income_prefix(
                "TEST",
                &observed,
                &proxy,
                IncomePrefixCapital::NoCapitalDistributionsModeled,
            )
            .unwrap();
        assert_eq!(
            columns(&observed_only),
            columns(&combined.window(month(2), month(3)).unwrap())
        );
    }

    #[test]
    fn observed_income_prefix_rejects_gaps_suffix_fill_and_initialization() {
        let (observed, proxy) = income_prefix_fixture();
        let build = |observed: &[FundMonth], proxy: &[IncomeFundMonth]| {
            deck().with_observed_income_prefix(
                "TEST",
                observed,
                proxy,
                IncomePrefixCapital::NoCapitalDistributionsModeled,
            )
        };
        assert!(build(&observed[..1], &proxy).is_err()); // proxy has missing suffix: never use it
        assert!(build(&[], &proxy).is_err());
        assert!(build(&observed, &[]).is_err());
        assert!(build(&observed, &proxy[1..]).is_err());
        let mut gap = observed.clone();
        gap[1].month = month(4);
        assert!(build(&gap, &proxy).is_err());
        let mut warmup = proxy.clone();
        warmup[0].initialization_period = true;
        assert!(build(&observed, &warmup).is_err());
        let mut invalid = observed.clone();
        invalid[0].capital_gain_distribution_yield = -0.01;
        assert!(build(&invalid, &proxy).is_err());
        let mut duplicate = proxy.clone();
        duplicate[1].month = month(1);
        assert!(build(&observed, &duplicate).is_err());
    }
    #[test]
    fn equity_proxy_uses_existing_inflation_join_and_retains_other_legs() {
        let build = || {
            DatedMarket::global(GlobalForecast::household())
                .unwrap()
                .window(month(1), month(3))
                .unwrap()
        };
        let rows = vec![
            ReinvestedMonth {
                month: month(1),
                nominal_total_return: 0.05,
            },
            ReinvestedMonth {
                month: month(2),
                nominal_total_return: -0.1,
            },
            ReinvestedMonth {
                month: month(3),
                nominal_total_return: 0.02,
            },
        ];
        let ordinary = build().with_reinvested_months("CHECK", &rows).unwrap();
        let proxy = build()
            .with_equity_proxy("Synthetic global equity", &rows)
            .unwrap();
        let series = |d: &DatedMarket, name: &str| {
            d.columns
                .iter()
                .find_map(|c| match c {
                    Column::Sampled { symbol, series } if symbol.as_str() == name => {
                        Some(series.clone())
                    }
                    _ => None,
                })
                .unwrap()
        };
        assert_eq!(
            series(&proxy, "SYNTH_STOCKS"),
            series(&ordinary, "FUND_CHECK_RETURN")
        );
        let base = build();
        assert_eq!(proxy.calendar, base.calendar);
        assert_eq!(proxy.columns.len(), base.columns.len());
        for col in &base.columns {
            let Column::Sampled {
                symbol,
                series: original,
            } = col
            else {
                unreachable!()
            };
            if symbol.as_str() != "SYNTH_STOCKS" {
                assert_eq!(series(&proxy, symbol.as_str()), *original);
            }
        }
        assert!(proxy.funds.is_empty());
        let receipt = proxy.receipt();
        assert_eq!(
            receipt.equity_proxy.as_ref().unwrap().dividend_assumption,
            "retain_base_dividend_and_withholding_legs"
        );
        assert_ne!(
            receipt.observations_sha256,
            base.receipt().observations_sha256
        );
        assert_ne!(
            receipt.observations_sha256,
            build()
                .with_equity_proxy("Different declared proxy", &rows)
                .unwrap()
                .receipt()
                .observations_sha256
        );
        assert_ne!(
            proxy
                .moments("SYNTH_STOCKS", "SYNTH_BONDS")
                .unwrap()
                .stock_monthly,
            base.moments("SYNTH_STOCKS", "SYNTH_BONDS")
                .unwrap()
                .stock_monthly
        );
        assert!(proxy.with_equity_proxy("Second proxy", &rows).is_err());
        assert!(build().with_equity_proxy("", &rows).is_err());
        assert!(
            build()
                .with_equity_proxy("Missing month", &rows[1..])
                .is_err()
        );
        let mut invalid = rows;
        invalid[0].nominal_total_return = -1.;
        assert!(build().with_equity_proxy("Invalid", &invalid).is_err());
    }
    fn month(m: u32) -> YearMonth {
        YearMonth::new(2020, m).unwrap()
    }
    fn column(name: &str, values: &[f64]) -> Column {
        Column::Sampled {
            symbol: Symbol::new(name),
            series: values
                .iter()
                .map(|v| ReturnRate::new(Decimal::from_f64_retain(*v).unwrap()))
                .collect(),
        }
    }
    fn deck() -> DatedMarket {
        DatedMarket::new(
            (1..=3).map(month).collect(),
            vec![
                column("SYNTH_STOCKS", &[0.1, 0.2, 0.3]),
                column(crate::inflation::US_CONTRACT, &[0., 0.1, -0.1]),
            ],
        )
        .unwrap()
    }
    fn history() -> Vec<LadderMonth> {
        [0.02, -0.08, 0.05]
            .into_iter()
            .enumerate()
            .map(|(i, r)| LadderMonth {
                month: month(i as u32 + 1),
                nominal_total_return: r,
                ex_distribution_return: r - 0.005,
                distribution_yield: 0.005,
                gross_coupon_yield: 0.005,
                expense_yield: 0.,
                initialization_period: false,
                accrual: None,
            })
            .collect()
    }
    #[test]
    fn all_asset_and_income_legs_share_the_core_indices_even_across_block_seams() {
        let rows = history();
        let income = rows
            .iter()
            .enumerate()
            .map(|(i, r)| IncomeFundMonth {
                month: r.month,
                nominal_total_return: r.nominal_total_return,
                distribution_yield: 0.001 * (i + 1) as f64,
                ex_distribution_return: r.nominal_total_return - 0.001 * (i + 1) as f64,
                net_investment_income_yield: 0.001 * (i + 1) as f64,
                economic_realized_gain_yield: 0.,
                initialization_period: false,
            })
            .collect::<Vec<_>>();
        let market = deck()
            .with_ladder("VGSH_PROXY", &rows)
            .unwrap()
            .with_income_fund("INCOME_PROXY", &income)
            .unwrap()
            .with_reinvested_months(
                "RETAINED",
                &rows
                    .iter()
                    .map(|r| ReinvestedMonth {
                        month: r.month,
                        nominal_total_return: r.nominal_total_return,
                    })
                    .collect::<Vec<_>>(),
            )
            .unwrap();
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let mut config = crate::CanonicalChainConfig::production(start, None);
        config.market = crate::MarketSpec::Dated {
            deck: std::sync::Arc::new(market),
            block_size: 2,
        };
        config.id_prefix = "fund-alignment-test";
        let sampler = crate::canonical_v3_chain(config).unwrap().market;
        let log = events::EventLog::in_memory();
        let portfolio = crate::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::HouseholdSnapshot::empty();
        let tax = crate::TaxState::default();
        let horizon = TimeRange::new(start, 36);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        for seed in 0..8 {
            let indices = crate::block_bootstrap_indices(seed, 2, 0, 36, 3);
            let mut state = sampler.init_path(&view, seed);
            let mut counter = 0;
            for (t, index) in indices.iter().enumerate() {
                let ym = YearMonth::new(2026, 1).unwrap().add_months(t);
                let at = Timestamp::from_date(Date::from_ymd(ym.year(), ym.month(), 1).unwrap());
                let mut month = sampler.opening(&view, &mut state, at, seed, &mut counter);
                month.extend(sampler.sample(&view, &mut state, at, seed, &mut counter));
                let values: BTreeMap<_, _> = month
                    .iter()
                    .map(|e| {
                        let market::MarketEvent::ReturnsObserved { symbol, return_ } =
                            market::codec::decode(e).unwrap();
                        (
                            symbol.as_str().to_owned(),
                            return_.value().to_f64().unwrap(),
                        )
                    })
                    .collect();
                let i = *index as usize;
                let cpi = [0., 0.1, -0.1][i];
                assert!((values["SYNTH_STOCKS"] - [0.1, 0.2, 0.3][i]).abs() < 1e-12);
                assert!(
                    (values["FUND_VGSH_PROXY_RETURN"]
                        - ((1. + rows[i].nominal_total_return) / (1. + cpi) - 1.))
                        .abs()
                        < 1e-12
                );
                assert!(
                    (values["FUND_VGSH_PROXY_DISTRIBUTION"] - rows[i].distribution_fraction())
                        .abs()
                        < 1e-12
                );
                assert_eq!(
                    values["FUND_INCOME_PROXY_RETURN"],
                    values["FUND_VGSH_PROXY_RETURN"]
                );
                assert_eq!(
                    values["FUND_RETAINED_RETURN"],
                    values["FUND_VGSH_PROXY_RETURN"]
                );
                assert!(!values.contains_key("FUND_RETAINED_DISTRIBUTION"));
                assert!(
                    (values["FUND_INCOME_PROXY_DISTRIBUTION"]
                        - income[i].distribution_yield / (1. + income[i].nominal_total_return))
                        .abs()
                        < 1e-12
                );
            }
        }
    }
    #[test]
    fn declared_window_moves_all_columns_and_rejects_missing_or_initialization_rows() {
        let subset = deck()
            .window(month(2), month(3))
            .unwrap()
            .with_ladder("TEST", &history())
            .unwrap();
        assert_eq!(subset.calendar(), &[month(2), month(3)]);
        for column in subset.into_columns() {
            let Column::Sampled { series, .. } = column else {
                panic!()
            };
            assert_eq!(series.len(), 2);
        }
        assert!(deck().window(month(1), month(4)).is_err());
        assert!(deck().with_ladder("TEST", &history()[1..]).is_err());
        let mut rows = history();
        rows[0].initialization_period = true;
        assert!(deck().with_ladder("TEST", &rows).is_err());
        let mut rows = history();
        rows[0].distribution_yield = f64::NAN;
        assert!(deck().with_ladder("TEST", &rows).is_err());
        assert!(
            deck()
                .with_ladder("TEST", &history())
                .unwrap()
                .with_ladder("TEST", &history())
                .is_err()
        );
        let global = DatedMarket::global(GlobalForecast::household()).unwrap();
        assert!(!global.calendar().is_empty());
    }

    #[test]
    fn retained_returns_cannot_fill_history_gaps_or_claim_cash_details() {
        let mut rows = history()
            .into_iter()
            .map(|r| ReinvestedMonth {
                month: r.month,
                nominal_total_return: r.nominal_total_return,
            })
            .collect::<Vec<_>>();
        let complete = deck()
            .with_reinvested_months("TEST", &rows)
            .unwrap()
            .receipt();
        assert_eq!(
            complete.funds[0].history_kind,
            "reinvested_monthly_total_return"
        );
        assert!(complete.funds[0].cash_columns.is_empty());
        let missing = vec![rows[0], rows[2]];
        assert!(deck().with_reinvested_months("TEST", &missing).is_err());
        assert!(deck().with_reinvested_months("TEST", &rows[1..]).is_err());
        rows[0].nominal_total_return += 0.001;
        assert_ne!(
            complete.observations_sha256,
            deck()
                .with_reinvested_months("TEST", &rows)
                .unwrap()
                .receipt()
                .observations_sha256
        );
        for invalid in [-1., f64::NAN, f64::INFINITY] {
            rows[0].nominal_total_return = invalid;
            assert!(deck().with_reinvested_months("TEST", &rows).is_err());
        }
    }

    #[test]
    fn observed_cash_channels_forecasts_and_identity_use_the_same_window() {
        let rows: Vec<_> = history()
            .iter()
            .enumerate()
            .map(|(i, r)| FundMonth {
                month: r.month,
                nominal_total_return: r.nominal_total_return,
                distribution_yield: 0.004,
                capital_gain_distribution_yield: 0.001 * i as f64,
                quoted_price_return: r.nominal_total_return - 0.01,
            })
            .collect();
        let build = || deck().with_observed_fund("OBS", &rows).unwrap();
        let all = build();
        let clipped = build().window(month(2), month(3)).unwrap();
        let m = clipped.moments("SYNTH_STOCKS", "FUND_OBS_RETURN").unwrap();
        assert!((m.stock_monthly - 0.25).abs() < 1e-12);
        let expected = ((0.92 / 1.1 - 1.) + (1.05 / 0.9 - 1.)) / 2.;
        assert!((m.bond_monthly - expected).abs() < 1e-12);
        assert!(clipped.moments("SYNTH_STOCKS", "ABSENT").is_err());
        let get = |name: &str| -> Vec<f64> {
            clipped
                .columns()
                .iter()
                .find_map(|c| match c {
                    Column::Sampled { symbol, series } if symbol.as_str() == name => {
                        Some(series.iter().map(|x| x.value().to_f64().unwrap()).collect())
                    }
                    _ => None,
                })
                .unwrap()
        };
        assert!((get("FUND_OBS_DISTRIBUTION")[0] - 0.004 / 0.92).abs() < 1e-12);
        assert!((get("FUND_OBS_CAPITAL_GAIN_DISTRIBUTION")[0] - 0.001 / 0.92).abs() < 1e-12);
        let before = deck()
            .window(month(2), month(3))
            .unwrap()
            .with_observed_fund("OBS", &rows)
            .unwrap();
        assert_eq!(
            before.receipt().observations_sha256,
            clipped.receipt().observations_sha256
        );
        assert_ne!(
            all.receipt().observations_sha256,
            clipped.receipt().observations_sha256
        );
        // Same total returns but different cash character must bind differently.
        let mut changed = rows.clone();
        changed[1].distribution_yield -= 0.001;
        changed[1].capital_gain_distribution_yield += 0.001;
        let changed = deck().with_observed_fund("OBS", &changed).unwrap();
        assert_ne!(
            all.receipt().observations_sha256,
            changed.receipt().observations_sha256
        );
        assert!(!all.receipt().tax_character_validated);
        let mut invalid = rows.clone();
        invalid[0].capital_gain_distribution_yield = -0.01;
        assert!(deck().with_observed_fund("OBS", &invalid).is_err());
        assert!(deck().with_observed_fund("OBS", &rows[1..]).is_err());
    }
}

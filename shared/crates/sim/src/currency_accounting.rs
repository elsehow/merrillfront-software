//! The local-currency occurrence clock. It reads the already sampled month;
//! it never samples, uses a later row, or infers nominal FX from a legacy deck.
use cashflow::{
    YearMonth,
    accounting::{AccountingValuation, CashflowValuation},
};
use domain::{
    symbol::Symbol,
    time::{TimeRange, Timestamp},
};
use market::MarketProjection;
use rust_decimal::{Decimal, prelude::ToPrimitive};
use std::collections::BTreeMap;

pub type OccurrencePrices = BTreeMap<YearMonth, CashflowValuation>;

pub(crate) mod archive;

/// Explicit forward assumptions for the supported nominal currency contract.
/// Inflation forecasts are annual effective rates, not future sampled draws.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CurrencyPolicy {
    pub initial_cad_to_usd: f64,
    pub expected_us_inflation_annual: f64,
    pub expected_ca_inflation_annual: f64,
}
impl CurrencyPolicy {
    /// Forward planning approximation from the same eligible historical months
    /// that supply observed-opening currency changes (excluding the first row). This is an unconditional
    /// monthly arithmetic mean, compounded to an annual effective rate, not a
    /// sampled future or a valuation-conditioned inflation forecast.
    pub fn from_shared_calendar(
        initial_cad_to_usd: f64,
        columns: &[crate::Column],
    ) -> Result<Self, &'static str> {
        let columns = crate::market_forecast::opening_columns(columns)?;
        let series = |name: &str| {
            columns
                .iter()
                .find_map(|column| match column {
                    crate::Column::Sampled { symbol, series } if symbol.as_str() == name => {
                        Some(series)
                    }
                    _ => None,
                })
                .ok_or("missing shared currency forecast column")
        };
        let us = series(crate::inflation::US_CONTRACT)?;
        let ca = series(crate::inflation::CA_CONTRACT)?;
        let fx = series("SYNTH_CADUSD")?;
        if us.is_empty() || ca.len() != us.len() || fx.len() != us.len() {
            return Err("unaligned shared currency forecast calendar");
        }
        let annual = |values: &[domain::rate::ReturnRate]| -> Result<f64, &'static str> {
            let mut total = 0.;
            for value in values {
                let value = value
                    .value()
                    .to_f64()
                    .ok_or("invalid inflation forecast input")?;
                if !value.is_finite() || value <= -1. {
                    return Err("invalid inflation forecast input");
                }
                total += value;
            }
            Ok((1. + total / values.len() as f64).powi(12) - 1.)
        };
        let policy = Self {
            initial_cad_to_usd,
            expected_us_inflation_annual: annual(us)?,
            expected_ca_inflation_annual: annual(ca)?,
        };
        if !policy.valid() {
            return Err("invalid currency forecast policy");
        }
        Ok(policy)
    }
    pub fn valid(self) -> bool {
        self.initial_cad_to_usd.is_finite()
            && self.initial_cad_to_usd > 0.
            && [
                self.expected_us_inflation_annual,
                self.expected_ca_inflation_annual,
            ]
            .iter()
            .all(|v| v.is_finite() && *v > -1.)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CurrencyPath {
    pub policy: CurrencyPolicy,
    /// Opening occurrences only. Closing prices remain in the source history;
    /// future assumptions are never exported as actual observations.
    pub observed: OccurrencePrices,
    pub closing_ca: BTreeMap<YearMonth, Decimal>,
}

pub(crate) struct CurrencyClock {
    pub path: CurrencyPath,
    pub forecast: OccurrencePrices,
    ca_level: f64,
}
impl CurrencyClock {
    pub fn new(policy: CurrencyPolicy, horizon: &TimeRange) -> Self {
        assert!(policy.valid(), "invalid currency policy");
        let mut clock = Self {
            path: CurrencyPath {
                policy,
                observed: BTreeMap::new(),
                closing_ca: BTreeMap::new(),
            },
            forecast: BTreeMap::new(),
            ca_level: 1.,
        };
        clock.extend(
            YearMonth::from_date(horizon.start_at.date()),
            horizon,
            1.,
            1.,
            decimal(policy.initial_cad_to_usd),
        );
        clock
    }
    /// Month `t` opens: from it on, the forecast values months at the level
    /// the exchange rate opened at, at the opening US price level `us_open`
    /// and the Canadian one the clock holds. `observe` then records the same
    /// opening occurrence, so a decision made before the month's draws reads
    /// the prices the month is valued at.
    pub fn open(
        &mut self,
        market: &MarketProjection,
        t: Timestamp,
        horizon: &TimeRange,
        us_open: f64,
    ) {
        let symbol = Symbol::new("SYNTH_CADUSD");
        if market.latest_at(&symbol) != Some(t) {
            return;
        }
        let level = market.latest(&symbol).expect("an observed level").value();
        if level <= Decimal::ZERO {
            return;
        }
        let ca = self.ca_level;
        self.extend(
            YearMonth::from_date(t.date()),
            horizon,
            us_open,
            ca,
            Decimal::ONE / level,
        );
    }
    pub fn observe(
        &mut self,
        market: &MarketProjection,
        t: Timestamp,
        horizon: &TimeRange,
        us_open: f64,
        us_close: f64,
    ) -> Result<(), &'static str> {
        let read = |name: &str| {
            let symbol = Symbol::new(name);
            if market.latest_at(&symbol) != Some(t) {
                return Err("missing current nominal currency observation");
            }
            market
                .latest(&symbol)
                .map(|r| r.value())
                .ok_or("missing nominal currency leg")
        };
        let ca_inflation = read(crate::inflation::CA_CONTRACT)?
            .to_f64()
            .ok_or("invalid CA inflation")?;
        let us_inflation = read(crate::inflation::US_CONTRACT)?
            .to_f64()
            .ok_or("invalid US inflation")?;
        if [ca_inflation, us_inflation]
            .iter()
            .any(|p| !p.is_finite() || *p <= -1.)
        {
            return Err("invalid currency inflation");
        }
        if !us_open.is_finite()
            || us_open <= 0.
            || !us_close.is_finite()
            || us_close <= 0.
            || us_close != us_open * (1. + us_inflation)
        {
            return Err("USD currency clock differs from runner");
        }
        let level = read("SYNTH_CADUSD")?;
        if level <= Decimal::ZERO {
            return Err("nonpositive nominal FX");
        }
        let fx = Decimal::ONE / level;
        let month = YearMonth::from_date(t.date());
        let expected = self.path.observed.last_key_value().map_or(
            YearMonth::from_date(horizon.start_at.date()),
            |(prior, _)| prior.add_months(1),
        );
        if month != expected {
            return Err("nonconsecutive currency observation");
        }
        let price = occurrence(us_open, self.ca_level, fx);
        self.path.observed.insert(month, price);
        let ca_close = crate::inflation::advance_price_level(&mut self.ca_level, ca_inflation);
        self.path.closing_ca.insert(month, ca_close);
        self.forecast.clone_from(&self.path.observed);
        self.extend(month.add_months(1), horizon, us_close, self.ca_level, fx);
        Ok(())
    }
    fn extend(
        &mut self,
        start: YearMonth,
        horizon: &TimeRange,
        mut us: f64,
        mut ca: f64,
        fx: Decimal,
    ) {
        let end =
            YearMonth::from_date(horizon.start_at.date()).add_months(horizon.len_months as usize);
        let us_growth = (1. + self.path.policy.expected_us_inflation_annual).powf(1. / 12.);
        let ca_growth = (1. + self.path.policy.expected_ca_inflation_annual).powf(1. / 12.);
        let mut month = start;
        while month <= end {
            self.forecast.insert(month, occurrence(us, ca, fx));
            us *= us_growth;
            ca *= ca_growth;
            month = month.add_months(1);
        }
    }
}
fn decimal(value: f64) -> Decimal {
    Decimal::from_f64_retain(value)
        .filter(|p| *p > Decimal::ZERO)
        .expect("positive representable currency price")
}
fn occurrence(us: f64, ca: f64, fx: Decimal) -> CashflowValuation {
    CashflowValuation::local_cad(
        AccountingValuation::new(decimal(us), fx).unwrap(),
        decimal(ca),
    )
    .unwrap()
}

impl CurrencyPath {
    /// Rebuild occurrence prices from completed source observations, never the
    /// live cached map. Used by independent nominal accounting reconciliation.
    pub fn replay(
        log: &events::EventLog,
        usd_closing: &BTreeMap<YearMonth, Decimal>,
        policy: CurrencyPolicy,
    ) -> Result<Self, &'static str> {
        if !policy.valid() || usd_closing.is_empty() {
            return Err("invalid currency replay policy/history");
        }
        let mut rows: BTreeMap<YearMonth, Vec<&events::EventEnvelope>> = BTreeMap::new();
        for env in log
            .iter()
            .filter(|e| e.variant == "MarketEvent::ReturnsObserved")
        {
            let month = YearMonth::from_date(env.occurred_at.date());
            if usd_closing.contains_key(&month) {
                rows.entry(month).or_default().push(env);
            }
        }
        let first = *usd_closing.first_key_value().unwrap().0;
        let start = rows
            .get(&first)
            .and_then(|r| r.iter().map(|e| e.occurred_at).min())
            .ok_or("missing opening currency observations")?;
        let horizon = TimeRange::new(start, usd_closing.len() as u32);
        let mut clock = CurrencyClock::new(policy, &horizon);
        let mut market = market::MarketState::empty();
        let mut opening = 1.;
        for (month, closing) in usd_closing {
            let events = rows
                .get(month)
                .ok_or("missing currency observation month")?;
            for event in events {
                market.fold(event);
            }
            let t = market
                .projection
                .latest_at(&Symbol::new(crate::inflation::US_CONTRACT))
                .filter(|t| YearMonth::from_date(t.date()) == *month)
                .ok_or("missing current US currency observation")?;
            // Rebuild the native f64 accumulator from the original observations.
            // Round-tripping each saved Decimal through f64 would introduce a
            // second rounding path and can diverge by an ULP after many months.
            let rate = market
                .projection
                .latest(&Symbol::new(crate::inflation::US_CONTRACT))
                .and_then(|r| r.value().to_f64())
                .filter(|r| r.is_finite() && *r > -1.)
                .ok_or("invalid US inflation observation")?;
            let mut rebuilt_close = opening;
            let rebuilt_decimal = crate::inflation::advance_price_level(&mut rebuilt_close, rate);
            if rebuilt_decimal != *closing {
                return Err("USD closing history differs from source observations");
            }
            clock.observe(&market.projection, t, &horizon, opening, rebuilt_close)?;
            opening = rebuilt_close;
        }
        Ok(clock.path)
    }
}

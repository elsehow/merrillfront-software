//! Runner-owned currency clocks; ordered pairs let restoration reject duplicate
//! month keys. No monetary conversion or forecast formula lives here.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Archive {
    policy: CurrencyPolicy,
    observed: Vec<(YearMonth, CashflowValuation)>,
    closing_ca: Vec<(YearMonth, Decimal)>,
    forecast: Vec<(YearMonth, CashflowValuation)>,
    ca_level: f64,
}
fn pairs<V: Copy>(map: &BTreeMap<YearMonth, V>) -> Vec<(YearMonth, V)> {
    map.iter().map(|(k, v)| (*k, *v)).collect()
}
fn map<V: Copy>(pairs: &[(YearMonth, V)]) -> Result<BTreeMap<YearMonth, V>, &'static str> {
    let result: BTreeMap<_, _> = pairs.iter().copied().collect();
    (result.len() == pairs.len())
        .then_some(result)
        .ok_or("duplicate currency checkpoint month")
}
impl CurrencyClock {
    pub(crate) fn archive(&self) -> Archive {
        Archive {
            policy: self.path.policy,
            observed: pairs(&self.path.observed),
            closing_ca: pairs(&self.path.closing_ca),
            forecast: pairs(&self.forecast),
            ca_level: self.ca_level,
        }
    }
}
impl Archive {
    pub(crate) fn restore(
        &self,
        policy: CurrencyPolicy,
        completed: usize,
        horizon: &TimeRange,
        us_close: f64,
    ) -> Result<CurrencyClock, &'static str> {
        if self.policy != policy
            || !policy.valid()
            || !self.ca_level.is_finite()
            || self.ca_level <= 0.
        {
            return Err("invalid currency checkpoint policy or price");
        }
        let observed = map(&self.observed)?;
        let closing_ca = map(&self.closing_ca)?;
        if observed.len() != completed
            || closing_ca.len() != completed
            || closing_ca.values().any(|p| *p <= Decimal::ZERO)
        {
            return Err("currency checkpoint boundary differs");
        }
        let first = YearMonth::from_date(horizon.start_at.date());
        for (i, month) in observed.keys().enumerate() {
            if *month != first.add_months(i) || !closing_ca.contains_key(month) {
                return Err("currency checkpoint calendar differs");
            }
        }
        let expected_ca = closing_ca
            .last_key_value()
            .map_or(Decimal::ONE, |(_, v)| *v);
        if decimal(self.ca_level) != expected_ca {
            return Err("currency checkpoint closing level differs");
        }
        let forecast = map(&self.forecast)?;
        let mut clock = CurrencyClock {
            path: CurrencyPath {
                policy,
                observed,
                closing_ca,
            },
            forecast: BTreeMap::new(),
            ca_level: self.ca_level,
        };
        clock.forecast.clone_from(&clock.path.observed);
        let fx = clock.path.observed.last_key_value().map_or_else(
            || decimal(policy.initial_cad_to_usd),
            |(_, p)| p.cad_to_usd(),
        );
        clock.extend(
            first.add_months(completed),
            horizon,
            us_close,
            self.ca_level,
            fx,
        );
        if clock.forecast != forecast {
            return Err("currency checkpoint forecast differs from retained observations");
        }
        Ok(clock)
    }
}

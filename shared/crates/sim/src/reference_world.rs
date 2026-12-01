//! A deterministic planning control, not an expected Monte Carlo outcome.
//! Composite equity/dividend legs are averaged AFTER historical composition.
//! FX stays at the adopted nominal quote; inflation uses the bound forecasts.
//! Bill distributions are recomputed from that control month's real return and
//! inflation using the same decomposition as the sampled deck. Scored worlds
//! still use the unchanged joint block bootstrap. No study seed is read here.
use crate::{
    BlockBootstrapSampler, Column,
    currency_accounting::CurrencyPolicy,
    dated_market::{DatedMarket, DeckReceipt, FundLeg},
    market_forecast::GlobalForecast,
};
use domain::{rate::ReturnRate, symbol::Symbol, time::Timestamp};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use std::collections::BTreeMap;

#[derive(Clone, Debug, serde::Serialize)]
pub struct Control {
    kind: &'static str,
    market: GlobalForecast,
    historical_months: usize,
    historical_calendar: &'static str,
    monthly: BTreeMap<String, f64>,
    hazards: &'static str,
    security_relative_gross: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    dated_deck: Option<DeckReceipt>,
    #[serde(skip_serializing_if = "Option::is_none")]
    fund_cash_rule: Option<&'static str>,
}
impl Control {
    pub fn new(market: GlobalForecast, currency: CurrencyPolicy) -> Result<Self, &'static str> {
        Self::from_columns(market, currency, &market.columns())
    }
    /// Same deterministic policy reference, built from the exact window and
    /// fund observations used by the shared sampler. Fund cash is independent
    /// of price gain: preserve mean real cash per opening dollar, then express
    /// it as a fraction of the control's cum-distribution value. Averaging
    /// fractions alone would lose their covariance with returns.
    /// This assembles market legs, not fund/account or tax-character admission.
    pub fn from_dated(deck: &DatedMarket, currency: CurrencyPolicy) -> Result<Self, &'static str> {
        let market = deck
            .origin()
            .ok_or("dated control requires a declared native base market")?;
        let mut control = Self::build(market, currency, deck.columns(), deck.funds())?;
        control.dated_deck = Some(deck.receipt());
        control.fund_cash_rule = Some("mean_real_cash_per_opening_dollar_over_control_real_gross");
        Ok(control)
    }
    fn from_columns(
        market: GlobalForecast,
        currency: CurrencyPolicy,
        columns: &[Column],
    ) -> Result<Self, &'static str> {
        Self::build(market, currency, columns, &[])
    }
    fn build(
        market: GlobalForecast,
        currency: CurrencyPolicy,
        columns: &[Column],
        funds: &[FundLeg],
    ) -> Result<Self, &'static str> {
        if !currency.valid()
            || market.safe_asset != crate::global_developed::GlobalSafeAsset::NominalBill
        {
            return Err(
                "accounted control requires a valid currency forecast and nominal bill decomposition",
            );
        }
        let columns = crate::market_forecast::opening_columns(columns)?;
        let columns = columns.as_slice();
        let mut n = None;
        let mut means = BTreeMap::new();
        for column in columns {
            let Column::Sampled { symbol, series } = column else {
                return Err("reference control needs an explicit rule for derived market columns");
            };
            if series.is_empty() || n.is_some_and(|n| n != series.len()) {
                return Err("reference control market calendar is incomplete");
            }
            n = Some(series.len());
            // The original country weights/returns are not independently
            // averaged and recombined: the deck already composed each month.
            if symbol.as_str().starts_with("GBL_") {
                continue;
            }
            let mut sum = 0.;
            for r in series {
                let value = r
                    .value()
                    .to_f64()
                    .filter(|v| v.is_finite())
                    .ok_or("invalid control input")?;
                sum += value;
            }
            if means
                .insert(symbol.as_str().to_owned(), sum / series.len() as f64)
                .is_some()
            {
                return Err("duplicate reference market column");
            }
        }
        let required = [
            "SYNTH_STOCKS",
            "SYNTH_BONDS",
            "SYNTH_CADUSD",
            "SYNTH_CA_RATE",
            crate::inflation::US_CONTRACT,
            crate::inflation::CA_CONTRACT,
            crate::global_developed::CA_NOMINAL_GOVERNMENT_RATE,
            "SYNTH_BOND_INTEREST",
            crate::global_developed::BILL_NOMINAL_PRICE,
            "SYNTH_DIV_US_QUAL",
            "SYNTH_DIV_CA_ELIG",
            "SYNTH_DIV_FGN_QUAL",
            "SYNTH_DIV_FGN_ORD",
            "SYNTH_DIV_WHT_QUAL",
            "SYNTH_DIV_WHT_ORD",
        ];
        for name in required {
            if !means.contains_key(name) {
                return Err("reference control lacks a required accounting leg");
            }
        }
        for name in means.keys() {
            if !(required.contains(&name.as_str())
                || funds
                    .iter()
                    .any(|fund| fund.return_column == *name || fund.cash_columns.contains(name))
                || market.housing_calendar
                    && ["SYNTH_HOUSE_CAPGAIN", "SYNTH_HOUSE_YIELD"].contains(&name.as_str()))
            {
                return Err("reference control needs an explicit rule for this market column");
            }
        }
        if market.housing_calendar
            && ["SYNTH_HOUSE_CAPGAIN", "SYNTH_HOUSE_YIELD"]
                .iter()
                .any(|k| !means.contains_key(*k))
        {
            return Err("reference control lacks its housing calendar");
        }
        let us_inflation = (1. + currency.expected_us_inflation_annual).powf(1. / 12.) - 1.;
        let ca_inflation = (1. + currency.expected_ca_inflation_annual).powf(1. / 12.) - 1.;
        means.insert(crate::inflation::US_CONTRACT.into(), us_inflation);
        means.insert(crate::inflation::CA_CONTRACT.into(), ca_inflation);
        means.insert("SYNTH_CADUSD".into(), 1. / currency.initial_cad_to_usd);
        means.insert(
            "SYNTH_BOND_INTEREST".into(),
            crate::global_developed::bill_distribution_fraction(means["SYNTH_BONDS"], us_inflation)
                .ok_or("invalid control bill return")?,
        );
        means.insert(
            crate::global_developed::BILL_NOMINAL_PRICE.into(),
            crate::global_developed::bill_nominal_price_return(means["SYNTH_BONDS"], us_inflation)
                .ok_or("invalid control bill price")?,
        );
        let series = |name: &str| {
            columns
                .iter()
                .find_map(|c| match c {
                    Column::Sampled { symbol, series } if symbol.as_str() == name => Some(series),
                    _ => None,
                })
                .ok_or("missing declared fund accounting leg")
        };
        for fund in funds {
            let returns = series(&fund.return_column)?;
            let gross = 1. + means[&fund.return_column];
            let mut cash_fraction = 0.;
            for name in &fund.cash_columns {
                let cash = series(name)?;
                let mut total = 0.;
                for (r, d) in returns.iter().zip(cash) {
                    let r = r.value().to_f64().ok_or("invalid fund return")?;
                    let d = d.value().to_f64().ok_or("invalid fund cash fraction")?;
                    if !r.is_finite() || r <= -1. || !d.is_finite() || !(0. ..1.).contains(&d) {
                        return Err("invalid fund cash decomposition");
                    }
                    total += (1. + r) * d;
                }
                let fraction = total / returns.len() as f64 / gross;
                if !fraction.is_finite() || !(0. ..1.).contains(&fraction) {
                    return Err("invalid control fund cash fraction");
                }
                cash_fraction += fraction;
                means.insert(name.clone(), fraction);
            }
            if cash_fraction >= 1. {
                return Err("control fund has no remaining ex-distribution value");
            }
        }
        if means
            .values()
            .any(|v| !v.is_finite() || *v <= -1. || Decimal::from_f64_retain(*v).is_none())
        {
            return Err("invalid reference control observation");
        }
        Ok(Self {
            kind: "native_accounted_deterministic_control_v1",
            market,
            historical_months: n.ok_or("empty reference calendar")?,
            historical_calendar: "observed-opening-fx-predecessor-available-months-v1",
            monthly: means,
            hazards: "no_mortality_income_disruption_or_forced_move",
            security_relative_gross: 1.,
            dated_deck: None,
            fund_cash_rule: None,
        })
    }
    pub fn sampler(&self, start: Timestamp) -> BlockBootstrapSampler {
        // A one-row deck has no stochastic choice: the runner's seed only
        // namespaces event identities. It is never a scoring/holdout seed.
        let columns = self
            .monthly
            .iter()
            .map(|(name, value)| Column::Sampled {
                symbol: Symbol::new(name),
                series: vec![ReturnRate::new(
                    Decimal::from_f64_retain(*value).expect("validated control value"),
                )],
            })
            .collect();
        BlockBootstrapSampler::from_columns(
            columns,
            1,
            0,
            start,
            events::SamplerId("native-accounted-control".into()),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn uses_composed_market_means_and_bound_currency_without_sampling() {
        let market = GlobalForecast::household();
        let columns = market.columns();
        let currency = CurrencyPolicy::from_shared_calendar(0.73, &columns).unwrap();
        let control = Control::new(market, currency).unwrap();
        let moments = market.opening_moments().unwrap();
        assert_eq!(control.monthly["SYNTH_STOCKS"], moments.stock_monthly);
        assert_eq!(control.monthly["SYNTH_BONDS"], moments.bond_monthly);
        assert_eq!(control.monthly["SYNTH_CADUSD"], 1. / 0.73);
        assert!(!control.monthly.keys().any(|k| k.starts_with("GBL_")));
        let interest = crate::global_developed::bill_distribution_fraction(
            moments.bond_monthly,
            control.monthly[crate::inflation::US_CONTRACT],
        )
        .unwrap();
        assert_eq!(control.monthly["SYNTH_BOND_INTEREST"], interest);
        let mut incomplete = market.columns();
        incomplete.pop();
        assert!(Control::from_columns(market, currency, &incomplete).is_err());
        let mut unknown = columns;
        unknown.push(Column::Sampled {
            symbol: Symbol::new("UNKNOWN_ASSET"),
            series: vec![ReturnRate::zero(); control.historical_months],
        });
        assert!(Control::from_columns(market, currency, &unknown).is_err());
        let mut out_of_range = currency;
        out_of_range.initial_cad_to_usd = 1e-40;
        assert!(Control::new(market, out_of_range).is_err());
        let encoded = serde_json::to_value(&control).unwrap();
        assert!(encoded.get("dated_deck").is_none());
        assert!(encoded.get("fund_cash_rule").is_none());
    }

    #[test]
    fn dated_reference_preserves_real_cash_not_the_average_fraction_or_price_gain() {
        use domain::YearMonth;
        use market::historical::fund_history::FundMonth;
        let start = YearMonth::new(2020, 1).unwrap();
        let end = start.next();
        let previous = YearMonth::new(2019, 12).unwrap();
        let history = [
            FundMonth {
                month: previous,
                nominal_total_return: 0.,
                distribution_yield: 0.,
                capital_gain_distribution_yield: 0.,
                quoted_price_return: 0.,
            },
            FundMonth {
                month: start,
                nominal_total_return: -0.2,
                distribution_yield: 0.01,
                capital_gain_distribution_yield: 0.,
                quoted_price_return: -0.21,
            },
            FundMonth {
                month: end,
                nominal_total_return: 0.2,
                distribution_yield: 0.03,
                capital_gain_distribution_yield: 0.02,
                quoted_price_return: 0.15,
            },
        ];
        let market = GlobalForecast::household();
        let deck = DatedMarket::global(market)
            .unwrap()
            .window(previous, end)
            .unwrap()
            .with_observed_fund("TEST", &history)
            .unwrap()
            .with_reinvested_months(
                "RETAINED",
                &history
                    .iter()
                    .map(|r| market::historical::fund_history::ReinvestedMonth {
                        month: r.month,
                        nominal_total_return: r.nominal_total_return,
                    })
                    .collect::<Vec<_>>(),
            )
            .unwrap();
        let currency = CurrencyPolicy::from_shared_calendar(0.73, deck.columns()).unwrap();
        let control = Control::from_dated(&deck, currency).unwrap();
        let columns = crate::market_forecast::opening_columns(deck.columns()).unwrap();
        let moments =
            crate::market_forecast::moments_for(&columns, "SYNTH_STOCKS", "FUND_TEST_RETURN")
                .unwrap();
        assert_eq!(control.monthly["SYNTH_STOCKS"], moments.stock_monthly);
        assert_eq!(control.monthly["FUND_TEST_RETURN"], moments.bond_monthly);
        assert_eq!(
            control.monthly["FUND_RETAINED_RETURN"],
            moments.bond_monthly
        );
        assert!(!control.monthly.contains_key("FUND_RETAINED_DISTRIBUTION"));
        assert!(
            control
                .dated_deck
                .as_ref()
                .unwrap()
                .funds
                .iter()
                .find(|f| f.return_column == "FUND_RETAINED_RETURN")
                .unwrap()
                .cash_columns
                .is_empty()
        );
        assert!((market.moments().unwrap().stock_monthly - moments.stock_monthly).abs() > 1e-8);
        let inflation = deck
            .columns()
            .iter()
            .find_map(|c| match c {
                Column::Sampled { symbol, series }
                    if symbol.as_str() == crate::inflation::US_CONTRACT =>
                {
                    Some(series)
                }
                _ => None,
            })
            .unwrap();
        for (name, nominal_cash) in [
            ("FUND_TEST_DISTRIBUTION", [0.01, 0.03]),
            ("FUND_TEST_CAPITAL_GAIN_DISTRIBUTION", [0., 0.02]),
        ] {
            let real_cash = nominal_cash
                .iter()
                .zip(&inflation[1..])
                .map(|(c, i)| c / (1. + i.value().to_f64().unwrap()))
                .sum::<f64>()
                / 2.;
            assert!(
                ((1. + moments.bond_monthly) * control.monthly[name] - real_cash).abs() < 1e-12
            );
        }
        let naive_fraction = (0.01 / 0.8 + 0.03 / 1.2) / 2.;
        assert!((control.monthly["FUND_TEST_DISTRIBUTION"] - naive_fraction).abs() > 1e-4);
        assert_eq!(
            control.dated_deck.as_ref().unwrap().observations_sha256,
            deck.receipt().observations_sha256
        );
        assert_eq!(control.historical_months, 2);
        // An unlabeled arbitrary deck cannot masquerade as the global model.
        let arbitrary = DatedMarket::new(deck.calendar().to_vec(), deck.into_columns()).unwrap();
        assert!(Control::from_dated(&arbitrary, currency).is_err());
    }
}

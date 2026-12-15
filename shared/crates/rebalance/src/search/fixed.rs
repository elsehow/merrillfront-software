use super::{Lot, Search};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Executable shares from the broker, with purchases valued at their marks.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct FixedBasket {
    sell_shares: BTreeMap<usize, f64>,
    buy_dollars: BTreeMap<String, f64>,
    consolidations: BTreeSet<usize>,
    #[serde(default)]
    pub(super) limit_ratios: BTreeMap<String, f64>,
}

pub(super) struct FixedDecisions {
    pub(super) sell: Vec<f64>,
    pub(super) harvest: Vec<f64>,
    pub(super) rebal: Vec<f64>,
    pub(super) consol: Vec<f64>,
    pub(super) buy: Vec<f64>,
}

impl FixedBasket {
    pub(super) fn decisions(&self, search: &Search) -> Result<FixedDecisions, String> {
        let mut shares = self.sell_shares.clone();
        for (&idx, qty) in &mut shares {
            let (_, source) = search
                .sources
                .get(&idx)
                .ok_or_else(|| format!("Fixed basket sells unknown source lot {idx}"))?;
            if !source.is_finite() || *source <= 0. || !qty.is_finite() || *qty <= 0. {
                return Err(format!(
                    "Invalid fixed basket quantity for source lot {idx}"
                ));
            }
            // Accommodate round-off in a sum of quantities from the broker.
            if (*qty - source).abs() <= 8. * f64::EPSILON * source {
                *qty = *source;
            }
            if *qty > *source || search.blocked_sales.contains(&idx) {
                return Err(format!(
                    "Fixed basket exceeds sale eligibility for source lot {idx}"
                ));
            }
        }

        if self
            .consolidations
            .iter()
            .any(|&i| i >= search.consolidations.len())
        {
            return Err("Fixed basket has an unknown consolidation".into());
        }
        let mut consol = vec![0.; search.consolidations.len()];
        for (i, candidate) in search.consolidations.iter().enumerate() {
            if !self.consolidations.contains(&i) {
                if candidate.required {
                    return Err("Fixed basket omits a required consolidation".into());
                }
                continue;
            }
            // Loss lots are mapped by the harvest variables below. Gain
            // lots are sold solely by the selected consolidation variable.
            for idx in
                candidate
                    .lots
                    .iter()
                    .map(|lot| Ok(lot.idx))
                    .chain(candidate.losses.iter().map(|&j| {
                        search
                            .stock
                            .get(j)
                            .map(|lot| lot.idx)
                            .ok_or("invalid loss index")
                    }))
            {
                let idx = idx?;
                if shares.get(&idx) != search.sources.get(&idx).map(|(_, qty)| qty)
                    || !shares.contains_key(&idx)
                {
                    return Err(format!(
                        "Fixed consolidation does not sell all of source lot {idx}"
                    ));
                }
            }
            for lot in &candidate.lots {
                shares.remove(&lot.idx);
            }
            consol[i] = 1.;
        }

        let mut whole_lots = |lots: &[Lot]| {
            lots.iter()
                .map(|lot| match shares.get(&lot.idx) {
                    Some(qty) if *qty == search.sources[&lot.idx].1 => {
                        shares.remove(&lot.idx);
                        1.
                    }
                    _ => 0.,
                })
                .collect::<Vec<_>>()
        };
        let sell = whole_lots(&search.etf);
        let harvest = whole_lots(&search.stock);
        let rebal = search
            .trims
            .iter()
            .map(|lot| {
                shares
                    .remove(&lot.idx)
                    .map_or(0., |qty| qty / search.sources[&lot.idx].1)
            })
            .collect();
        if let Some(idx) = shares.keys().next() {
            return Err(format!(
                "Fixed quantity for source lot {idx} has no eligible sale variable"
            ));
        }

        let mut dollars = self.buy_dollars.clone();
        if dollars
            .values()
            .any(|amount| !amount.is_finite() || *amount <= 0.)
        {
            return Err("Fixed basket has a nonpositive or nonfinite purchase".into());
        }
        let buy = search
            .buys
            .iter()
            .map(|candidate| dollars.remove(&candidate.symbol).unwrap_or_default())
            .collect();
        if let Some(symbol) = dollars.keys().next() {
            return Err(format!(
                "Fixed basket purchase of {symbol} is outside the eligible menu"
            ));
        }
        Ok(FixedDecisions {
            sell,
            harvest,
            rebal,
            consol,
            buy,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn lot(idx: usize, symbol: &str) -> serde_json::Value {
        json!({"idx": idx, "symbol": symbol, "mv": 100, "pnl": 0, "long": true,
            "restricted": false, "exposure": {}, "ca": 0, "fee": 0})
    }

    #[test]
    fn maps_fixed_quantities_to_overlapping_sale_routes() {
        let search = serde_json::from_value(json!({
            "etf": [lot(0, "FUND")],
            "stock": [lot(1, "STOCK")],
            "trims": [lot(0, "FUND"), lot(1, "STOCK"), lot(2, "STOCK")],
            "consolidations": [{
                "losses": [0], "lots": [lot(2, "STOCK")], "required": false,
                "unitemized_fees": 0, "short": 0, "long": 0
            }],
            "buys": [{"symbol": "NEW", "exposure": {}, "new": true}],
            "sources": {"0": ["FUND", 8], "1": ["STOCK", 10], "2": ["STOCK", 8.5]},
            "classes": [], "wealth": 300, "cash": 0, "band": 0, "floor": 0,
            "simplification": 10, "minimum_fee": 0, "buy_rate": 0, "buffer": 0, "cash_drag": 0,
            "rates": {"rate_st": 0, "rate_lt": 0, "cv_st": 0, "cv_lt": 0,
                "free_room": 0, "gain_deferral_credit": 0, "blended_gain_rate": 0},
            "factors": [], "seconds": 2
        }))
        .unwrap();
        let mut basket = FixedBasket {
            sell_shares: BTreeMap::from([(0, 3.), (1, 10.), (2, 8.5)]),
            buy_dollars: BTreeMap::from([("NEW".into(), 84.)]),
            consolidations: BTreeSet::from([0]),
            limit_ratios: BTreeMap::new(),
        };
        let fixed = basket.decisions(&search).unwrap();
        assert_eq!(fixed.sell, [0.]);
        assert_eq!(fixed.harvest, [1.]);
        assert_eq!(fixed.rebal, [0.375, 0., 0.]);
        assert_eq!(fixed.consol, [1.]);
        assert_eq!(fixed.buy, [84.]);

        basket.sell_shares.insert(2, 8.);
        assert!(basket.decisions(&search).is_err());
    }
}

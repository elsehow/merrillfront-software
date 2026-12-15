//! Apply the exposure matrix from tax_optimize in both search and fitting.
use crate::model::{Expr, Model};
use serde::Deserialize;
use std::collections::BTreeMap;

pub type Weights = BTreeMap<String, f64>;
pub type Amounts = BTreeMap<String, Expr>;

#[derive(Deserialize)]
pub struct Company {
    pub band: f64,
    pub before: Weights,
    pub exposures: BTreeMap<String, Weights>,
    pub uncertainty: Option<Uncertainty>,
    pub wealth: f64,
    pub risk: f64,
}

#[derive(Deserialize)]
pub struct Uncertainty {
    actual: f64,
    target: f64,
    maximum: f64,
    weights: Weights,
}

pub enum Stage {
    Search,
    Fit,
    AtMarks,
}

impl Company {
    pub fn apply(&self, m: &mut Model, deltas: &Amounts, stage: Stage) -> Result<Expr, String> {
        let band = self.band
            * if matches!(stage, Stage::Search) {
                0.99
            } else {
                1.
            };
        if band < 0. || self.wealth <= 0. || self.risk < 0. {
            return Err("invalid company model".into());
        }
        let mut rows: Amounts = self
            .before
            .iter()
            .map(|(k, v)| (k.clone(), Expr::constant(*v)))
            .collect();
        let mut actual = Expr::default();
        for (symbol, delta) in deltas {
            let weights = self
                .exposures
                .get(symbol)
                .ok_or_else(|| format!("missing exposure for {symbol}"))?;
            let net = m.bind(delta);
            for (name, w) in weights {
                rows.entry(name.clone()).or_default().add(&net, *w)
            }
            if let Some(u) = &self.uncertainty {
                actual.add(&net, *u.weights.get(symbol).unwrap_or(&0.));
            }
        }
        let mut lower = -band;
        if let Some(u) = &self.uncertainty {
            actual = m.bind(&actual.plus(u.actual));
            lower += u.target;
            if u.target > band {
                return Err("infeasible unidentified benchmark weight".into());
            }
            m.constrain(&actual, Some(0.), Some(band.min(u.maximum)));
        }
        let mut cost = Expr::default();
        for row in rows.into_values() {
            let (lo, hi) = m.bounds(&row);
            if lo < lower {
                m.constrain(&row, Some(lower), None)
            }
            let mut upper = row.clone();
            upper.add(&actual, 1.);
            if m.bounds(&upper).1 > band {
                m.constrain(&upper, None, Some(band))
            }
            if matches!(stage, Stage::Fit) || self.risk == 0. {
                continue;
            }
            // Mandated piecewise company penalty. Drop only tangents
            // dominated by zero on the entire feasible interval.
            let (lo, hi) = (lo.max(lower), hi.min(band));
            let size = lo.abs().max(hi.abs());
            let first = 0.0001 * self.wealth;
            if size <= first / 2. {
                continue;
            }
            let price = m.var(0., self.risk * size * size, false);
            cost.add(&price, 1.);
            for k in 0..13 {
                let p = first * 2_f64.powi(k);
                for x in [-p, p] {
                    if x > 0. && hi <= x / 2. || x < 0. && lo >= x / 2. {
                        continue;
                    }
                    let mut cut = price.clone();
                    cut.add(&row, -2. * self.risk * x);
                    m.constrain(&cut, Some(-self.risk * x * x), None)
                }
            }
        }
        Ok(cost)
    }
}

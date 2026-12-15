//! Fit integer orders at conservative limit prices, preserving the best
//! class fit before breaking ties by intended purchase amounts.
use crate::{
    company::{Amounts, Company, Weights},
    model::{Expr, Model},
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Buy {
    symbol: String,
    mark: f64,
    limit: f64,
    desired: f64,
    exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fit {
    buys: Vec<Buy>,
    sales: Weights,
    base: Weights,
    anchor: Weights,
    #[serde(default)]
    limits: std::collections::BTreeMap<String, [f64; 2]>,
    equity_range: Option<[f64; 2]>,
    available: f64,
    floor: f64,
    minimum: f64,
    commission: f64,
    spread: f64,
    company: Option<Company>,
    seconds: f64,
}

fn distance(m: &mut Model, x: &Expr) -> Expr {
    let (a, b) = m.bounds(x);
    let y = m.dollars(0., a.abs().max(b.abs()));
    for sign in [-1., 1.] {
        let mut gap = y.clone();
        gap.add(x, sign);
        m.constrain(&gap, Some(0.), None)
    }
    y
}

impl Fit {
    pub fn run(self) -> Result<Value, String> {
        if self.available < 0.
            || self.buys.is_empty()
            || self.minimum < 0.
            || self.commission < 0.
            || self.spread < 0.
        {
            return Err("invalid buy budget or fees".into());
        }
        let mut m = Model::default();
        let mut cost = Expr::default();
        let mut lots = vec![];
        let mut deltas: Amounts = self
            .sales
            .into_iter()
            .map(|(s, x)| (s, Expr::constant(-x)))
            .collect();
        for b in &self.buys {
            if b.mark <= 0. || b.limit <= 0. || b.desired < 0. {
                return Err("invalid buy quote".into());
            }
            let max = (self.available / b.limit).floor();
            let qty = m.var(0., max, true);
            // A proposed ticker can round to zero shares. Charge its minimum
            // commission only when an order survives the fit.
            let fee = m.dollars(0., self.minimum.max(max * self.commission));
            if self.minimum > 0. {
                let active = m.var(0., 1., true);
                m.constrain(&qty.difference(&active.scaled(max)), None, Some(0.));
                m.constrain(&qty.difference(&active), Some(0.), None);
                m.constrain(
                    &fee.difference(&active.scaled(self.minimum)),
                    Some(0.),
                    None,
                );
            }
            m.constrain(
                &fee.difference(&qty.scaled(self.commission)),
                Some(0.),
                None,
            );
            cost.add(&qty, b.limit + self.spread * b.mark);
            cost.add(&fee, 1.);
            deltas
                .entry(b.symbol.clone())
                .or_default()
                .add(&qty, b.mark);
            lots.push(qty)
        }
        m.constrain(&cost, None, Some(self.available));
        if let Some(c) = self.company {
            c.apply(&mut m, &deltas, crate::company::Stage::Fit)?;
        }
        let mut errors = vec![];
        let mut primary = Expr::default();
        let mut equity = Expr::default();
        for (class, anchor) in self.anchor {
            let mut post = Expr::constant(*self.base.get(&class).ok_or("missing class")?);
            let mut tolerance = 0_f64;
            for (qty, b) in lots.iter().zip(&self.buys) {
                let amount = b.exposure.get(&class).unwrap_or(&0.) * b.mark;
                tolerance = tolerance.max(amount);
                post.add(qty, amount);
            }
            if class != "Bonds" && class != "Cash" {
                equity.add(&post, 1.);
            }
            let floor = if class == "Bonds" { self.floor } else { 0. };
            let mut lo = floor.max(anchor - tolerance);
            let mut hi = anchor + tolerance;
            if let Some([lower, upper]) = self.limits.get(&class) {
                lo = lo.max(*lower);
                hi = hi.min(*upper);
            }
            if lo > hi + 0.01 {
                return Err(format!("infeasible rounded {class} band"));
            }
            m.constrain(&post, Some(lo.min(hi)), Some(hi));
            let dev = post.plus(-anchor);
            primary.add(&distance(&mut m, &dev), 1.);
            errors.push(dev)
        }
        if let Some([lower, upper]) = self.equity_range {
            if lower > upper {
                return Err("invalid household equity range".into());
            }
            m.constrain(&equity, Some(lower), Some(upper));
        }
        let mut best = m.solve(&primary, self.seconds, 0.000001)?;
        let mut checks = vec![best.verification.clone()];
        if best.verification != "verified" {
            return Err("unresolved whole-share class fit".into());
        }
        let error = |values: &[f64]| errors.iter().map(|e| e.eval(values).abs()).sum::<f64>();
        let optimum = error(&best.values);
        if lots.len() > 1 {
            m.constrain(&primary, None, Some(optimum + 1e-6));
            let mut symbol = Expr::default();
            for (qty, b) in lots.iter().zip(&self.buys) {
                symbol.add(&distance(&mut m, &qty.scaled(b.mark).plus(-b.desired)), 1.);
            }
            best = m.solve(&symbol, self.seconds, 0.000001)?;
            if best.verification != "verified" || error(&best.values) > optimum + 0.001 {
                return Err("unresolved whole-share symbol fit".into());
            }
            checks.push(best.verification);
        }
        let shares: Vec<_> = lots.iter().map(|q| q.eval(&best.values) as u64).collect();
        Ok(json!({"shares":shares,"checks":checks,"class_error":optimum}))
    }
}

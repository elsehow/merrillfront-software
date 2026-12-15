//! Translate the shared tax arithmetic directly. A positive part with
//! uncertain sign needs one binary, with bounds taken from its operands.
use crate::model::{Expr, Model};
use rust_decimal::prelude::ToPrimitive;
use serde::Deserialize;
use std::collections::BTreeMap;
use tax::{
    arithmetic::Node,
    bridge::{Request, compile},
};

impl Expr {
    pub fn difference(&self, rhs: &Self) -> Self {
        let mut x = self.clone();
        x.add(rhs, -1.);
        x
    }
}

impl Model {
    pub fn equal(&mut self, a: &Expr, b: &Expr) {
        self.constrain(&a.difference(b), Some(0.), Some(0.));
    }
    pub fn dollars(&mut self, lo: f64, hi: f64) -> Expr {
        self.var(lo / 1000., hi / 1000., false).scaled(1000.)
    }
    pub fn bind(&mut self, x: &Expr) -> Expr {
        let (lo, hi) = self.bounds(x);
        if lo == hi {
            return Expr::constant(lo);
        }
        let y = self.dollars(lo, hi);
        self.equal(&y, x);
        y
    }
    pub fn positive(&mut self, x: &Expr) -> Expr {
        let (lo, hi) = self.bounds(x);
        if lo >= 0. {
            return x.clone();
        }
        if hi <= 0. {
            return Expr::default();
        }
        let sign = self.var(0., 1., true);
        let y = self.dollars(0., hi);
        self.constrain(&y.difference(x), Some(0.), None);
        self.constrain(&y.difference(&sign.scaled(hi)), None, Some(0.));
        self.constrain(
            &y.difference(x).difference(&sign.scaled(lo)),
            None,
            Some(-lo),
        );
        y
    }
}

type Map = BTreeMap<String, Expr>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Joint {
    annual: Request,
    valuation: Request,
    inputs: BTreeMap<String, f64>,
}

fn evaluate(
    m: &mut Model,
    program: &tax::arithmetic::Program,
    inputs: &Map,
) -> Result<Map, String> {
    let mut nodes: Vec<Expr> = Vec::new();
    for node in program.nodes.iter().cloned() {
        let expr = match node {
            Node::Constant { value } => Expr::constant(value.to_f64().ok_or("invalid constant")?),
            Node::Input { name } => inputs
                .get(&name)
                .ok_or_else(|| format!("missing tax input {name}"))?
                .clone(),
            Node::Add { a, b } => {
                let mut x = nodes[a].clone();
                x.add(&nodes[b], 1.);
                x
            }
            Node::Sub { a, b } => nodes[a].difference(&nodes[b]),
            Node::Scale { a, value } => nodes[a].scaled(value.to_f64().ok_or("invalid scale")?),
            Node::Divide { a, value } => {
                nodes[a].scaled(1. / value.to_f64().ok_or("invalid divisor")?)
            }
            Node::Positive { a } => m.positive(&nodes[a]),
        };
        nodes.push(expr);
    }
    Ok(program
        .outputs
        .iter()
        .map(|(key, i)| (key.clone(), nodes[*i].clone()))
        .collect())
}

impl Joint {
    pub fn cost(self, m: &mut Model, st: &Expr, lt: &Expr, ca: &Expr) -> Result<Expr, String> {
        if !matches!(self.annual, Request::Annual { .. })
            || !matches!(self.valuation, Request::Valuation { .. })
        {
            return Err("expected annual and valuation tax requests".into());
        }
        let mut inputs: Map = self
            .inputs
            .into_iter()
            .map(|(k, v)| (k, Expr::constant(v)))
            .collect();
        let mut pricing = Map::new();
        let (st, lt, ca) = (m.bind(st), m.bind(lt), m.bind(ca));
        let annual = compile(self.annual)?.program;
        for phase in ["before", "after"] {
            if phase == "after" {
                for (name, x) in [("st", &st), ("lt", &lt), ("ca_gain", &ca)] {
                    inputs
                        .get_mut(name)
                        .ok_or("missing annual gain")?
                        .add(x, 1.);
                }
            }
            let out = evaluate(m, &annual, &inputs)?;
            let mut bank = out["carryforward_st"].clone();
            bank.add(&out["carryforward_lt"], 1.);
            for (key, x) in [
                ("us_tax", &out["us_tax"]),
                ("ca_tax", &out["ca_tax_cad"]),
                ("us_bank", &bank),
                ("ca_bank", &out["ca_bank"]),
            ] {
                pricing.insert(format!("{key}_{phase}"), x.clone());
            }
        }
        let mut us = st;
        us.add(&lt, 1.);
        pricing.insert("us_gain".into(), us);
        pricing.insert("ca_gain".into(), ca);
        Ok(evaluate(m, &compile(self.valuation)?.program, &pricing)?["value"].clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tax::{
        income::{CaPolicy, UsPolicy},
        us::federal::FilingStatus,
    };

    // The full gate supplies the two native solvers. Fix the incomes with
    // equations after building the graph so the hinges cannot fold away.
    #[test]
    fn both_objective_directions_match_the_decimal_graph() {
        let annual = compile(Request::Annual {
            us: UsPolicy::load(FilingStatus::MarriedJoint, 2026).unwrap(),
            ca: CaPolicy::load(2026).unwrap(),
        })
        .unwrap()
        .program;
        for (st, lt, ca) in [
            (0, 0, 0),
            (-10000, 10000, -20000),
            (10000, -10000, 200000),
            (-500000, -100000, -500000),
            (100000, 0, 1000000),
            (0, 613700, 150000),
            (20000, -30000, 450000),
        ] {
            let mut m = Model::default();
            let mut inputs = Map::new();
            let mut decimal = BTreeMap::new();
            for (name, value) in [
                ("salary", 135000),
                ("distributions", 5000),
                ("qualified", 3000),
                ("st", st),
                ("lt", lt),
                ("ca_ordinary", 180000),
                ("ca_gain", ca),
                ("ca_bank", 2500),
            ] {
                let x = if matches!(name, "st" | "lt" | "ca_gain") {
                    let x = m.dollars(-1e6, 1e6);
                    m.equal(&x, &Expr::constant(value as f64));
                    x
                } else {
                    Expr::constant(value as f64)
                };
                inputs.insert(name.into(), x);
                decimal.insert(name.into(), value.into());
            }
            let expected = annual.evaluate(&decimal).unwrap();
            let out = evaluate(&mut m, &annual, &inputs).unwrap();
            let mut cost = out["us_tax"].clone();
            cost.add(&out["ca_tax_cad"], 1.);
            cost.add(&out["ca_bank"], 1.);
            cost.add(&out["carryforward_lt"], -0.2);
            for sign in [-1., 1.] {
                let result = m.solve(&cost.scaled(sign), 10., 0.001).unwrap();
                assert_eq!(result.verification, "verified");
                for (key, value) in &expected {
                    let error = out[key].eval(&result.values) - value.to_f64().unwrap();
                    assert!(error.abs() < 0.01, "{key} differed by {error}");
                }
            }
        }
    }
}

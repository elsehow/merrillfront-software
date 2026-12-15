//! Build the lot model once, including all sources of sell proceeds.
//! The search uses mark prices. A later fit spends cash at buy limits.
mod fixed;
use fixed::FixedBasket;

use crate::{
    company::{Amounts, Company, Weights},
    model::{Expr, Model},
    tax_graph::Joint,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
struct Lot {
    idx: usize,
    symbol: String,
    mv: f64,
    pnl: f64,
    long: bool,
    restricted: bool,
    exposure: Weights,
    ca: f64,
    fee: f64,
}

#[derive(Deserialize)]
struct Consolidation {
    losses: Vec<usize>,
    lots: Vec<Lot>,
    required: bool,
    unitemized_fees: f64,
    short: f64,
    long: f64,
}

#[derive(Deserialize)]
struct Buy {
    symbol: String,
    exposure: Weights,
    new: bool,
}

#[derive(Deserialize)]
struct Rates {
    rate_st: f64,
    rate_lt: f64,
    cv_st: f64,
    cv_lt: f64,
    free_room: f64,
    gain_deferral_credit: f64,
    blended_gain_rate: f64,
    cv_st_gross: Option<f64>,
    cv_lt_gross: Option<f64>,
}

#[derive(Deserialize)]
struct Allocation {
    name: String,
    held: f64,
    target: f64,
    forward: f64,
    anchor: Option<f64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Search {
    fixed: Option<FixedBasket>,
    #[serde(default)]
    skip_eligible_bound: bool,
    // Optional exploration interval for net US realization before commissions.
    // It restricts proposals only. The closing comparison covers the original menu.
    realization_range_usd: Option<[f64; 2]>,
    etf: Vec<Lot>,
    stock: Vec<Lot>,
    trims: Vec<Lot>,
    consolidations: Vec<Consolidation>,
    buys: Vec<Buy>,
    sources: BTreeMap<usize, (String, f64)>,
    classes: Vec<Allocation>,
    wealth: f64,
    cash: f64,
    band: f64,
    floor: f64,
    simplification: f64,
    minimum_fee: f64,
    buy_rate: f64,
    buffer: f64,
    cash_drag: f64,
    equity_range: Option<[f64; 2]>,
    #[serde(default)]
    blocked_sales: BTreeSet<usize>,
    rates: Rates,
    joint: Option<Joint>,
    company: Option<Company>,
    factors: Vec<Vec<f64>>,
    seconds: f64,
}

#[derive(Default)]
struct Trades {
    proceeds: Expr,
    purchases: Expr,
    fees: Expr,
    st: Expr,
    lt: Expr,
    ca: Expr,
    gains: Expr,
    losses: Expr,
    legacy: Expr,
    preference: Expr,
    funds: Amounts,
    classes: Amounts,
    fractions: BTreeMap<usize, Expr>,
    loss_sales: BTreeMap<String, Vec<Expr>>,
}

impl Trades {
    fn change(&mut self, symbol: &str, exposure: &Weights, x: &Expr, scale: f64) {
        self.funds
            .entry(symbol.to_owned())
            .or_default()
            .add(x, scale);
        for (c, w) in exposure {
            self.classes.entry(c.clone()).or_default().add(x, scale * w)
        }
    }
    fn sell(&mut self, lot: &Lot, x: &Expr, consolidating: bool, r: &Rates) {
        self.change(&lot.symbol, &lot.exposure, x, -lot.mv);
        self.fractions.entry(lot.idx).or_default().add(x, 1.);
        self.proceeds.add(x, lot.mv);
        self.fees.add(x, lot.fee);
        if lot.long { &mut self.lt } else { &mut self.st }.add(x, lot.pnl);
        self.ca.add(x, lot.ca);
        if consolidating {
            return;
        }
        if lot.pnl < 0. {
            self.loss_sales
                .entry(lot.symbol.clone())
                .or_default()
                .push(x.clone());
            self.losses.add(x, -lot.pnl);
            self.legacy
                .add(x, lot.pnl * if lot.long { r.cv_lt } else { r.cv_st });
        } else {
            self.gains.add(x, lot.pnl);
            let rate = if lot.long { r.rate_lt } else { r.rate_st };
            self.legacy
                .add(x, lot.pnl * (rate - r.gain_deferral_credit))
        }
    }

    fn quantities(&self, m: &mut Model, s: &Search) -> Result<(), String> {
        for x in self.fractions.values() {
            m.constrain(x, None, Some(1.))
        }
        if s.sources.is_empty() {
            return Ok(());
        }
        let mut active = BTreeSet::new();
        for idx in self.fractions.keys() {
            active.insert(&s.sources.get(idx).ok_or("missing source lot")?.0);
        }
        let trims: BTreeSet<_> = s.trims.iter().map(|l| l.idx).collect();
        let mut exits = BTreeMap::new();
        for (sym, qty) in s.sources.values() {
            if *qty <= 0. {
                return Err("nonpositive source lot".into());
            }
            if qty.fract() != 0. && active.contains(sym) {
                exits.entry(sym).or_insert_with(|| m.var(0., 1., true));
            }
        }
        for (idx, (sym, qty)) in &s.sources {
            let zero = Expr::default();
            let x = self.fractions.get(idx).unwrap_or(&zero);
            let exit = exits.get(sym).unwrap_or(&zero);
            if exits.contains_key(sym) {
                m.constrain(&x.difference(exit), Some(0.), None)
            }
            if self.fractions.contains_key(idx) && (trims.contains(idx) || qty.fract() != 0.) {
                let mut shares = m.var(0., qty.floor(), true);
                shares.add(exit, qty.fract());
                m.equal(&shares, &x.scaled(*qty))
            }
        }
        Ok(())
    }

    fn allocation(
        &self,
        m: &mut Model,
        s: &Search,
        limits: &mut BTreeMap<String, [f64; 2]>,
    ) -> Result<Vec<Expr>, String> {
        let mut equity = Expr::default();
        let mut dev = vec![];
        for c in &s.classes {
            let post = self
                .classes
                .get(&c.name)
                .cloned()
                .unwrap_or_default()
                .plus(c.held);
            let target = s.wealth * c.target;
            let mut lo = c
                .held
                .min(s.wealth * (c.target - s.band - (c.forward - c.target).max(0.)));
            let hi = c
                .held
                .max(s.wealth * (c.target + s.band + (c.target - c.forward).max(0.)));
            if s.etf
                .iter()
                .any(|l| l.exposure.get(&c.name).is_some_and(|x| *x > 0.))
            {
                lo = lo.max(c.held.min(target))
            }
            if c.name == "Bonds" {
                lo = lo.max(s.floor)
            } else if c.name != "Cash" {
                equity.add(&post, 1.)
            }
            if lo > hi || c.anchor.is_some_and(|v| v < lo - 1e-6 || v > hi + 1e-6) {
                return Err("infeasible allocation".into());
            }
            limits.insert(c.name.clone(), [lo, hi]);
            let y = m.dollars(
                c.anchor.unwrap_or(lo) - target,
                c.anchor.unwrap_or(hi) - target,
            );
            m.equal(&y, &post.plus(-target));
            dev.push(y);
        }
        if let Some([lower, upper]) = s.equity_range {
            if lower > upper {
                return Err("invalid household equity range".into());
            }
            m.constrain(&equity, Some(lower), Some(upper));
        }
        Ok(dev)
    }
}

impl Search {
    fn absorption_rate(&self) -> f64 {
        let r = &self.rates;
        let (mut st, mut lt) = (0., 0.);
        for lot in self.etf.iter().chain(&self.stock) {
            if lot.long {
                lt += lot.pnl.abs()
            } else {
                st += lot.pnl.abs()
            }
        }
        let a = r.cv_st_gross.unwrap_or(r.cv_st);
        let b = r.cv_lt_gross.unwrap_or(r.cv_lt);
        if st + lt > 0. {
            (st * a + lt * b) / (st + lt)
        } else {
            a
        }
    }

    pub fn run(mut self) -> Result<Value, String> {
        let fixed = self
            .fixed
            .as_ref()
            .map(|f| f.decisions(&self))
            .transpose()?;
        if fixed.is_some() {
            // A rounded basket can depart from the allocation anchor by a share.
            // Dropping the anchor altogether gives a superset for the lower bound.
            for c in &mut self.classes {
                c.anchor = None;
            }
        }
        let mut m = Model::default();
        let mut t = Trades::default();
        let r = &self.rates;
        let mut sale_vars = |lots: &[Lot], binary| {
            lots.iter()
                .map(|l| {
                    let blocked = l.restricted && l.pnl < 0.;
                    let x = m.var(0., if blocked { 0. } else { 1. }, binary);
                    t.sell(l, &x, false, r);
                    x
                })
                .collect::<Vec<_>>()
        };
        let sell = sale_vars(&self.etf, true);
        let harvest = sale_vars(&self.stock, true);
        let rebal = sale_vars(&self.trims, false);
        let mut consol = vec![];
        for c in &self.consolidations {
            let x = m.var(if c.required { 1. } else { 0. }, 1., true);
            for &i in &c.losses {
                m.constrain(
                    &x.difference(harvest.get(i).ok_or("invalid loss index")?),
                    None,
                    Some(0.),
                );
            }
            for l in &c.lots {
                t.sell(l, &x, true, r)
            }
            if c.unitemized_fees != 0. {
                if c.unitemized_fees < 0.
                    || self.joint.is_some()
                    || !self.sources.is_empty()
                    || !c.lots.is_empty()
                {
                    return Err("unitemized fees require a rates-only summary".into());
                }
                t.fees.add(&x, c.unitemized_fees);
            }
            let gains = c.short + c.long;
            t.gains.add(&x, gains);
            t.legacy.add(
                &x,
                c.short * r.rate_st + c.long * r.rate_lt - gains * r.gain_deferral_credit,
            );
            t.preference.add(&x, -self.simplification);
            consol.push(x)
        }
        // A household restriction follows the source lot through every kind
        // of sale, including a complete exit via consolidation.
        for idx in &self.blocked_sales {
            if !self.sources.contains_key(idx) {
                return Err("unknown restricted source lot".into());
            }
            if let Some(sold) = t.fractions.get(idx) {
                m.constrain(sold, None, Some(0.));
            }
        }
        t.quantities(&mut m, &self)?;
        if let Some([lo, hi]) = self.realization_range_usd {
            if lo > hi || self.sources.is_empty() {
                return Err("invalid realization interval or missing lot evidence".into());
            }
            if fixed.is_none() {
                let mut gain = t.lt.clone();
                gain.add(&t.st, 1.);
                m.constrain(&gain, Some(lo), Some(hi));
            }
        }
        let mut buy = vec![];
        let mut opens = vec![];
        let mut maximum = self.cash + m.bounds(&t.proceeds).1;
        if fixed.is_some() {
            // A positive cent-rounded buy limit is at least half the mark.
            maximum = 2. * (maximum + 0.01 * (self.sources.len() + self.buys.len()) as f64);
        }
        for b in &self.buys {
            let x = m.dollars(0., maximum);
            if let Some(losses) = t.loss_sales.get(&b.symbol) {
                let sold = m.var(0., 1., true);
                for l in losses {
                    m.constrain(&l.difference(&sold), None, Some(0.))
                }
                let mut spending = x.clone();
                spending.add(&sold, maximum);
                m.constrain(&spending, None, Some(maximum));
            }
            if b.new && self.simplification > 0. {
                let open = m.var(0., 1., true);
                m.constrain(&x.difference(&open.scaled(maximum)), None, Some(0.));
                t.preference.add(&open, self.simplification);
                opens.push(open)
            }
            t.change(&b.symbol, &b.exposure, &x, 1.);
            t.purchases.add(&x, 1.);
            buy.push(x)
        }
        let mut spending = t.purchases.difference(&t.proceeds);
        if fixed.is_none()
            && (self.company.is_some() || self.classes.iter().any(|c| c.anchor.is_some()))
        {
            spending.add(&t.purchases, self.buffer + self.buy_rate);
            spending.add(&t.fees, 1.);
            // Do not make a hold infeasible just because the buy menu
            // has a minimum commission. Reserve for the full menu only
            // when the basket actually makes purchases.
            let reserve = self.minimum_fee * buy.len() as f64;
            if self.cash < reserve {
                let active = m.var(0., 1., true);
                m.constrain(
                    &t.purchases.difference(&active.scaled(maximum)),
                    None,
                    Some(0.),
                );
                spending.add(&active, reserve);
            } else {
                spending = spending.plus(reserve);
            }
        }
        if let Some(basket) = &self.fixed {
            for (item, dollars) in self.buys.iter().zip(&buy) {
                // A missing quote cannot justify a tighter lower bound. A
                // positive rounded limit is at least half its unrounded mark.
                let ratio = basket
                    .limit_ratios
                    .get(&item.symbol)
                    .copied()
                    .unwrap_or(0.5);
                if !ratio.is_finite() || ratio < 0.5 {
                    return Err("invalid limit to mark ratio".into());
                }
                spending.add(dollars, ratio - 1.);
            }
        }
        // The order ledger rounds each sale credit and purchase debit to cents.
        // In the outer model only, allow a cent per possible posting.
        let cash = if fixed.is_some() {
            self.cash + 0.01 * (self.sources.len() + buy.len()) as f64
        } else {
            self.cash
        };
        m.constrain(&spending, None, Some(cash));
        t.fees.add(&t.purchases, self.buy_rate);
        let mut limits = BTreeMap::new();
        let dev = t.allocation(&mut m, &self, &mut limits)?;
        let stage = if fixed.is_some() {
            crate::company::Stage::AtMarks
        } else {
            crate::company::Stage::Search
        };
        let company = match &self.company {
            Some(c) => c.apply(&mut m, &t.funds, stage)?,
            None => Expr::default(),
        };
        let mut turnover = t.proceeds.clone();
        turnover.add(&t.purchases, 1.);
        let tax = if let Some(j) = self.joint.take() {
            j.cost(&mut m, &t.st, &t.lt, &t.ca)?
        } else {
            let excess = t.gains.difference(&t.losses).plus(-r.free_room);
            let absorbed = t.gains.difference(&m.positive(&excess));
            let mut legacy = t.legacy;
            legacy.add(&absorbed, self.absorption_rate() - r.blended_gain_rate);
            legacy
        };
        let cash = if buy.is_empty() {
            Expr::default()
        } else {
            t.proceeds.difference(&t.purchases).scaled(self.cash_drag)
        };
        // One dollar objective for every mandate. Turnover is reported only.
        let mut cost = tax.clone();
        for term in [&t.fees, &company, &t.preference, &cash] {
            cost.add(term, 1.);
        }
        let mut risks = vec![];
        for factor in &self.factors {
            if factor.len() != dev.len() {
                return Err("invalid risk factor".into());
            }
            let mut y = Expr::default();
            for (d, w) in dev.iter().zip(factor) {
                y.add(d, *w)
            }
            let (lo, hi) = m.bounds(&y);
            let size = lo.abs().max(hi.abs());
            if size == 0. {
                continue;
            }
            let y = m.bind(&y);
            let price = m.var(0., size * size, false);
            cost.add(&price, 1.);
            let n = ((size * (dev.len() as f64 / 0.65).sqrt()).ceil() as usize).clamp(2, 512);
            for k in 0..=n {
                tangent(&mut m, &price, &y, lo + (hi - lo) * k as f64 / n as f64);
            }
            tangent(&mut m, &price, &y, 0.);
            risks.push((y, price))
        }
        // Obtain the lower bound *before* fixing any order. Keep the same six
        // prices, but omit search-only cushions that could exclude executable
        // orders. Continuous purchases and risk tangents relax the model.
        let eligible_lower_bound = if let Some(selected) = &fixed {
            let bound = if self.skip_eligible_bound {
                None
            } else {
                m.solve(&cost, self.seconds.min(60.), 0.2)?.bound
            };
            for (open, &amount) in opens.iter().zip(
                self.buys
                    .iter()
                    .zip(&selected.buy)
                    .filter_map(|(menu, amount)| menu.new.then_some(amount)),
            ) {
                let active = f64::from(amount > 0.);
                m.constrain(open, Some(active), Some(active));
            }
            for (variables, values) in [
                (&sell, &selected.sell),
                (&harvest, &selected.harvest),
                (&rebal, &selected.rebal),
                (&consol, &selected.consol),
                (&buy, &selected.buy),
            ] {
                for (variable, &value) in variables.iter().zip(values) {
                    m.constrain(variable, Some(value), Some(value));
                }
            }
            bound
        } else {
            None
        };
        // Reserve part of the one dollar budget for the tangent error.
        let mut best = m.solve(&cost, self.seconds, 0.2)?;
        let mut error = 0.;
        for iteration in 0..=16 {
            error = risks
                .iter()
                .map(|(y, p)| y.eval(&best.values).powi(2) - p.eval(&best.values))
                .sum::<f64>();
            if error < 0.00001 || iteration == 16 || (!self.sources.is_empty() && error <= 0.7) {
                break;
            }
            for (y, p) in &risks {
                tangent(&mut m, p, y, y.eval(&best.values))
            }
            best = m.solve(&cost, self.seconds, 0.2)?;
        }
        let gap = best.bound.map(|lb| (best.cost + error - lb).max(0.));
        let risk: f64 = risks
            .iter()
            .map(|(y, _)| y.eval(&best.values).powi(2))
            .sum();
        let terms = BTreeMap::from([
            ("tax_and_deferral", tax.eval(&best.values)),
            ("fees", t.fees.eval(&best.values)),
            ("company_risk", company.eval(&best.values)),
            ("allocation_risk", risk),
            ("positions", t.preference.eval(&best.values)),
            ("idle_cash", cash.eval(&best.values)),
        ]);
        if !terms.values().all(|x| x.is_finite())
            || (terms.values().sum::<f64>() - best.cost - error).abs() > 0.0001
        {
            return Err("economic cost disagrees with audited objective".into());
        }
        let values = |vars: &[Expr]| {
            vars.iter()
                .map(|x| x.eval(&best.values))
                .collect::<Vec<_>>()
        };
        Ok(json!({
            "sell":values(&sell),"harvest":values(&harvest),"rebal":values(&rebal),
            "consol":values(&consol),"buy":values(&buy),"opens":values(&opens),"drift_dev":values(&dev),
            "proceeds":t.proceeds.eval(&best.values),"cost":best.cost+error,"status":best.status,
            "diagnostics": {
                "coverage": if fixed.is_some() { "fixed_basket" } else if self.realization_range_usd.is_some() { "realization_range" } else { "eligible_lots" },
                "trim_lots": self.trims.len(), "realization_range_usd": self.realization_range_usd, "eligible_lower_bound": eligible_lower_bound,
                "class_limits": limits, "checks": [best.verification],
                "economic_cost_usd": best.cost + error, "components_usd": terms,
                "approximation_usd": error, "lower_bound": best.bound, "gap_usd": gap,
                "company_risk_usd": company.eval(&best.values), "turnover": turnover.eval(&best.values)
            }
        }))
    }
}

fn tangent(m: &mut Model, price: &Expr, y: &Expr, point: f64) {
    if point.abs() < 1e-10 {
        return;
    }
    let mut cut = price.clone();
    cut.add(y, -2. * point);
    m.constrain(&cut, Some(-point * point), None)
}

#[cfg(test)]
mod tests;

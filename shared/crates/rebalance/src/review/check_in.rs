//! Closed-month comparisons and a dated, pre-funding cash forecast.
//! Policy calls use the lowest projected balance, never an assumed bond sale.
use super::report_precision;
use chrono::{Datelike, Months, NaiveDate as Date};
use rust_decimal::Decimal as D;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

const RANGE: &str = "Check-in outside the supported range.";
type Checked<T> = Result<T, String>;

fn add(a: D, b: D) -> Checked<D> {
    report_precision(a.checked_add(b).ok_or(RANGE)?)
}
fn mul(a: D, b: D) -> Checked<D> {
    report_precision(a.checked_mul(b).ok_or(RANGE)?)
}
fn ratio(a: D, b: D) -> Checked<D> {
    report_precision(a.checked_div(b).ok_or(RANGE)?)
}
fn month(day: Date) -> Date {
    day.with_day(1).expect("all months have a first day")
}
fn next(day: Date, n: u32) -> Checked<Date> {
    day.checked_add_months(Months::new(n))
        .ok_or_else(|| RANGE.into())
}
fn prior(day: Date, n: u32) -> Checked<Date> {
    day.checked_sub_months(Months::new(n))
        .ok_or_else(|| RANGE.into())
}
fn key(day: Date) -> String {
    day.format("%Y-%m").to_string()
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Income,
    Spending,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    kind: Kind,
    amount: D,
    start: Date,
    end: Option<Date>,
    once: Option<Date>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lifetime {
    as_of: Date,
    reference: Option<D>,
    alert_fraction: Option<D>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Observation {
    day: Date,
    cash: D,
    total: D,
    equity: D,
    floor: D,
    cpi: D,
    fx: D,
    budgets: BTreeMap<Date, [D; 2]>,
    changes: Vec<Change>,
    ytd: [Option<D>; 2],
    ttm: [Option<D>; 2],
    material_fraction: D,
    payout: D,
    receipts: Vec<(Date, D)>,
    tax_due: Date,
    tax_cad: D,
    prepaid: D,
    high_cad: Option<D>,
    review_months: Vec<u32>,
    policy_start: Date,
    last_reviewed: Option<Date>,
    band: Option<[D; 2]>,
    target: Option<D>,
    stale: bool,
    early: bool,
    explained: bool,
    life_change: bool,
    dated_preview: bool,
    lifetime: Option<Lifetime>,
}

impl Observation {
    fn validate(&self) -> Checked<()> {
        if self.cpi <= D::ZERO
            || self.fx <= D::ZERO
            || self.total <= D::ZERO
            || self.floor < D::ZERO
            || !(D::ZERO..=D::ONE).contains(&self.material_fraction)
            || self.review_months.iter().any(|m| !(1..=12).contains(m))
            || self
                .band
                .is_some_and(|[lo, hi]| lo < D::ZERO || lo > hi || hi > D::ONE)
            || self
                .target
                .is_some_and(|w| !(D::ZERO..=D::ONE).contains(&w))
            || self.receipts.iter().any(|(_, a)| *a < D::ZERO)
            || self
                .ytd
                .iter()
                .chain(&self.ttm)
                .flatten()
                .any(|v| *v < D::ZERO)
            || self.tax_cad < D::ZERO
            || self.prepaid < D::ZERO
            || self.high_cad.is_some_and(|x| x < D::ZERO)
        {
            return Err(RANGE.into());
        }
        for change in &self.changes {
            if change.start.day() != 1
                || change.end.is_some_and(|d| d.day() != 1 || d < change.start)
                || change
                    .once
                    .is_some_and(|d| month(d) != change.start || change.end != Some(change.start))
            {
                return Err("Invalid check-in change window.".into());
            }
        }
        Ok(())
    }

    fn budget(&self, period: Date, fraction: D, forward: bool) -> Checked<[D; 2]> {
        let [income, spending] = *self
            .budgets
            .get(&period)
            .ok_or_else(|| format!("Missing budget for {}", key(period)))?;
        let adjusted = |v| mul(mul(v, self.cpi)?, fraction);
        let mut amounts = [adjusted(income)?, adjusted(spending)?];
        for change in &self.changes {
            if period < change.start || change.end.is_some_and(|end| period > end) {
                continue;
            }
            let delta = match change.once {
                Some(day) if forward && day <= self.day => continue,
                Some(_) => change.amount,
                None => mul(change.amount, fraction)?,
            };
            let index = match change.kind {
                Kind::Income => 0,
                Kind::Spending => 1,
            };
            amounts[index] = add(amounts[index], delta)?;
        }
        if amounts.iter().any(|v| *v < D::ZERO) {
            return Err(format!(
                "Adjustments make the {} budget negative.",
                key(period)
            ));
        }
        Ok(amounts)
    }

    fn comparisons(&self) -> Checked<(Vec<Value>, bool)> {
        let closed = prior(month(self.day.succ_opt().ok_or(RANGE)?), 1)?;
        let mut rows = Vec::new();
        let mut material = false;
        let ytd = if closed.year() == self.day.year() {
            closed.month()
        } else {
            0
        };
        for (label, count, actual) in [("YTD", ytd, self.ytd), ("TTM", 12, self.ttm)] {
            if count == 0 {
                continue;
            }
            let start = prior(closed, count - 1)?;
            let mut plans = [D::ZERO; 2];
            for i in 0..count {
                let amounts = self.budget(next(start, i)?, D::ONE, false)?;
                for j in 0..2 {
                    plans[j] = add(plans[j], amounts[j])?;
                }
            }
            for (j, kind) in ["income", "spending"].iter().enumerate() {
                let plan = plans[j];
                let delta = actual[j].map(|v| add(v, -plan)).transpose()?;
                let threshold = mul(plan, self.material_fraction)?;
                let significant = delta.is_some_and(|d| !d.is_zero() && d.abs() >= threshold);
                material |= significant;
                rows.push(
                    json!({"period":label,"start":key(start),"end":key(closed),"kind":kind,
                    "plan":plan,"actual":actual[j],"delta":delta,"material":significant}),
                );
            }
        }
        Ok((rows, material && !self.explained))
    }

    fn due(&self) -> Checked<Option<Date>> {
        let after = next(month(self.day), 1)?;
        for i in 0..=12 {
            let end = prior(after, i)?.pred_opt().ok_or(RANGE)?;
            if self.policy_start <= end
                && end <= self.day
                && self.review_months.contains(&end.month())
            {
                return Ok(Some(end));
            }
        }
        Ok(None)
    }

    fn lifetime(&self, post_total: D, check_budget: bool) -> Checked<Option<Value>> {
        let Some(study) = &self.lifetime else {
            return Ok(None);
        };
        let review = next(month(study.as_of), 12)?;
        let recurring = self.changes.iter().any(|c| {
            c.once.is_none()
                && !c.amount.is_zero()
                && c.end.is_none_or(|end| end >= month(self.day))
        });
        let alert = match study.reference {
            Some(reference) if !self.stale => {
                let fraction = study
                    .alert_fraction
                    .ok_or("Missing balance alert fraction")?;
                if !(D::ZERO..=D::ONE).contains(&fraction) {
                    return Err(RANGE.into());
                }
                post_total < mul(mul(reference, self.cpi)?, D::ONE - fraction)?
            }
            _ => false,
        };
        let status = if alert {
            "Update the lifetime study because portfolio assets fell materially below the cash-flow-adjusted baseline."
        } else if month(self.day) >= review || recurring || self.life_change {
            "Update the lifetime study using current balances and assumptions."
        } else if check_budget {
            "Check whether the spending or cash difference changes the lifetime budget."
        } else {
            "Use the dated study as the planning baseline."
        };
        Ok(Some(json!({"status":status,"next_review":key(review)})))
    }

    pub(super) fn report(self) -> Checked<Value> {
        self.validate()?;
        let (comparisons, unresolved) = self.comparisons()?;
        // A bill settling today changes both wealth and cash. It cannot
        // enter the partial-month forecast a second time.
        let mut settling = D::ZERO;
        for change in &self.changes {
            if change.once == Some(self.day) {
                settling = add(
                    settling,
                    match change.kind {
                        Kind::Income => change.amount,
                        Kind::Spending => -change.amount,
                    },
                )?;
            }
        }
        let post_cash = add(self.cash, settling)?;
        let post_total = add(self.total, settling)?;
        if post_total <= D::ZERO {
            return Err(
                "Today’s unposted expenses exhaust household assets. Review the funding inputs."
                    .into(),
            );
        }
        let mut cash = post_cash;
        let mut lowest = cash;
        let mut first_gap = (cash < self.floor).then(|| key(self.day));
        let payable = |cad: D| mul(add(cad, -self.prepaid)?.max(D::ZERO), self.fx);
        let tax_due = payable(self.tax_cad)?;
        let extra = if self.tax_due > self.day {
            self.high_cad
                .map(|cad| add(payable(cad)?, -tax_due))
                .transpose()?
        } else {
            None
        };
        let mut sensitivity = extra.map(|_| D::ZERO);
        let mut forecast = Vec::new();
        for i in 0..=12 {
            let period = next(month(self.day), i)?;
            let end = next(period, 1)?.pred_opt().ok_or(RANGE)?;
            let fraction = if i == 0 {
                ratio((end.day() - self.day.day()).into(), end.day().into())?
            } else {
                D::ONE
            };
            if fraction.is_zero() {
                continue;
            }
            let [income, spending] = self.budget(period, fraction, true)?;
            let payouts = mul(mul(self.payout, self.cpi)?, fraction)?;
            let tax = if self.tax_due > self.day && month(self.tax_due) == period {
                tax_due
            } else {
                D::ZERO
            };
            let mut receipts = D::ZERO;
            for &(when, v) in &self.receipts {
                if self.day < when && month(when) == period {
                    receipts = add(receipts, v)?;
                }
            }
            let net = add(add(add(add(income, payouts)?, receipts)?, -spending)?, -tax)?;
            cash = add(cash, net)?;
            lowest = lowest.min(cash);
            let shortfall = add(self.floor, -cash)?;
            let gap = if shortfall > D::ZERO {
                shortfall
            } else {
                D::ZERO
            };
            if !gap.is_zero() {
                first_gap.get_or_insert_with(|| key(period));
            }
            if let Some(extra) = extra
                && month(self.tax_due) <= period
            {
                sensitivity = Some(sensitivity.unwrap_or_default().max(add(shortfall, extra)?));
            }
            forecast.push(
                json!({"month":key(period),"other_receipts":receipts,"income":income,
                "spending":spending,"payouts":payouts,"tax":tax,"cash":cash,"gap":gap}),
            );
        }
        let due = self.due()?;
        let scheduled = due.is_some_and(|d| self.last_reviewed.is_none_or(|last| last < d));
        let mut timing = None;
        let mut breach = false;
        if let Some([lower, upper]) = self.band
            && self.day >= self.policy_start
        {
            let weight = ratio(self.equity, post_total)?;
            breach = weight < lower || weight > upper;
            let mut info =
                json!({"weight":weight,"lower":lower,"upper":upper,"outside_band":breach});
            if let Some(target) = self.target {
                info["target"] = json!(target);
                info["drift_percentage_points"] =
                    json!(mul(D::ONE_HUNDRED, add(weight, -target)?)?);
            }
            timing = Some(info);
        }
        let review = (scheduled || self.early || (breach && !self.stale))
            && (!self.stale || self.dated_preview);
        let lifetime = self.lifetime(post_total, unresolved || first_gap.is_some())?;
        Ok(
            json!({"comparisons":comparisons,"unresolved":unresolved,"lowest":lowest,
            "sensitivity_gap":sensitivity,"forecast":forecast,"first_gap":first_gap,"settling":settling,
            "post_cash":post_cash,"post_total":post_total,"due":due,"scheduled":scheduled,
            "review":review,"allocation_timing":timing,"lifetime":lifetime,"equity_weight":ratio(self.equity,self.total)?}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn observation() -> Observation {
        let start = Date::from_ymd_opt(2031, 2, 1).unwrap();
        let budgets: BTreeMap<_, _> = (0..25)
            .map(|i| (next(start, i).unwrap(), ["29", "29"]))
            .collect();
        serde_json::from_value(json!({
            "day":"2032-02-28","cash":"100","total":"1000","equity":"600","floor":"100",
            "cpi":"1","fx":"1","budgets":budgets,"changes":[],"ytd":[null,null],"ttm":[null,null],
            "material_fraction":"0.05","payout":"0","receipts":[],"tax_due":"2032-02-29",
            "tax_cad":"0","prepaid":"0","review_months":[2,8],"policy_start":"2032-01-01",
            "band":["0.6","0.7"],"stale":false,"early":false,"explained":false,
            "life_change":false,"dated_preview":false
        }))
        .unwrap()
    }

    #[test]
    fn exact_floor_and_band_edges_do_not_trigger_action() {
        for (equity, outside) in [
            ("599.9999", true),
            ("600", false),
            ("700", false),
            ("700.0001", true),
        ] {
            let mut input = observation();
            input.equity = equity.parse().unwrap();
            let report = input.report().unwrap();
            assert!(report["first_gap"].is_null());
            assert_eq!(report["review"], outside);
        }
        let mut input = observation();
        input.cash -= D::new(1, 4);
        input.receipts.push((input.tax_due, D::ONE));
        let report = input.report().unwrap();
        assert_eq!(report["first_gap"], "2032-02");
        assert_eq!(report["forecast"][0]["gap"], json!(D::ZERO));
    }

    #[test]
    fn month_closes_on_leap_day_and_stale_review_requires_preview() {
        let mut input = observation();
        input.tax_cad = D::ONE;
        let before = input.report().unwrap();
        assert_eq!(before["forecast"].as_array().unwrap().len(), 13);
        assert_eq!(before["first_gap"], "2032-02");
        assert!(before["due"].is_null());
        for preview in [true, false] {
            let mut input = observation();
            input.day = input.tax_due;
            input.tax_cad = D::ONE;
            input.stale = true;
            input.dated_preview = preview;
            let report = input.report().unwrap();
            assert_eq!(report["forecast"].as_array().unwrap().len(), 12);
            assert!(report["first_gap"].is_null());
            assert_eq!(report["due"], "2032-02-29");
            assert_eq!(report["review"], preview);
            assert_eq!(report["comparisons"][0]["end"], "2032-02");
        }
    }

    #[test]
    fn materiality_includes_exact_threshold_and_ignores_missing_actuals() {
        for (v, material) in [("365.3999", false), ("365.4", true), ("330.6", true)] {
            let mut input = observation();
            input.ttm[1] = Some(v.parse().unwrap());
            let report = input.report().unwrap();
            assert_eq!(report["unresolved"], material);
            assert_eq!(report["comparisons"][2]["material"], false);
        }
    }

    #[test]
    fn incomplete_dates_are_rejected() {
        let mut input = observation();
        input.budgets.remove(&month(input.day));
        assert!(input.report().unwrap_err().contains("Missing budget"));
        let mut input = observation();
        input.changes.push(Change {
            kind: Kind::Spending,
            amount: D::ONE,
            start: month(input.day),
            end: Some(input.policy_start),
            once: None,
        });
        assert!(input.report().unwrap_err().contains("window"));
    }
}

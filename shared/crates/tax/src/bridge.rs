//! Stable, local arithmetic contract for the broker (ADR 0135): law
//! parameters and dates (`parameters`, `holding_period`, `replacement_window`),
//! small tax expressions the broker evaluates one input at a time (`brackets`,
//! `canadian_bank`, `basic_personal_amount`) and the arithmetic that values a
//! plan from figures the engine reported (`valuation`).
//!
//! Every tax figure a planner reports, stores or acts on is the proved
//! engine's dry run of the year with the candidate's trades
//! (`crate::engine::trial`, `finplan-tax`'s `year` operation), not a figure
//! from here.
use crate::{
    arithmetic::{Expression as E, Program, Scalar},
    income,
};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "snake_case", deny_unknown_fields)]
pub enum Request {
    Parameters {
        filing: crate::us::federal::FilingStatus,
        year: i32,
    },
    HoldingPeriod {
        acquired: chrono::NaiveDate,
    },
    ReplacementWindow {
        as_of: chrono::NaiveDate,
        related_dates: BTreeMap<String, Vec<chrono::NaiveDate>>,
        radius_days: u16,
        past_only: bool,
    },
    Brackets {
        brackets: Vec<(Decimal, Decimal)>,
    },
    CanadianBank {
        inclusion: Decimal,
    },
    BasicPersonalAmount {
        max: Decimal,
        min: Decimal,
        start: Decimal,
        end: Decimal,
    },
    Valuation {
        discount_factors: Vec<(Decimal, Decimal, Decimal)>,
        tail_discount: Decimal,
        us_rate: Decimal,
        ca_rate: Decimal,
        fx: Decimal,
        step_up: bool,
        inclusion: Decimal,
    },
}
#[derive(Serialize)]
pub struct Response {
    pub schema_version: u32,
    pub engine: &'static str,
    pub scope: &'static str,
    pub program: Program,
}
fn input(name: &str) -> E {
    E::input(name)
}
/// The schedule check every bracket table passes, within a request's size
/// limit.
fn valid_brackets(b: &[(Decimal, Decimal)]) -> bool {
    b.len() <= 100 && crate::brackets::check_brackets(b).is_ok()
}
pub fn compile(request: Request) -> Result<Response, String> {
    let mut out = BTreeMap::new();
    match request {
        Request::ReplacementWindow {
            as_of,
            related_dates,
            radius_days,
            past_only,
        } => {
            use chrono::Datelike;
            let window = crate::replacement_window::Window::screening(radius_days)?;
            if related_dates.len() > 10_000
                || related_dates.values().map(Vec::len).sum::<usize>() > 100_000
            {
                return Err("replacement screening history exceeds request limit".into());
            }
            // Export a batch of constants through the existing arithmetic-only
            // bridge. Zero means no hit in supplied history, never tax clearance.
            out.insert("screening_only".into(), E::constant(Decimal::ONE));
            for (symbol, dates) in related_dates {
                if symbol.is_empty() {
                    return Err("replacement screening symbol cannot be empty".into());
                }
                let clears = window.clears_after(as_of, &dates, past_only)?;
                out.insert(
                    format!("clear_ordinal:{symbol}"),
                    E::constant(Decimal::from(
                        clears.map_or(0, |date| date.num_days_from_ce()),
                    )),
                );
            }
        }
        Request::Parameters { filing, year } => {
            let (threshold, rate) = crate::us::niit::parameters(filing);
            out.insert("loss_cap".into(), E::constant(income::loss_cap(filing)));
            out.insert(
                "inclusion".into(),
                E::constant(crate::ca::cap_gains::inclusion_rate(year).map_err(|e| e.to_string())?),
            );
            out.insert("niit_threshold".into(), E::constant(threshold));
            out.insert("niit_rate".into(), E::constant(rate));
        }
        Request::HoldingPeriod { acquired } => {
            use chrono::Datelike;
            out.insert(
                "last_short_term_day".into(),
                E::constant(Decimal::from(
                    crate::us::cap_gains::long_term_anniversary(acquired).num_days_from_ce(),
                )),
            );
        }
        Request::Brackets { brackets } => {
            if !valid_brackets(&brackets) {
                return Err("invalid brackets".into());
            }
            out.insert(
                "tax".into(),
                income::progressive(input("income"), &brackets),
            );
        }
        Request::CanadianBank { inclusion } => {
            if inclusion <= Decimal::ZERO || inclusion > Decimal::ONE {
                return Err("invalid inclusion".into());
            }
            let included = input("gain") * inclusion;
            let (taxable, bank) = income::ca_loss_bank(included.clone(), input("bank"));
            out.insert("included".into(), included.positive());
            out.insert("gross_exposed".into(), taxable.clone() / inclusion);
            out.insert("taxable".into(), taxable);
            out.insert("bank".into(), bank);
        }
        Request::BasicPersonalAmount {
            max,
            min,
            start,
            end,
        } => {
            if min < Decimal::ZERO || max < min || start < Decimal::ZERO || end < start {
                return Err("invalid BPA policy".into());
            }
            out.insert(
                "bpa".into(),
                income::bpa(input("income"), max, min, start, end),
            );
        }
        Request::Valuation {
            discount_factors,
            tail_discount,
            us_rate,
            ca_rate,
            fx,
            step_up,
            inclusion,
        } => {
            if fx <= Decimal::ZERO {
                return Err("FX must be positive".into());
            }
            let asset = |amount: E, rate: Decimal, ca: bool| {
                let mut remaining = amount.clone();
                let mut worth = amount * rate * tail_discount;
                for &(us_capacity, ca_capacity, df) in &discount_factors {
                    let used = remaining.clone().minimum(E::constant(if ca {
                        ca_capacity
                    } else {
                        us_capacity
                    }));
                    worth = worth + used.clone() * rate * (df - tail_discount);
                    remaining = remaining - used;
                }
                worth
            };
            let mut value = input("us_tax_after") - input("us_tax_before")
                + (input("ca_tax_after") - input("ca_tax_before")) / fx;
            value = value - asset(input("us_bank_after"), us_rate, false)
                + asset(input("us_bank_before"), us_rate, false);
            value = value
                - (asset(input("ca_bank_after"), ca_rate, true)
                    - asset(input("ca_bank_before"), ca_rate, true))
                    / fx;
            if !step_up {
                value = value - input("us_gain") * us_rate * tail_discount;
            }
            value = value - input("ca_gain") * inclusion * ca_rate * tail_discount / fx;
            out.insert("value".into(), value);
        }
    }
    Ok(Response {
        schema_version: 1,
        engine: "merrillfront-tax",
        scope: "separate_jurisdictions_before_credits",
        program: Program::compile(out),
    })
}

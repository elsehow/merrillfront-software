//! Stable, local tax-expression contract for trade constructors (ADR 0135):
//! a piecewise-linear graph of a year that the broker's optimizer searches
//! over. A mixed-integer program needs the year's kinks as positive parts;
//! the proved engine (`crate::engine`) is integer code a solver cannot read.
//!
//! **An approximation used only for search, never for a reported figure.**
//! Every tax figure a planner reports, stores or acts on is the proved
//! engine's dry run of the year with the candidate's trades
//! (`crate::engine::trial`, `finplan-tax`'s `year` operation). The graph is
//! checked against the engine on invented households
//! (`tests/search_graph_against_engine.rs`): before credits, the US tax of
//! wages, dividends and short- and long-term gains and losses, the NIIT and
//! the losses carried out, and Canada's tax and net capital loss on interest and gains
//! above BC's tax reduction, agree to a dollar. Where it departs:
//!
//! * wages in Canada: the graph leaves out the CPP and EI credit (s. 118.7),
//!   the employment amount (s. 118(10)) and the enhanced CPP deduction
//!   (s. 60(e)), about C$1,400 of tax on C$100,000 of wages and 0.3% of a
//!   gain stacked on them;
//! * what the graph has no input for: either country's age amounts and the
//!   US senior deduction, BC's tax reduction at low incomes, the minimum
//!   taxes (Canada's is a separate output, `ca_minimum_tax_cad`, the US's is
//!   not computed), plan withdrawals, Canadian dividends, gifts, and the
//!   foreign tax credits between the two returns (`scope`: before credits).
//!
//! The broker also reads the engine for its annual
//! estimate and exit scenarios. The brokerage expatriation scenario supplies
//! an explicit exclusion-allocation assumption before the engine assesses
//! the resulting year; it does not claim a proved treatment of §877A.
//!
//! The other requests are law parameters and dates (`parameters`,
//! `holding_period`, `replacement_window`) or arithmetic the optimizer
//! values a plan with (`valuation`, `loss_rates`), given figures from the
//! engine when a plan is reported.
use crate::{
    arithmetic::{Expression as E, Program, Scalar},
    income::{self, CaPolicy, UsPolicy},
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
    Annual {
        us: UsPolicy,
        ca: CaPolicy,
    },
    Netting,
    HoldingPeriod {
        acquired: chrono::NaiveDate,
    },
    ReplacementWindow {
        as_of: chrono::NaiveDate,
        related_dates: BTreeMap<String, Vec<chrono::NaiveDate>>,
        radius_days: u16,
        past_only: bool,
    },
    Expatriation {
        st_gains: Decimal,
        lt_gains: Decimal,
        st_losses: Decimal,
        lt_losses: Decimal,
        exclusion: Decimal,
    },
    TerminalTax {
        rate: Decimal,
        discount: Decimal,
        step_up: bool,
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
    Niit {
        threshold: Decimal,
        rate: Decimal,
    },
    LossRates {
        position: Decimal,
        future_gains: Decimal,
        rate_st: Decimal,
        rate_lt: Decimal,
        discount: Decimal,
        cap: Decimal,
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
        Request::Annual { us, ca } => {
            if ![&us.ordinary, &us.long_term, &ca.federal, &ca.bc]
                .iter()
                .all(|b| valid_brackets(b))
                || us.deduction < Decimal::ZERO
                || us.loss_cap < Decimal::ZERO
                || us.niit_rate < Decimal::ZERO
                || us.niit_rate > Decimal::ONE
                || ca.inclusion <= Decimal::ZERO
                || ca.inclusion > Decimal::ONE
                || us.niit_threshold < Decimal::ZERO
                || ca.bpa_min < Decimal::ZERO
                || ca.bpa_max < ca.bpa_min
                || ca.bpa_start < Decimal::ZERO
                || ca.bpa_end < ca.bpa_start
                || ca.bc_bpa < Decimal::ZERO
            {
                return Err("invalid tax policy".into());
            }
            let u = income::us_account(
                input("salary"),
                input("distributions"),
                input("qualified"),
                input("st"),
                input("lt"),
                &us,
            );
            out.insert(
                "us_tax".into(),
                u.income.ordinary_tax.clone() + u.income.lt_tax.clone() + u.income.niit.clone(),
            );
            out.insert("ordinary_tax".into(), u.income.ordinary_tax);
            out.insert("lt_tax".into(), u.income.lt_tax);
            out.insert("niit".into(), u.income.niit);
            out.insert("magi".into(), u.income.magi);
            out.insert("nii".into(), u.income.nii);
            out.insert("ordinary_income".into(), u.income.ordinary_taxable);
            out.insert("lt_income".into(), u.income.lt_taxable);
            out.insert("carryforward_st".into(), u.net.carry_st);
            out.insert("carryforward_lt".into(), u.net.carry_lt);
            out.insert("ordinary_offset".into(), u.net.ordinary_offset);
            let c = income::ca_account(
                input("ca_ordinary"),
                input("ca_gain"),
                input("ca_bank"),
                &ca,
            );
            out.insert(
                "ca_tax_cad".into(),
                c.income.federal.clone() + c.income.bc.clone(),
            );
            // Reported beside regular tax; `ca_tax_cad` stays the regular amount.
            out.insert(
                "ca_minimum_tax_cad".into(),
                c.minimum_tax.federal + c.minimum_tax.bc,
            );
            out.insert("ca_federal_tax".into(), c.income.federal);
            out.insert("ca_bc_tax".into(), c.income.bc);
            out.insert("ca_taxable_gain".into(), c.taxable_gain);
            out.insert("ca_bank".into(), c.bank);
            out.insert("ca_included".into(), c.included.positive());
        }
        // IRC §877A(a), Notice 2009-85 §3: allocate exclusion among gain
        // properties BEFORE netting losses. Parameters are pre-aggregated by character.
        Request::Expatriation {
            st_gains,
            lt_gains,
            st_losses,
            lt_losses,
            exclusion,
        } => {
            let allocation = crate::engine::trial::Expatriation {
                st_gains,
                lt_gains,
                st_losses,
                lt_losses,
                exclusion,
            }
            .allocate()?;
            out.insert("exclusion".into(), E::constant(allocation.exclusion));
            out.insert("st".into(), E::constant(allocation.st));
            out.insert("lt".into(), E::constant(allocation.lt));
        }
        // Explicit flat-rate valuation assumptions, not an annual return.
        Request::TerminalTax {
            rate,
            discount,
            step_up,
        } => {
            if !(Decimal::ZERO..=Decimal::ONE).contains(&rate) || discount < Decimal::ZERO {
                return Err("invalid terminal assumption".into());
            }
            let (taxable, bank) = if step_up {
                (E::constant(Decimal::ZERO), input("bank"))
            } else {
                income::ca_loss_bank(input("gain"), input("bank"))
            };
            out.insert(
                "wealth_adjustment".into(),
                (bank - taxable) * rate * discount,
            );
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
        Request::Netting => {
            let st = input("st");
            let lt = input("lt");
            let n = income::netting(st.clone(), lt.clone(), input("cap"));
            out.insert("net_st".into(), st.clone());
            out.insert("net_lt".into(), lt.clone());
            out.insert("overall_net".into(), st + lt);
            out.insert("taxable_st".into(), n.taxable_st);
            out.insert("taxable_lt".into(), n.taxable_lt);
            out.insert("ordinary_offset".into(), n.ordinary_offset);
            out.insert("new_carryforward_st".into(), n.carry_st);
            out.insert("new_carryforward_lt".into(), n.carry_lt);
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
        Request::Niit { threshold, rate } => {
            if threshold < Decimal::ZERO || !(Decimal::ZERO..=Decimal::ONE).contains(&rate) {
                return Err("invalid NIIT policy".into());
            }
            out.insert(
                "niit".into(),
                income::niit(input("magi"), input("nii"), threshold, rate),
            );
        }
        Request::LossRates {
            position,
            future_gains,
            rate_st,
            rate_lt,
            discount,
            cap,
        } => {
            use rust_decimal::prelude::ToPrimitive;
            if cap <= Decimal::ZERO || discount <= -Decimal::ONE {
                return Err("invalid loss valuation assumption".into());
            }
            let d = Decimal::ONE / (Decimal::ONE + discount);
            let (st, lt, single) = if position > Decimal::ZERO {
                (rate_st, rate_lt, rate_st)
            } else if position >= -cap {
                (rate_st, rate_st, rate_st)
            } else if -position - cap < future_gains {
                (rate_st * d, rate_lt * d, rate_lt * d)
            } else {
                let years = ((-position - cap - future_gains) / cap)
                    .to_u32()
                    .ok_or("loss horizon out of range")?
                    .saturating_add(2);
                if years > 100000 {
                    return Err("loss horizon out of range".into());
                }
                let mut value = rate_st;
                for _ in 0..years {
                    value *= d;
                }
                (value, value, value)
            };
            out.insert("st".into(), E::constant(st));
            out.insert("lt".into(), E::constant(lt));
            out.insert("single".into(), E::constant(single));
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

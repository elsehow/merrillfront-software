//! Stable, local arithmetic contract for the broker (ADR 0135): law
//! parameters and dates (`parameters`),
//! and a small tax expression the broker evaluates one input at a time
//! (`canadian_bank`).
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
    CanadianBank {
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
pub fn compile(request: Request) -> Result<Response, String> {
    let mut out = BTreeMap::new();
    match request {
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
    }
    Ok(Response {
        schema_version: 1,
        engine: "merrillfront-tax",
        scope: "separate_jurisdictions_before_credits",
        program: Program::compile(out),
    })
}

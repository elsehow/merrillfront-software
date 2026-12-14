//! Read-only request for the dated USD/CAD assessment and funding valuation.
use domain::{id::MemberId, time::Date};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use tax::{
    engine::{Carried, Household, figures, native},
    numeraire::TableIndices,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    year: i32,
    household: Household,
    joint: bool,
    joint_before: bool,
    indices: Option<TableIndices>,
    observations: Vec<native::Observation>,
    tax: native::TaxEvidence,
    payment_date: Date,
    payment_usd_per_cad: Decimal,
    #[serde(default)]
    canada_loss_cents: BTreeMap<MemberId, u64>,
    #[serde(default)]
    us_loss_cents: (u64, u64),
}

pub(super) fn evaluate(input: Value) -> anyhow::Result<Value> {
    let input: Request = serde_json::from_value(input)?;
    let people = input.household.people.len();
    anyhow::ensure!(
        (1..=2).contains(&people),
        "a native year requires one or two taxpayers"
    );
    anyhow::ensure!(
        input.us_loss_cents == (0, 0) || people == 1 || (input.joint && input.joint_before),
        "opening US loss balances for two taxpayers require consecutive joint returns"
    );
    let indices = match input.indices {
        Some(indices) => indices,
        None if input.year == figures::YEAR => TableIndices::BASE,
        None => anyhow::bail!(
            "a native year outside {} requires explicit table indices",
            figures::YEAR
        ),
    };
    anyhow::ensure!(
        input
            .canada_loss_cents
            .keys()
            .all(|member| input.household.index_of(*member).is_some()),
        "Canadian losses name a member outside the household"
    );
    let losses = input
        .canada_loss_cents
        .into_iter()
        .map(|(member, amount)| (member, figures::dollars(amount.into())))
        .collect();
    let carried = Carried::opening(
        &input.household,
        &losses,
        figures::dollars(input.us_loss_cents.0.into()),
        figures::dollars(input.us_loss_cents.1.into()),
    );
    let payment_quote = input
        .tax
        .settlement_quote(input.payment_date, input.payment_usd_per_cad)?;
    let assessed = native::assess(
        &input.household,
        &native::Year {
            year: input.year,
            joint: input.joint,
            joint_before: input.joint_before,
            indices,
            observations: &input.observations,
            tax: &input.tax,
        },
        &carried,
    )?;
    let (_, canada_funding_usd) = assessed.canada_funding(payment_quote)?;
    let (us_short, us_long) = assessed.carried.us_losses();
    Ok(json!({
        "year": input.year,
        "payment_date": input.payment_date,
        "payment_quote_usd_per_cad": payment_quote,
        "us_before_credits_usd": assessed.us_before_credits,
        "us_due_usd": assessed.us_due,
        "canada_before_credits_cad": assessed.canada_before_credits,
        "canada_due_cad": assessed.canada_due,
        "canada_funding_usd": canada_funding_usd,
        "total_funding_usd": assessed.us_due + canada_funding_usd,
        "canada_losses_cad": assessed.carried.canada_losses(&input.household),
        "us_losses_usd": [us_short, us_long],
    }))
}

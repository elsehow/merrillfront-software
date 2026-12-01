//! Inspect a declared monthly proxy without fitting parameters or sampling.
use market::historical::fund_history::proxy_prefix::{WeightedHistory, constant_weight_months};
use std::io::Read;
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    components: Vec<WeightedHistory>,
    start: domain::YearMonth,
    end: domain::YearMonth,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let r: Request = serde_json::from_str(&input)?;
    if r.start > r.end {
        return Err("reversed proxy calendar".into());
    }
    let mut months = vec![r.start];
    while *months.last().unwrap() < r.end {
        months.push(months.last().unwrap().next());
    }
    let rows = constant_weight_months(&r.components, &months)?;
    println!("{}", serde_json::to_string_pretty(&rows)?);
    Ok(())
}

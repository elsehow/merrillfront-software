//! Completed month-end index intake; all investment math remains native.
use std::io::Read;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let rows: Vec<market::historical::fund_history::MonthlyTotalReturnIndex> =
        serde_json::from_str(&input)?;
    let months = market::historical::fund_history::monthly_reinvested_index_returns(&rows)?;
    println!("{}", serde_json::to_string_pretty(&months)?);
    Ok(())
}

//! Total-return index research intake. Uses the same native calendar and
//! aggregation as market-inputs; generates no futures or tax-income claims.
use std::io::Read;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let rows: Vec<market::historical::fund_history::DailyTotalReturnIndex> =
        serde_json::from_str(&input)?;
    let months = market::historical::fund_history::reinvested_index_months(&rows)?;
    println!("{}", serde_json::to_string_pretty(&months)?);
    Ok(())
}

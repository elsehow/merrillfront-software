//! Research intake: JSON daily split-normalized prices -> observed monthly
//! nominal return/income components. No simulation or recommendation authority.
use std::io::Read;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let rows: Vec<market::historical::fund_history::DailyFundPrice> = serde_json::from_str(&input)?;
    let observations = market::historical::fund_history::observed_months(&rows)?;
    println!("{}", serde_json::to_string_pretty(&observations)?);
    Ok(())
}

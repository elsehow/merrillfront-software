//! Print unindexed Canadian payroll inputs or the figures for Canada/Payroll.lean.
#[path = "support/payroll.rs"]
mod payroll;
fn main() {
    match std::env::args().nth(1).as_deref() {
        None => println!(
            "{}",
            serde_json::to_string_pretty(tax::ca::payroll::schedule()).unwrap()
        ),
        Some("--lean") => print!("{}", payroll::lean()),
        _ => panic!("usage: payroll_schedule [--lean]"),
    }
}

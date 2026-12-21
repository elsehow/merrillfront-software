//! Print unindexed Canadian payroll inputs or the figures for Canada/Payroll.lean.
#[path = "support/payroll.rs"]
mod payroll;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => println!(
            "{}",
            serde_json::to_string_pretty(tax::ca::payroll::rows_by_year()).unwrap()
        ),
        ["--lean"] => print!("{}", payroll::lean()),
        ["--lean", year] => print!("{}", payroll::lean_of(year.parse().expect("a year"))),
        _ => panic!("usage: payroll_schedule [--lean [earlier year]]"),
    }
}

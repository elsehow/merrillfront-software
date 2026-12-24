//! Print the Canadian payroll figures for Canada/Payroll.lean.
#[path = "support/payroll.rs"]
mod payroll;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => print!("{}", payroll::lean()),
        [year] => print!("{}", payroll::lean_of(year.parse().expect("a year"))),
        _ => panic!("usage: payroll_schedule [earlier year]"),
    }
}

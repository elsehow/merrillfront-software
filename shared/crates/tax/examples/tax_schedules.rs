//! Print the dated input blocks for the Canadian and US Lean specifications.
#[path = "support/schedules.rs"]
mod schedules;

fn main() {
    let source = match std::env::args().nth(1).as_deref() {
        Some("canada") => schedules::canada(),
        Some("us") => schedules::us(),
        _ => panic!("usage: tax_schedules canada|us"),
    };
    print!("{source}");
}

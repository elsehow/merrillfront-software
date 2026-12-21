//! Print the dated input blocks for the Canadian and US Lean specifications:
//! the newest year's, or an earlier vendored year's when one is given.
#[path = "support/schedules.rs"]
mod schedules;

fn main() {
    let mut args = std::env::args().skip(1);
    let (kind, year) = (args.next(), args.next().map(|y| y.parse::<i32>()));
    let source = match (kind.as_deref(), year) {
        (Some("canada"), None) => schedules::canada(),
        (Some("us"), None) => schedules::us(),
        (Some("canada"), Some(Ok(year))) => schedules::canada_of(year),
        (Some("us"), Some(Ok(year))) => schedules::us_of(year),
        _ => panic!("usage: tax_schedules canada|us [earlier year]"),
    };
    print!("{source}");
}

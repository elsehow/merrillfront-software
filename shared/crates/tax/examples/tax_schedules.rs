//! Print a vendored year's dated input block for the Canadian or US Lean
//! specification.
#[path = "support/schedules.rs"]
mod schedules;

fn main() {
    let mut args = std::env::args().skip(1);
    let (kind, year) = (args.next(), args.next().map(|y| y.parse::<i32>()));
    let source = match (kind.as_deref(), year) {
        (Some("canada"), Some(Ok(year))) => schedules::canada(year),
        (Some("us"), Some(Ok(year))) => schedules::us(year),
        _ => panic!("usage: tax_schedules canada|us YEAR"),
    };
    print!("{source}");
}

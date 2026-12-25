//! Only the dated inputs are generated. The definitions and the statutory
//! examples in the surrounding Lean source remain independent.
use rust_decimal::Decimal;
use std::fmt::Write;
use tax::ca::payroll::ROWS;
use taxes::canada::payroll::Payroll;

/// The table `lean` exports; an earlier year's row stands alone.
const TABLE: i32 = 2026;

/// A row's fields.
fn stated(p: Payroll) -> [(&'static str, String); 8] {
    let rate = |n: u128| format!("pct {}", Decimal::new(n as i64, 4).normalize());
    let ympe = p.exemption + p.contributory;
    [
        ("exemption", p.exemption.to_string()),
        ("contributory", format!("{ympe} - {}", p.exemption)),
        ("additional", format!("{} - {ympe}", ympe + p.additional)),
        ("insurable", p.insurable.to_string()),
        ("base", rate(p.base)),
        ("first", rate(p.first)),
        ("second", rate(p.second)),
        ("ei", rate(p.ei)),
    ]
}

/// The block of the row `year` has of its own.
fn row(year: i32) -> String {
    let (_, row) = ROWS
        .iter()
        .find(|(of, _)| *of == year)
        .expect("a row of its own");
    let mut out = format!(
        "-- Begin payroll figures from data/tax/ca/cpp_ei_{year}.yaml\ndef payroll{year} : Payroll where\n"
    );
    for (name, value) in stated(*row) {
        writeln!(out, "  {name} := {value}").unwrap();
    }
    out
}

/// The block for the table's row and what each later year changes of it.
pub fn lean() -> String {
    let mut out = row(TABLE);
    out.push_str("\ndef Payroll.inForce (year : ℕ) (p : Payroll) : Payroll :=\n");
    for pair in ROWS.windows(2).filter(|pair| pair[0].0 >= TABLE) {
        let changes: Vec<_> = stated(pair[1].1)
            .into_iter()
            .zip(stated(pair[0].1))
            .filter(|(new, old)| new != old)
            .map(|((name, value), _)| format!("{name} := {value}"))
            .collect();
        if !changes.is_empty() {
            writeln!(
                out,
                "  let p := if {} ≤ year then\n    {{ p with {} }}\n  else p",
                pair[1].0,
                changes.join(", ")
            )
            .unwrap();
        }
    }
    out.push_str("  p\n-- End payroll figures\n");
    out
}

/// The block for an earlier year's own row, before the table `lean` exports.
pub fn lean_of(year: i32) -> String {
    assert!(year < TABLE, "the table's years are `lean`'s");
    row(year) + "-- End payroll figures\n"
}

//! Only the dated inputs are generated. The definitions and the statutory
//! examples in the surrounding Lean source remain independent.
use std::fmt::Write;
use tax::ca::payroll::{Schedule, rows_by_year, schedule};

/// A row's fields, and the parameters standing for what it leaves unstated:
/// CPP2's band and rate, and the first additional rate (the base being the
/// rest of the stated CPP rate).
fn fields(p: Schedule) -> ([(&'static str, String); 8], Vec<&'static str>) {
    let rate = |n: u32| format!("⟨{n}, by decide⟩");
    let mut params = Vec::new();
    let additional = match p.yampe {
        Some(yampe) => format!("{}00 - {}00", yampe, p.ympe),
        None => {
            params.push("(additional : ℕ)");
            "additional".into()
        }
    };
    let (base, first) = match p.first_ppm {
        Some(first) => (rate(p.cpp_ppm - first), rate(first)),
        None => {
            params.push("(first : Rate)");
            (
                format!("⟨{} - first.millionths, by omega⟩", p.cpp_ppm),
                "first".into(),
            )
        }
    };
    let second = match p.cpp2_ppm {
        Some(second) => rate(second),
        None => {
            params.push("(second : Rate)");
            "second".into()
        }
    };
    let fields = [
        ("exemption", format!("{}00", p.exemption)),
        ("contributory", format!("{}00 - {}00", p.ympe, p.exemption)),
        ("additional", additional),
        ("insurable", format!("{}00", p.insurable)),
        ("base", base),
        ("first", first),
        ("second", second),
        ("ei", rate(p.ei_ppm)),
    ];
    (fields, params)
}

fn stated(p: Schedule) -> [(&'static str, String); 8] {
    let (fields, params) = fields(p);
    assert!(
        params.is_empty(),
        "the {} row leaves figures unstated",
        p.year
    );
    fields
}

pub fn lean() -> String {
    let rows = schedule();
    let mut out = String::from("-- Begin payroll figures from data/tax/ca/cpp_ei_2026.yaml\n");
    writeln!(out, "def payroll{} : Payroll where", rows[0].year).unwrap();
    for (name, value) in stated(rows[0]) {
        writeln!(out, "  {name} := {value}").unwrap();
    }
    out.push_str("\ndef Payroll.inForce (year : ℕ) (p : Payroll) : Payroll :=\n");
    for pair in rows.windows(2) {
        let changes: Vec<_> = stated(pair[1])
            .into_iter()
            .zip(stated(pair[0]))
            .filter(|(new, old)| new != old)
            .map(|((name, value), _)| format!("{name} := {value}"))
            .collect();
        if !changes.is_empty() {
            writeln!(
                out,
                "  let p := if {} ≤ year then\n    {{ p with {} }}\n  else p",
                pair[1].year,
                changes.join(", ")
            )
            .unwrap();
        }
    }
    out.push_str("  p\n-- End payroll figures\n");
    out
}

/// The block for an earlier year's own row, before the table `lean` exports:
/// what the row leaves unstated is a parameter of its definition.
pub fn lean_of(year: i32) -> String {
    assert!(year < schedule()[0].year, "the table's years are `lean`'s");
    let row = *rows_by_year()
        .iter()
        .find(|row| row.year == year)
        .expect("a row of its own");
    let (fields, params) = fields(row);
    let mut out = format!("-- Begin payroll figures from data/tax/ca/cpp_ei_{year}.yaml\n");
    let signature: String = params.iter().map(|p| format!(" {p}")).collect();
    writeln!(out, "def payroll{year}{signature} : Payroll where").unwrap();
    for (name, value) in fields {
        writeln!(out, "  {name} := {value}").unwrap();
    }
    out.push_str("-- End payroll figures\n");
    out
}

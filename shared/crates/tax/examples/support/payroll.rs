//! Only the dated inputs are generated. The definitions and the statutory
//! examples in the surrounding Lean source remain independent.
use std::fmt::Write;
use tax::ca::payroll::{Schedule, schedule};

fn fields(p: Schedule) -> [(&'static str, String); 8] {
    let rate = |n: u32| format!("⟨{n}, by decide⟩");
    [
        ("exemption", format!("{}00", p.exemption)),
        ("contributory", format!("{}00 - {}00", p.ympe, p.exemption)),
        ("additional", format!("{}00 - {}00", p.yampe, p.ympe)),
        ("insurable", format!("{}00", p.insurable)),
        ("base", rate(p.cpp_ppm - p.first_ppm)),
        ("first", rate(p.first_ppm)),
        ("second", rate(p.cpp2_ppm)),
        ("ei", rate(p.ei_ppm)),
    ]
}

pub fn lean() -> String {
    let rows = schedule();
    let mut out = String::from("-- Begin payroll figures from data/tax/ca/cpp_ei_2026.yaml\n");
    writeln!(out, "def payroll{} : Payroll where", rows[0].year).unwrap();
    for (name, value) in fields(rows[0]) {
        writeln!(out, "  {name} := {value}").unwrap();
    }
    out.push_str("\ndef Payroll.inForce (year : ℕ) (p : Payroll) : Payroll :=\n");
    for pair in rows.windows(2) {
        let changes: Vec<_> = fields(pair[1])
            .into_iter()
            .zip(fields(pair[0]))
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

//! Surgical goal-priority rewriting (ADR 0108 §8 — the `/plan` editor's write
//! seam).
//!
//! `config/household.yaml` is a hand-authored, heavily-commented document; a
//! serde round-trip would destroy it. This module edits ONLY the `priority:`
//! integer on each goal's line, in place, preserving every other byte —
//! indentation, trailing comments, ordering, everything.
//!
//! Goal ids come in three shapes (mirroring `compile.rs`'s desugar):
//! - a literal `goals:`-block entry (`- id: <goal_id>` … `priority: N`);
//! - a housing GRADE — goal id `{phase}_grade_r{n}` (1-based ladder order,
//!   ADR 0119: one tenure-agnostic goal per grade), priority on the grade's
//!   `flex_tiers` entry;
//! - the phase's OWN goal — goal id `{phase}_own`, priority on the phase's
//!   `own_priority:` line.
//!
//! The request must reassign the ENTIRE ranked stack: leximin needs a total
//! order (`validate_goals` enforces distinct priorities), and a complete
//! assignment is the only shape the `/plan` editor sends. Every edit is
//! verified by re-parsing the result and re-deriving the id → priority map —
//! a mismatch is a hard error, never a silent partial write.

use std::collections::BTreeMap;

use thiserror::Error;

use crate::schema::Plan;

#[derive(Debug, Error)]
pub enum PriorityEditError {
    #[error("yaml parse: {0}")]
    Yaml(#[from] serde_yaml::Error),
    #[error("unknown goal id '{0}' — not a goals: entry or derived housing goal")]
    UnknownGoal(String),
    #[error("request must cover every ranked goal; missing: {0:?}")]
    IncompleteAssignment(Vec<String>),
    #[error("priorities must be distinct (leximin total order); duplicated: {0}")]
    DuplicatePriority(u32),
    #[error("could not locate the `priority:` line for {0} in the YAML text")]
    SiteNotFound(String),
    #[error("post-edit verification failed for '{id}': wanted {want}, file reads {got}")]
    VerifyMismatch { id: String, want: u32, got: u32 },
}

/// Where a goal's priority integer lives in the YAML text.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Site {
    /// A literal `goals:`-block entry.
    GoalsEntry { id: String },
    /// The `i`-th (0-based) grade entry of `phase`'s `flex_tiers`.
    GradeTier { phase: String, tier_index: usize },
    /// The phase's `own_priority:` line (the single Own goal, ADR 0119).
    OwnPriority { phase: String },
}

/// The goal id each site answers to, in the derived-id scheme `compile.rs` uses.
fn site_map(plan: &Plan) -> Vec<(String, Site)> {
    let mut out: Vec<(String, Site)> = Vec::new();
    for g in &plan.goals {
        out.push((g.id.clone(), Site::GoalsEntry { id: g.id.clone() }));
    }
    for ph in &plan.housing_needs {
        for (tier_index, _tier) in ph.flex_tiers.iter().enumerate() {
            out.push((
                format!("{}_grade_r{}", ph.phase, tier_index + 1),
                Site::GradeTier {
                    phase: ph.phase.clone(),
                    tier_index,
                },
            ));
        }
        if ph.own_priority.is_some() {
            out.push((
                format!("{}_own", ph.phase),
                Site::OwnPriority {
                    phase: ph.phase.clone(),
                },
            ));
        }
    }
    out
}

/// Read the current `goal id → priority` map off a parsed plan (derived housing
/// goals included) — used for post-edit verification.
pub fn current_priorities(plan: &Plan) -> BTreeMap<String, u32> {
    let mut out = BTreeMap::new();
    for g in &plan.goals {
        out.insert(g.id.clone(), g.priority);
    }
    for ph in &plan.housing_needs {
        for (i, tier) in ph.flex_tiers.iter().enumerate() {
            out.insert(format!("{}_grade_r{}", ph.phase, i + 1), tier.priority);
        }
        if let Some(p) = ph.own_priority {
            out.insert(format!("{}_own", ph.phase), p);
        }
    }
    out
}

/// Rewrite `yaml` so the ranked stack carries exactly the priorities in `want`
/// (a COMPLETE `goal id → priority` assignment). Only `priority:` integers
/// change; every other byte survives.
pub fn set_goal_priorities(
    yaml: &str,
    want: &BTreeMap<String, u32>,
) -> Result<String, PriorityEditError> {
    let plan: Plan = serde_yaml::from_str(yaml)?;
    let sites = site_map(&plan);

    // Completeness: every ranked goal must be assigned…
    let missing: Vec<String> = sites
        .iter()
        .map(|(id, _)| id.clone())
        .filter(|id| !want.contains_key(id))
        .collect();
    if !missing.is_empty() {
        return Err(PriorityEditError::IncompleteAssignment(missing));
    }
    // …every assigned id must be a ranked goal…
    for id in want.keys() {
        if !sites.iter().any(|(sid, _)| sid == id) {
            return Err(PriorityEditError::UnknownGoal(id.clone()));
        }
    }
    // …and the assignment must be a total order.
    let mut seen = std::collections::BTreeSet::new();
    for p in want.values() {
        if !seen.insert(*p) {
            return Err(PriorityEditError::DuplicatePriority(*p));
        }
    }

    let mut text = yaml.to_string();
    for (id, site) in &sites {
        let priority = want[id];
        text = match site {
            Site::GoalsEntry { id } => edit_goals_entry(&text, id, priority)?,
            Site::GradeTier { phase, tier_index } => {
                edit_flex_tier(&text, phase, *tier_index, priority)?
            }
            Site::OwnPriority { phase } => edit_own_priority(&text, phase, priority)?,
        };
    }

    // Verify by re-parse: the edited document must read back EXACTLY `want`.
    let reparsed: Plan = serde_yaml::from_str(&text)?;
    let got = current_priorities(&reparsed);
    for (id, want_p) in want {
        match got.get(id) {
            Some(g) if g == want_p => {}
            Some(g) => {
                return Err(PriorityEditError::VerifyMismatch {
                    id: id.clone(),
                    want: *want_p,
                    got: *g,
                });
            }
            None => return Err(PriorityEditError::SiteNotFound(id.clone())),
        }
    }
    Ok(text)
}

/// Replace the integer on a `priority:` line, preserving indentation and any
/// trailing comment. Returns `None` if the line isn't a priority line.
fn rewrite_priority_line(line: &str, priority: u32) -> Option<String> {
    let indent_len = line.len() - line.trim_start().len();
    let (indent, rest) = line.split_at(indent_len);
    // A tier may open with its priority (`- priority: N`) — treat the dash as
    // part of the prefix.
    let (dash, rest) = match rest.strip_prefix("- ") {
        Some(r) => ("- ", r),
        None => ("", rest),
    };
    let rest = rest.strip_prefix("priority:")?;
    let after_key = rest.trim_start();
    let digits_len = after_key.chars().take_while(|c| c.is_ascii_digit()).count();
    if digits_len == 0 {
        return None;
    }
    let tail = &after_key[digits_len..];
    Some(format!("{indent}{dash}priority: {priority}{tail}"))
}

/// Edit the `priority:` line of the `goals:`-block entry with `- id: <id>`.
fn edit_goals_entry(text: &str, id: &str, priority: u32) -> Result<String, PriorityEditError> {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut in_entry = false;
    let mut entry_indent = 0usize;
    // Scan immutably, collect the single edit, apply after (keeps the scan
    // borrow-free; clippy's iterator form).
    let mut edit: Option<(usize, String)> = None;
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if let Some(rest) = trimmed.strip_prefix("- id:") {
            in_entry = rest.split_whitespace().next() == Some(id);
            entry_indent = indent;
            continue;
        }
        if in_entry {
            // A new sequence entry at the same indent ends this entry.
            if trimmed.starts_with("- ") && indent <= entry_indent {
                in_entry = false;
                continue;
            }
            if let Some(new_line) = rewrite_priority_line(line, priority) {
                edit = Some((i, new_line));
                break;
            }
        }
    }
    let Some((i, new_line)) = edit else {
        return Err(PriorityEditError::SiteNotFound(format!("goals entry {id}")));
    };
    lines[i] = new_line;
    Ok(rejoin(lines, text))
}

/// Edit the `priority:` line of the `i`-th (0-based) `flex_tiers:` item inside
/// the `- phase: <phase>` entry. Grade tiers are plain mappings (no `kind:`
/// discriminant since ADR 0119); a tier begins at each `- ` sequence item
/// directly under `flex_tiers:`, and its priority integer may sit on the
/// opener line (`- priority: N`) or an inner line (`priority: N`).
fn edit_flex_tier(
    text: &str,
    phase: &str,
    tier_index: usize,
    priority: u32,
) -> Result<String, PriorityEditError> {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut in_phase = false;
    let mut phase_indent = 0usize;
    let mut tiers_indent: Option<usize> = None; // indent of the `flex_tiers:` key
    let mut tier_seen = 0usize; // tiers encountered so far (1-based after increment)
    let mut tier_item_indent = 0usize;
    // Scan immutably, collect the single edit, apply after.
    let mut edit: Option<(usize, String)> = None;
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("- phase:") {
            in_phase = rest.split_whitespace().next() == Some(phase);
            phase_indent = indent;
            tiers_indent = None;
            continue;
        }
        if !in_phase {
            continue;
        }
        // Leaving the phase entry: a new same-indent sequence entry, or a
        // top-level key.
        if (trimmed.starts_with("- ") && indent <= phase_indent) || indent == 0 {
            in_phase = false;
            tiers_indent = None;
            continue;
        }
        if trimmed.starts_with("flex_tiers:") {
            tiers_indent = Some(indent);
            continue;
        }
        let Some(ti) = tiers_indent else { continue };
        // Leaving the flex_tiers block: any key back at (or above) its indent.
        if indent <= ti && !trimmed.starts_with("- ") {
            tiers_indent = None;
            continue;
        }
        if trimmed.starts_with("- ") && indent > ti {
            if tier_seen == 0 {
                tier_item_indent = indent;
            }
            if indent == tier_item_indent {
                tier_seen += 1;
            }
        }
        if tier_seen == tier_index + 1 {
            if let Some(new_line) = rewrite_priority_line(line, priority) {
                edit = Some((i, new_line));
                break;
            }
        }
    }
    let Some((i, new_line)) = edit else {
        return Err(PriorityEditError::SiteNotFound(format!(
            "phase '{phase}' grade tier #{}",
            tier_index + 1
        )));
    };
    lines[i] = new_line;
    Ok(rejoin(lines, text))
}

/// Edit the phase's `own_priority:` integer (the single Own goal, ADR 0119),
/// preserving indentation and any trailing comment.
fn edit_own_priority(text: &str, phase: &str, priority: u32) -> Result<String, PriorityEditError> {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut in_phase = false;
    let mut phase_indent = 0usize;
    let mut edit: Option<(usize, String)> = None;
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("- phase:") {
            in_phase = rest.split_whitespace().next() == Some(phase);
            phase_indent = indent;
            continue;
        }
        if !in_phase {
            continue;
        }
        if (trimmed.starts_with("- ") && indent <= phase_indent) || indent == 0 {
            in_phase = false;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("own_priority:") {
            let after_key = rest.trim_start();
            let digits_len = after_key.chars().take_while(|c| c.is_ascii_digit()).count();
            if digits_len == 0 {
                continue;
            }
            let tail = &after_key[digits_len..];
            let indent_str = &line[..indent];
            edit = Some((i, format!("{indent_str}own_priority: {priority}{tail}")));
            break;
        }
    }
    let Some((i, new_line)) = edit else {
        return Err(PriorityEditError::SiteNotFound(format!(
            "phase '{phase}' own_priority"
        )));
    };
    lines[i] = new_line;
    Ok(rejoin(lines, text))
}

/// Re-join edited lines, preserving the original's trailing-newline state.
fn rejoin(lines: Vec<String>, original: &str) -> String {
    let mut out = lines.join("\n");
    if original.ends_with('\n') {
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Synthetic plan (ADR 0078) with every site shape: two goals-block
    /// entries (one with a trailing comment), a housing phase with two GRADE
    /// tiers (ADR 0119 — one whole-house rent side) and an `own_priority`.
    const SYNTH: &str = r#"evaluation_date: 2026-01-01
members:
  - { name: a, birth_year: 1990, sex: male }
expenses:
  essential: []
  flexible:
    - name: fun
      amount_per_yr: 1200
      end_year: 2050
housing_needs:
  - phase: family
    spec: { neighbourhood: nicetown, type: condo, beds: 3, baths: 2, niceness_percentile: 50 }
    start_year: 2029
    end_year: 2050
    flex_tiers:
      - priority: 5           # grade 1
        rent_spec: { neighbourhood: nicetown, type: condo, beds: 3, baths: 2, niceness_percentile: 50 }
        buy_spec: { neighbourhood: nicetown, type: condo, beds: 3, baths: 2, niceness_percentile: 50 }
      - priority: 8           # grade 2
        rent_whole_house: true
        rent_spec: { neighbourhood: nicetown, beds: 5, baths: 2, niceness_percentile: 80 }
        buy_spec: { neighbourhood: nicetown, type: detached, beds: 5, baths: 2, niceness_percentile: 80 }
    own_priority: 6           # the tenure preference
goals:
  - id: travel
    priority: 9
    jnd: 0.03
    unit: { kind: fraction_of_cost_funded }
    binds:
      - lines: [fun]
  - id: gifts
    priority: 7                   # a load-bearing trailing comment
    jnd: 0.03
    unit: { kind: fraction_of_cost_funded }
    binds:
      - lines: [fun]
"#;

    fn want(pairs: &[(&str, u32)]) -> BTreeMap<String, u32> {
        pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
    }

    fn full(pairs: &[(&str, u32)]) -> BTreeMap<String, u32> {
        // The SYNTH stack: travel, gifts, 2 grades, the own goal.
        let mut m = want(&[
            ("travel", 9),
            ("gifts", 7),
            ("family_grade_r1", 5),
            ("family_grade_r2", 8),
            ("family_own", 6),
        ]);
        for (k, v) in pairs {
            m.insert(k.to_string(), *v);
        }
        m
    }

    #[test]
    fn identity_assignment_is_a_byte_identical_no_op() {
        let out = set_goal_priorities(SYNTH, &full(&[])).unwrap();
        assert_eq!(out, SYNTH);
    }

    #[test]
    fn goals_entry_edit_preserves_trailing_comment() {
        let out =
            set_goal_priorities(SYNTH, &full(&[("gifts", 3), ("family_grade_r1", 7)])).unwrap();
        assert!(
            out.contains("priority: 3                   # a load-bearing trailing comment"),
            "trailing comment must survive:\n{out}"
        );
    }

    #[test]
    fn grade_tiers_edit_independently_by_ladder_order() {
        let out = set_goal_priorities(
            SYNTH,
            &full(&[("family_grade_r1", 8), ("family_grade_r2", 5)]),
        )
        .unwrap();
        let plan: Plan = serde_yaml::from_str(&out).unwrap();
        let got = current_priorities(&plan);
        assert_eq!(got["family_grade_r1"], 8);
        assert_eq!(got["family_grade_r2"], 5);
        // Opener-line form (`- priority:`) and tier comments survive.
        assert!(out.contains("- priority: 8           # grade 1"));
        assert!(out.contains("- priority: 5           # grade 2"));
    }

    #[test]
    fn own_priority_edits_the_phase_line() {
        let out = set_goal_priorities(SYNTH, &full(&[("family_own", 2)])).unwrap();
        let plan: Plan = serde_yaml::from_str(&out).unwrap();
        assert_eq!(current_priorities(&plan)["family_own"], 2);
        assert!(
            out.contains("own_priority: 2           # the tenure preference"),
            "trailing comment must survive:\n{out}"
        );
    }

    #[test]
    fn only_priority_lines_change() {
        let out = set_goal_priorities(
            SYNTH,
            &full(&[("travel", 1), ("gifts", 9), ("family_own", 2)]),
        )
        .unwrap();
        let diff: Vec<(&str, &str)> = SYNTH
            .lines()
            .zip(out.lines())
            .filter(|(a, b)| a != b)
            .collect();
        assert_eq!(diff.len(), 3, "exactly the three priority lines: {diff:?}");
        assert!(diff.iter().all(|(a, _)| {
            let t = a.trim_start();
            t.starts_with("priority:") || t.starts_with("own_priority:")
        }));
    }

    #[test]
    fn incomplete_assignment_is_rejected() {
        let err = set_goal_priorities(SYNTH, &want(&[("travel", 1)])).unwrap_err();
        assert!(matches!(err, PriorityEditError::IncompleteAssignment(_)));
    }

    #[test]
    fn unknown_goal_is_rejected() {
        let err = set_goal_priorities(SYNTH, &full(&[("nope", 12)])).unwrap_err();
        assert!(matches!(err, PriorityEditError::UnknownGoal(_)));
    }

    #[test]
    fn duplicate_priorities_are_rejected() {
        let err = set_goal_priorities(SYNTH, &full(&[("travel", 7)])).unwrap_err();
        assert!(matches!(err, PriorityEditError::DuplicatePriority(7)));
    }
}

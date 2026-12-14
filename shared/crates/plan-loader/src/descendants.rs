//! Descendant lifecycle template + recursive materialization.
//!
//! A `DescendantTemplate` captures the generic shape of an adult
//! financial lifecycle — income streams, baseline essentials, baseline
//! flex, gift behavior toward one's own kids. The same template applies
//! to every Member: explicit children of the root household get their
//! adult phase from it; template-derived hypothetical descendants get
//! their entire lifecycle from it.
//!
//! Stream content is fully data-driven via the three `*_streams` lists —
//! Rust knows nothing about specific streams like housing/groceries/luxe.
//! YAML authors add, rename, or remove streams without touching this file.

use serde::Deserialize;

#[derive(Debug, Deserialize, Clone)]
pub struct DescendantTemplate {
    /// Age at which adulthood begins. Default `start_age` for any
    /// stream that omits it.
    pub career_start_age: i32,

    /// Income streams (career earnings, side income, etc.). Multi-phase
    /// salary curves are expressed as multiple entries with disjoint
    /// `start_age`/`end_age` windows.
    #[serde(default)]
    pub income_streams: Vec<TemplateStream>,
    /// Essentials (must-fund) recurring cashflows for the adult phase.
    #[serde(default)]
    pub essential_streams: Vec<TemplateStream>,
    /// Flex (discretionary) recurring cashflows for the adult phase.
    #[serde(default)]
    pub flexible_streams: Vec<TemplateStream>,

    #[serde(default)]
    pub num_kids: u32,
    #[serde(default = "default_first_birth_age")]
    pub kids_birth_age_first: i32,
    #[serde(default = "default_gap_years")]
    pub kids_birth_gap_years: i32,

    /// Annual-exclusion gift size per donor per recipient, real USD.
    /// Materialization generates one gift cashflow per (donor, recipient)
    /// pair at this amount, running from the recipient's birth year for
    /// the donor's plausible lifetime (cashflow projection consumes
    /// `MemberDeceased` events and caps gifts at the donor's sampled
    /// death — see `crates/cashflow/src/projection.rs` preamble).
    #[serde(default = "default_gift_amount")]
    pub gift_per_donor_per_recipient_real: f64,

    /// Whether materialized descendants get a synthetic partner past
    /// age 30 (so H-R household type = couple, δ=0.024).
    #[serde(default = "default_has_partner")]
    pub has_partner: bool,
}

#[derive(Debug, Deserialize, Clone)]
pub struct TemplateStream {
    pub name: String,
    pub amount_per_yr: f64,
    #[serde(default)]
    pub real_growth_rate: f64,
    /// Age at which the stream begins. Defaults to `career_start_age`.
    #[serde(default)]
    pub start_age: Option<i32>,
    /// Age at which the stream ends. Defaults to `career_start_age + 100`
    /// (lifelong; mortality sampler caps actual scoring).
    #[serde(default)]
    pub end_age: Option<i32>,
}

fn default_first_birth_age() -> i32 {
    30
}
fn default_gap_years() -> i32 {
    3
}
fn default_gift_amount() -> f64 {
    19000.0
}
fn default_has_partner() -> bool {
    true
}

use crate::schema::{Expenses, Member, Plan, RecurringCashflow, SexYaml};

#[derive(Debug)]
pub struct ExpandedPlan {
    pub plan: Plan,
    /// Per-Member standalone Plans built from the template. Indexed
    /// by Member name. Includes existing-Member-derived Plans (their
    /// adult phase) and hypothetical-descendant Plans (the full thing).
    pub plans_by_member: std::collections::HashMap<String, Plan>,
}

#[derive(Debug, thiserror::Error)]
pub enum ExpansionError {
    #[error("descendants entry references unknown member '{0}'")]
    UnknownMember(String),
    #[error(
        "descendants entry must declare exactly one of `members` or `count` (found neither or both)"
    )]
    AmbiguousDecl,
    #[error("override count ({n}) does not match declared count ({count})")]
    OverrideCountMismatch { n: usize, count: u32 },
}

pub fn expand_descendants(
    mut plan: Plan,
    template: &DescendantTemplate,
    depth: u32,
) -> Result<ExpandedPlan, ExpansionError> {
    let mut plans_by_member: std::collections::HashMap<String, Plan> = Default::default();

    // Pre-compute the list of adult donors in this household (members
    // who are adults at horizon start). Used to auto-generate gifts.
    let adult_donors: Vec<String> = plan
        .members
        .iter()
        .filter(|m| {
            if let Some(eval) = plan.evaluation_date {
                use chrono::Datelike;
                m.birth_year + 18 <= eval.year()
            } else {
                false
            }
        })
        .map(|m| m.name.clone())
        .collect();

    // --- Household-level descendants: apply template to existing Members ---
    let household_descendants = std::mem::take(&mut plan.descendants);
    for decl in &household_descendants {
        if decl.members.is_empty() && decl.count == 0 {
            continue;
        }
        if !decl.members.is_empty() && decl.count > 0 {
            return Err(ExpansionError::AmbiguousDecl);
        }
        for kid_name in &decl.members {
            let kid = plan
                .members
                .iter()
                .find(|m| &m.name == kid_name)
                .ok_or_else(|| ExpansionError::UnknownMember(kid_name.clone()))?;
            let kid_clone = kid.clone();
            apply_template_to_member(
                &mut plan.income,
                &mut plan.expenses.essential,
                &mut plan.expenses.flexible,
                &kid_clone,
                template,
                &adult_donors,
            );
            plans_by_member.insert(
                kid_name.clone(),
                materialize_standalone_plan(
                    kid_clone.name.clone(),
                    kid_clone.birth_year,
                    kid_clone.sex,
                    template,
                ),
            );
        }
    }
    plan.descendants = household_descendants;

    // --- Per-Member descendants: hypothetical kids at depth >= 1 ---
    if depth > 0 {
        // Materialized hypothetical descendants are CHILDREN of the
        // household, not adults. We push them into `plan.members` (so their
        // cashflows + mortality flow), and ALSO record their names in a
        // household-level `descendants:` decl so downstream membership
        // classification (compile.rs: child iff named in a household
        // `descendants:` block) recognizes them as children rather than
        // mistaking them for additional adult spouses. Without this, a
        // depth>=1 expansion would yield >2 "adults" and trip
        // CompileError::UnsupportedAdultCount.
        let mut materialized_child_names: Vec<String> = Vec::new();
        let snapshot: Vec<Member> = plan.members.clone();
        for parent_member in &snapshot {
            for decl in &parent_member.descendants {
                if decl.members.is_empty() && decl.count == 0 {
                    continue;
                }
                if !decl.members.is_empty() {
                    return Err(ExpansionError::AmbiguousDecl);
                }
                if !decl.overrides.is_empty() && decl.overrides.len() as u32 != decl.count {
                    return Err(ExpansionError::OverrideCountMismatch {
                        n: decl.overrides.len(),
                        count: decl.count,
                    });
                }
                for i in 0..decl.count as usize {
                    let (kid_name, kid_birth_year, kid_sex) = synth_descendant_identity(
                        &parent_member.name,
                        parent_member.birth_year,
                        template,
                        i,
                        &decl.overrides,
                    );
                    plan.members.push(Member {
                        name: kid_name.clone(),
                        birth_year: kid_birth_year,
                        sex: kid_sex,
                        descendants: if depth > 1 && template.num_kids > 0 {
                            vec![crate::schema::DescendantDecl {
                                count: template.num_kids,
                                ..Default::default()
                            }]
                        } else {
                            vec![]
                        },
                        heirs: None,
                        tax_facts: Default::default(),
                    });
                    materialized_child_names.push(kid_name.clone());
                    plan.expenses.flexible.push(gift_cashflow(
                        &parent_member.name,
                        &kid_name,
                        kid_birth_year,
                        template,
                    ));
                    plans_by_member.insert(
                        kid_name.clone(),
                        materialize_standalone_plan(
                            kid_name.clone(),
                            kid_birth_year,
                            kid_sex,
                            template,
                        ),
                    );
                }
            }
        }
        if !materialized_child_names.is_empty() {
            plan.descendants.push(crate::schema::DescendantDecl {
                members: materialized_child_names,
                ..Default::default()
            });
        }
    }

    // Recurse for deeper levels. Each descendant's expansion may
    // materialize *their* kids (root's next generation down); those
    // new Members and their auto-gen gift cashflows must propagate
    // up to root so the household's MemberDeceased machinery and
    // gift_target extraction see the full lineage. Otherwise depth=2
    // fails with "materialized member 'X_kid_Y_kid_Z' missing from
    // members map" at score time. The standalone plan's own essential/
    // flex/income streams stay LOCAL to the descendant's plan — root
    // doesn't directly fund those; only the gifts ride up.
    if depth > 1 {
        let snapshot: Vec<String> = plans_by_member.keys().cloned().collect();
        for name in snapshot {
            let kid_plan = plans_by_member.remove(&name).unwrap();
            let kid_members_before: std::collections::HashSet<String> =
                kid_plan.members.iter().map(|m| m.name.clone()).collect();
            let kid_flex_before: std::collections::HashSet<String> = kid_plan
                .expenses
                .flexible
                .iter()
                .map(|cf| cf.name.clone())
                .collect();
            let expanded_kid = expand_descendants(kid_plan, template, depth - 1)?;
            // Propagate newly-added members up to root, deduping by name.
            // Track which propagated members are children (descendants of the
            // descendant) so they can be registered in root's household
            // `descendants:` block below — without this, propagated
            // great-grandkids would be misclassified as adults at compile.
            let kid_child_names: std::collections::HashSet<&str> = expanded_kid
                .plan
                .descendants
                .iter()
                .flat_map(|d| d.members.iter())
                .map(|s| s.as_str())
                .collect();
            let mut propagated_child_names: Vec<String> = Vec::new();
            for m in &expanded_kid.plan.members {
                if !kid_members_before.contains(&m.name)
                    && !plan.members.iter().any(|rm| rm.name == m.name)
                {
                    plan.members.push(m.clone());
                    if kid_child_names.contains(m.name.as_str()) {
                        propagated_child_names.push(m.name.clone());
                    }
                }
            }
            if !propagated_child_names.is_empty() {
                plan.descendants.push(crate::schema::DescendantDecl {
                    members: propagated_child_names,
                    ..Default::default()
                });
            }
            // Propagate newly-added gift cashflows up to root, deduping by name.
            for cf in &expanded_kid.plan.expenses.flexible {
                if !kid_flex_before.contains(&cf.name)
                    && !plan.expenses.flexible.iter().any(|rcf| rcf.name == cf.name)
                {
                    plan.expenses.flexible.push(cf.clone());
                }
            }
            plans_by_member.insert(name, expanded_kid.plan);
            for (gk, gk_plan) in expanded_kid.plans_by_member {
                plans_by_member.insert(gk, gk_plan);
            }
        }
    }

    Ok(ExpandedPlan {
        plan,
        plans_by_member,
    })
}

fn apply_template_to_member(
    income: &mut Vec<RecurringCashflow>,
    essential: &mut Vec<RecurringCashflow>,
    flexible: &mut Vec<RecurringCashflow>,
    kid: &Member,
    template: &DescendantTemplate,
    adult_donors: &[String],
) {
    for stream in &template.income_streams {
        income.push(emit_stream(
            stream,
            &kid.name,
            kid.birth_year,
            template.career_start_age,
            0,
        ));
    }
    for stream in &template.essential_streams {
        essential.push(emit_stream(
            stream,
            &kid.name,
            kid.birth_year,
            template.career_start_age,
            0,
        ));
    }
    for stream in &template.flexible_streams {
        flexible.push(emit_stream(
            stream,
            &kid.name,
            kid.birth_year,
            template.career_start_age,
            1,
        ));
    }
    for donor in adult_donors {
        flexible.push(gift_cashflow(donor, &kid.name, kid.birth_year, template));
    }
}

/// Turn one template stream into a concrete `RecurringCashflow` for
/// the given member. Stream age windows are resolved against the
/// member's birth year and the template's `career_start_age` default.
fn emit_stream(
    stream: &TemplateStream,
    member: &str,
    birth_year: i32,
    career_start_age: i32,
    priority: u8,
) -> RecurringCashflow {
    let start_age = stream.start_age.unwrap_or(career_start_age);
    let end_age = stream.end_age.unwrap_or(career_start_age + 100);
    RecurringCashflow {
        name: format!("{}_{}", member, stream.name),
        member: Some(member.to_string()),
        amount_per_yr: stream.amount_per_yr,
        start_year: Some(birth_year + start_age),
        end_year: birth_year + end_age,
        real_growth_rate: stream.real_growth_rate,
        priority,
        beneficiary: None,
        tax_character: None,
        employer: None,
        // Default USD (the numéraire). Descendant career streams are
        // generic; a CAD descendant would set this in the template (bead 1th).
        currency: None,
        // Descendant adult-phase streams aren't surfaced in the Plan Viewer
        // (ADR 0101 self-describing fields are for the primary household).
        label: None,
        description: None,
        cadence: None,
    }
}

fn gift_cashflow(
    donor_name: &str,
    recipient_name: &str,
    recipient_birth_year: i32,
    template: &DescendantTemplate,
) -> RecurringCashflow {
    RecurringCashflow {
        name: format!("{}_gift_to_{}", donor_name, recipient_name),
        member: Some(donor_name.to_string()),
        amount_per_yr: template.gift_per_donor_per_recipient_real,
        start_year: Some(recipient_birth_year),
        end_year: recipient_birth_year + 100,
        real_growth_rate: 0.0,
        priority: 1,
        beneficiary: Some(recipient_name.to_string()),
        tax_character: None,
        employer: None,
        // IRS annual-exclusion gifts are USD-denominated (US-source intent).
        currency: None,
        label: None,
        description: None,
        cadence: None,
    }
}

fn synth_descendant_identity(
    parent_name: &str,
    parent_birth_year: i32,
    template: &DescendantTemplate,
    i: usize,
    overrides: &[crate::schema::DescendantOverride],
) -> (String, i32, SexYaml) {
    if let Some(ov) = overrides.get(i) {
        let sex = ov.sex.unwrap_or(if i % 2 == 0 {
            SexYaml::Male
        } else {
            SexYaml::Female
        });
        return (ov.name.clone(), ov.birth_year, sex);
    }
    let name = format!("{}_kid_{}", parent_name, i + 1);
    let by = parent_birth_year
        + template.kids_birth_age_first
        + (i as i32) * template.kids_birth_gap_years;
    let sex = if i % 2 == 0 {
        SexYaml::Male
    } else {
        SexYaml::Female
    };
    (name, by, sex)
}

fn materialize_standalone_plan(
    name: String,
    birth_year: i32,
    sex: SexYaml,
    template: &DescendantTemplate,
) -> Plan {
    let mut members = vec![Member {
        name: name.clone(),
        birth_year,
        sex,
        descendants: if template.num_kids > 0 {
            vec![crate::schema::DescendantDecl {
                count: template.num_kids,
                ..Default::default()
            }]
        } else {
            vec![]
        },
        heirs: None,
        tax_facts: Default::default(),
    }];
    if template.has_partner {
        let partner_sex = match sex {
            SexYaml::Male => SexYaml::Female,
            SexYaml::Female => SexYaml::Male,
        };
        members.push(Member {
            name: format!("{}_partner", name),
            birth_year: birth_year + 2,
            sex: partner_sex,
            descendants: vec![],
            heirs: None,
            tax_facts: Default::default(),
        });
    }

    let income: Vec<RecurringCashflow> = template
        .income_streams
        .iter()
        .map(|s| emit_stream(s, &name, birth_year, template.career_start_age, 0))
        .collect();
    let essential: Vec<RecurringCashflow> = template
        .essential_streams
        .iter()
        .map(|s| emit_stream(s, &name, birth_year, template.career_start_age, 0))
        .collect();
    let flexible: Vec<RecurringCashflow> = template
        .flexible_streams
        .iter()
        .map(|s| emit_stream(s, &name, birth_year, template.career_start_age, 1))
        .collect();

    Plan {
        evaluation_date: None,
        opening_tax_year: None,
        initial_wealth: 0.0,
        ca_net_capital_loss_carryforward: Default::default(),
        us_capital_loss_carryover: Default::default(),
        disability_insurance: Default::default(),
        hazards: Default::default(),
        tax: Default::default(),
        cash_buffer: Default::default(),
        preferences: Default::default(),
        housing_whole_house_rent_edge: Default::default(),
        members,
        income,
        expenses: Expenses {
            essential,
            flexible,
        },
        lump_sums: vec![],
        accounts: None,
        policy: None,
        descendants: vec![],
        goals: vec![],
        housing_needs: vec![],
        uncertainty: vec![],
        children: None,
        heirs: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn template_parses_invented_yaml() {
        let yaml = include_str!("../tests/fixtures/lifecycle.synthetic.yaml");
        let t: DescendantTemplate = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(t.career_start_age, 22);
        assert_eq!(t.num_kids, 1);
        assert!(t.has_partner);
        // Canonical template carries non-empty stream lists.
        assert!(!t.income_streams.is_empty());
        assert!(!t.essential_streams.is_empty());
        assert!(!t.flexible_streams.is_empty());
    }

    #[test]
    fn template_minimal_uses_defaults() {
        let yaml = r#"
career_start_age: 22
"#;
        let t: DescendantTemplate = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(t.kids_birth_age_first, 30);
        assert_eq!(t.gift_per_donor_per_recipient_real, 19000.0);
        assert!(t.has_partner);
        assert!(t.income_streams.is_empty());
        assert!(t.essential_streams.is_empty());
        assert!(t.flexible_streams.is_empty());
    }

    #[test]
    fn stream_age_defaults_to_career_start_and_career_start_plus_100() {
        let yaml = r#"
career_start_age: 23
essential_streams:
  - { name: housing, amount_per_yr: 42000 }
"#;
        let t: DescendantTemplate = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(t.essential_streams[0].start_age, None);
        assert_eq!(t.essential_streams[0].end_age, None);
        assert_eq!(t.essential_streams[0].real_growth_rate, 0.0);
    }
}

#[cfg(test)]
mod augmentation_tests {
    use super::*;
    use crate::schema::*;

    fn template() -> DescendantTemplate {
        DescendantTemplate {
            career_start_age: 23,
            income_streams: vec![
                TemplateStream {
                    name: "career_income_early".into(),
                    amount_per_yr: 60000.0,
                    real_growth_rate: 0.025,
                    start_age: Some(23),
                    end_age: Some(39),
                },
                TemplateStream {
                    name: "career_income_late".into(),
                    amount_per_yr: 90000.0,
                    real_growth_rate: 0.005,
                    start_age: Some(40),
                    end_age: Some(65),
                },
            ],
            essential_streams: vec![
                stream("housing", 18000.0, 0.0),
                stream("healthcare", 3000.0, 0.005),
                stream("groceries", 6000.0, 0.0),
                stream("transportation", 4000.0, 0.0),
            ],
            flexible_streams: vec![stream("luxe", 2000.0, 0.0), stream("travel", 5000.0, 0.0)],
            num_kids: 0,
            kids_birth_age_first: 30,
            kids_birth_gap_years: 3,
            gift_per_donor_per_recipient_real: 19000.0,
            has_partner: false,
        }
    }

    fn stream(name: &str, amount: f64, growth: f64) -> TemplateStream {
        TemplateStream {
            name: name.into(),
            amount_per_yr: amount,
            real_growth_rate: growth,
            start_age: None,
            end_age: None,
        }
    }

    fn parent_with_one_kid() -> Plan {
        Plan {
            evaluation_date: Some(chrono::NaiveDate::from_ymd_opt(2026, 5, 1).unwrap()),
            opening_tax_year: None,
            initial_wealth: 1_000_000.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![
                Member {
                    name: "parent_a".into(),
                    birth_year: 1970,
                    sex: SexYaml::Male,
                    descendants: vec![],
                    heirs: None,
                    tax_facts: Default::default(),
                },
                Member {
                    name: "parent_b".into(),
                    birth_year: 1975,
                    sex: SexYaml::Female,
                    descendants: vec![],
                    heirs: None,
                    tax_facts: Default::default(),
                },
                Member {
                    name: "child1".into(),
                    birth_year: 2027,
                    sex: SexYaml::Male,
                    descendants: vec![],
                    heirs: None,
                    tax_facts: Default::default(),
                },
            ],
            income: vec![],
            expenses: Expenses {
                essential: vec![],
                flexible: vec![],
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![DescendantDecl {
                members: vec!["child1".into()],
                ..Default::default()
            }],
            heirs: None,
        }
    }

    #[test]
    fn applying_template_emits_income_streams_with_explicit_ages() {
        let plan = parent_with_one_kid();
        let expanded = expand_descendants(plan, &template(), 0).unwrap();
        // Born 2027 + start_age 23 = 2050; end_age 39 = 2066.
        let early = expanded
            .plan
            .income
            .iter()
            .find(|cf| cf.name == "child1_career_income_early")
            .expect("expected child1_career_income_early");
        assert_eq!(early.start_year, Some(2050));
        assert_eq!(early.end_year, 2066);
        assert!((early.amount_per_yr - 60000.0).abs() < 1e-9);
        // Born 2027 + start_age 40 = 2067; end_age 65 = 2092.
        let late = expanded
            .plan
            .income
            .iter()
            .find(|cf| cf.name == "child1_career_income_late")
            .expect("expected child1_career_income_late");
        assert_eq!(late.start_year, Some(2067));
        assert_eq!(late.end_year, 2092);
    }

    #[test]
    fn applying_template_emits_essentials_and_flex_by_stream_name() {
        let plan = parent_with_one_kid();
        let expanded = expand_descendants(plan, &template(), 0).unwrap();
        let names: Vec<&str> = expanded
            .plan
            .expenses
            .essential
            .iter()
            .map(|cf| cf.name.as_str())
            .collect();
        assert!(names.contains(&"child1_housing"));
        assert!(names.contains(&"child1_healthcare"));
        assert!(names.contains(&"child1_groceries"));
        assert!(names.contains(&"child1_transportation"));
        let flex_names: Vec<&str> = expanded
            .plan
            .expenses
            .flexible
            .iter()
            .map(|cf| cf.name.as_str())
            .collect();
        assert!(flex_names.contains(&"child1_luxe"));
        assert!(flex_names.contains(&"child1_travel"));
    }

    #[test]
    fn stream_without_explicit_ages_defaults_to_career_start_and_plus_100() {
        let plan = parent_with_one_kid();
        let expanded = expand_descendants(plan, &template(), 0).unwrap();
        // Born 2027 + career_start_age 23 = 2050; lifelong end = 2127.
        let housing = expanded
            .plan
            .expenses
            .essential
            .iter()
            .find(|cf| cf.name == "child1_housing")
            .unwrap();
        assert_eq!(housing.start_year, Some(2050));
        assert_eq!(housing.end_year, 2150);
    }

    #[test]
    fn applying_template_generates_gifts_from_each_adult() {
        let plan = parent_with_one_kid();
        let expanded = expand_descendants(plan, &template(), 0).unwrap();
        let gifts: Vec<&RecurringCashflow> = expanded
            .plan
            .expenses
            .flexible
            .iter()
            .filter(|cf| cf.beneficiary.as_deref() == Some("child1"))
            .collect();
        // Two invented parents produce two gift streams to child1.
        assert_eq!(gifts.len(), 2);
        for g in &gifts {
            assert!((g.amount_per_yr - 19000.0).abs() < 1e-9);
        }
        let donors: std::collections::HashSet<&str> =
            gifts.iter().filter_map(|g| g.member.as_deref()).collect();
        assert!(donors.contains("parent_a"));
        assert!(donors.contains("parent_b"));
    }

    fn parent_with_kid_having_descendants() -> Plan {
        let mut plan = parent_with_one_kid();
        // Give child1 their own descendants block.
        if let Some(c) = plan.members.iter_mut().find(|m| m.name == "child1") {
            c.descendants = vec![DescendantDecl {
                count: 2,
                ..Default::default()
            }];
        }
        plan
    }

    #[test]
    fn depth_0_does_not_materialize_grandkids() {
        let plan = parent_with_kid_having_descendants();
        let expanded = expand_descendants(plan, &template(), 0).unwrap();
        // Only the 3 explicit Members. child1's descendants are not expanded.
        assert_eq!(expanded.plan.members.len(), 3);
    }

    #[test]
    fn depth_1_materializes_grandkids_as_members() {
        let plan = parent_with_kid_having_descendants();
        let expanded = expand_descendants(plan, &template(), 1).unwrap();
        // 3 originals + 2 grandkids = 5 members on the household plan.
        assert_eq!(expanded.plan.members.len(), 5);
        // 2 standalone grandkid Plans + 1 existing-Member-derived (child1).
        assert_eq!(expanded.plans_by_member.len(), 3);
    }

    #[test]
    fn depth_1_generates_gifts_from_child_to_grandkid() {
        let plan = parent_with_kid_having_descendants();
        let expanded = expand_descendants(plan, &template(), 1).unwrap();
        // child1's flex now has 2 gifts: child1_gift_to_child1_kid_1 and _2.
        let from_child1: Vec<&RecurringCashflow> = expanded
            .plan
            .expenses
            .flexible
            .iter()
            .filter(|cf| cf.member.as_deref() == Some("child1") && cf.beneficiary.is_some())
            .collect();
        assert_eq!(from_child1.len(), 2);
    }

    #[test]
    fn depth_2_materializes_great_grandkids() {
        let mut t = template();
        t.num_kids = 2;
        let plan = parent_with_kid_having_descendants();
        let expanded = expand_descendants(plan, &t, 2).unwrap();
        // 3 originals + 2 grandkids (child1_kid_1, child1_kid_2) +
        // 4 great-grandkids (child1_kid_*_kid_*) = 9.
        // Great-grandkids propagate to root.plan.members so the household's
        // MemberDeceased + gift-target machinery sees the full lineage
        // (otherwise CLI score fails with "missing from members map").
        assert_eq!(
            expanded.plan.members.len(),
            9,
            "expected 9 root members after d=2 propagation; got {:?}",
            expanded
                .plan
                .members
                .iter()
                .map(|m| &m.name)
                .collect::<Vec<_>>()
        );
        for n in [
            "child1_kid_1_kid_1",
            "child1_kid_1_kid_2",
            "child1_kid_2_kid_1",
            "child1_kid_2_kid_2",
        ] {
            assert!(
                expanded.plan.members.iter().any(|m| m.name == n),
                "expected great-grandkid {n} in root.plan.members"
            );
        }
        // Gift cashflows from grandkid to great-grandkid also propagate up
        // so root.plan funds the dynastic transfer chain.
        let gk_to_ggk_gifts: Vec<_> = expanded
            .plan
            .expenses
            .flexible
            .iter()
            .filter(|cf| {
                cf.member
                    .as_deref()
                    .map(|m| m.starts_with("child1_kid_"))
                    .unwrap_or(false)
                    && cf
                        .beneficiary
                        .as_deref()
                        .map(|b| b.contains("_kid_") && b.matches("_kid_").count() == 2)
                        .unwrap_or(false)
            })
            .collect();
        assert_eq!(
            gk_to_ggk_gifts.len(),
            4,
            "expected 4 grandkid→great-grandkid gifts propagated to root; got {}",
            gk_to_ggk_gifts.len()
        );
        // Standalone plans: 2 grandkids + 4 great-grandkids + 1 existing (child1) = 7.
        assert!(
            expanded.plans_by_member.len() >= 7,
            "expected >= 7 standalone plans at depth 2, got {}",
            expanded.plans_by_member.len()
        );
    }
}

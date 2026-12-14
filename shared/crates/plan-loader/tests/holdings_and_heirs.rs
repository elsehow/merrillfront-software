//! A plan file declares how each account is held and by whom, what each
//! country's tax treatment needs to know about each member at a death, and
//! who inherits from each member, as `shared/spec/Merrillfront/Core/Ownership/Spec.lean`
//! and `Household/Spec.lean` take them: a holding is alone, in common, or
//! joint with right of survivorship, its owners listed once with weights not
//! all zero, and a joint holding has two or more owners; each member's heirs
//! are listed once, with weights not all zero, and no member is their own
//! heir. Everything here is invented.

use domain::country::CountryCode;
use domain::id::MemberId;
use domain::tax_attribution::TaxAttribution;
use plan::{HouseholdEvent, PersonEvent};
use plan_loader::compile::{CompileError, CompiledPlan, compile};
use plan_loader::load_plan;
use plan_loader::schema::{HeirSpec, Plan};
use portfolio::AccountEvent;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::str::FromStr;

fn fixture(name: &str) -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("tests/fixtures");
    p.push(name);
    p
}

fn d(value: &str) -> Decimal {
    Decimal::from_str(value).unwrap()
}

/// Each opened account's legal owners and attribution, by name.
fn opened(
    compiled: &CompiledPlan,
    plan: &Plan,
) -> BTreeMap<String, (BTreeSet<MemberId>, TaxAttribution)> {
    let opened: Vec<_> = compiled
        .log
        .iter()
        .filter_map(|env| match portfolio::codec::account::decode(env) {
            Ok(AccountEvent::Opened {
                legal_owners,
                tax_attribution,
                ..
            }) => Some((legal_owners, tax_attribution)),
            _ => None,
        })
        .collect();
    plan.accounts
        .iter()
        .flatten()
        .map(|spec| spec.name.clone())
        .zip(opened)
        .collect()
}

fn person_events(compiled: &CompiledPlan) -> Vec<PersonEvent> {
    compiled
        .log
        .iter()
        .filter_map(|env| plan::codec::person::decode(env).ok())
        .collect()
}

/// Each member's heirs as named, by member, each heir with their share.
fn heirs_named(compiled: &CompiledPlan) -> BTreeMap<MemberId, Vec<(MemberId, Decimal)>> {
    let named: Vec<_> = compiled
        .log
        .iter()
        .filter_map(|env| match plan::codec::household::decode(env) {
            Ok(HouseholdEvent::HeirsNamed { member, heirs, .. }) => Some((
                member,
                heirs
                    .iter()
                    .map(|(member, share)| (*member, share.value()))
                    .collect(),
            )),
            _ => None,
        })
        .collect();
    let by_member: BTreeMap<_, _> = named.iter().cloned().collect();
    assert_eq!(by_member.len(), named.len(), "each member is named once");
    by_member
}

/// Heirs as a plan writes them.
fn heirs(list: &[(&str, f64)]) -> Vec<HeirSpec> {
    list.iter()
        .map(|(name, share)| HeirSpec {
            name: name.to_string(),
            share: *share,
        })
        .collect()
}

fn schema(name: &str) -> Plan {
    serde_yaml::from_str(&std::fs::read_to_string(fixture(name)).unwrap()).unwrap()
}

#[test]
fn a_plan_declares_joint_and_in_common_holdings_by_what_each_contributed() {
    let compiled = load_plan(fixture("joint_household.yaml")).unwrap();
    let plan = schema("joint_household.yaml");
    let [ada, ben] = ["ada", "ben"].map(|name| compiled.members[name]);
    let both = BTreeSet::from([ada, ben]);
    let accounts = opened(&compiled, &plan);
    let weights = |name: &str| {
        let (owners, attribution) = &accounts[name];
        assert_eq!(owners, &attribution.owners().into_iter().collect());
        let mut weights = attribution.weights();
        weights.sort();
        weights
    };
    let mut halves = vec![(ada, d("0.5")), (ben, d("0.5"))];
    halves.sort();
    let mut quarter = vec![(ada, d("0.25")), (ben, d("0.75"))];
    quarter.sort();
    let mut three_quarters = vec![(ada, d("0.75")), (ben, d("0.25"))];
    three_quarters.sort();

    assert!(accounts["Joint checking"].1.is_joint());
    assert_eq!(weights("Joint checking"), halves);
    assert!(accounts["Joint brokerage"].1.is_joint());
    assert_eq!(accounts["Joint brokerage"].0, both);
    assert_eq!(weights("Joint brokerage"), quarter);
    // `owners:` with no `holding:` is held in common.
    assert!(matches!(
        accounts["Brokerage in common"].1,
        TaxAttribution::SplitByContribution(_)
    ));
    assert_eq!(weights("Brokerage in common"), three_quarters);
    assert_eq!(accounts["RRSP"].1, TaxAttribution::SoleOwner(ada));
    assert_eq!(accounts["TFSA"].1, TaxAttribution::SoleOwner(ben));
    // The joint brokerage's income is divided by what each contributed.
    let parts = accounts["Joint brokerage"].1.divide(d("90"));
    assert!(parts.contains(&(ada, d("22.5"))) && parts.contains(&(ben, d("67.5"))));
}

#[test]
fn a_plan_declares_citizenship_residence_and_the_election_per_member() {
    let compiled = load_plan(fixture("joint_household.yaml")).unwrap();
    let id = |name: &str| compiled.members[name];
    let events = person_events(&compiled);
    let citizenship: BTreeMap<MemberId, Vec<CountryCode>> = events
        .iter()
        .filter_map(|event| match event {
            PersonEvent::Birthed {
                id, citizenship, ..
            } => Some((*id, citizenship.clone())),
            _ => None,
        })
        .collect();
    assert_eq!(citizenship[&id("ada")], vec![CountryCode::US]);
    assert_eq!(citizenship[&id("ben")], vec![CountryCode::US]);
    assert_eq!(citizenship[&id("cy")], Vec::<CountryCode>::new());
    // Only Ben differs from the default, resident in Canada with no
    // election, so only he is declared.
    let declared: Vec<_> = events
        .iter()
        .filter_map(|event| match event {
            PersonEvent::DeathTaxFactsDeclared {
                person,
                resident_in_canada,
                elects_out_of_rollover,
            } => Some((*person, *resident_in_canada, *elects_out_of_rollover)),
            _ => None,
        })
        .collect();
    assert_eq!(declared, vec![(id("ben"), false, false)]);
}

/// Each member names their own heirs, in shares, as `Household.heirs` does.
/// A member who names none takes the plan's top-level `heirs:`, or else the
/// children named in `descendants:` equally, less themselves either way.
#[test]
fn each_member_names_their_own_heirs_or_takes_the_default() {
    let compiled = load_plan(fixture("joint_household.yaml")).unwrap();
    let [ada, ben, cy, di] = ["ada", "ben", "cy", "di"].map(|name| compiled.members[name]);
    let sorted = |mut heirs: Vec<(MemberId, Decimal)>| {
        heirs.sort();
        heirs
    };
    // Ben names Di; Ada, Cy and Di take the plan's heirs, three to one, less
    // themselves.
    assert_eq!(
        heirs_named(&compiled),
        BTreeMap::from([
            (ada, sorted(vec![(cy, d("0.75")), (di, d("0.25"))])),
            (ben, vec![(di, d("1"))]),
            (cy, vec![(di, d("1"))]),
            (di, vec![(cy, d("1"))]),
        ])
    );

    // Without the plan's `heirs:`, the children named in `descendants:`
    // inherit equally from whoever names no one; Ben's are still his own.
    let mut plan = schema("joint_household.yaml");
    plan.heirs = None;
    let compiled = compile(plan).unwrap();
    let [ada, ben, cy, di] = ["ada", "ben", "cy", "di"].map(|name| compiled.members[name]);
    assert_eq!(
        heirs_named(&compiled),
        BTreeMap::from([
            (ada, sorted(vec![(cy, d("0.5")), (di, d("0.5"))])),
            (ben, vec![(di, d("1"))]),
            (cy, vec![(di, d("1"))]),
            (di, vec![(cy, d("1"))]),
        ])
    );

    // A member the default leaves with no one has no heirs: Cy, when the
    // plan's heirs are Cy alone.
    let mut plan = schema("joint_household.yaml");
    plan.heirs = Some(heirs(&[("cy", 1.)]));
    let compiled = compile(plan).unwrap();
    let [ada, ben, cy, di] = ["ada", "ben", "cy", "di"].map(|name| compiled.members[name]);
    assert_eq!(
        heirs_named(&compiled),
        BTreeMap::from([
            (ada, vec![(cy, d("1"))]),
            (ben, vec![(di, d("1"))]),
            (di, vec![(cy, d("1"))]),
        ])
    );

    // With no children and no one named, no one is.
    let mut plan = schema("joint_household.yaml");
    plan.heirs = None;
    plan.descendants.clear();
    plan.members.retain(|m| m.name == "ada" || m.name == "ben");
    plan.members[1].heirs = None;
    assert!(heirs_named(&compile(plan).unwrap()).is_empty());
}

/// A plan with one `owner` per account loads as it always has: every
/// account held alone, no facts declared beyond the defaults, and no heirs.
#[test]
fn a_plan_with_one_owner_per_account_loads_unchanged() {
    let mut path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    path.pop();
    path.pop();
    path.push("data/fixtures/multi_account_smoke.yaml");
    let compiled = load_plan(&path).unwrap();
    let plan: Plan = serde_yaml::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let owner = compiled.members["example_owner"];
    for (owners, attribution) in opened(&compiled, &plan).into_values() {
        assert_eq!(owners, BTreeSet::from([owner]));
        assert_eq!(attribution, TaxAttribution::SoleOwner(owner));
    }
    assert!(
        !person_events(&compiled)
            .iter()
            .any(|e| matches!(e, PersonEvent::DeathTaxFactsDeclared { .. }))
    );
    assert!(heirs_named(&compiled).is_empty());
}

/// What cannot be written down in the specification is refused here: an
/// account with no owner or two ways of naming them, an owner who is not a
/// member or is listed twice, weights below zero or all zero, a joint holding
/// with one owner, an account held alone by two; and heirs, the plan's or a
/// member's own, who are not members, are listed twice, weigh below zero or
/// nothing, or are no one, and a member who is their own heir.
/// A change to a plan.
type Change = Box<dyn Fn(&mut Plan)>;

#[test]
fn a_holding_or_heirs_that_cannot_be_written_down_is_refused() {
    let base = schema("joint_household.yaml");
    let refused = |change: &dyn Fn(&mut Plan)| {
        let mut plan = base.clone();
        change(&mut plan);
        compile(plan).err().map(|e| e.to_string())
    };
    let owners = |plan: &mut Plan, list: &[(&str, f64)]| {
        let account = &mut plan.accounts.as_mut().unwrap()[1];
        account.owners = Some(
            list.iter()
                .map(|(name, contributed)| {
                    serde_yaml::from_str(&format!("{{name: {name}, contributed: {contributed}}}"))
                        .unwrap()
                })
                .collect(),
        );
    };
    let cases: Vec<(&str, Change)> = vec![
        (
            "not both",
            Box::new(|plan: &mut Plan| {
                plan.accounts.as_mut().unwrap()[1].owner = Some("ada".into())
            }),
        ),
        (
            "no owner",
            Box::new(|plan: &mut Plan| plan.accounts.as_mut().unwrap()[1].owners = None),
        ),
        (
            "unknown owner",
            Box::new(move |plan: &mut Plan| owners(plan, &[("ada", 1.), ("zed", 1.)])),
        ),
        (
            "listed twice",
            Box::new(move |plan: &mut Plan| owners(plan, &[("ada", 1.), ("ada", 1.)])),
        ),
        (
            "below zero",
            Box::new(move |plan: &mut Plan| owners(plan, &[("ada", -1.), ("ben", 2.)])),
        ),
        (
            "all zero",
            Box::new(move |plan: &mut Plan| owners(plan, &[("ada", 0.), ("ben", 0.)])),
        ),
        (
            "two or more owners",
            Box::new(move |plan: &mut Plan| owners(plan, &[("ada", 1.)])),
        ),
        (
            "held alone has one owner",
            Box::new(|plan: &mut Plan| {
                plan.accounts.as_mut().unwrap()[1].holding =
                    Some(plan_loader::schema::HoldingYaml::Alone)
            }),
        ),
        (
            "heirs: unknown member",
            Box::new(|plan: &mut Plan| {
                plan.heirs.as_mut().unwrap()[0].name = "zed".into();
            }),
        ),
        (
            "heirs: the weights are all zero",
            Box::new(|plan: &mut Plan| {
                for heir in plan.heirs.as_mut().unwrap() {
                    heir.share = 0.;
                }
            }),
        ),
        (
            "heirs: names no one",
            Box::new(|plan: &mut Plan| plan.heirs = Some(vec![])),
        ),
        (
            "member 'ben': heirs: unknown member 'zed'",
            Box::new(|plan: &mut Plan| plan.members[1].heirs = Some(heirs(&[("zed", 1.)]))),
        ),
        (
            "member 'ben': heirs: 'di' is listed twice",
            Box::new(|plan: &mut Plan| {
                plan.members[1].heirs = Some(heirs(&[("di", 1.), ("di", 1.)]))
            }),
        ),
        (
            "member 'ben': heirs: 'cy' has a weight below zero",
            Box::new(|plan: &mut Plan| {
                plan.members[1].heirs = Some(heirs(&[("cy", -1.), ("di", 2.)]))
            }),
        ),
        (
            "member 'ben': heirs: the weights are all zero",
            Box::new(|plan: &mut Plan| {
                plan.members[1].heirs = Some(heirs(&[("cy", 0.), ("di", 0.)]))
            }),
        ),
        (
            "member 'ben': heirs: names no one",
            Box::new(|plan: &mut Plan| plan.members[1].heirs = Some(vec![])),
        ),
        (
            "member 'ben': heirs: 'ben' cannot be their own heir",
            Box::new(|plan: &mut Plan| {
                plan.members[1].heirs = Some(heirs(&[("ben", 1.), ("di", 1.)]))
            }),
        ),
    ];
    for (expected, change) in cases {
        let error = refused(&*change).unwrap_or_else(|| panic!("{expected}: accepted"));
        assert!(error.contains(expected), "{expected}: {error}");
    }
    // An owner who contributed nothing is still an owner, and an heir who
    // takes nothing is still an heir.
    let mut plan = base.clone();
    owners(&mut plan, &[("ada", 0.), ("ben", 1.)]);
    plan.members[1].heirs = Some(heirs(&[("cy", 0.), ("di", 1.)]));
    assert!(compile(plan).is_ok());
    // A member's heirs that cannot be written down are refused even when the
    // plan's would do, and the error names the member.
    let mut plan = base.clone();
    plan.members[0].heirs = Some(heirs(&[("ada", 1.)]));
    assert!(matches!(
        compile(plan),
        Err(CompileError::MemberHeirs { member, .. }) if member == "ada"
    ));
    // And the error type names the account.
    let mut plan = base;
    plan.accounts.as_mut().unwrap()[1].owners = None;
    assert!(matches!(
        compile(plan),
        Err(CompileError::AccountOwnership { account, .. }) if account == "Joint brokerage"
    ));
}

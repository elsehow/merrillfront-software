//! Invented event-log lifecycle and durability example.
//!
//! Four fictional people exercise founding, birth, marriage, parenthood,
//! jurisdiction assignment, dependent membership and death. Reopening the
//! on-disk log must reproduce both household and person projections exactly.

use std::collections::BTreeSet;

use domain::country::{CaProvince, CountryCode};
use domain::currency::{Currency, USD};
use domain::household::{HouseholdRole, MemberExitReason, RelationshipKind};
use domain::id::{EventId, HouseholdId, MemberId};
use domain::jurisdiction::Jurisdiction;
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SystemActor, project};
use plan::{
    HouseholdEvent, HouseholdProjection, PersonEvent, PersonProjection, build_event,
    build_person_event,
};
use rust_decimal::Decimal;
use tempfile::TempDir;

use test_support::ymd;
fn ts(date: Date) -> Timestamp {
    Timestamp::from_date(date)
}

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

#[test]
fn worked_example_full_household_lifecycle() {
    // -------- Setup: tempdir-backed event log --------
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    // Stable IDs we'll reference through the scenario.
    let hh_id = HouseholdId::new();
    let founder = MemberId::new();
    let partner = MemberId::new();
    let kid = MemberId::new();
    let grandma = MemberId::new();

    // -------- Build + append the event sequence --------
    {
        let mut log = EventLog::open(&log_path).expect("open empty log");

        // 1. Found the household.
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh_id,
                founding_member: founder,
            },
            EventId::new(),
            ts(ymd(2008, 1, 1)),
            actor(),
        ))
        .unwrap();

        // 2. Birth Founder + assign three jurisdictions.
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: founder,
                dob: ymd(1970, 1, 1),
                citizenship: vec![CountryCode::US],
                sex: Sex::Male,
            },
            EventId::new(),
            ts(ymd(2008, 1, 1)),
            actor(),
        ))
        .unwrap();
        for juris in [
            Jurisdiction::UsFederal,
            Jurisdiction::CaFederal,
            Jurisdiction::CaProvince(CaProvince::BC),
        ] {
            log.append(build_person_event(
                &PersonEvent::TaxJurisdictionAssigned {
                    person: founder,
                    juris,
                },
                EventId::new(),
                ts(ymd(2008, 1, 1)),
                actor(),
            ))
            .unwrap();
        }

        // 3. Partner arrives.
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: partner,
                dob: ymd(1975, 1, 1),
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            ts(ymd(2009, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh_id,
                member: partner,
                role: HouseholdRole::Partner,
            },
            EventId::new(),
            ts(ymd(2009, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MarriageRecorded {
                household: hh_id,
                members: (founder, partner),
            },
            EventId::new(),
            ts(ymd(2009, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::TaxJurisdictionAssigned {
                person: partner,
                juris: Jurisdiction::CaFederal,
            },
            EventId::new(),
            ts(ymd(2009, 1, 1)),
            actor(),
        ))
        .unwrap();

        // 4. Child arrives.
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: kid,
                dob: ymd(2010, 1, 1),
                citizenship: vec![CountryCode::US, CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            ts(ymd(2010, 1, 1)),
            actor(),
        ))
        .unwrap();
        let mut parents = BTreeSet::new();
        parents.insert(founder);
        parents.insert(partner);
        log.append(build_event(
            &HouseholdEvent::ChildBorn {
                household: hh_id,
                child: kid,
                parents,
            },
            EventId::new(),
            ts(ymd(2010, 1, 1)),
            actor(),
        ))
        .unwrap();

        // 6. Grandma (Founder's mother) joins as a Dependent. Born long ago;
        // joined the household when she could no longer live alone.
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: grandma,
                dob: ymd(1940, 1, 1),
                citizenship: vec![CountryCode::US],
                sex: Sex::Female,
            },
            EventId::new(),
            ts(ymd(2012, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh_id,
                member: grandma,
                role: HouseholdRole::Dependent,
            },
            EventId::new(),
            ts(ymd(2012, 1, 1)),
            actor(),
        ))
        .unwrap();

        // 7. Grandma dies. Tests the cross-family read in PersonProjection
        // (sets `died_at` on the Person) AND the HouseholdProjection mutation
        // (sets `exited_at` + `exit_reason` on MemberInHousehold).
        let died_at = ymd(2020, 1, 1);
        log.append(build_event(
            &HouseholdEvent::MemberDeceased {
                household: hh_id,
                member: grandma,
                wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
            },
            EventId::new(),
            ts(died_at),
            actor(),
        ))
        .unwrap();
    }

    // -------- First projection (from in-memory log we just wrote) --------
    let log = EventLog::open(&log_path).expect("reopen log");
    let household = project(&log, &HouseholdProjection, None)
        .expect("household projection")
        .expect("household initialized by Founded");
    let people = project(&log, &PersonProjection, None).expect("person projection");

    // Household shape: 4 members, 1 marriage, 2 parent-child, grandma exited.
    assert_eq!(household.id, hh_id);
    assert_eq!(household.founded_at, ymd(2008, 1, 1));
    assert_eq!(
        household.members.len(),
        4,
        "founder + partner + kid + grandma"
    );
    assert_eq!(household.members[&founder].role, HouseholdRole::Self_);
    assert_eq!(household.members[&partner].role, HouseholdRole::Partner);
    assert_eq!(household.members[&kid].role, HouseholdRole::Child);
    assert_eq!(household.members[&kid].joined_at, ymd(2010, 1, 1));
    assert_eq!(household.members[&grandma].role, HouseholdRole::Dependent);
    assert_eq!(household.members[&grandma].joined_at, ymd(2012, 1, 1));
    // Grandma's death: both exit fields set on the MemberInHousehold.
    assert_eq!(household.members[&grandma].exited_at, Some(ymd(2020, 1, 1)));
    assert_eq!(
        household.members[&grandma].exit_reason,
        Some(MemberExitReason::Death)
    );
    // Living members still have no exit.
    assert!(household.members[&founder].exited_at.is_none());
    assert!(household.members[&partner].exited_at.is_none());
    assert!(household.members[&kid].exited_at.is_none());

    let marriages: Vec<_> = household
        .relationships
        .iter()
        .filter(|r| r.kind == RelationshipKind::SpouseOf)
        .collect();
    assert_eq!(marriages.len(), 1);
    assert!(marriages[0].members.contains(&founder));
    assert!(marriages[0].members.contains(&partner));

    let parent_rels: Vec<_> = household
        .relationships
        .iter()
        .filter(|r| r.kind == RelationshipKind::ParentOf)
        .collect();
    assert_eq!(parent_rels.len(), 2, "one ParentOf per parent");
    for rel in &parent_rels {
        assert!(rel.members.contains(&kid));
        assert!(rel.members.contains(&founder) || rel.members.contains(&partner));
    }

    // People: each person's state.
    assert_eq!(people.len(), 4);
    let founder_p = &people[&founder];
    assert_eq!(founder_p.dob, ymd(1970, 1, 1));
    assert_eq!(founder_p.citizenship, vec![CountryCode::US]);
    assert_eq!(founder_p.tax_jurisdictions.len(), 3);
    assert!(founder_p.died_at.is_none());

    let partner_p = &people[&partner];
    assert_eq!(partner_p.citizenship, vec![CountryCode::CA]);
    assert_eq!(partner_p.tax_jurisdictions, vec![Jurisdiction::CaFederal]);

    let kid_p = &people[&kid];
    assert_eq!(kid_p.dob, ymd(2010, 1, 1));
    assert_eq!(kid_p.citizenship, vec![CountryCode::US, CountryCode::CA]);
    assert!(kid_p.tax_jurisdictions.is_empty());

    // Grandma: MemberDeceased should set `died_at` via the cross-family read
    // in PersonProjection. Confirms HouseholdEvent::MemberDeceased reaches
    // both projections from one event.
    let grandma_p = &people[&grandma];
    assert_eq!(grandma_p.dob, ymd(1940, 1, 1));
    assert_eq!(grandma_p.citizenship, vec![CountryCode::US]);
    assert_eq!(grandma_p.died_at, Some(ymd(2020, 1, 1)));

    // -------- Durability check: reopen log from disk + reproject --------
    let reopened = EventLog::open(&log_path).expect("reopen from disk");
    assert_eq!(
        reopened.len(),
        log.len(),
        "reopened log has same event count"
    );
    let household2 = project(&reopened, &HouseholdProjection, None)
        .expect("reprojection")
        .expect("reprojected household initialized");
    let people2 = project(&reopened, &PersonProjection, None).expect("reprojection");

    assert_eq!(
        household, household2,
        "household state must survive disk round-trip"
    );
    assert_eq!(people, people2, "person state must survive disk round-trip");
}

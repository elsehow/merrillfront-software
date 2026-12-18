//! Terminal-member detection (axis C of the settlement unification).
//!
//! Tax settlement needs to know the
//! LAST household death: its turn (for the terminal December/death-turn
//! settlement trigger) and its member (the `dying_member` passed to
//! `settle_year_terminal`). This is the single, member-aware decode.
//!
//! Pure-functional: a log fold, no I/O, no clock, no mutation.

use domain::id::MemberId;
use domain::time::Timestamp;
use events::EventLog;

/// Decode EVERY `HouseholdEvent::MemberDeceased` in `log`, in chronological
/// (turn) order, as `(occurred_at, member)`.
///
/// The per-settled-year TERMINAL members both tax orchestrations apply rule B
/// to are derived from this (via [`terminal_members_in_year`]). Every member
/// who dies DURING a settled year settles their CA return under terminal rule B
/// (ITA §111(2)) — not only the last death. A first
/// decedent's death-year loss bank must offset their death-year ordinary income
/// and then EXPIRE (no spousal transfer of a net-capital-loss carryforward),
/// exactly as ADR 0046 §4 specifies; the pre-fix code left a non-last
/// decedent's bank intact, stranding it and overstating death-year CA tax.
pub(crate) fn all_deaths(log: &EventLog) -> Vec<(Timestamp, MemberId)> {
    log.iter()
        .filter(|env| env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .filter_map(|env| match plan::codec::household::decode(env) {
            Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) => {
                Some((env.occurred_at, member))
            }
            _ => None,
        })
        .collect()
}

/// The household's facts as the tax engine reads them, from the log: each
/// member, in the order the household lists them, with their date of birth
/// and the day they died, if they have; US citizens resident in Canada, the
/// first two married to each other. Every member the log records has a date
/// of birth (a plan's `birth_year`); a log that cannot be read is refused.
pub fn household_from_log(
    log: &EventLog,
) -> Result<tax::engine::Household, crate::settle::SettleError> {
    let snapshot = sim::household_state::HouseholdSnapshot::from_log(log)
        .map_err(|e| crate::settle::SettleError::Household(e.to_string()))?;
    let deaths = all_deaths(log);
    let mut members: Vec<MemberId> = snapshot.all_member_ids().collect();
    members.sort();
    let mut people = Vec::new();
    for member in members {
        let born = snapshot
            .dob_of(member)
            .ok_or(tax::engine::EngineError::NoDateOfBirth(member))?;
        people.push(tax::engine::Person {
            died: deaths
                .iter()
                .find(|(_, m)| *m == member)
                .map(|(at, _)| at.date()),
            ..tax::engine::Person::citizen_in_canada(member, born)
        });
    }
    let spouses = (people.len() >= 2).then_some((0, 1));
    Ok(tax::engine::Household { people, spouses })
}

//! Relationship eligibility for the existing exact replacement allocator.
//! The plan owns marriage facts; this module adds no independent tax formula.
use super::*;
use domain::household::RelationshipKind;
use std::collections::BTreeSet;

pub const MATCHING_CONTRACT: &str = "same_owner_and_plan_spouses_v1";
pub const SPOUSE_IRA_ASSUMPTION: &str = "us_spouse_ira_permanent_denial_assumed";

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Marriage {
    members: [MemberId; 2],
    started_at: Date,
    ended_at: Option<Date>,
}

impl Marriage {
    fn contains(&self, member: MemberId, at: Date) -> bool {
        self.members.contains(&member)
            && at >= self.started_at
            && self.ended_at.is_none_or(|end| at < end)
    }
}

pub(super) fn validate(marriages: &[Marriage]) -> Result<(), &'static str> {
    for (i, marriage) in marriages.iter().enumerate() {
        if marriage.members[0] >= marriage.members[1]
            || marriage.ended_at.is_some_and(|at| at < marriage.started_at)
            || (i > 0 && marriages[i - 1] >= *marriage)
        {
            return Err("invalid replacement marriage history");
        }
        for prior in &marriages[..i] {
            if prior.members.iter().any(|m| marriage.members.contains(m))
                && prior.ended_at.is_none_or(|end| marriage.started_at < end)
                && marriage.ended_at.is_none_or(|end| prior.started_at < end)
            {
                return Err("overlapping replacement marriage history");
            }
        }
    }
    Ok(())
}

/// Actual native mode and tax-rule assumptions encountered on this path.
/// This is scope evidence, not legal certification or a deductible-loss claim.
#[derive(Debug, Clone, serde::Serialize)]
pub struct Status {
    pub mode: &'static str,
    pub inheritance_policy: &'static str,
    pub spousal_relationships: usize,
    pub assumptions_used: BTreeSet<String>,
}

/// The plan's marriages, each ending when it ends or one spouse leaves the
/// household.
fn marriages(household: &plan::Household) -> Result<Vec<Marriage>, &'static str> {
    let mut marriages = Vec::new();
    for relationship in &household.relationships {
        if relationship.kind != RelationshipKind::SpouseOf {
            continue;
        }
        let members: [MemberId; 2] = relationship
            .members
            .iter()
            .copied()
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "marriage requires two members")?;
        let mut end = relationship.ended_at;
        for member in members {
            let person = household
                .members
                .get(&member)
                .ok_or("marriage member is absent")?;
            if person.joined_at > relationship.started_at {
                return Err("marriage precedes household membership");
            }
            if let Some(exited) = person.exited_at {
                end = Some(end.map_or(exited, |old| old.min(exited)));
            }
        }
        marriages.push(Marriage {
            members,
            started_at: relationship.started_at,
            ended_at: end,
        });
    }
    marriages.sort();
    validate(&marriages)?;
    Ok(marriages)
}

impl PortfolioState {
    /// Without a pooled book, bind the plan's marriages: a spouse's purchase
    /// replaces a loss (Pub. 550; ITA s. 251.1(1)(a)). Binding the same
    /// marriages again changes nothing.
    pub fn bind_unbound_replacement_household(
        &mut self,
        household: &plan::Household,
    ) -> Result<(), &'static str> {
        let marriages = marriages(household)?;
        let journal = &mut self.replacement_journal;
        match &journal.spousal_scope {
            Some(old) if *old != marriages => Err("replacement marriage scope changed"),
            Some(_) => Ok(()),
            None => {
                journal.spousal_scope = Some(marriages);
                Ok(())
            }
        }
    }

    pub fn us_replacement_status(&self) -> Status {
        let journal = &self.replacement_journal;
        Status {
            mode: "unbound_spousal_scope",
            spousal_relationships: journal.spousal_scope.as_ref().map_or(0, Vec::len),
            inheritance_policy: "unresolved",
            assumptions_used: BTreeSet::new(),
        }
    }
}

pub(super) fn spouses(
    scope: Option<&[Marriage]>,
    seller: MemberId,
    buyer: MemberId,
    sold: Date,
    bought: Date,
) -> bool {
    seller != buyer
        && scope.is_some_and(|marriages| {
            marriages.iter().any(|marriage| {
                marriage.contains(seller, sold)
                    && marriage.contains(buyer, bought)
                    && marriage.contains(seller, bought)
                    && marriage.contains(buyer, sold)
            })
        })
}

#[cfg(test)]
pub(crate) fn test_household(
    a: MemberId,
    b: MemberId,
    started: Date,
    ended: Option<Date>,
) -> plan::Household {
    plan::Household {
        id: domain::id::HouseholdId::new(),
        founded_at: started,
        members: [a, b]
            .into_iter()
            .map(|member| {
                (
                    member,
                    plan::MemberInHousehold {
                        member,
                        role: domain::household::HouseholdRole::Partner,
                        joined_at: started,
                        exited_at: None,
                        exit_reason: None,
                    },
                )
            })
            .collect(),
        relationships: vec![plan::Relationship {
            kind: RelationshipKind::SpouseOf,
            members: [a, b].into(),
            started_at: started,
            ended_at: ended,
        }],
        heirs: Default::default(),
    }
}

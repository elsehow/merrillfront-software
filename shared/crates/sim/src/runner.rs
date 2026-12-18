//! The scheduled account runner and the death it applies.

pub mod accounts;
pub mod monthly;

use domain::id::MemberId;
use domain::tax_attribution::TaxAttribution;

/// One member's death, as each country's tax treatment is told it
/// (`Death` in `shared/spec/Merrillfront/Simulator/Death/Spec.lean`): who died, the
/// facts about them, the spouse who survives them with the facts about that
/// spouse, and who the dead person's share of an account held alone or in
/// common passes to. A share held jointly passes to the surviving joint
/// owners instead ([`TaxAttribution::takers`]).
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Death {
    pub(crate) died: MemberId,
    pub(crate) facts: tax::treatment::Facts,
    pub(crate) spouse: Option<tax::treatment::Spouse>,
    /// Who takes a share held alone or in common: the surviving spouse, all
    /// of it; otherwise the dead person's own heirs in their shares. Empty if no spouse
    /// survives and there are no heirs: the spec cannot state such a death,
    /// and those accounts stay where they are.
    pub(crate) successors: Vec<(MemberId, rust_decimal::Decimal)>,
}

impl Death {
    /// The surviving spouse, if the dead person's share of an account held
    /// this way passes to them alone (`Death.spouseTaking`). A share held
    /// jointly with someone else passes by survivorship to the surviving
    /// joint owners, so not to the spouse alone even when one survives.
    fn spouse_taking(&self, holding: &TaxAttribution) -> Option<tax::treatment::Spouse> {
        self.spouse.filter(|(spouse, _)| {
            matches!(holding.takers(self.died, &self.successors).as_slice(), [(only, _)] if only == spouse)
        })
    }

    /// What `treatment` does at this death to the share of an account held
    /// this way: its rule, told the facts about the person who died and about
    /// the spouse the share passes to, if it passes to one
    /// (`Death.passing`).
    pub(crate) fn passing(
        &self,
        treatment: &tax::treatment::TaxTreatment,
        holding: &TaxAttribution,
    ) -> tax::treatment::Passing {
        treatment.at_death(
            self.facts,
            self.spouse_taking(holding).map(|(_, facts)| facts),
        )
    }
}

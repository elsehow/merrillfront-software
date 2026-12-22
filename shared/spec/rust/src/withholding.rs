//! What a pretax plan's payer must withhold from a withdrawal
//! (`Law/Withholding.lean`): the highest share of a withdrawal either country
//! requires withheld from it, whatever its amount, and whether a withholding
//! rate reaches it, so that every withdrawal from the plan withholds at least
//! what the law requires.

/// A pretax plan, as the opening states it: its kind and, for an RRSP, where
/// its payee resides, on which Canada's withholding depends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanKind {
    /// A traditional IRA.
    Ira,
    /// A 401(k) or a 403(b).
    Elective,
    /// A governmental §457(b) plan.
    Governmental,
    /// An RRSP whose payee resides in Quebec.
    RrspQuebec,
    /// An RRSP whose payee resides in another province.
    RrspOtherProvince,
    /// An RRSP whose payee resides beyond any province or outside Canada.
    RrspOutside,
}

/// The highest percent of a withdrawal from `plan` the two countries together
/// require withheld, whatever its amount: the US's rate from an IRA, a 401(k),
/// a 403(b) or a governmental 457(b) plan, Canada's rate on a lump sum above
/// $15,000 from an RRSP. Each plan is withheld from by one country only.
pub fn most_withheld_percent(plan: PlanKind) -> u64 {
    match plan {
        PlanKind::Ira => 10,
        PlanKind::Elective => 20,
        PlanKind::Governmental => 20,
        PlanKind::RrspQuebec => 15,
        PlanKind::RrspOtherProvince => 20,
        PlanKind::RrspOutside => 30,
    }
}

/// Whether withholding at the rate `withhold`, over `postings::RATE`, from
/// every withdrawal from `plan` withholds at least what the law requires,
/// whatever its amount: whether the rate is at least the highest percent.
pub fn withholds_enough(plan: PlanKind, withhold: u64) -> bool {
    withhold as u128 * 100 >= most_withheld_percent(plan) as u128 * crate::postings::RATE
}

/// The country a withdrawal from `plan` is withheld toward, by
/// `crate::paying`'s index: the one country that requires anything withheld
/// from it (`Law.US.minimumWithheld`, `Law.Canada.minimumWithheld`), the US
/// from an IRA, a 401(k), a 403(b) or a governmental 457(b) plan, Canada from
/// an RRSP.
pub fn withheld_toward(plan: PlanKind) -> usize {
    match plan {
        PlanKind::Ira => crate::paying::US,
        PlanKind::Elective => crate::paying::US,
        PlanKind::Governmental => crate::paying::US,
        PlanKind::RrspQuebec => crate::paying::CANADA,
        PlanKind::RrspOtherProvince => crate::paying::CANADA,
        PlanKind::RrspOutside => crate::paying::CANADA,
    }
}

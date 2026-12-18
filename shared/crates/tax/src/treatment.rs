//! Each country's tax treatment, as `shared/spec/Merrillfront/Treatment` states
//! it: which accounts it shelters, how it counts the dead person's share of an
//! account at a death, and what a death does to the share of a lot that
//! passes. [`US`] and [`CANADA`] encode `Treatment/Examples.lean`, which cites
//! the statute paragraph each rule comes from: IRC §1014 and §2040 for the US,
//! ITA s. 70(5) and 70(6) for Canada. Which accounts each shelters is our
//! reading, not the law.
//!
//! Deaths (`sim::runner::pass_books_at_deaths`), loss replacements (the
//! replacement journal in `sim::portfolio_state::wash_sale`, and
//! `crate::wash_sale` beside the proved ledgers) and the gains and income an
//! account realizes ([`as_it_arises`], `Law/Taxed.lean`) ask these
//! treatments; nothing else decides by country. How each country matches a
//! loss to its replacements (`replacing`) is `Law/US/WashSale.lean`'s and
//! `Law/Canada/SuperficialLoss.lean`'s.

use cashflow::{InvestmentIncome, TaxFacet};
use domain::account_type::AccountType;
use domain::id::MemberId;
use domain::tax_attribution::TaxAttribution;
use portfolio::replacement::Replacing;
use rust_decimal::Decimal;

/// What a treatment needs to know about a person at a death, as it stood
/// immediately before the death. Each is given; nothing here works out
/// citizenship or residence.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Facts {
    /// A citizen of the United States. Read of a surviving spouse, for
    /// §2056(d).
    pub us_citizen: bool,
    /// Resident in Canada immediately before the death. Read of the person
    /// who died, for the opening words of s. 70(6), and of the spouse, for
    /// 70(6)(a).
    pub resident_in_canada: bool,
    /// At this person's death their legal representative elects under
    /// s. 70(6.2) that s. 70(6) not apply. Read of the person who died.
    pub elects_out_of_rollover: bool,
}

/// What a country does at a death to the share of a lot that passes
/// (`Passing` in the specification).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Passing {
    /// Its basis becomes its value, and nothing is realized.
    StepUp,
    /// It is treated as sold at its value: the gain is realized, and the
    /// value is its basis.
    DeemSale,
    /// It keeps its basis, and nothing is realized.
    CarryOver,
}

/// What a country does with a loss a sale realized once a replacement is
/// matched to it (`TaxTreatment.replaceLoss` in the specification).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LossReplacement {
    /// Realized back and added to the replacement's basis.
    Defer,
    /// Realized back and added to no basis: the replacement is in an account
    /// the country shelters.
    Deny,
}

/// The surviving spouse, with the facts about them.
pub type Spouse = (MemberId, Facts);

/// Each owner of an account with a weight, as a country counts it.
pub type Count = Vec<(MemberId, Decimal)>;

/// One country's tax rules, as far as deaths and loss replacements use them.
#[derive(Debug, Clone, Copy)]
pub struct TaxTreatment {
    /// The country's name, for messages.
    pub name: &'static str,
    shelters: fn(AccountType) -> bool,
    counts: fn(&TaxAttribution, MemberId, Option<Spouse>) -> Count,
    at_death: fn(Facts, Option<Facts>) -> Passing,
    replacing: Replacing,
}

impl TaxTreatment {
    /// Whether the country shelters an account of this type: it taxes nothing
    /// in it as it happens, a lot in it keeps its basis at a death, and a loss
    /// whose replacement is bought in it is denied.
    pub fn shelters(&self, account: AccountType) -> bool {
        (self.shelters)(account)
    }

    /// How the country counts an account at `died`'s death, told how the
    /// account is held and the spouse who survives them, if one does: each
    /// owner with a weight. Only `died`'s part of each lot in the count is
    /// used.
    pub fn counts(
        &self,
        holding: &TaxAttribution,
        died: MemberId,
        spouse: Option<Spouse>,
    ) -> Count {
        (self.counts)(holding, died, spouse)
    }

    /// `died`'s part of the account as the country counts it: their weight
    /// over all the weights, or zero if they have none.
    pub fn counted_share(
        &self,
        holding: &TaxAttribution,
        died: MemberId,
        spouse: Option<Spouse>,
    ) -> Decimal {
        let count = self.counts(holding, died, spouse);
        let total: Decimal = count.iter().map(|(_, weight)| *weight).sum();
        let theirs = count
            .iter()
            .find(|(member, _)| *member == died)
            .map_or(Decimal::ZERO, |(_, weight)| *weight);
        if total <= Decimal::ZERO {
            Decimal::ZERO
        } else {
            theirs / total
        }
    }

    /// What a death does to the share of a lot that passes, told the facts
    /// about the person who died and about the surviving spouse, if the share
    /// passes to one.
    pub fn at_death(&self, died: Facts, spouse: Option<Facts>) -> Passing {
        (self.at_death)(died, spouse)
    }

    /// How the country matches a loss to the shares that replace it: the days
    /// before and after the sale, and whether the replacement must still be
    /// held when they end.
    pub fn replacing(&self) -> Replacing {
        self.replacing
    }

    /// What the country does with a loss whose replacement is bought in an
    /// account of this type: denies it if it shelters the account, and
    /// otherwise defers it into the replacement.
    pub fn replace_loss(&self, replacement: AccountType) -> LossReplacement {
        if self.shelters(replacement) {
            LossReplacement::Deny
        } else {
            LossReplacement::Defer
        }
    }
}

// --- The US ------------------------------------------------------------------

/// §2040(b)(2): a qualified joint interest is held by the decedent and the
/// decedent's spouse as tenants by the entirety, or as joint tenants with
/// right of survivorship of whom they are the only two.
fn qualified_joint_interest(holding: &TaxAttribution, died: MemberId, spouse: MemberId) -> bool {
    let owners = holding.owners();
    holding.is_joint()
        && owners.contains(&died)
        && owners.contains(&spouse)
        && owners
            .iter()
            .all(|owner| *owner == died || *owner == spouse)
}

/// The decedent's own share of an account held alone or in common, acquired
/// by inheritance (§1014(b)(1)); of a joint interest, the part in the gross
/// estate (§1014(b)(9)): one-half of a qualified joint interest of spouses
/// (§2040(b)(1)), and otherwise the part the decedent furnished (§2040(a)).
/// §2040(b) does not apply if the surviving spouse is not a US citizen
/// (§2056(d)).
fn us_counts(holding: &TaxAttribution, died: MemberId, spouse: Option<Spouse>) -> Count {
    let halves = spouse.is_some_and(|(spouse, facts)| {
        facts.us_citizen && qualified_joint_interest(holding, died, spouse)
    });
    let weights = holding.weights();
    if halves {
        weights
            .into_iter()
            .map(|(owner, _)| (owner, Decimal::ONE))
            .collect()
    } else {
        weights
    }
}

/// **The US at a death, from IRC §1014 and §2040.** The counted share's basis
/// is its value (§1014(a)) whoever died and whoever survives, and nothing is
/// realized. It shelters, in our reading, an IRA and a Roth IRA, the other US
/// retirement plans (a 401(k), a 457(b), the UC plan), a 529 plan, an HSA,
/// a life-insurance cash value, and an RRSP under the treaty; not a TFSA,
/// which for a US citizen is an ordinary account, nor a taxable or cash
/// account.
pub const US: TaxTreatment = TaxTreatment {
    name: "US",
    // The table is `portfolio::shelters`, which the holdings projection reads too.
    shelters: portfolio::shelters::us,
    counts: us_counts,
    at_death: |_, _| Passing::StepUp,
    // §1091(a): 30 days before and after the sale; nothing asks that the
    // replacement still be held when they end.
    replacing: Replacing {
        days: 30,
        held_at_end: false,
    },
};

// --- Canada ------------------------------------------------------------------

/// s. 70(6): the rollover to a spouse applies to the property of a taxpayer
/// resident in Canada immediately before their death, transferred to their
/// spouse or common-law partner resident in Canada immediately before it
/// (70(6)(a)), unless their legal representative elects under s. 70(6.2)
/// that it not.
pub fn rolls_over(died: Facts, spouse: Option<Facts>) -> bool {
    died.resident_in_canada
        && !died.elects_out_of_rollover
        && spouse.is_some_and(|spouse| spouse.resident_in_canada)
}

/// **Canada at a death, from ITA s. 70(5) and 70(6).** It counts what is the
/// dead person's own (70(5)(a)): the account's weights. The share rolls over
/// at its cost to a spouse (`rolls_over`, 70(6)(c), (d)(ii)); otherwise it is
/// deemed sold for its value, which becomes its cost (70(5)(a), (b)), whoever
/// died. It shelters, in our reading, an RRSP, a TFSA, a US IRA and Roth IRA
/// and the other US retirement plans, and a life-insurance cash value; not a
/// 529 plan, an HSA, nor a taxable or cash account.
pub const CANADA: TaxTreatment = TaxTreatment {
    name: "Canada",
    // The table is `portfolio::shelters`, which the holdings projection reads
    // too: Canada pools identical properties in every account it does not
    // shelter (s. 47(1)).
    shelters: portfolio::shelters::canada,
    counts: |holding, _, _| holding.weights(),
    at_death: |died, spouse| {
        if rolls_over(died, spouse) {
            Passing::CarryOver
        } else {
            Passing::DeemSale
        }
    },
    // s. 54 "superficial loss" (a): 30 days before and after the disposition;
    // (b): the substituted property owned at the end of that period.
    replacing: Replacing {
        days: 30,
        held_at_end: true,
    },
};

/// Both treatments, the US's first.
pub const BOTH: [TaxTreatment; 2] = [US, CANADA];

/// **What each country taxes as it arises** (`TaxTreatment.taxed`,
/// `Law/Taxed.lean`): a gain or income realized in an account of this type
/// goes on the return of each country that does not shelter the account, and
/// on no other. Gives the facet it goes on under, or `None` if no country it
/// is for taxes it.
///
/// A sale's gain is each country's own, measured from that country's books:
/// `RealizedLTCGUS` and `RealizedSTCGUS` the US's, `RealizedGainCA` Canada's,
/// and a currency gain likewise. Each is kept where its country does not
/// shelter the account: a TFSA's US gain, a 529 plan's or an HSA's Canadian
/// gain, an ordinary account's both, an RRSP's or an IRA's neither.
///
/// Interest and dividends paid into an account are one amount for both
/// countries. Where only one country taxes them, they go on its return alone
/// with their own character: a TFSA's on the US return
/// (`InvestmentIncomeUS`), a 529 plan's or an HSA's on Canada's
/// (`InvestmentIncomeCA`). The spec states this for gains; income here
/// follows the same shelters.
///
/// Not encoded: a US citizen's Canadian fund, in a TFSA or an ordinary
/// account, may be stock of a PFIC, which the US taxes otherwise, perhaps
/// each year (roadmap item 13b). That would change the US side here.
///
/// Panics on a facet that is neither: nothing else is realized in an account.
pub fn as_it_arises(account: AccountType, facet: TaxFacet) -> Option<TaxFacet> {
    let us = !US.shelters(account);
    let canada = !CANADA.shelters(account);
    match facet {
        TaxFacet::RealizedLTCGUS
        | TaxFacet::RealizedSTCGUS
        | TaxFacet::CurrencyInvestmentGainUS => us.then_some(facet),
        TaxFacet::RealizedGainCA | TaxFacet::CurrencyCapitalGainCA => canada.then_some(facet),
        _ => {
            let income = InvestmentIncome::of(facet)
                .unwrap_or_else(|| panic!("{facet:?} is not realized in an account"));
            match (us, canada) {
                (true, true) => Some(facet),
                (true, false) => Some(TaxFacet::InvestmentIncomeUS(income)),
                (false, true) => Some(TaxFacet::InvestmentIncomeCA(income)),
                (false, false) => None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    //! The examples of `Treatment/Examples.lean` and the counts of
    //! `Death/Examples.lean`, on invented people.
    use super::*;
    use domain::contribution_share::{ContributionShare, ContributionShares};
    use std::collections::BTreeMap;
    use std::str::FromStr;

    fn d(value: &str) -> Decimal {
        Decimal::from_str(value).unwrap()
    }

    const US_CITIZEN_IN_CANADA: Facts = Facts {
        us_citizen: true,
        resident_in_canada: true,
        elects_out_of_rollover: false,
    };
    const US_CITIZEN_IN_US: Facts = Facts {
        us_citizen: true,
        resident_in_canada: false,
        elects_out_of_rollover: false,
    };
    const NON_CITIZEN_IN_CANADA: Facts = Facts {
        us_citizen: false,
        resident_in_canada: true,
        elects_out_of_rollover: false,
    };

    /// Ada, Ben and Cy, in `MemberId` order.
    fn people() -> (MemberId, MemberId, MemberId) {
        let mut ids: Vec<_> = (0..3).map(|_| MemberId::new()).collect();
        ids.sort();
        (ids[0], ids[1], ids[2])
    }

    fn shares(pairs: &[(MemberId, &str)]) -> ContributionShares {
        ContributionShares::new(
            pairs
                .iter()
                .map(|(member, share)| (*member, ContributionShare::new(d(share)).unwrap()))
                .collect::<BTreeMap<_, _>>(),
        )
        .unwrap()
    }

    #[test]
    fn what_each_shelters() {
        use AccountType::*;
        assert!(CANADA.shelters(Tfsa) && !US.shelters(Tfsa));
        for account in [Rrsp, TraditionalIra, RothIra] {
            assert!(
                US.shelters(account) && CANADA.shelters(account),
                "{account:?}"
            );
        }
        let plan529 = Plan529 {
            beneficiary: MemberId::new(),
        };
        for account in [plan529, Hsa] {
            assert!(
                US.shelters(account) && !CANADA.shelters(account),
                "{account:?}"
            );
        }
        for account in [Taxable, CaNonRegistered, Cash] {
            assert!(
                !US.shelters(account) && !CANADA.shelters(account),
                "{account:?}"
            );
        }
    }

    /// The table of `Law/US/Shelters.lean` and `Law/Canada/Shelters.lean`
    /// (the examples of `Simulator/Register/Examples.lean` run it on a sale),
    /// wrapper by wrapper: an ordinary account is sheltered by neither, a
    /// TFSA by Canada alone, a 529 plan and an HSA by the US alone, and an
    /// RRSP, an IRA, a 401(k) and a governmental 457(b) plan by both.
    #[test]
    fn the_shelters_are_the_specifications_table() {
        use AccountType::*;
        let plan529 = Plan529 {
            beneficiary: MemberId::new(),
        };
        // The specification's wrapper, the account types it stands for, and
        // whether the US and Canada shelter it.
        let table: [(&str, Vec<AccountType>, bool, bool); 8] = [
            ("ordinary", vec![Taxable, CaNonRegistered], false, false),
            ("tfsa", vec![Tfsa], false, true),
            ("rrsp", vec![Rrsp], true, true),
            ("ira", vec![TraditionalIra, RothIra], true, true),
            ("plan529", vec![plan529], true, false),
            ("hsa", vec![Hsa], true, false),
            ("elective", vec![Plan401k], true, true),
            ("governmental", vec![Plan457b], true, true),
        ];
        for (wrapper, accounts, us, canada) in table {
            for account in accounts {
                assert_eq!(US.shelters(account), us, "US, {wrapper}: {account:?}");
                assert_eq!(
                    CANADA.shelters(account),
                    canada,
                    "Canada, {wrapper}: {account:?}"
                );
            }
        }
    }

    /// `Law/Taxed.lean`'s reading: each country taxes, as it arises, what is
    /// realized in the accounts it does not shelter.
    #[test]
    fn each_country_taxes_as_it_arises_what_it_does_not_shelter() {
        use AccountType::*;
        let plan529 = Plan529 {
            beneficiary: MemberId::new(),
        };
        let us_gain = TaxFacet::RealizedLTCGUS;
        let ca_gain = TaxFacet::RealizedGainCA;
        let dividend = TaxFacet::QualifiedDividendUS;
        let income = InvestmentIncome::QualifiedDividendUS;
        for account in [Taxable, CaNonRegistered] {
            assert_eq!(as_it_arises(account, us_gain), Some(us_gain));
            assert_eq!(as_it_arises(account, ca_gain), Some(ca_gain));
            assert_eq!(as_it_arises(account, dividend), Some(dividend));
        }
        assert_eq!(as_it_arises(Tfsa, us_gain), Some(us_gain));
        assert_eq!(as_it_arises(Tfsa, ca_gain), None);
        assert_eq!(
            as_it_arises(Tfsa, dividend),
            Some(TaxFacet::InvestmentIncomeUS(income))
        );
        for account in [plan529, Hsa] {
            assert_eq!(as_it_arises(account, us_gain), None);
            assert_eq!(as_it_arises(account, ca_gain), Some(ca_gain));
            assert_eq!(
                as_it_arises(account, dividend),
                Some(TaxFacet::InvestmentIncomeCA(income))
            );
        }
        for account in [Rrsp, TraditionalIra, RothIra, Plan401k, Plan457b, Ucrp] {
            for facet in [us_gain, ca_gain, dividend] {
                assert_eq!(as_it_arises(account, facet), None, "{account:?}");
            }
        }
    }

    #[test]
    fn what_each_does_at_a_death() {
        let both = Some(US_CITIZEN_IN_CANADA);
        assert_eq!(US.at_death(US_CITIZEN_IN_CANADA, both), Passing::StepUp);
        assert_eq!(
            CANADA.at_death(US_CITIZEN_IN_CANADA, both),
            Passing::CarryOver
        );
        // A spouse not resident in Canada gets no rollover (70(6)(a)), nor a
        // spouse of someone who was not (70(6), opening words), nor if the
        // legal representative elects out (70(6.2)).
        for (died, spouse) in [
            (US_CITIZEN_IN_CANADA, US_CITIZEN_IN_US),
            (US_CITIZEN_IN_US, US_CITIZEN_IN_CANADA),
            (
                Facts {
                    elects_out_of_rollover: true,
                    ..US_CITIZEN_IN_CANADA
                },
                US_CITIZEN_IN_CANADA,
            ),
        ] {
            assert_eq!(CANADA.at_death(died, Some(spouse)), Passing::DeemSale);
        }
        // With no spouse, Canada deems the share sold whoever died.
        assert_eq!(
            CANADA.at_death(US_CITIZEN_IN_CANADA, None),
            Passing::DeemSale
        );
        assert_eq!(CANADA.at_death(US_CITIZEN_IN_US, None), Passing::DeemSale);
        // The US steps up whoever died and whoever survives.
        assert_eq!(US.at_death(US_CITIZEN_IN_US, None), Passing::StepUp);
        assert_eq!(
            US.at_death(US_CITIZEN_IN_CANADA, Some(NON_CITIZEN_IN_CANADA)),
            Passing::StepUp
        );
    }

    #[test]
    fn a_loss_replacement_in_a_tfsa_is_deferred_in_the_us_and_denied_in_canada() {
        assert_eq!(US.replace_loss(AccountType::Tfsa), LossReplacement::Defer);
        assert_eq!(
            CANADA.replace_loss(AccountType::Tfsa),
            LossReplacement::Deny
        );
        for treatment in BOTH {
            assert_eq!(
                treatment.replace_loss(AccountType::Rrsp),
                LossReplacement::Deny
            );
            assert_eq!(
                treatment.replace_loss(AccountType::Taxable),
                LossReplacement::Defer
            );
        }
    }

    /// The brokerage held jointly, a quarter Ada's and three quarters Ben's.
    /// With Ben, a US citizen, surviving her, the US counts half as hers
    /// (§2040(b)); Canada counts her quarter (70(5)(a)).
    #[test]
    fn how_each_counts_a_joint_account() {
        let (ada, ben, cy) = people();
        let brokerage = TaxAttribution::joint(shares(&[(ada, "0.25"), (ben, "0.75")])).unwrap();
        let ben_citizen = Some((ben, US_CITIZEN_IN_CANADA));
        assert_eq!(US.counted_share(&brokerage, ada, ben_citizen), d("0.5"));
        assert_eq!(
            CANADA.counted_share(&brokerage, ada, ben_citizen),
            d("0.25")
        );
        // A surviving spouse who is not a US citizen: §2040(a), her quarter.
        let ben_not = Some((ben, NON_CITIZEN_IN_CANADA));
        assert_eq!(US.counted_share(&brokerage, ada, ben_not), d("0.25"));
        // Held in common, it is no joint interest.
        let in_common = TaxAttribution::split_by_contribution(
            shares(&[(ada, "0.25"), (ben, "0.75")])
                .iter()
                .map(|(m, s)| (*m, *s))
                .collect(),
        )
        .unwrap();
        assert_eq!(US.counted_share(&in_common, ada, ben_citizen), d("0.25"));
        // With no spouse surviving her, it is not a joint interest of spouses.
        assert_eq!(US.counted_share(&brokerage, ada, None), d("0.25"));
        // Ben furnished all of it: still half hers in the US, none in Canada.
        let bens_all = TaxAttribution::joint(shares(&[(ada, "0"), (ben, "1")])).unwrap();
        assert_eq!(US.counted_share(&bens_all, ada, ben_citizen), d("0.5"));
        assert_eq!(CANADA.counted_share(&bens_all, ada, ben_citizen), d("0"));
        // A joint account Cy holds too is not of spouses only (§2040(b)(2)(B)).
        let with_cy =
            TaxAttribution::joint(shares(&[(ada, "0.25"), (ben, "0.25"), (cy, "0.5")])).unwrap();
        assert_eq!(US.counted_share(&with_cy, ada, ben_citizen), d("0.25"));
        // A sole owner's whole share, in both.
        for treatment in BOTH {
            assert_eq!(
                treatment.counted_share(&TaxAttribution::SoleOwner(ada), ada, ben_citizen),
                Decimal::ONE
            );
            assert_eq!(
                treatment.counted_share(&TaxAttribution::SoleOwner(ben), ada, ben_citizen),
                Decimal::ZERO
            );
        }
    }
}

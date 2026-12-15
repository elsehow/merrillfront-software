//! Two spouses, both US citizens resident in Canada. Ownership is uniform
//! across the taxable account. The survivor takes the entire account.
//! Keep income earned before a transfer separate from subsequent income.

use super::{Ledger, Losses, Opening, Rules};
use crate::{realization::Inheritance, runner::Death};
use cashflow::TaxFacet;
use domain::{
    currency::{CAD, Currency, USD},
    id::MemberId,
    tax_attribution::TaxAttribution,
    time::Date,
};
use rust_decimal::{
    Decimal,
    prelude::{FromPrimitive, ToPrimitive},
};
use serde::Deserialize;
use std::collections::BTreeMap;
use tax::{
    annual::{AnnualReturn, Jurisdiction, TaxYear},
    engine::{
        self, Carried, Household, Year, facet_key,
        figures::{cents, dollars},
    },
    numeraire::TableIndices,
    treatment::{CANADA, Facts, Passing, US},
    us::federal::FilingStatus,
};

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ownership {
    /// Same order as the dates of birth. Both spouses file jointly in the US.
    pub filers: [MemberId; 2],
    pub taxable: TaxAttribution,
    pub wage_earner: MemberId,
    /// The opening losses all belong to one person. Later losses follow
    /// the annual engine's allocation to each filer.
    pub opening_loss_owner: MemberId,
    pub first_death: Option<FirstDeath>,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirstDeath {
    /// Zero-based month. The transfer follows the month's income and trades.
    pub month: usize,
    pub died: MemberId,
    pub elects_out_of_rollover: bool,
}

#[derive(Debug, Clone)]
pub(super) struct Filers {
    facts: Ownership,
    born: [Date; 2],
    transfer: Option<Transfer>,
}

#[derive(Debug, Clone)]
struct Transfer {
    date: Date,
    died: MemberId,
    after: TaxAttribution,
    gains: [f64; 3],
    payouts: [f64; 2],
    deemed_cad: f64,
}

fn decimal(x: f64) -> Decimal {
    Decimal::from_f64(x).expect("finite ledger amount")
}

impl Ledger {
    /// Use explicit taxable ownership. A bare opening continues to mean
    /// one holder with all the income and no change of ownership.
    pub fn open_attributed(
        opening: &Opening,
        rules: &Rules,
        facts: &Ownership,
    ) -> Result<Self, String> {
        let mut book = Self::open(opening, rules)?;
        let ids = facts.filers;
        if opening.us_filing_status != FilingStatus::MarriedJoint || ids[0] == ids[1] {
            return Err("ownership needs two distinct married joint filers".into());
        }
        let owners = facts.taxable.owners();
        if owners.is_empty()
            || (facts.taxable.is_joint() && owners.len() != 2)
            || owners.iter().any(|id| !ids.contains(id))
            || !ids.contains(&facts.wage_earner)
            || !ids.contains(&facts.opening_loss_owner)
            || facts
                .first_death
                .is_some_and(|event| !ids.contains(&event.died))
        {
            return Err("ownership, wages, losses and death must name the joint filers".into());
        }
        if ids[1] == facts.opening_loss_owner {
            book.banks.swap(0, 1);
        }
        book.owners = Some(Box::new(Filers {
            facts: facts.clone(),
            born: [opening.dates_of_birth[0], opening.dates_of_birth[1]],
            transfer: None,
        }));
        Ok(book)
    }

    pub(crate) fn pass_at_death(&mut self, month: usize, level: f64) {
        let Some(event) = self
            .owners
            .as_ref()
            .and_then(|f| f.facts.first_death)
            .filter(|e| e.month == month)
        else {
            return;
        };
        let date = self.date(month);
        let filers = self.owners.as_mut().unwrap();
        let survivor = filers.facts.filers[usize::from(event.died == filers.facts.filers[0])];
        let citizen = Facts {
            us_citizen: true,
            resident_in_canada: true,
            elects_out_of_rollover: false,
        };
        let death = Death {
            died: event.died,
            facts: Facts {
                elects_out_of_rollover: event.elects_out_of_rollover,
                ..citizen
            },
            spouse: Some((survivor, citizen)),
            successors: vec![(survivor, Decimal::ONE)],
        };
        let holding = &filers.facts.taxable;
        let after = holding
            .pass_at_death(death.died, &death.successors)
            .expect("a sole survivor");
        let share = |law: &tax::treatment::TaxTreatment, action| {
            if death.passing(law, holding) == action {
                law.counted_share(holding, death.died, death.spouse)
                    .to_f64()
                    .unwrap()
            } else {
                0.
            }
        };
        let us = share(&US, Passing::StepUp);
        let ca = share(&CANADA, Passing::DeemSale);
        let mut deemed_cad = 0.;
        let inheritance = Inheritance::new(us, date);
        for (book, quote) in self.books.iter_mut().zip(self.price) {
            if us > 0. {
                for lot in &mut book.lots {
                    inheritance.apply(&mut lot.us, &mut lot.date, quote);
                }
            }
            if ca > 0. {
                for [units, cost] in &mut book.pools {
                    let gain = ca * (*units * quote / (self.usd_per_cad * level) - *cost);
                    *cost += gain;
                    deemed_cad += gain;
                }
            }
        }
        filers.transfer = Some(Transfer {
            date,
            died: death.died,
            after,
            gains: self.gains,
            payouts: self.payouts,
            deemed_cad,
        });
        filers.facts.first_death = None;
    }
}

pub(super) struct Income {
    pub year: i32,
    pub actual: bool,
    pub wage: f64,
    pub gains: [f64; 3],
    pub payouts: [f64; 2],
    pub banks: Losses,
    pub level: f64,
    pub usd_per_cad: f64,
}

impl Filers {
    pub(super) fn assess(&self, x: Income) -> (f64, Losses) {
        let ids = self.facts.filers;
        let transfer = self.transfer.as_ref();
        let final_year = transfer.filter(|t| x.actual && t.date.year() == x.year);
        let current = transfer.map_or(&self.facts.taxable, |t| &t.after);
        let people: Vec<_> = ids
            .into_iter()
            .zip(self.born)
            .filter_map(|(id, born)| {
                let died = transfer.filter(|t| t.died == id).map(|t| t.date);
                (died.is_none_or(|d| d.year() >= x.year)).then_some((id, born, died))
            })
            .collect();
        let household = Household::citizens_in_canada(&people);
        let joint = people.len() == 2;
        let fx = decimal(x.usd_per_cad);
        let mut carried = Carried::none(people.len());
        let mut us = AnnualReturn::<USD>::empty(TaxYear(x.year), Jurisdiction::Us);
        let mut ca = BTreeMap::new();
        let mut gains = Vec::new();
        for (p, &(id, _, _)) in people.iter().enumerate() {
            let i = usize::from(id == ids[1]);
            let [short, long, cad] = x.banks[i].map(|a| cents(decimal(a / x.level)));
            carried.0[p].us_losses.short = short;
            carried.0[p].us_losses.long = long;
            carried.0[p].canada_losses = cad;
            let part = |holding: &TaxAttribution, amount| {
                holding
                    .divide(decimal(amount))
                    .into_iter()
                    .find(|(owner, _)| *owner == id)
                    .map_or(Decimal::ZERO, |(_, v)| v)
            };
            let split =
                |total, before| part(&self.facts.taxable, before) + part(current, total - before);
            let payouts = final_year.map_or([0.; 2], |t| t.payouts);
            let wage = if self.facts.wage_earner == id {
                x.wage
            } else {
                0.
            };
            let mut canadian = AnnualReturn::<CAD>::empty(TaxYear(x.year), Jurisdiction::Ca);
            for (facet, amount) in [
                (TaxFacet::EmploymentSalary, decimal(wage)),
                (
                    TaxFacet::QualifiedDividendUS,
                    split(x.payouts[0], payouts[0]),
                ),
                (TaxFacet::OrdinaryInterest, split(x.payouts[1], payouts[1])),
            ] {
                us.line_items
                    .insert(facet_key(id, facet), Currency::new(amount));
                canadian
                    .line_items
                    .insert(facet_key(id, facet), Currency::new(amount / fx));
            }
            ca.insert(id, canadian);
            let before = final_year.map_or([0.; 3], |t| t.gains);
            let mut amounts = std::array::from_fn::<_, 3, _>(|k| split(x.gains[k], before[k]));
            if let Some(t) = final_year.filter(|t| t.died == id) {
                amounts[2] += decimal(t.deemed_cad);
            }
            gains.push((id, i, amounts.map(|a| a / decimal(x.level))));
        }
        let assess = |us: &AnnualReturn<USD>,
                      ca: &BTreeMap<MemberId, AnnualReturn<CAD>>,
                      losses: &Carried| {
            engine::assess(
                &household,
                &Year {
                    year: x.year,
                    us,
                    ca,
                    joint,
                    joint_before: joint || transfer.is_some_and(|t| t.date.year() + 1 == x.year),
                    usd_per_cad: fx,
                    indices: TableIndices::BASE,
                },
                losses,
            )
            .expect("validated account return")
        };
        let base = assess(&us, &ca, &Carried::none(people.len()));
        for &(id, _, [short, long, cad]) in &gains {
            us.line_items.insert(
                facet_key(id, TaxFacet::RealizedSTCGUS),
                Currency::new(short),
            );
            us.line_items
                .insert(facet_key(id, TaxFacet::RealizedLTCGUS), Currency::new(long));
            ca.get_mut(&id)
                .unwrap()
                .line_items
                .insert(facet_key(id, TaxFacet::RealizedGainCA), Currency::new(cad));
        }
        let with = assess(&us, &ca, &carried);
        let mut banks = [[0.; 3]; 2];
        for ((id, i, _), carry) in gains.into_iter().zip(with.carried.0) {
            if transfer.is_none_or(|t| t.died != id) {
                banks[i] = [
                    carry.us_losses.short,
                    carry.us_losses.long,
                    carry.canada_losses,
                ]
                .map(|c| dollars(c).to_f64().unwrap() * x.level);
            }
        }
        (
            (with.us + with.canada - base.us - base.canada)
                .to_f64()
                .unwrap(),
            banks,
        )
    }
}

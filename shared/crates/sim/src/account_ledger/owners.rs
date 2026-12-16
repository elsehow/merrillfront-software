//! Tax attribution for two US-citizen spouses resident in Canada.

use super::{Ledger, Opening, Payouts, Rules, Shares, TaxAmounts};
use crate::{realization::Inheritance, runner::Death};
use domain::{id::MemberId, tax_attribution::TaxAttribution, time::Date};
use rust_decimal::{
    Decimal,
    prelude::{FromPrimitive, ToPrimitive},
};
use serde::Deserialize;
use tax::{
    engine::{
        Household, account,
        figures::{cents, dollars},
    },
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

/// Explicit opening ownership for married joint US filers who file separately in Canada.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OwnerOpening {
    /// Filers in the same order as the dates of birth and wages.
    pub filers: [MemberId; 2],
    /// One entry per opening position. Taxable stock and bond lots each need
    /// a sole owner. Cash and sheltered positions use `None`.
    pub positions: Vec<Option<MemberId>>,
    /// Tax attribution of all later taxable purchases in both sleeves. A
    /// partial US step-up of a mixed-ownership purchase uses a blended basis
    /// and retains the original holding period for the entire lot.
    pub purchase_owner: TaxAttribution,
    /// Tax attribution of taxable cash interest, including on later cash balances.
    pub cash_interest_owner: TaxAttribution,
    /// Annual US-dollar wages in filer order, totaling `Opening::wage_usd`.
    /// Used only when monthly pay is absent. In that case the opening
    /// convention prorates wages through the month of first death.
    pub wages_usd: [f64; 2],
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
    pub(super) ids: [MemberId; 2],
    /// Filer one alone, filer two alone, and purchases (also legacy opening lots).
    holdings: [TaxAttribution; 3],
    pub shares: [Shares; 3],
    pub cash_shares: Shares,
    pub opening_loss_owner: usize,
    pub(super) wages_usd: [f64; 2],
    pub(super) individual_positions: bool,
    pub(super) monthly: Option<[super::Wages; 2]>,
    pub(super) income: Option<super::income::Year>,
    first_death: Option<FirstDeath>,
    pub(super) last_closed: Option<usize>,
    pub(super) died: Option<(MemberId, Date)>,
}

pub(super) fn decimal(x: f64) -> Decimal {
    Decimal::from_f64(x).expect("finite ledger amount")
}

impl Ledger {
    /// Use one explicit tax attribution across the taxable account and a
    /// single wage earner. Bare openings keep their original interpretation.
    pub fn open_attributed(
        opening: &Opening,
        rules: &Rules,
        facts: &Ownership,
    ) -> Result<Self, String> {
        if !facts.filers.contains(&facts.wage_earner) {
            return Err("the wage earner must be a joint filer".into());
        }
        let mut wages = [0.; 2];
        wages[usize::from(facts.wage_earner == facts.filers[1])] = opening.wage_usd;
        let filers = Filers::new(
            opening,
            &OwnerOpening {
                filers: facts.filers,
                positions: vec![],
                purchase_owner: facts.taxable.clone(),
                cash_interest_owner: facts.taxable.clone(),
                wages_usd: wages,
                opening_loss_owner: facts.opening_loss_owner,
                first_death: facts.first_death,
            },
            false,
        )?;
        Self::open_book(opening, rules, Some(filers), None)
    }

    /// Use named owners on each taxable lot and explicit attribution for
    /// purchases, wages, losses and cash interest.
    pub fn open_with_owners(
        opening: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
    ) -> Result<Self, String> {
        let filers = Filers::new(opening, facts, true)?;
        Self::open_book(opening, rules, Some(filers), Some(&facts.positions))
    }

    /// Replace the scheduled first death before the month closes. A path can
    /// clear an inherited schedule or bind its own observed death. Cloned
    /// ledgers retain transfers that already happened.
    pub fn set_first_death(&mut self, death: Option<FirstDeath>) -> Result<(), String> {
        if let Some(event) = death {
            let filers = self
                .owners
                .as_ref()
                .ok_or("death requires explicit ownership")?;
            if !filers.ids.contains(&event.died) {
                return Err("first death must name a joint filer".into());
            }
            if filers.died.is_some()
                || event.month < self.tax_month
                || filers.last_closed.is_some_and(|last| event.month <= last)
            {
                return Err("first death cannot change a period already modeled".into());
            }
        }
        if let Some(filers) = &mut self.owners {
            filers.first_death = death;
        }
        Ok(())
    }

    pub(crate) fn pass_at_death(&mut self, month: usize, level: f64) {
        let Some(filers) = &mut self.owners else {
            return;
        };
        // Projections may pause at any month end, including within a tax year.
        filers.last_closed = Some(month);
        let Some(event) = filers.first_death.take_if(|event| event.month == month) else {
            return;
        };
        let date = self.date(month);
        let filers = self.owners.as_mut().unwrap();
        filers.divide_uniform(&mut self.gains);
        filers.divide_uniform(&mut self.payouts);
        let decedent = filers.index(event.died);
        let survivor = 1 - decedent;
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
            spouse: Some((filers.ids[survivor], citizen)),
            successors: vec![(filers.ids[survivor], Decimal::ONE)],
        };
        let inheritances = filers.holdings.each_ref().map(|holding| {
            let share = US.counted_share(holding, death.died, death.spouse);
            (!share.is_zero() && death.passing(&US, holding) == Passing::StepUp)
                .then(|| Inheritance::new(share.to_f64().unwrap(), date))
        });
        // Both filers hold their own Canadian pool for each property. The
        // decedent's share of any holding passes entirely to their spouse.
        let deemed = death.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale;
        let usd_per_cad = self.usd_per_cad * level;
        for (book, quote) in self.books.iter_mut().zip(self.price) {
            for lot in &mut book.lots {
                if let Some(inheritance) = &inheritances[lot.holding] {
                    inheritance.apply(&mut lot.us, &mut lot.date, quote);
                }
            }
            book.lots.sort_by(|a, b| a.us.total_cmp(&b.us));
            for pool in &mut book.pools {
                let [units, cost] = std::mem::take(&mut pool[decedent]);
                let cost = if deemed {
                    let market = units * quote / usd_per_cad;
                    self.gains[decedent][2] += market - cost;
                    market
                } else {
                    cost
                };
                pool[survivor][0] += units;
                pool[survivor][1] += cost;
            }
            book.owned_units = [0.; 2];
            book.owned_units[survivor] = book.units;
        }
        let mut shares = [0.; 2];
        shares[survivor] = 1.;
        filers.shares.fill(shares);
        filers.cash_shares = shares;
        filers.died = Some((event.died, date));
    }
}

pub(super) struct Income<'a> {
    pub terminal: Option<Date>,
    pub sales: &'a super::Sales,
    pub year: i32,
    pub born: [Date; 2],
    pub working: bool,
    pub gains: TaxAmounts,
    pub payouts: Payouts,
    pub banks: TaxAmounts,
    pub level: f64,
    pub usd_per_cad: f64,
}

impl Filers {
    fn new(
        opening: &Opening,
        facts: &OwnerOpening,
        individual_positions: bool,
    ) -> Result<Self, String> {
        let ids = facts.filers;
        if opening.us_filing_status != FilingStatus::MarriedJoint || ids[0] == ids[1] {
            return Err("ownership needs two distinct married joint filers".into());
        }
        let shares = |holding: &TaxAttribution| {
            let weights = holding.weights();
            let total: Decimal = weights.iter().map(|(_, weight)| *weight).sum();
            if total <= Decimal::ZERO || weights.iter().any(|(id, _)| !ids.contains(id)) {
                return Err("tax attribution must name the joint filers");
            }
            let first = (holding.weight_of(ids[0]) / total).to_f64().unwrap();
            Ok([first, 1. - first])
        };
        if !ids.contains(&facts.opening_loss_owner)
            || facts.positions.iter().flatten().any(|id| !ids.contains(id))
            || facts
                .first_death
                .is_some_and(|event| !ids.contains(&event.died))
        {
            return Err("position owners, losses and death must name the joint filers".into());
        }
        let total: f64 = facts.wages_usd.iter().sum();
        if facts
            .wages_usd
            .iter()
            .any(|wage| !wage.is_finite() || *wage < 0.)
            || !total.is_finite()
            || !opening.wage_usd.is_finite()
            || (total - opening.wage_usd).abs() > 4. * f64::EPSILON * total.max(1.)
        {
            return Err("nonnegative wages by filer must total the opening USD wage".into());
        }
        Ok(Self {
            ids,
            holdings: [
                TaxAttribution::SoleOwner(ids[0]),
                TaxAttribution::SoleOwner(ids[1]),
                facts.purchase_owner.clone(),
            ],
            shares: [[1., 0.], [0., 1.], shares(&facts.purchase_owner)?],
            cash_shares: shares(&facts.cash_interest_owner)?,
            opening_loss_owner: usize::from(facts.opening_loss_owner == ids[1]),
            wages_usd: facts.wages_usd,
            individual_positions,
            monthly: None,
            income: None,
            first_death: facts.first_death,
            last_closed: None,
            died: None,
        })
    }

    pub fn index(&self, id: MemberId) -> usize {
        usize::from(id == self.ids[1])
    }

    /// One attribution covers the entire account in a uniform opening.
    /// Divide its annual totals once, carrying fractional cents to the last
    /// owner. A transfer ends the period of common ownership.
    fn divide_uniform<const N: usize>(&self, values: &mut [[f64; N]; 2]) {
        if self.individual_positions || self.died.is_some() {
            return;
        }
        let holding = &self.holdings[super::PURCHASE_HOLDING];
        if matches!(holding, TaxAttribution::SoleOwner(_)) {
            return;
        }
        let [first, second] = values;
        for (a, b) in first.iter_mut().zip(second) {
            let total = decimal(*a + *b);
            for (id, part) in holding.divide(total) {
                let value = part.to_f64().unwrap();
                if id == self.ids[0] {
                    *a = value;
                } else {
                    *b = value;
                }
            }
        }
    }

    pub(super) fn assess(&self, mut x: Income<'_>) -> super::TaxBill {
        self.divide_uniform(&mut x.gains);
        self.divide_uniform(&mut x.payouts);
        let people: Vec<_> = self
            .ids
            .into_iter()
            .zip(x.born)
            .filter_map(|(id, born)| {
                let died = self
                    .died
                    .filter(|(who, _)| *who == id)
                    .map(|(_, date)| date);
                (died.is_none_or(|d| d.year() >= x.year)).then_some((id, born, died))
            })
            .collect();
        // Keep the original death dates for payroll and for prior-year exclusions.
        // Only the estate quote marks all survivors as dying this year.
        let mut household = Household::citizens_in_canada(&people);
        if let Some(date) = x.terminal {
            for person in &mut household.people {
                person.died.get_or_insert(date);
            }
        }
        let joint = people.len() == 2;
        let fx = decimal(x.usd_per_cad);
        let mut filers = [account::Filer::default(); 2];
        for (p, &(id, _, died)) in people.iter().enumerate() {
            let i = self.index(id);
            let [us_short, us_long, canada_gain] = x.gains[i].map(|a| decimal(a / x.level));
            let [short_loss, long_loss, canada_loss] =
                x.banks[i].map(|a| cents(decimal(a / x.level)));
            let payouts = x.payouts[i].map(|a| {
                let usd = decimal(a);
                (usd, usd / fx)
            });
            let [parental_ei, qualifying_top_up] = self
                .income
                .as_ref()
                .map(|year| year.leave[i].map(decimal))
                .unwrap_or_default();
            filers[p] = account::Filer {
                parental_ei,
                qualifying_top_up,
                retirement: self
                    .income
                    .as_ref()
                    .map(|year| year.retirement(i))
                    .unwrap_or_default(),
                wages: self.tax_wages(i, x.working, died, fx),
                dividends: payouts[0],
                interest: payouts[1],
                us_short,
                us_long,
                canada_gain,
                carried: account::CapitalLosses {
                    us_short: short_loss,
                    us_long: long_loss,
                    canada: canada_loss,
                },
            };
        }
        let sales: Vec<_> = people
            .iter()
            .map(|&(id, _, _)| super::sale_cents(&x.sales[self.index(id)], x.level, x.usd_per_cad))
            .collect();
        let assessed = account::assess_sales(
            &household,
            &account::Year {
                year: x.year,
                joint,
                joint_before: joint || self.died.is_some_and(|(_, date)| date.year() + 1 == x.year),
                usd_per_cad: fx,
                filers: &filers[..people.len()],
            },
            &sales,
        )
        .expect("validated account return");
        let mut banks = [[0.; 3]; 2];
        for ((id, _, died), carry) in people.into_iter().zip(assessed.carried) {
            if died.is_none() {
                banks[self.index(id)] = [carry.us_short, carry.us_long, carry.canada]
                    .map(|c| dollars(c).to_f64().unwrap() * x.level);
            }
        }
        super::TaxBill {
            gains: assessed.incremental_tax.to_f64().unwrap(),
            total: assessed.total_tax.to_f64().unwrap(),
            banks,
        }
    }
}

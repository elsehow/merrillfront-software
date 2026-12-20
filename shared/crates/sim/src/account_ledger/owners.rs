//! Tax attribution for two US-citizen spouses resident in Canada.

use super::{
    Ledger, Opening, Rules, SaleRows, Shares,
    holdings::{Holdings, share_units},
    income::retirement,
    rate_of,
};
use crate::{portfolio_state::proved::to_cents, realization::Inheritance, runner::Death};
use books::ledger::{self, Annual, Pay};
use books::postings::RATE;
use books::year::{Banks, Gains, Payouts, carry_us, deflate, real_us, to_cad, whole};
use domain::{id::MemberId, tax_attribution::TaxAttribution, time::Date};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Deserialize;
use tax::{
    engine::{Household, account, figures::signed_cents},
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
    pub opening_loss_owner: usize,
    /// The annual US wage of each filer, real cents.
    pub(super) wages: [u64; 2],
    pub(super) individual_positions: bool,
    /// The filer who owns each pretax governmental plan, by account, once the
    /// ledger reconciles all income (`state.annual.on`).
    pub(super) plans: Vec<Option<usize>>,
    first_death: Option<FirstDeath>,
    pub(super) died: Option<(MemberId, Date)>,
}

/// Whole cents, as the dollars the tax engine reads: exact.
pub(super) fn exact(cents: impl Into<i128>) -> Decimal {
    Decimal::from_i128_with_scale(cents.into(), 2)
}

/// A rate over `RATE`, as the exact decimal the tax engine reads.
pub(super) fn rate(rate: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(rate), 12)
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
        let (filers, cash_weights) = Filers::new(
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
        Self::open_book(opening, rules, Some(filers), cash_weights, None)
    }

    /// Use named owners on each taxable lot and explicit attribution for
    /// purchases, wages, losses and cash interest.
    pub fn open_with_owners(
        opening: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
    ) -> Result<Self, String> {
        let (filers, cash_weights) = Filers::new(opening, facts, true)?;
        Self::open_book(
            opening,
            rules,
            Some(filers),
            cash_weights,
            Some(&facts.positions),
        )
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
                || event.month < self.state.who.tax_month
                || self
                    .state
                    .who
                    .last_closed
                    .is_some_and(|last| event.month <= last)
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
        let event = filers.first_death.take_if(|event| event.month == month);
        let mut steps: [Option<Inheritance>; 3] = Default::default();
        let mut death = None;
        if let Some(event) = event {
            let date = self.date(month);
            let filers = self.owners.as_mut().unwrap();
            let decedent = filers.index(event.died);
            let survivor = 1 - decedent;
            let citizen = Facts {
                us_citizen: true,
                resident_in_canada: true,
                elects_out_of_rollover: false,
            };
            let facts = Death {
                died: event.died,
                facts: Facts {
                    elects_out_of_rollover: event.elects_out_of_rollover,
                    ..citizen
                },
                spouse: Some((filers.ids[survivor], citizen)),
                successors: vec![(filers.ids[survivor], Decimal::ONE)],
            };
            steps = filers.holdings.each_ref().map(|holding| {
                let share = US.counted_share(holding, facts.died, facts.spouse);
                (!share.is_zero() && facts.passing(&US, holding) == Passing::StepUp)
                    .then(|| Inheritance::new(share_rate(share), date))
            });
            // Both filers hold their own Canadian pool for each property. The
            // decedent's share of any holding passes entirely to their spouse.
            death = Some(ledger::Death {
                decedent,
                deemed: facts.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale,
            });
            filers.died = Some((event.died, date));
        }
        let quote = self.quotes();
        let mut lots = Inherited {
            fx: rate_of(self.usd_per_cad * level),
            books: &mut self.books,
            steps,
        };
        ledger::pass(
            &mut self.state.who,
            &mut self.state.tallies.gains,
            &mut lots,
            month,
            death,
            quote,
        );
    }
}

/// The taxable lots at a death, for the ledger's seam: what the US steps up
/// in each holding, and the exchange rate.
struct Inherited<'a> {
    books: &'a mut [Holdings; 2],
    steps: [Option<Inheritance>; 3],
    fx: u64,
}

impl ledger::Bequest for Inherited<'_> {
    fn pass(&mut self, sleeve: usize, died: usize, deemed: bool, quote: u64) -> i64 {
        self.books[sleeve].pass(died, &self.steps, deemed, quote, self.fx)
    }
}

/// The share a step-up counts, as a whole number over `RATE`.
fn share_rate(share: Decimal) -> u64 {
    (share * Decimal::from(RATE as u64))
        .round()
        .to_u64()
        .expect("a share between none and all")
}

/// What a year's return reads, in whole cents: the gains and the carried
/// losses nominal, the payouts real, the price level and the exchange rate
/// integers over `RATE`.
pub(super) struct Income<'a> {
    pub terminal: Option<Date>,
    pub sales: &'a SaleRows,
    pub year: i32,
    pub born: [Date; 2],
    pub working: bool,
    pub gains: Gains,
    pub payouts: Payouts,
    pub banks: Banks,
    pub level: u64,
    pub fx: u64,
    pub pay: &'a Pay,
    pub annual: &'a Annual,
}

impl Filers {
    fn new(
        opening: &Opening,
        facts: &OwnerOpening,
        individual_positions: bool,
    ) -> Result<(Self, [u64; 2]), String> {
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
        let cash_weights = share_units(shares(&facts.cash_interest_owner)?);
        let filers = Self {
            ids,
            holdings: [
                TaxAttribution::SoleOwner(ids[0]),
                TaxAttribution::SoleOwner(ids[1]),
                facts.purchase_owner.clone(),
            ],
            shares: [[1., 0.], [0., 1.], shares(&facts.purchase_owner)?],
            opening_loss_owner: usize::from(facts.opening_loss_owner == ids[1]),
            wages: facts.wages_usd.map(to_cents),
            individual_positions,
            plans: Vec::new(),
            first_death: facts.first_death,
            died: None,
        };
        Ok((filers, cash_weights))
    }

    pub fn index(&self, id: MemberId) -> usize {
        usize::from(id == self.ids[1])
    }

    pub(super) fn assess(&self, x: Income<'_>) -> super::TaxBill {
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
        let fx = rate(x.fx);
        let fits = "the year's amounts fit";
        let real = |nominal: i64| exact(deflate(nominal, x.level).expect(fits));
        let loss = |nominal: u64| u128::from(real_us(nominal, x.level).expect(fits));
        let mut filers = [account::Filer::default(); 2];
        for (p, &(id, _, died)) in people.iter().enumerate() {
            let i = self.index(id);
            let [us_short, us_long, canada_gain] = x.gains[i].map(real);
            let [short_loss, long_loss, canada_loss] = x.banks[i].map(loss);
            let payouts = x.payouts[i].map(|fine| {
                let usd = whole(fine);
                (exact(usd), exact(to_cad(usd, x.fx).expect(fits)))
            });
            let [parental_ei, qualifying_top_up] = if x.annual.on {
                x.annual.leave[i].map(exact)
            } else {
                Default::default()
            };
            filers[p] = account::Filer {
                parental_ei,
                qualifying_top_up,
                retirement: if x.annual.on {
                    retirement(x.annual, i)
                } else {
                    Default::default()
                },
                wages: self.tax_wages(x.pay, i, x.working, died, x.fx),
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
        // Joint filers are in household order. After the death year only
        // the survivor's row is present in the annual input.
        let first = self.index(people[0].0);
        let assessed = account::assess_sales(
            &household,
            &account::Year {
                year: x.year,
                joint,
                joint_before: joint || self.died.is_some_and(|(_, date)| date.year() + 1 == x.year),
                usd_per_cad: fx,
                filers: &filers[..people.len()],
            },
            &x.sales[first..first + people.len()],
        )
        .expect("validated account return");
        let mut banks = [[0; 3]; 2];
        for ((id, _, died), carry) in people.into_iter().zip(assessed.carried) {
            if died.is_none() {
                let out = |c: u128| u64::try_from(c).expect(fits);
                banks[self.index(id)] = [
                    carry_us(out(carry.us_short), x.level).expect(fits),
                    carry_us(out(carry.us_long), x.level).expect(fits),
                    carry_us(out(carry.canada), x.level).expect(fits),
                ];
            }
        }
        super::TaxBill {
            gains: i64::try_from(signed_cents(assessed.incremental_tax)).expect(fits),
            total: i64::try_from(signed_cents(assessed.total_tax)).expect(fits),
            banks,
        }
    }
}

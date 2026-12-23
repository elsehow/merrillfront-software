//! Tax attribution for two US-citizen spouses resident in Canada.

use super::{
    IncomeTax, Ledger, Opening, PriorIncome, Rules, SaleRows, Shares, Wages,
    holdings::{Holdings, share_units},
    income::retirement,
    rate_of,
};
use crate::{realization::Inheritance, runner::Death};
use books::ledger::{self, Annual, Pay};
use books::postings::RATE;
use books::year::{Banks, Gains, Payouts, carry_us, deflate, deflate_u, real_us, to_cad, whole};
use domain::{id::MemberId, tax_attribution::TaxAttribution, time::Date};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Deserialize;
use tax::{
    engine::{Household, account, figures::signed_cents},
    treatment::{CANADA, Facts, Passing, US},
    us::federal::FilingStatus,
};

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
    /// The death of the one who survives the first death, which ends the run:
    /// none if both are alive at the horizon.
    #[serde(default)]
    pub last_death: Option<LastDeath>,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirstDeath {
    /// Zero-based month. The transfer follows the month's income and trades.
    pub month: usize,
    pub died: MemberId,
    pub elects_out_of_rollover: bool,
}

/// The survivor's death, in the month of the first death or after it. The
/// run ends with that month: its close is the run's last, assessed as the
/// end of the horizon is, and no month after it is modeled.
#[derive(Debug, Clone, Copy, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LastDeath {
    /// Zero-based month.
    pub month: usize,
}

#[derive(Debug, Clone)]
pub(super) struct Filers {
    pub(super) ids: [MemberId; 2],
    /// Filer one alone, filer two alone, and purchases (also legacy opening lots).
    holdings: [TaxAttribution; 3],
    pub shares: [Shares; 3],
    pub opening_loss_owner: usize,
    /// The filer who owns each pretax governmental plan, by account.
    pub(super) plans: Vec<Option<usize>>,
    first_death: Option<FirstDeath>,
    /// The month of the last death, the run's last month.
    pub(super) last_death: Option<usize>,
    pub(super) died: Option<(MemberId, Date)>,
    /// The survivor and the date of their death, once it has passed.
    pub(super) last_died: Option<(MemberId, Date)>,
    /// The opening's `tax_year`, whose law every year is assessed on.
    table: i32,
}

const LAST_AFTER_FIRST: &str = "the last death needs a first death in its month or before it";

/// Whole cents, as the dollars the tax engine reads: exact.
pub(super) fn exact(cents: impl Into<i128>) -> Decimal {
    Decimal::from_i128_with_scale(cents.into(), 2)
}

/// A rate over `RATE`, as the exact decimal the tax engine reads.
pub(super) fn rate(rate: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(rate), 12)
}

impl Ledger {
    /// Open the household's ledger: named owners on each taxable lot and
    /// explicit attribution for purchases, losses and cash interest; wages
    /// taken month by month; and the year's income reconciled, with `plans`
    /// naming the filer who owns each pretax governmental plan (and no other
    /// account). `history` is the income of the months of the opening's year
    /// before it: `Some` takes one observation for each, `None` takes none and
    /// leaves the opening month unchecked. A history with any income is
    /// refused beside a stated year to date, which would count its months
    /// twice.
    pub fn open_with_owners(
        opening: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
        plans: &[Option<MemberId>],
        history: Option<&[PriorIncome]>,
    ) -> Result<Self, String> {
        let told = |m: &PriorIncome| {
            m.wages != [Wages::default(); 2] || m.income != [IncomeTax::default(); 2]
        };
        if history.is_some_and(|months| months.iter().any(told)) && !opening.year_to_date.is_empty()
        {
            return Err(
                "state the months before the opening once: a history or a year to date".into(),
            );
        }
        let (filers, cash_weights) = Filers::new(opening, facts)?;
        let mut book =
            Self::open_book(opening, rules, filers, cash_weights, Some(&facts.positions))?;
        book.start_annual(plans, history)?;
        Ok(book)
    }

    /// Replace the scheduled first death before the month closes. A path can
    /// clear an inherited schedule or bind its own observed death. Cloned
    /// ledgers retain transfers that already happened.
    pub fn set_first_death(&mut self, death: Option<FirstDeath>) -> Result<(), String> {
        if let Some(event) = death {
            let filers = &self.owners;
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
        if let Some(last) = self.owners.last_death
            && self.owners.died.is_none()
            && death.is_none_or(|event| event.month > last)
        {
            return Err(LAST_AFTER_FIRST.into());
        }
        self.owners.first_death = death;
        Ok(())
    }

    /// Replace the scheduled last death before its month is modeled. It needs
    /// a first death in its month or before it, scheduled or already passed:
    /// set the first death before the last, and clear the last before the
    /// first.
    pub fn set_last_death(&mut self, death: Option<LastDeath>) -> Result<(), String> {
        if let Some(event) = death {
            if event.month < self.state.who.tax_month
                || self
                    .state
                    .who
                    .last_closed
                    .is_some_and(|last| event.month <= last)
            {
                return Err("last death cannot change a period already modeled".into());
            }
            let filers = &self.owners;
            let first = (filers.first_death.map(|first| self.date(first.month)))
                .or(filers.died.map(|(_, date)| date));
            if first.is_none_or(|date| date > self.date(event.month)) {
                return Err(LAST_AFTER_FIRST.into());
            }
        }
        self.owners.last_death = death.map(|event| event.month);
        Ok(())
    }

    /// The end of a run over the months before `horizon`: the month after the
    /// last death, if it comes first. A run is `start..end_of_run(horizon)`,
    /// so that the month of the last death is its last and its close the end
    /// of the horizon; nothing after it is modeled.
    pub fn end_of_run(&self, horizon: usize) -> usize {
        (self.owners.last_death).map_or(horizon, |month| horizon.min(month + 1))
    }

    pub(crate) fn pass_at_death(&mut self, month: usize, level: f64) {
        // Projections may pause at any month end, including within a tax year.
        let event = self
            .owners
            .first_death
            .take_if(|event| event.month == month);
        let date = self.date(month);
        let citizen = Facts {
            us_citizen: true,
            resident_in_canada: true,
            elects_out_of_rollover: false,
        };
        // The month's deaths in turn, the first then the last; a month with
        // none still closes.
        let mut deaths: Vec<([Option<Inheritance>; 3], Option<ledger::Death>)> = vec![];
        if let Some(event) = event {
            let filers = &mut self.owners;
            let decedent = filers.index(event.died);
            let survivor = 1 - decedent;
            let facts = Death {
                died: event.died,
                facts: Facts {
                    elects_out_of_rollover: event.elects_out_of_rollover,
                    ..citizen
                },
                spouse: Some((filers.ids[survivor], citizen)),
                successors: vec![(filers.ids[survivor], Decimal::ONE)],
            };
            let steps = filers.holdings.each_ref().map(|holding| {
                let share = US.counted_share(holding, facts.died, facts.spouse);
                (!share.is_zero() && facts.passing(&US, holding) == Passing::StepUp)
                    .then(|| Inheritance::new(share_rate(share), date))
            });
            // Both filers hold their own Canadian pool for each property. The
            // decedent's share of any holding passes entirely to their spouse.
            let death = ledger::Death {
                decedent,
                deemed: facts.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale,
            };
            deaths.push((steps, Some(death)));
            filers.died = Some((event.died, date));
        }
        if self.owners.last_death == Some(month) {
            let filers = &mut self.owners;
            let (first, _) = filers.died.expect("the last death follows the first");
            let decedent = 1 - filers.index(first);
            // No spouse survives: each country's rule for a death with none.
            // The survivor holds every lot since the first death, so the US
            // counts the whole of each holding. The other owner's place takes
            // the lots, standing for the heirs; the run ends with the month.
            let facts = Death {
                died: filers.ids[decedent],
                facts: citizen,
                spouse: None,
                successors: vec![],
            };
            let steps = filers.holdings.each_ref().map(|holding| {
                (facts.passing(&US, holding) == Passing::StepUp)
                    .then(|| Inheritance::new(share_rate(Decimal::ONE), date))
            });
            let death = ledger::Death {
                decedent,
                deemed: facts.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale,
            };
            deaths.push((steps, Some(death)));
            filers.last_died = Some((facts.died, date));
        }
        let quote = self.quotes();
        self.fx = rate_of(self.usd_per_cad * level);
        if deaths.is_empty() {
            deaths.push((Default::default(), None));
        }
        for (steps, death) in deaths {
            let mut lots = Inherited {
                fx: self.fx,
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
    pub gains: Gains,
    pub payouts: Payouts,
    pub banks: Banks,
    /// Each owner's Canadian net tax owing for the year before, nominal
    /// cents.
    pub owing: [u64; 2],
    /// The year's price level, which deflates every nominal amount, once.
    pub level: u64,
    pub fx: u64,
    pub pay: &'a Pay,
    pub annual: &'a Annual,
}

/// The year's pay and income figures, nominal cents, as real cents at the
/// year's price `level`, each amount deflated once.
pub(super) fn real_income(pay: &Pay, annual: &Annual, level: u64) -> (Pay, Annual) {
    let real = |cents: u64| deflate_u(cents, level).expect("the year's amounts fit");
    (
        Pay {
            total: pay.total.map(|row| row.map(real)),
        },
        Annual {
            benefits: annual.benefits.map(|row| row.map(real)),
            leave: annual.leave.map(|row| row.map(real)),
            withheld: annual.withheld.map(|row| row.map(real)),
        },
    )
}

impl Filers {
    pub(super) fn new(opening: &Opening, facts: &OwnerOpening) -> Result<(Self, [u64; 2]), String> {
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
        if facts
            .last_death
            .is_some_and(|last| (facts.first_death).is_none_or(|first| first.month > last.month))
        {
            return Err(LAST_AFTER_FIRST.into());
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
            plans: Vec::new(),
            first_death: facts.first_death,
            last_death: facts.last_death.map(|event| event.month),
            died: None,
            last_died: None,
            table: opening.tax_year,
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
                let died = [self.died, self.last_died]
                    .into_iter()
                    .flatten()
                    .find(|(who, _)| *who == id)
                    .map(|(_, date)| date);
                (died.is_none_or(|d| d.year() >= x.year)).then_some((id, born, died))
            })
            .collect();
        // No one files a year after the last death.
        if people.is_empty() {
            return super::TaxBill {
                gains: 0,
                due: [0; 2],
                base: [0; 2],
                owing: [0; 2],
                banks: [[0; 3]; 2],
            };
        }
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
        let (pay, annual) = real_income(x.pay, x.annual, x.level);
        let mut filers = [account::Filer::default(); 2];
        for (p, &(id, _, _)) in people.iter().enumerate() {
            let i = self.index(id);
            let [us_short, us_long, canada_gain] = x.gains[i].map(real);
            let [short_loss, long_loss, canada_loss] = x.banks[i].map(loss);
            let payouts = x.payouts[i].map(|fine| {
                let usd = whole(deflate_u(fine, x.level).expect(fits));
                (exact(usd), exact(to_cad(usd, x.fx).expect(fits)))
            });
            let [parental_ei, qualifying_top_up] = annual.leave[i].map(exact);
            filers[p] = account::Filer {
                parental_ei,
                qualifying_top_up,
                retirement: retirement(&annual, i),
                wages: (exact(pay.total[i][0]), exact(pay.total[i][1])),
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
                canada_withheld: exact(annual.withheld[i][books::paying::CANADA]),
                canada_owing_before: u128::from(real_us(x.owing[i], x.level).expect(fits)),
            };
        }
        // Joint filers are in household order. After the death year only
        // the survivor's row is present in the annual input.
        let first = self.index(people[0].0);
        let assessed = account::assess_sales(
            &household,
            &account::Year {
                year: x.year,
                table: self.table,
                joint,
                joint_before: joint || self.died.is_some_and(|(_, date)| date.year() + 1 == x.year),
                usd_per_cad: fx,
                filers: &filers[..people.len()],
            },
            &x.sales[first..first + people.len()],
        )
        .expect("validated account return");
        let mut banks = [[0; 3]; 2];
        let mut owing = [0; 2];
        for (((id, _, died), carry), canada_owing) in people
            .into_iter()
            .zip(assessed.carried)
            .zip(assessed.canada_owing)
        {
            if died.is_none() {
                owing[self.index(id)] =
                    carry_us(u64::try_from(canada_owing).expect(fits), x.level).expect(fits);
                let out = |c: u128| u64::try_from(c).expect(fits);
                banks[self.index(id)] = [
                    carry_us(out(carry.us_short), x.level).expect(fits),
                    carry_us(out(carry.us_long), x.level).expect(fits),
                    carry_us(out(carry.canada), x.level).expect(fits),
                ];
            }
        }
        let signed = |dollars: Decimal| i64::try_from(signed_cents(dollars)).expect(fits);
        super::TaxBill {
            gains: signed(assessed.incremental_tax),
            due: assessed.due.map(signed),
            base: assessed
                .instalment_base
                .map(|dollars| u64::try_from(signed_cents(dollars)).expect(fits)),
            owing,
            banks,
        }
    }
}

//! Tax attribution for two US-citizen spouses resident in Canada.

use super::{
    Ledger, Opening, Rules, Shares,
    holdings::{Holdings, share_units},
    rate_of,
};
use crate::{portfolio_state::proved::day, runner::Death};
use books::ledger::{self, Annual, Pay};
use books::lots::Step;
use books::postings::RATE;
use books::year::deflate_u;
use domain::{id::MemberId, tax_attribution::TaxAttribution, time::Date};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Deserialize;
use std::sync::{Arc, OnceLock};
use tax::{
    engine::{
        figures,
        taxes::{self, account, canada::Rates, holding, us::Figures},
    },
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
    pub(super) tables: Arc<Tables>,
}

impl Ledger {
    /// Open the household's ledger: named owners on each taxable lot and
    /// explicit attribution for purchases, losses and cash interest; wages
    /// taken month by month; and the year's income reconciled, with `plans`
    /// naming the filer who owns each pretax governmental plan (and no other
    /// account).
    pub fn open_with_owners(
        opening: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
        plans: &[Option<MemberId>],
    ) -> Result<Self, String> {
        let (filers, cash_weights) = Filers::new(opening, facts)?;
        let mut book =
            Self::open_book(opening, rules, filers, cash_weights, Some(&facts.positions))?;
        book.own_plans(plans)?;
        book.state_deaths(facts.first_death, facts.last_death)?;
        Ok(book)
    }

    /// State the deaths of the months not yet modeled, instead of those
    /// stated before: the `first`, unless one has passed, and the `last`,
    /// none if someone is alive at the horizon. What a death that has passed
    /// transferred stays. A path may state its own on a copy of the ledger.
    pub fn state_deaths(
        &mut self,
        first: Option<FirstDeath>,
        last: Option<LastDeath>,
    ) -> Result<(), String> {
        let who = &self.state.who;
        let next = who
            .last_closed
            .map_or(0, |month| month + 1)
            .max(who.tax_month);
        let passed = who.died.iter().flatten().count();
        if passed == 2 {
            return Err("no death follows the last".into());
        }
        if first.is_some_and(|event| !self.owners.ids.contains(&event.died)) {
            return Err("the first death must name a joint filer".into());
        }
        if first.is_some() && passed == 1 {
            return Err("the first death has passed".into());
        }
        let months = [
            first.map(|event| event.month),
            last.map(|event| event.month),
        ];
        if months.iter().flatten().any(|&month| month < next) {
            return Err("a death cannot change a month already modeled".into());
        }
        if passed == 0 && months[1].is_some_and(|last| months[0].is_none_or(|first| first > last)) {
            return Err("the last death needs a first death in its month or before it".into());
        }
        self.owners.first_death = first;
        self.owners.last_death = months[1];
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
        self.fx = rate_of(self.usd_per_cad * level);
        // The month's deaths in turn, the first then the last; a month with
        // none still closes.
        if let Some(event) = event {
            let filers = &self.owners;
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
                    .then(|| step_up(share_rate(share), date))
            });
            // Both filers hold their own Canadian pool for each property. The
            // decedent's share of any holding passes entirely to their spouse.
            let death = ledger::Death {
                decedent,
                deemed: facts.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale,
            };
            self.pass(month, steps, Some(death));
        }
        if self.owners.last_death == Some(month) {
            let filers = &self.owners;
            let living = self.state.who.died.iter().position(Option::is_none);
            let decedent = living.expect("the last death follows the first only");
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
                (facts.passing(&US, holding) == Passing::StepUp).then(|| step_up(RATE as u64, date))
            });
            let death = ledger::Death {
                decedent,
                deemed: facts.passing(&CANADA, &filers.holdings[decedent]) == Passing::DeemSale,
            };
            self.pass(month, steps, Some(death));
        } else if event.is_none() {
            self.pass(month, [None; 3], None);
        }
    }

    /// Close the owners' ledger of `month`, passing the lots at a `death`.
    fn pass(&mut self, month: usize, steps: [Option<Step>; 3], death: Option<ledger::Death>) {
        let quote = self.quotes();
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

/// The taxable lots at a death, for the ledger's seam: what the US steps up
/// in each holding, and the exchange rate.
struct Inherited<'a> {
    books: &'a mut [Holdings; 2],
    steps: [Option<Step>; 3],
    fx: u64,
}

impl ledger::Bequest for Inherited<'_> {
    fn pass(&mut self, sleeve: usize, died: usize, deemed: bool, quote: u64) -> i64 {
        self.books[sleeve].pass(died, &self.steps, deemed, quote, self.fx)
    }
}

/// The US step-up of `share` (over `RATE`) of a holding inherited at a death
/// on `died`. A partial inheritance blends basis and keeps the lot's original
/// holding period.
pub(super) fn step_up(share: u64, died: Date) -> Step {
    let start = holding::inherited_holding_start(&statute_date(died))
        .expect("supported inheritance calendar");
    Step {
        share,
        start_day: day(native_date(&start)),
    }
}

/// A date of the statutes' code.
pub(super) fn native_date(d: &taxes::Date) -> Date {
    Date::from_ymd(d.year as i32, d.month as u32, d.day as u32).expect("a calendar date")
}

/// A date as the statutes' code counts it.
pub(super) fn statute_date(d: Date) -> taxes::Date {
    taxes::Date {
        year: d.year().max(0) as u128,
        month: u128::from(d.month()),
        day: u128::from(d.day()),
    }
}

/// The share a step-up counts, as a whole number over `RATE`.
fn share_rate(share: Decimal) -> u64 {
    (share * Decimal::from(RATE as u64))
        .round()
        .to_u64()
        .expect("a share between none and all")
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
        {
            return Err("position owners and losses must name the joint filers".into());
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
            first_death: None,
            last_death: None,
            tables: Arc::new(Tables::from(opening.tax_year)),
        };
        Ok((filers, cash_weights))
    }

    pub fn index(&self, id: MemberId) -> usize {
        usize::from(id == self.ids[1])
    }
}

/// The most tax years a run reaches.
const YEARS: usize = 150;

/// The run's tax tables: every year assessed on those of the opening's
/// `tax_year`, `table`. Each year's are read once, when first assessed.
#[derive(Debug)]
pub(super) struct Tables {
    table: i32,
    years: [OnceLock<Table>; YEARS],
}

/// A year's figures for both countries, the proved engine's
/// (`taxes::account::assess`).
#[derive(Debug)]
pub(super) struct Table {
    us: Figures,
    canada: Rates,
}

impl Tables {
    fn from(table: i32) -> Self {
        Self {
            table,
            years: [const { OnceLock::new() }; YEARS],
        }
    }

    pub(super) fn of(&self, year: u128) -> &Table {
        let year = year as i32;
        self.years[(year - self.table) as usize].get_or_init(|| {
            let (us, canada) = figures::tables_on(self.table, year).expect("the run's tables");
            Table { us, canada }
        })
    }
}

impl ledger::Engine for Table {
    fn assess(&self, year: &account::Year) -> Option<account::Assessment> {
        account::assess(year, self.us.clone(), &self.canada)
    }
}

//! Tax attribution for two US-citizen spouses resident in Canada.

use super::{Ledger, Opening, Rules, refused};
use books::ledger::{self, Annual, Pay, Title, WHOLE};
use books::year::deflate_u;
use domain::{id::MemberId, tax_attribution::TaxAttribution, time::Date};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Deserialize;
use std::{
    ops::Range,
    sync::{Arc, OnceLock},
};
use tax::{
    engine::{
        figures,
        taxes::{self, account, canada::Rates, us::Figures},
    },
    us::federal::FilingStatus,
};

/// Explicit opening ownership for married joint US filers who file separately in Canada.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OwnerOpening {
    /// Filers in the same order as the dates of birth.
    pub filers: [MemberId; 2],
    /// Tax attribution of all later taxable purchases in both sleeves. A
    /// partial US step-up of a mixed-ownership purchase uses a blended basis
    /// and retains the original holding period for the entire lot.
    pub purchase_owner: TaxAttribution,
    /// Tax attribution of taxable cash interest, including on later cash balances.
    pub cash_interest_owner: TaxAttribution,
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
    pub(super) tables: Arc<Tables>,
}

impl Ledger {
    /// Open the household's ledger: explicit
    /// attribution for purchases and cash interest; wages
    /// taken month by month; and the year's income reconciled, with `plans`
    /// naming the filer who owns each pretax governmental plan (and no other
    /// account).
    pub fn open_with_owners(
        opening: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
        plans: &[Option<MemberId>],
    ) -> Result<Self, String> {
        let (filers, titles, cash_weights) = Filers::new(opening, facts)?;
        let mut book = Self::open_book(opening, rules, filers, titles, cash_weights)?;
        book.own_plans(plans)?;
        book.state_deaths(facts.first_death, facts.last_death)?;
        Ok(book)
    }

    /// State the deaths of the months not yet modeled, instead of those stated
    /// before (`ledger::state_deaths`). What a death that has passed transferred
    /// stays. A path may state its own on a copy of the ledger.
    pub fn state_deaths(
        &mut self,
        first: Option<FirstDeath>,
        last: Option<LastDeath>,
    ) -> Result<(), String> {
        let ids = self.owners.ids;
        let first = first.map(|event| ledger::FirstDeath {
            month: event.month,
            dead: (ids.iter().position(|id| *id == event.died)).unwrap_or(ids.len()),
            elects_out: event.elects_out_of_rollover,
        });
        let (who, schedule) = (&self.ledger.state.who, &mut self.ledger.schedule);
        ledger::state_deaths(who, schedule, first, last.map(|event| event.month)).map_err(refused)
    }

    /// The end of a run over the months before `horizon`: the month after the
    /// last death, if it comes first. A run is `start..end_of_run(horizon)`,
    /// so that the month of the last death is its last and its close the end
    /// of the horizon; nothing after it is modeled.
    pub fn end_of_run(&self, horizon: usize) -> usize {
        (self.ledger.schedule.last).map_or(horizon, |month| horizon.min(month + 1))
    }

    /// The months of a run, which start at the ledger's and end the run.
    pub(crate) fn run_over(&mut self, months: &Range<usize>) {
        assert_eq!(months.start, self.month());
        self.ledger.schedule.end = months.end.checked_sub(1);
    }

    /// The month the run is at.
    pub(super) fn month(&self) -> usize {
        ledger::month_at(&self.ledger.state.who)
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
    /// The filers; who owns the lots of filer one alone, of filer two alone and
    /// of purchases; and each filer's part of the cash interest.
    pub(super) fn new(
        opening: &Opening,
        facts: &OwnerOpening,
    ) -> Result<(Self, [Title; 3], [u64; 2]), String> {
        let ids = facts.filers;
        if opening.us_filing_status != FilingStatus::MarriedJoint || ids[0] == ids[1] {
            return Err("ownership needs two distinct married joint filers".into());
        }
        let title = |holding: &TaxAttribution| {
            let weights = holding.weights();
            let total: Decimal = weights.iter().map(|(_, weight)| *weight).sum();
            if total <= Decimal::ZERO || weights.iter().any(|(id, _)| !ids.contains(id)) {
                return Err("tax attribution must name the joint filers");
            }
            let first = weights.iter().filter(|(id, _)| *id == ids[0]);
            let part = first.map(|(_, weight)| *weight).sum::<Decimal>() * Decimal::from(WHOLE);
            let first = (part / total)
                .to_u64()
                .filter(|units| Decimal::from(*units) * total == part)
                .ok_or("an owner's share of a tax attribution has at most eight decimals")?;
            Ok(Title {
                units: [first, WHOLE - first],
                joint: holding.is_joint(),
            })
        };
        let cash_weights = title(&facts.cash_interest_owner)?.units;
        let titles = [
            title(&TaxAttribution::SoleOwner(ids[0]))?,
            title(&TaxAttribution::SoleOwner(ids[1]))?,
            title(&facts.purchase_owner)?,
        ];
        let filers = Self {
            ids,
            tables: Arc::new(Tables::from(opening.tax_year)),
        };
        Ok((filers, titles, cash_weights))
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
struct Table {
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

    fn of(&self, year: u128) -> &Table {
        let year = year as i32;
        self.years[(year - self.table) as usize].get_or_init(|| {
            let (us, canada) = figures::tables_on(self.table, year).expect("the run's tables");
            Table { us, canada }
        })
    }
}

impl ledger::Engine for Tables {
    fn assess(&self, year: &account::Year) -> Option<account::Assessment> {
        let table = self.of(year.year);
        account::assess(year, table.us.clone(), &table.canada)
    }
}

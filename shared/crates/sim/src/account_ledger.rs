//! Household account ledger for paired policy comparisons.
//!
//! The shared [account runner](crate::runner::accounts) owns monthly changes.
//! A policy receives a read-only ledger at each decision.
//!
//! This ledger pays a dated plan from named accounts:
//!
//! - one taxable account holding stock and bond lots, each with a US cost per
//!   unit and a share of a Canadian identical-property cost pool;
//! - any number of pretax and Roth accounts holding stock and bond share units.
//!
//! Cash, the unpaid bill and every posting are whole nominal cents. Each
//! sleeve is counted in units, each worth a hundred-millionth of a dollar at
//! the opening; a sheltered account's stocks and bonds are units, the taxable
//! account's are only its lots. A share of a taxable pool is a whole number
//! of units: its opening price in hundredths of a cent times ten thousand,
//! so a lot of whole ten-thousandths of a share is whole units. A quote is
//! the price of a hundred million units in 1e-8 of a cent; rates and exchange
//! levels are integers over 1e12.
//! Rounding is to the nearest unit, ties to even, by `books::rounding::nearest`,
//! except the units sold to raise a given amount, which round up. The integer
//! postings are in [`books::postings`] and the year's figures in
//! [`books::year`], neither with floating point; both are modules of the proved
//! crate `books`, translated in the build. This file converts the market's
//! floating-point figures (prices, the price level, the exchange level) and the
//! callers' real dollars to integers once per phase, and computes the
//! real-dollar views a caller reads.
//!
//! Each month the household's one rebalancing rule decides what to sell, buy,
//! exchange and withdraw, and the proved ledger carries it out (see
//! [`order`]). A taxable sale is of the lots the rule lists, each lot a sale
//! of its own paid what its units are worth at the quote, rounded once; it
//! realizes a US specific-lot gain and a Canadian pooled-cost gain. Payments
//! are made from cash alone, in the section's cash order, pretax accounts
//! skipped: the bill, then essential, flexible and extra spending. Costs stay
//! nominal while the views are
//! real, so gains include inflation. Each December the US federal schedule and
//! the Canadian federal and British Columbia schedules assess the year's gains
//! above that year's payouts and wages, net of the carried losses, through
//! the proved tax engine. It assesses both countries' returns
//! with the credits between them in the treaty's order. The bill falls due
//! the next month. Every ledger names the filers who own its taxable lots,
//! takes each month's gross pay and reconciles the year's income: the full
//! annual return settles against all prepayments, with withholding and the
//! governmental plan owners given at opening.
//! Only the taxable account's payouts enter the annual return.
//!
//! Unsupported: US state tax, another province, a wash sale's disallowed loss
//! (the rule's gate holds such a sale back), minimum-tax
//! recovery, more than one taxable account and a change of tax residence.
//! Every rate, yield and ordering is an
//! explicit input; nothing here describes a particular household.

use books::ledger::{self, Annual, Calendar, Pay, State, Tallies, Tax as TaxBill};
use books::lots::{self, Held};
use books::postings::{Account, Fault, Rates};
use books::year::{self, Banks, Gains, Payouts, Rows, Weights};
use domain::{YearMonth, id::MemberId, time::Date};
#[cfg(test)]
use holdings::{Holdings, Trades};
use holdings::{Reads, Shard};
use owners::{native_date, statute_date};
#[cfg(test)]
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::Deserialize;
use std::collections::BTreeMap;
use tax::us::federal::FilingStatus;

use crate::portfolio_state::proved::to_cents;
#[cfg(test)]
use crate::portfolio_state::proved::to_units;

/// The year's sale rows as the tax engine reads them, in real US cents.
type SaleRows = [Vec<tax::engine::Sale>; 2];

mod holdings;
mod income;
mod order;
mod owners;
mod rule_facts;
mod wages;
pub(crate) use books::postings::RATE;
pub use income::{IncomeTax, Withheld};
pub use order::RuleMonth;
pub use owners::{FirstDeath, LastDeath, OwnerOpening};
pub use rebalance::policy::RebalancingRule;
pub use wages::Wages;

/// Each owner's sole holding, and purchases the first owner's.
#[cfg(test)]
const DEFAULT_TITLES: [ledger::Title; 3] = {
    const fn sole(units: [u64; 2]) -> ledger::Title {
        ledger::Title {
            units,
            joint: false,
        }
    }
    let whole = ledger::WHOLE;
    [sole([whole, 0]), sole([0, whole]), sole([whole, 0])]
};

/// A step-up of `share` at a death on `died`, held from the day before the
/// same day a year earlier.
#[cfg(test)]
fn step_up(share: u64, died: Date) -> lots::Step {
    let year = Date::from_ymd(died.year() - 1, died.month(), died.day()).expect("a calendar date");
    lots::Step {
        share,
        start_day: crate::portfolio_state::proved::day(year) - 1,
    }
}

use books::postings::{BOND, CASH, STOCK};

/// Share units in one share, as the proved books count them.
const SHARE_UNITS: f64 = ledger::WHOLE as f64;
/// The most decimal places a taxable lot's share count may have.
pub const SHARE_PLACES: u32 = 4;
/// The most ticks, hundredths of a cent, a pool's share opens at: a million
/// dollars.
const MOST_TICKS: u64 = 10_000_000_000;
/// A share of a pool priced at one tick at the opening holds this many sleeve
/// units: a sleeve unit is worth a hundred-millionth of a dollar at the
/// opening, so a share of a pool priced at `t` ticks holds `t` times this,
/// and a lot of whole ten-thousandths of a share holds whole units.
const UNITS_PER_TICK: u64 = 10_000;
/// An integer rate is its real value times this.
const RATE_SCALE: f64 = 1e12;
/// An integer quote is a dollar price times this: hundred-millionths of a cent.
const QUOTE_SCALE: f64 = 1e10;

/// A figure in dollars, a mark or a view, as signed whole cents: the one
/// rounding of its entry into the year.
fn view_cents(dollars: f64) -> i64 {
    assert!(dollars.is_finite(), "non-finite scheduled disposition");
    (dollars * 100.).round_ties_even() as i64
}

/// A rate or an exchange rate as the integer over a trillion the postings use.
fn rate_of(x: f64) -> u64 {
    (x * RATE_SCALE).round_ties_even() as u64
}

/// A price in dollars a share as the integer quote.
fn quote_of(price: f64) -> u64 {
    (price * QUOTE_SCALE).round_ties_even() as u64
}

fn refused(fault: Fault) -> String {
    match fault {
        Fault::Range => "ledger amount out of range".into(),
        Fault::Quantity => "unrepresentable scheduled lot quantity".into(),
        Fault::Lots(why) => why.into(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Treatment {
    Taxable,
    Pretax,
    Roth,
}

/// The plan a pretax account is, as the law reads it for what its payer
/// must withhold from a withdrawal: its kind and, for an RRSP, where its
/// payee resides.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Plan {
    /// A traditional IRA.
    Ira,
    /// A 401(k) or a 403(b).
    Elective,
    /// A governmental 457(b) plan.
    Governmental,
    /// An RRSP whose payee resides in Quebec.
    RrspQuebec,
    /// An RRSP whose payee resides in another province.
    RrspOtherProvince,
    /// An RRSP whose payee resides outside any province or outside Canada.
    RrspOutside,
}

impl Plan {
    /// What a withdrawal from the plan is withheld at, over `RATE`, and the
    /// country it is withheld toward: the most the law requires withheld from
    /// it, toward the one country that requires it.
    fn withheld(self) -> (u64, usize) {
        let plan = self.proved();
        let percent = books::withholding::most_withheld_percent(plan);
        (
            (u128::from(percent) * RATE / 100) as u64,
            books::withholding::withheld_toward(plan),
        )
    }

    fn proved(self) -> books::withholding::PlanKind {
        use books::withholding::PlanKind as P;
        match self {
            Plan::Ira => P::Ira,
            Plan::Elective => P::Elective,
            Plan::Governmental => P::Governmental,
            Plan::RrspQuebec => P::RrspQuebec,
            Plan::RrspOtherProvince => P::RrspOtherProvince,
            Plan::RrspOutside => P::RrspOutside,
        }
    }
}

/// The sleeve a Canadian pool's security is of.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Asset {
    Stock,
    Bond,
}

/// What an account opens with.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Balance {
    /// Whole US cents.
    pub cash: u64,
    /// A sheltered account's stock and bond units, each worth a
    /// hundred-millionth of a dollar at the opening; none for the taxable
    /// account, whose stocks and bonds are the opening's `lots`.
    #[serde(default)]
    pub units: [u64; 2],
}

/// A Canadian identical-property pool: one security, of one sleeve.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pool {
    pub asset: Asset,
    /// The price of a share on the first month, in ticks, hundredths of a US
    /// cent. It then moves with its sleeve's returns.
    pub ticks: u64,
}

/// One opening lot of the taxable account, worth its shares at its pool's
/// price.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lot {
    /// The name of its pool.
    pub pool: String,
    /// The filer who owns it.
    pub owner: MemberId,
    /// The ten-thousandths of a share it holds.
    pub share_parts: u64,
    /// Its whole US cost, in US cents.
    pub us_cost: u64,
    /// Its whole Canadian cost, in Canadian cents.
    pub ca_cost: u64,
    /// Start of its US holding period.
    pub acquired: Date,
}

/// The household's accounts on the first modeled month and the facts its two
/// tax returns need.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    /// First modeled month. Reviews and tax years follow the calendar.
    pub start: YearMonth,
    pub accounts: Vec<Treatment>,
    /// Each account's name, as the rebalancing rule's orders name it: each
    /// its own, the taxable account's [`rebalance::policy::TAXABLE`].
    pub account_names: Vec<String>,
    /// The stock fund and the bond fund each sheltered account holds, two
    /// different securities; none for the taxable account, whose lots are
    /// each of the security its Canadian pool names.
    pub account_funds: Vec<Option<[String; 2]>>,
    /// The plan each pretax account is; none for any other account. Each
    /// withdrawal from it is withheld at the most the law requires withheld
    /// from a withdrawal from its plan.
    pub account_plans: Vec<Option<Plan>>,
    /// What each account opens with.
    pub balances: Vec<Balance>,
    /// The Canadian pools by name: every lot's, and those of the stock fund
    /// and the bond fund the rule buys.
    pub pools: BTreeMap<String, Pool>,
    /// The taxable lots, in the order a sale breaks its last tie by: the
    /// later listed is sold first.
    pub lots: Vec<Lot>,
    /// Each filer's carried losses: US short-term and long-term, nominal US
    /// cents, and Canadian at the inclusion rate, nominal Canadian cents.
    pub carried_losses: Banks,
    /// US dollars per Canadian dollar on the first month.
    pub usd_per_cad: f64,
    /// Year of the tax schedules, held constant in real terms.
    pub tax_year: i32,
    pub us_filing_status: FilingStatus,
    /// The two filers' dates of birth, in filer order. The tax engine reads
    /// their ages at the end of each calendar year.
    pub dates_of_birth: [Date; 2],
    /// The household's tax position as the run opens: the year before's
    /// tax and what was paid toward it and toward the opening year.
    pub tax_position: TaxPosition,
    /// The opening year's own figures before the opening month.
    pub year_to_date: YearToDate,
}

/// The household's tax position as the run opens, in whole nominal US
/// cents, each `[US, Canada]` pair the US's figure first; whoever states the
/// opening converts any Canadian dollars. The year before the opening year
/// is always stated, closed: from March as assessed, in January and
/// February as February will assess it. A year with no tax is all zeros.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaxPosition {
    /// The year before's tax less what it refunds, a net refund negative.
    pub tax: [i64; 2],
    /// What was withheld toward the year before.
    pub withheld: [u64; 2],
    /// What its instalments paid toward the year before.
    pub paid: [u64; 2],
    /// The base of the opening year's instalments that the year before's
    /// assessment makes.
    pub next: [u64; 2],
    /// The base of the year before's own instalments, which the year before
    /// it made; only an opening in January reads it, for the US's January
    /// instalment toward the year before.
    pub base: [u64; 2],
    /// What was already paid toward the opening year on account of its
    /// instalments; nothing in a January opening. After April it includes
    /// any overpayment of the year before applied to them. Through April
    /// the year before's overpayment is still to come and is refunded in
    /// April, so it is not stated here.
    pub paid_this_year: [u64; 2],
    /// Each filer's Canadian net tax owing for the year before (s. 156.1(1)),
    /// in filer order, which the opening year's close reads for the next
    /// year's instalments.
    pub canada_owing: [u64; 2],
}

impl TaxPosition {
    fn proved(&self) -> ledger::Position {
        ledger::Position {
            tax: self.tax,
            withheld: self.withheld,
            paid: self.paid,
            next: self.next,
            base: self.base,
            paid_this_year: self.paid_this_year,
        }
    }
}

/// The opening year's own figures before the opening month, as the ledger's
/// tallies hold them: what the year's first close assesses with the months
/// from the opening, and what the household's estimate of the year and the
/// US's instalments read until then. Each owner in filer order. Whoever
/// states the opening converts; the ledger converts none of them. A
/// withdrawal from a pretax plan is stated as its owner's benefit and
/// withholding, as the ledger records one. Nothing in a January opening; a
/// year with nothing before the opening is all zeros, its rows empty.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct YearToDate {
    /// Each owner's gross pay: the whole of it in nominal US cents, and the
    /// whole of it in nominal Canadian cents.
    pub pay: [[u64; 2]; 2],
    /// Each owner's benefits, nominal US cents: CPP, OAS, Social Security,
    /// and a governmental plan's payments with the gross of each withdrawal
    /// from the owner's pretax plans.
    pub benefits: [[u64; 4]; 2],
    /// Each owner's parental EI and qualifying top-up, nominal US cents.
    pub leave: [[u64; 2]; 2],
    /// What was withheld from each owner toward the US and toward Canada,
    /// nominal US cents.
    pub withheld: [[u64; 2]; 2],
    /// Each owner's payouts in the taxable account, dividends and interest,
    /// nominal US cents.
    pub payouts: [[u64; 2]; 2],
    /// Each owner's realized gains: US short-term and long-term, nominal US
    /// cents, and Canadian, nominal Canadian cents.
    pub gains: Gains,
    /// Each owner's sales of each term, short-term first, then long-term: a
    /// row `[US gain, Canadian gain]` for each, in the gains' units.
    pub rows: Rows,
}

impl YearToDate {
    /// Nothing before the opening.
    pub(crate) fn is_empty(&self) -> bool {
        self.pay == [[0; 2]; 2]
            && self.benefits == [[0; 4]; 2]
            && self.leave == [[0; 2]; 2]
            && self.withheld == [[0; 2]; 2]
            && self.payouts == [[0; 2]; 2]
            && self.gains == [[0; 3]; 2]
            && self.rows.iter().flatten().all(Vec::is_empty)
    }

    /// The payouts in the fine units the ledger tallies them in; refused in
    /// a January opening, which nothing of its year precedes, or if they do
    /// not fit.
    fn payouts(&self, month: u32) -> Result<Payouts, String> {
        if month == 1 && !self.is_empty() {
            return Err("a January opening has nothing of its year before it".into());
        }
        let fine = |cents: u64| cents.checked_mul(year::FINE);
        let mut payouts = [[0; 2]; 2];
        for (owner, row) in payouts.iter_mut().zip(self.payouts) {
            for (tally, cents) in owner.iter_mut().zip(row) {
                *tally = fine(cents).ok_or("the opening's payouts to date do not fit")?;
            }
        }
        Ok(payouts)
    }
}

/// Rates, yields and the household's rebalancing rule. All annual rates are
/// decimal fractions.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rules {
    /// The planning estimate of the tax a pretax dollar bears when it is
    /// withdrawn, which [`Ledger::available`] takes off a pretax balance; not
    /// what is withheld from a withdrawal, which is its plan's.
    pub pretax_withdrawal_tax_rate: f64,
    /// Every sale is taxed: `false` is refused at opening. Requests carry it.
    #[serde(default = "yes")]
    pub tax_realized_gains: bool,
    /// Share of each sleeve paid out yearly and taxed as received.
    pub stock_payout_yield: f64,
    pub bond_payout_yield: f64,
    /// Nominal annual interest on cash.
    pub cash_interest: f64,
    pub inflation: f64,
    /// The policy's rebalancing rule section, as stated: the month's order
    /// is the rule's basket, its review months are the ledger's, its cash
    /// order is the order the month's payment takes cash in, and its stock
    /// and bond funds are the Canadian pools taxable purchases join. Its
    /// dollar settings are in the dollars of the opening.
    pub rebalancing_rule: RebalancingRule,
}

fn yes() -> bool {
    true
}

/// What one month's payment delivered.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Paid {
    pub essential: f64,
    pub flexible: f64,
    pub extra: f64,
    /// Cash the accounts could not supply, excluding arrears already reported.
    pub unfunded: f64,
}

#[derive(Debug, Clone)]
pub struct Ledger {
    /// The opening month and the owners' dates of birth.
    calendar: Calendar,
    treatments: Vec<Treatment>,
    taxable: usize,
    /// The accounts the month's payment takes cash from, first to last: the
    /// section's cash order by account name.
    cash_order: Vec<usize>,
    /// What the household states of its accounts to the rule.
    stated: rule_facts::Stated,
    rules: Rules,
    monthly_inflation: f64,
    /// The rules' rates as the integers the postings use, worked out once at
    /// opening: a month's inflation, cash interest and payouts.
    month_rates: Rates,
    review: [bool; 12],
    usd_per_cad: f64,
    /// Whether each account is pretax.
    pretax: Vec<bool>,
    /// What each account's withdrawals are withheld at, over `RATE`, and the
    /// country they are withheld toward, by `books::paying`'s index: its
    /// plan's most withheld percent (`books::withholding::most_withheld_percent`)
    /// toward its plan's country (`books::withholding::withheld_toward`);
    /// nothing, toward the US, for an account that is not a plan.
    withheld: Vec<(u64, usize)>,
    /// The integer state: each account's cash in nominal cents and, if
    /// sheltered, its stock and bond share units (the taxable account's stocks
    /// and bonds are `books`); the bill and the part of it already reported;
    /// this tax year's realized gains and sales in nominal cents, taxable
    /// payouts in real cents, and the carried losses; and the month of the
    /// open tax balances.
    state: State,
    /// The taxable lots, the days the rule's wash-sale screen reads, and the
    /// exchange rate, over `RATE`, the year so far is assessed at
    /// ([`Self::pending`]): the opening's, then that of the end of the last
    /// month closed, the rate a close in that month assesses the year at.
    books: Held<Shard>,
    /// The name of each Canadian pool, by the index the books give it.
    pool_names: Vec<String>,
    /// The opening price of a share of each pool, in ticks, by the same
    /// index: a share holds this many times [`UNITS_PER_TICK`] units.
    share_ticks: Vec<u64>,
    owners: owners::Filers,
    /// Nominal price of a hundred million units of each sleeve, a dollar at
    /// the opening.
    price: [f64; 2],
    price_level: f64,
    pub realized_gain_tax: f64,
    /// Sum of full annual liabilities when reconciling all income.
    pub assessed_tax: f64,
    /// Prepayments embedded in external net cash income.
    pub income_withheld: f64,
    /// Sum of signed annual settlements, before funding from the accounts.
    pub tax_settlements: f64,
    pub pretax_withdrawal_tax: f64,
    /// The rule's fees, paid from the taxable account's cash as each order
    /// is carried out.
    pub trading_costs: f64,
    /// What this month's order did.
    pub rule_month: RuleMonth,
}

impl Ledger {
    fn open_book(
        opening: &Opening,
        rules: &Rules,
        owners: owners::Filers,
        cash_weights: [u64; 2],
    ) -> Result<Self, String> {
        let n = opening.accounts.len();
        let taxable: Vec<usize> = (0..n)
            .filter(|&a| opening.accounts[a] == Treatment::Taxable)
            .collect();
        if taxable.len() != 1 {
            return Err("declare exactly one taxable account".into());
        }
        let taxable = taxable[0];
        let rate = |x: f64| x.is_finite() && (0.0..1.).contains(&x);
        if !(rate(rules.pretax_withdrawal_tax_rate)
            && rate(rules.stock_payout_yield)
            && rate(rules.bond_payout_yield)
            && rate(rules.cash_interest)
            && rate(rules.inflation))
        {
            return Err("invalid ledger rate or yield".into());
        }
        let section = rules.rebalancing_rule.clone().validated()?;
        if opening.account_plans.len() != n
            || (0..n).any(|a| {
                (opening.accounts[a] == Treatment::Pretax) != opening.account_plans[a].is_some()
            })
        {
            return Err(
                "give `account_plans` for every account: the plan of each pretax \
                        account, none for any other"
                    .into(),
            );
        }
        let cash_order = rule_facts::accounts_named(opening, taxable, &section)?;
        if !rules.tax_realized_gains {
            return Err("every realized gain is taxed: `tax_realized_gains` must be true".into());
        }
        let year = opening.tax_year;
        if let Err(e) = tax::engine::figures::tables_on(year, year) {
            return Err(format!("no tax data for {year}: {e}"));
        }
        let mut review = [false; 12];
        for &month in &section.review_months {
            review[month as usize - 1] = true;
        }
        if !(opening.usd_per_cad.is_finite() && opening.usd_per_cad > 0.) {
            return Err("invalid exchange rate".into());
        }
        if opening.balances.len() != n || opening.balances[taxable].units != [0; 2] {
            return Err(
                "give `balances` for every account, the taxable account's stocks and \
                        bonds as `lots`"
                    .into(),
            );
        }
        if let Some((name, _)) =
            (opening.pools.iter()).find(|(_, pool)| !(1..=MOST_TICKS).contains(&pool.ticks))
        {
            return Err(format!(
                "pool {name:?} must be priced from a hundredth of a cent to a million dollars a share"
            ));
        }
        let pool = |name: &String| {
            (opening.pools.keys().position(|key| key == name))
                .ok_or_else(|| format!("no opening pool is named {name:?}"))
        };
        let monthly_inflation = (1. + rules.inflation).powf(1. / 12.);
        let stated = rule_facts::Stated::new(
            &opening.accounts,
            taxable,
            opening.account_names.clone(),
            opening.account_funds.clone(),
        )?;
        let to_date = &opening.year_to_date;
        let payouts = to_date.payouts(opening.start.month())?;
        let lots = (opening.lots.iter())
            .map(|lot| {
                if lot.share_parts == 0 {
                    return Err(format!(
                        "a lot of pool {:?} acquired in {} has no shares: leave it out",
                        lot.pool,
                        lot.acquired.year()
                    ));
                }
                Ok(ledger::Lot {
                    pool: pool(&lot.pool)?,
                    holding: (owners.ids.iter().position(|id| *id == lot.owner))
                        .ok_or("a lot's owner must be a joint filer")?,
                    acquired: statute_date(lot.acquired),
                    parts: lot.share_parts,
                    basis: [lot.us_cost, lot.ca_cost],
                })
            })
            .collect::<Result<_, String>>()?;
        let (state, books) = ledger::open(ledger::Opening {
            month: opening.start.month(),
            accounts: (opening.balances.iter())
                .map(|&Balance { cash, units }| Account { cash, units })
                .collect(),
            tallies: Tallies {
                gains: to_date.gains,
                rows: to_date.rows.clone(),
                payouts,
                banks: opening.carried_losses,
                canada_owing: opening.tax_position.canada_owing,
                level: rate_of(1.),
            },
            pay: Pay { total: to_date.pay },
            annual: Annual {
                benefits: to_date.benefits,
                leave: to_date.leave,
                withheld: to_date.withheld,
            },
            cash_weights,
            position: opening.tax_position.proved(),
            pools: (opening.pools.values())
                .map(|pool| ledger::Pool {
                    sleeve: match pool.asset {
                        Asset::Stock => STOCK,
                        Asset::Bond => BOND,
                    },
                    ticks: pool.ticks,
                })
                .collect(),
            purchase: [pool(&section.stock_fund)?, pool(&section.bond_fund)?],
            titles: owners.titles,
            lots,
            fx: rate_of(opening.usd_per_cad),
        })
        .map_err(refused)?;
        // What was withheld before the opening is reported as withheld, as a
        // month's withholding is.
        let withheld_to_date = (to_date.withheld.iter().flatten())
            .try_fold(0u64, |sum, cents| sum.checked_add(*cents))
            .ok_or("the opening's withholding to date does not fit")?;
        Ok(Self {
            calendar: Calendar {
                start: opening.start.year() as u64 * 12 + u64::from(opening.start.month()) - 1,
                born: opening.dates_of_birth.map(statute_date),
            },
            treatments: opening.accounts.clone(),
            taxable,
            cash_order,
            stated,
            rules: Rules {
                rebalancing_rule: section.clone(),
                ..rules.clone()
            },
            monthly_inflation,
            month_rates: Rates {
                inflation: rate_of(monthly_inflation),
                interest: rate_of((1. + rules.cash_interest).powf(1. / 12.) - 1.),
                payout: [rules.stock_payout_yield, rules.bond_payout_yield]
                    .map(|y| rate_of(y / 12.)),
            },
            review,
            usd_per_cad: opening.usd_per_cad,
            pretax: opening
                .accounts
                .iter()
                .map(|t| *t == Treatment::Pretax)
                .collect(),
            withheld: opening
                .account_plans
                .iter()
                .map(|plan| plan.map_or((0, books::paying::US), Plan::withheld))
                .collect(),
            state,
            books,
            pool_names: opening.pools.keys().cloned().collect(),
            share_ticks: opening.pools.values().map(|pool| pool.ticks).collect(),
            owners,
            price: [1.; 2],
            price_level: 1.,
            realized_gain_tax: 0.,
            assessed_tax: 0.,
            income_withheld: withheld_to_date as f64 / 100.,
            tax_settlements: 0.,
            pretax_withdrawal_tax: 0.,
            trading_costs: 0.,
            rule_month: RuleMonth::default(),
        })
    }

    /// The first day of a modeled month.
    fn date(&self, month: usize) -> Date {
        native_date(&ledger::day_of(&self.calendar, month))
    }

    /// Whether the allocation is reviewed in this modeled month.
    pub fn reviews(&self, month: usize) -> bool {
        self.review[ledger::month_of(&self.calendar, month) as usize - 1]
    }

    /// Whether this modeled month closes a tax year.
    pub fn closes_tax_year(&self, month: usize) -> bool {
        ledger::closes_year(&self.calendar, month)
    }

    /// The price level, an integer over `RATE`.
    fn level(&self) -> u64 {
        rate_of(self.price_level)
    }

    /// What divides the taxable account's payouts among the owners.
    fn weights(&self) -> Weights {
        Weights {
            stock: lots::owned(&self.books.pair[STOCK].index),
            bond: lots::owned(&self.books.pair[BOND].index),
            cash: self.state.who.cash_weights,
        }
    }

    /// The market's quotes: the integer price of a share of each sleeve.
    fn quotes(&self) -> [u64; 2] {
        self.price.map(quote_of)
    }

    /// The share units the taxable lots hold in each sleeve.
    fn lots(&self) -> [u64; 2] {
        self.books.pair.each_ref().map(Reads::total_units)
    }

    /// Real dollars as nominal cents, to the nearest cent.
    fn nominal(&self, real: f64) -> i64 {
        (real * self.price_level * 100.).round_ties_even() as i64
    }

    /// Nominal cents as real dollars.
    fn real(&self, cents: i64) -> f64 {
        cents as f64 / 100. / self.price_level
    }

    /// An account's real dollars of stocks, bonds and cash.
    fn row(&self, a: usize) -> [f64; 3] {
        let account = &self.state.cash.accounts[a];
        let sleeve = |k: usize| {
            let units = if a == self.taxable {
                self.books.pair[k].total_units()
            } else {
                account.units[k]
            };
            units as f64 / SHARE_UNITS * self.price[k] / self.price_level
        };
        [sleeve(STOCK), sleeve(BOND), self.real(account.cash as i64)]
    }

    /// Tax not yet paid, in real dollars, a refund negative, whenever it is
    /// assessed and paid: the bill, what has fallen due; the closed years'
    /// balances not yet demanded (`ledger::outstanding`); and the year so far
    /// ([`Self::year_so_far`]).
    ///
    /// The three parts neither overlap nor leave a gap. Each instalment,
    /// toward either year, and each year's balance, when it falls due, leaves
    /// the part that counted it for the bill, by the same cents; paying the
    /// bill lowers the cash by what it lowers the bill. The December close
    /// makes `Closing.left` from the year's figures as the year so far reads
    /// them, with the same arithmetic, keeps it in `owing.this` and clears the
    /// figures: what the year so far counted, `outstanding` now counts, `left`
    /// less what was demanded toward the year, and the year so far reads the
    /// next year, whose figures are empty and whose dues are not yet in
    /// `owing` (the January turn makes them): it is nothing. So at the
    /// close's exchange rate the close changes the sum by nothing it does not
    /// round the same way. January's turn moves the closed year from
    /// `owing.this` to `owing.before`, both of which `outstanding` counts.
    /// February's assessment of the year before marks it assessed and sets
    /// this year's instalment bases, which no part reads.
    pub(crate) fn pending(&self) -> f64 {
        self.real(self.closed_pending().saturating_add(self.year_so_far()))
    }

    /// The bill and the closed years' balances not yet demanded, nominal
    /// cents, a refund negative.
    fn closed_pending(&self) -> i64 {
        let left = ledger::outstanding(&self.state.owing).expect("the tax owing fits");
        self.state.cash.bill.saturating_add(left)
    }

    /// The year so far, nominal cents, a refund negative: for each country,
    /// the tax the engine assesses (`Tax.due`) on the open tax year's figures
    /// as they stand, as a close now would assess them (its realized gains
    /// and sales, payouts, pay, benefits and withholding, carried losses and
    /// Canadian net tax owing, at the year's price level and the exchange
    /// rate `fx`, with no unrealized gain), nominal at the year's level, less
    /// what was withheld toward the country this year, as `ledger::close`
    /// makes `Closing.left`; less what this year's instalments demanded
    /// toward it while the year is open (not yet closed in `owing.this`).
    fn year_so_far(&self) -> i64 {
        let tax = self.assess_open_year(self.books.fx);
        ledger::estimate_open(&tax, &self.state)
            .expect("the year's tax fits")
            .0
    }

    /// **The start of a month**, before anything of it (`ledger::begin_month`).
    pub(crate) fn begin_month(&mut self, month: usize) {
        let table = self.owners.tables.of(self.year_of(month));
        ledger::begin_month(&mut self.state, table, &self.calendar, month, self.books.fx)
            .expect("the year's tax fits");
    }

    /// Real dollars of stocks, bonds and cash in each account.
    #[cfg(test)]
    fn balances(&self) -> Vec<[f64; 3]> {
        (0..self.state.cash.accounts.len())
            .map(|a| self.row(a))
            .collect()
    }

    /// Owe `real` dollars, at today's price level, instead of the bill.
    #[cfg(test)]
    fn set_pending(&mut self, real: f64) {
        self.state.cash.bill = self.nominal(real);
    }

    /// The overdue part of the bill, in nominal dollars.
    #[cfg(test)]
    fn overdue(&self) -> f64 {
        self.state.cash.overdue as f64 / 100.
    }

    #[cfg(test)]
    fn set_overdue(&mut self, nominal: f64) {
        self.state.cash.overdue = (nominal * 100.).round_ties_even() as u64;
    }

    /// This tax year's gains, in nominal dollars.
    #[cfg(test)]
    fn gains(&self) -> [[f64; 3]; 2] {
        self.state
            .tallies
            .gains
            .map(|owner| owner.map(|c| c as f64 / 100.))
    }

    /// This tax year's sale rows of each owner and term, in nominal dollars.
    #[cfg(test)]
    fn rows(&self) -> [[Vec<[f64; 2]>; 2]; 2] {
        self.state.tallies.rows.each_ref().map(|terms| {
            terms
                .each_ref()
                .map(|rows| rows.iter().map(|r| r.map(|c| c as f64 / 100.)).collect())
        })
    }

    /// This tax year's taxable payouts, in real dollars.
    #[cfg(test)]
    fn payouts(&self) -> [[f64; 2]; 2] {
        self.state
            .tallies
            .payouts
            .map(|owner| owner.map(|fine| fine as f64 / 100. / year::FINE as f64))
    }

    /// The carried losses, in nominal dollars.
    #[cfg(test)]
    fn banks(&self) -> [[f64; 3]; 2] {
        self.state
            .tallies
            .banks
            .map(|owner| owner.map(|c| c as f64 / 100.))
    }

    /// Set an owner's payouts so far this year, in nominal dollars.
    #[cfg(test)]
    fn set_payouts(&mut self, owner: usize, dollars: [f64; 2]) {
        self.state.tallies.payouts[owner] = dollars.map(|d| to_cents(d) * year::FINE);
    }

    /// Every account at face value.
    pub fn total(&self) -> f64 {
        (0..self.state.cash.accounts.len())
            .flat_map(|a| self.row(a))
            .sum()
    }

    /// Every account at face value, but each pretax balance less the planning
    /// estimate of its tax (`Rules::pretax_withdrawal_tax_rate`).
    pub fn available(&self) -> f64 {
        (0..self.state.cash.accounts.len())
            .map(|a| {
                self.row(a).iter().sum::<f64>()
                    * if self.pretax[a] {
                        1. - self.rules.pretax_withdrawal_tax_rate
                    } else {
                        1.
                    }
            })
            .sum()
    }

    /// `available` less the tax not yet paid ([`Self::pending`]): the bill,
    /// and the rest when it is owed. A refund not yet demanded is not
    /// counted: it is counted when it falls due, which the month's payment
    /// pays into cash. At the end of the horizon every balance is demanded,
    /// so the bill holds everything owed or due, signed.
    pub fn resources(&self) -> f64 {
        let left = ledger::outstanding(&self.state.owing).expect("the tax owing fits");
        let undemanded = left.saturating_add(self.year_so_far()).max(0);
        let owed = self.state.cash.bill.saturating_add(undemanded);
        (self.available() - self.real(owed)).max(0.)
    }

    /// Debt that remains at the horizon, excluding missed bills already
    /// reported in earlier months. Cash pays those older debts first.
    pub fn terminal_shortfall(&self) -> f64 {
        let older = self.real(self.state.cash.overdue as i64);
        (self.pending() - self.available().max(older)).max(0.)
    }

    /// Stocks as a share of every account at face value.
    pub fn stock_share(&self) -> f64 {
        let total = self.total();
        let empty = self
            .state
            .cash
            .accounts
            .iter()
            .all(|a| a.cash == 0 && a.units == [0; 2])
            && self.lots() == [0; 2];
        if empty || total.is_nan() || total <= 0. {
            0.
        } else {
            (0..self.state.cash.accounts.len())
                .map(|a| self.row(a)[STOCK])
                .sum::<f64>()
                / total
        }
    }

    /// The person each account's pretax withdrawals are the income of: the
    /// account's owner, or the survivor once the owner has died; none for an
    /// account no plan covers.
    fn withdrawal_people(&self) -> Vec<Option<usize>> {
        let died = &self.state.who.died;
        (self.owners.plans.iter())
            .map(|plan| {
                plan.map(|owner| {
                    if died[owner].is_some() {
                        1 - owner
                    } else {
                        owner
                    }
                })
            })
            .collect()
    }

    /// What a failed payment is: a refusal the caller reports, or a failure
    /// that is not recovered.
    fn failed(failure: ledger::Failure) -> String {
        match failure {
            ledger::Failure::Refused(fault) => refused(fault),
            ledger::Failure::Unfit => panic!("a pretax withdrawal fits the year's figures"),
        }
    }

    /// Spend `net_need` real dollars as a month outside a review does: the
    /// rule raises what the taxable account's cash lacks (its lots closest to
    /// their cost, then the accounts of the cash order) and the cash leaves the
    /// taxable account. Returns what could not be raised. For the tests of a
    /// sale's gains and tax.
    #[cfg(test)]
    fn spend(&mut self, net_need: f64, level: f64, month: usize) -> Result<f64, String> {
        let cents = self.nominal(net_need).max(0);
        let needed = Decimal::new(cents, 2);
        self.order(month, level, self.stock_share(), needed, false)?;
        if let Some(reason) = self.rule_month.refusal.clone() {
            return Err(reason);
        }
        let cash = &mut self.state.cash.accounts[self.taxable].cash;
        let taken = (*cash).min(cents as u64);
        *cash -= taken;
        Ok(self.real(cents - taken as i64))
    }

    /// Post the tax that falls due this month to the bill, settle the bill,
    /// then pay this month's spending in priority order from income and the
    /// cash of the accounts in the cash order, the pretax ones skipped.
    /// Nothing is sold.
    pub(crate) fn pay(
        &mut self,
        month: usize,
        income: f64,
        essential: f64,
        flexible: f64,
        extra: f64,
    ) -> Result<Paid, String> {
        let cents = |real: f64| self.nominal(real).max(0) as u64;
        let asked = [cents(essential), cents(flexible), cents(extra)];
        let income_cents = self.nominal(income);
        ledger::post_dues(
            &mut self.state.cash,
            &mut self.state.owing,
            &self.state.annual,
            ledger::month_of(&self.calendar, month),
            self.state.estimate,
        )
        .map_err(refused)?;
        let paid = ledger::pay_cash(
            &mut self.state.cash,
            &mut self.state.who,
            self.taxable,
            month,
            income_cents,
            asked,
            &self.cash_order,
            &self.pretax,
        )
        .map_err(refused)?;
        let unpaid =
            (asked[0] - paid.essential) + (asked[1] - paid.flexible) + (asked[2] - paid.extra);
        self.rule_month.unpaid = unpaid;
        let real = |cents: u64| self.real(cents as i64);
        // A payment made in full is reported as the amount asked, not as its
        // cents converted back, which can lie half a cent either side of it and
        // would leave a caller who sums the shortfalls with a one-sided dust.
        let report = |paid: u64, asked: u64, amount: f64| {
            if paid == asked {
                amount.max(0.)
            } else {
                real(paid)
            }
        };
        Ok(Paid {
            essential: report(paid.essential, asked[0], essential),
            flexible: report(paid.flexible, asked[1], flexible),
            extra: report(paid.extra, asked[2], extra),
            unfunded: real(paid.unfunded),
        })
    }

    /// Apply one month of real total returns to stocks and bonds, pay out the
    /// yields as cash. The taxable account's payouts are tallied in nominal
    /// cents.
    pub(crate) fn grow(&mut self, returns: [f64; 2]) {
        let inflation = self.monthly_inflation;
        let yields = [self.rules.stock_payout_yield, self.rules.bond_payout_yield];
        let rates = self.month_rates;
        let (lots, quote) = (self.lots(), self.quotes());
        for k in 0..2 {
            self.price[k] *= (1. + returns[k] - yields[k] / 12.) * inflation;
        }
        self.price_level *= inflation;
        let weights = self.weights();
        let State { cash, tallies, .. } = &mut self.state;
        ledger::grow(cash, tallies, self.taxable, lots, quote, &rates, &weights)
            .expect("a month's growth fits");
    }

    /// A year's taxable payouts at the balances the real dollars `taxable`
    /// hold, rounded to cents once and divided among the owners.
    fn payouts_view(&self, stock: f64, bond: f64, interest: f64) -> Payouts {
        year::view_payouts(
            to_cents(stock),
            to_cents(bond),
            to_cents(interest),
            &self.weights(),
        )
        .expect("a year's payouts fit")
    }

    /// Tax on the gains realized so far this year, as if the year closed now.
    #[cfg(test)]
    fn tax_on_gains_to_date(&self, level: f64) -> f64 {
        let bill = self.assess_open_year(rate_of(self.usd_per_cad * level));
        bill.gains as f64 / 100.
    }

    /// The open tax year's return as a close now would assess it, at the
    /// exchange rate `fx`: its figures as they stand, at its price level.
    fn assess_open_year(&self, fx: u64) -> TaxBill {
        let (st, month) = (&self.state, self.state.who.tax_month);
        ledger::assess_year(
            self.owners.tables.of(self.year_of(month)),
            &self.calendar,
            st,
            month,
            false,
            &st.tallies.gains,
            fx,
        )
        .expect("the year's tax fits")
    }

    /// The tax year of the run's month `month`.
    fn year_of(&self, month: usize) -> u128 {
        ledger::day_of(&self.calendar, month).year
    }

    /// Tax on the taxable account's unrealized gains if they were realized
    /// evenly over `years`, above a year's payouts at today's balances. The
    /// carried losses are spread over the same years. This is what a plan
    /// should not count as its own: face value overstates what the taxable
    /// lots can pay for. The marks are figures in dollars; each enters the
    /// year in cents, rounded once. The gains realized this year are not
    /// among them: their tax is the year so far's ([`Self::pending`]), and
    /// this is only the tax the unrealized gains would add.
    pub fn deferred_gain_tax(&self, month: usize, level: f64, years: usize) -> f64 {
        let years = years.max(1);
        let spread = years as f64;
        let usd_per_cad = self.usd_per_cad * level;
        let fx = rate_of(usd_per_cad);
        let taxable = self.row(self.taxable);
        let payouts = self.payouts_view(
            taxable[STOCK] * self.rules.stock_payout_yield,
            taxable[BOND] * self.rules.bond_payout_yield,
            taxable[CASH] * self.rules.cash_interest,
        );
        // Value each lot directly into the annual engine's sale rows, in real
        // cents, each rounded once. Keep sales separate even when losses
        // offset all gains.
        let real = |nominal: f64| view_cents(nominal / spread / self.price_level);
        let mut marks = [[0.; 3]; 2];
        let mut sales: SaleRows = std::array::from_fn(|i| {
            Vec::with_capacity(
                (self.books.pair.iter())
                    .filter(|book| lots::owned(&book.index)[i] > 0)
                    .map(|book| book.index.lots.len())
                    .sum(),
            )
        });
        for (book, price) in self.books.pair.iter().zip(self.price) {
            book.mark(price, usd_per_cad, &mut marks, |i, us, ca| {
                let (us, ca) = (
                    real(us),
                    view_cents(ca / spread / self.price_level * usd_per_cad),
                );
                // Each mark is a long-term gain, as `marks` counts it.
                sales[i].push(tax::engine::Sale::projection(
                    i128::from(us),
                    i128::from(ca),
                    i128::from(us),
                ));
            });
        }
        let gains = marks.map(|gains| gains.map(real));
        let banks = self.state.tallies.banks.map(|losses| {
            losses.map(|c| year::spread_real(c, years as u64, self.level()).expect("a loss fits"))
        });
        // The year's figures so far, at its price level, as the real cents of
        // the view.
        let level = self.state.tallies.level;
        let (Pay { total: pay }, annual) =
            owners::real_income(&self.state.pay, &self.state.annual, level);
        let owing = self
            .state
            .tallies
            .canada_owing
            .map(|c| year::real_us(c, level).expect("the year's amounts fit"));
        let year = self.year_of(month);
        let bill = ledger::assess(
            self.owners.tables.of(year),
            &ledger::Return {
                year,
                born: self.calendar.born,
                died: ledger::deaths(&self.calendar, &self.state.who),
                terminal: None,
                gains,
                sales,
                payouts,
                banks,
                owing,
                pay,
                annual,
                level: RATE as u64,
                fx,
            },
        )
        .expect("the year's tax fits")
        .gains;
        (bill as f64 * spread / 100.).max(0.)
    }

    /// `resources` less the tax deferred on unrealized gains.
    pub fn planning_resources(&self, month: usize, level: f64, years: usize) -> f64 {
        (self.resources() - self.deferred_gain_tax(month, level, years)).max(0.)
    }

    /// Close the tax year that ends in `month`: its tax joins `pending`, and
    /// falls due on the law's days (`ledger::fall_due`); with `last`, the end
    /// of the horizon, every closed year's balance falls due now.
    /// `level` is the Canadian dollar's real value after this month's change.
    /// With `last`, returns the estate after a Canadian deemed disposition of
    /// the taxable lots; the US cost steps up. After a stated last death the
    /// death phase has made that disposition and the year's return is the
    /// survivor's last: the estate is what is available less the bill.
    /// Otherwise a second return quotes every survivor dying in the month.
    pub(crate) fn close_tax_year(&mut self, month: usize, level: f64, last: bool) -> f64 {
        let usd_per_cad = self.usd_per_cad * level;
        let fx = rate_of(usd_per_cad);
        let died = self.state.who.died.iter().all(Option::is_some);
        let marks = if last && !died {
            let mut remaining = [[0.; 3]; 2];
            for (book, price) in self.books.pair.iter().zip(self.price) {
                book.mark_canada(price, usd_per_cad, &mut remaining);
            }
            Some([view_cents(remaining[0][2]), view_cents(remaining[1][2])])
        } else {
            None
        };
        // The estate is what is available less the bill and the closed
        // years' balances: the year's own tax is in the return of a death.
        let (available, pending) = (self.available(), self.real(self.closed_pending()));
        // The close follows the month's growth, so today's level is the next
        // tax year's, at its first month.
        let next_level = self.level();
        let table = self.owners.tables.of(self.year_of(month));
        let closed = ledger::close(
            &mut self.state,
            table,
            &self.calendar,
            month,
            next_level,
            fx,
            marks,
        )
        .expect("the bill fits");
        if last {
            ledger::settle_up(&mut self.state.cash, &mut self.state.owing).expect("the bill fits");
        }
        self.assessed_tax += self.real(closed.liability);
        self.tax_settlements += self.real(closed.due);
        self.realized_gain_tax += self.real(closed.gains);
        let mut estate = 0.;
        if let Some(death) = closed.death {
            estate = (available - pending - self.real(death)).max(0.);
        }
        if last && died {
            estate = (available - self.real(self.closed_pending())).max(0.);
        }
        estate
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::tax_attribution::TaxAttribution;

    mod last_death;
    mod life;
    mod opening_tax;
    mod ownership;
    mod receipts;
    mod reconciliation;
    mod rule_facts;
    mod scheduled;
    mod year_so_far;
    mod year_to_date;

    /// An invented section: 60 percent stock, traded below 57 percent to 59
    /// and above 63 percent to 61, reviewed in January and July, with no fees
    /// and no reserve. The plan exchanges first, then the Roth when selling
    /// stock; cash comes from the taxable account, then the plan, then the Roth.
    fn section() -> RebalancingRule {
        serde_json::from_value(serde_json::json!({
            "schema_version": 1, "target": "0.6",
            "band": {"lower_trigger": "0.57", "lower_destination": "0.59",
                     "upper_destination": "0.61", "upper_trigger": "0.63"},
            "review_months": [1, 7], "min_cash_reserve": "0",
            "stock_fund": "STOCKS", "bond_fund": "BONDS",
            "fees": {"commission_per_share": "0", "min_commission": "0",
                     "spread_rate": "0", "limit_buffer": "0"},
            "max_gain_per_excess": "0.3", "min_excess_share": "0.2",
            "trading_cost": "0", "min_order_usd": "0", "invest_cash": false,
            "sheltered": {"buy_stock_order": ["plan"], "sell_stock_order": ["plan", "roth"]},
            "cash_order": ["taxable", "plan", "roth"],
            "replacements": {}
        }))
        .unwrap()
    }

    fn rules() -> Rules {
        Rules {
            pretax_withdrawal_tax_rate: 0.25,
            tax_realized_gains: true,
            stock_payout_yield: 0.,
            bond_payout_yield: 0.,
            cash_interest: 0.,
            inflation: 0.,
            rebalancing_rule: section(),
        }
    }

    /// What an opening position is of.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Asset {
        Stock,
        Bond,
        Cash,
    }

    /// One opening lot or balance, in dollars, as these tests state one.
    #[derive(Debug, Clone)]
    struct Position {
        account: usize,
        asset: Asset,
        value: f64,
        /// A taxable lot's pool, owner (by filer), shares, costs and date.
        pool: Option<String>,
        owner: usize,
        shares: Option<Decimal>,
        us_cost: f64,
        ca_cost: f64,
        acquired: Option<Date>,
    }

    fn lot(asset: Asset, value: f64, us_cost: f64, ca_cost: f64) -> Position {
        Position {
            pool: Some(
                if asset == Asset::Stock {
                    "STOCKS"
                } else {
                    "BONDS"
                }
                .into(),
            ),
            // At the opening's share prices of a dollar.
            shares: Some(shares_at(value, 1.)),
            us_cost,
            ca_cost,
            acquired: Some(Date::from_ymd(2020, 1, 1).unwrap()),
            ..held(0, asset, value)
        }
    }

    /// The second filer's.
    fn bens(position: Position) -> Position {
        Position {
            owner: 1,
            ..position
        }
    }

    /// The shares `value` buys at `price`, to the ten-thousandth.
    fn shares_at(value: f64, price: f64) -> Decimal {
        Decimal::from_f64_retain(value / price)
            .unwrap()
            .round_dp(SHARE_PLACES)
    }

    fn held(account: usize, asset: Asset, value: f64) -> Position {
        Position {
            account,
            asset,
            value,
            pool: None,
            owner: 0,
            shares: None,
            us_cost: 0.,
            ca_cost: 0.,
            acquired: None,
        }
    }

    fn opening(positions: Vec<Position>) -> Opening {
        opening_at([1.; 2], positions)
    }

    /// An opening of `positions`, the stock fund and the bond fund the rule
    /// buys at `prices` dollars a share, every other pool at its lots' value
    /// over their shares.
    fn opening_at(prices: [f64; 2], positions: Vec<Position>) -> Opening {
        let ticks = |usd: f64| (usd * 1e4).round() as u64;
        let accounts = positions.iter().map(|p| p.account + 1).max();
        let mut dollars = vec![[0.; 3]; accounts.unwrap_or(0).max(3)];
        let mut totals = BTreeMap::new();
        let mut lots = vec![];
        for p in &positions {
            let Some(pool) = &p.pool else {
                dollars[p.account][p.asset as usize] += p.value;
                continue;
            };
            let shares = p.shares.unwrap();
            let asset = match p.asset {
                Asset::Stock => super::Asset::Stock,
                _ => super::Asset::Bond,
            };
            let total = totals.entry(pool.clone()).or_insert((asset, 0., 0.));
            total.1 += p.value;
            total.2 += shares.to_f64().unwrap();
            lots.push(Lot {
                pool: pool.clone(),
                owner: filers()[p.owner],
                share_parts: (shares * Decimal::from(10_000)).to_u64().unwrap(),
                us_cost: to_cents(p.us_cost),
                ca_cost: to_cents(p.ca_cost),
                acquired: p.acquired.unwrap(),
            });
        }
        let mut pools: BTreeMap<_, _> = (totals.into_iter())
            .map(|(name, (asset, value, shares))| {
                let ticks = ticks(value / shares);
                (name, Pool { asset, ticks })
            })
            .collect();
        for (name, asset, usd) in [
            ("STOCKS", super::Asset::Stock, prices[STOCK]),
            ("BONDS", super::Asset::Bond, prices[BOND]),
        ] {
            let ticks = ticks(usd);
            pools.insert(name.into(), Pool { asset, ticks });
        }
        Opening {
            start: YearMonth::new(2030, 1).unwrap(),
            accounts: vec![Treatment::Taxable, Treatment::Pretax, Treatment::Roth],
            account_names: ["taxable", "plan", "roth"].map(String::from).to_vec(),
            account_funds: vec![
                None,
                Some(["PLAN-STOCK".into(), "PLAN-BOND".into()]),
                Some(["ROTH-STOCK".into(), "ROTH-BOND".into()]),
            ],
            account_plans: vec![None, Some(Plan::Governmental), None],
            balances: (dollars.iter())
                .map(|row| Balance {
                    cash: to_cents(row[CASH]),
                    units: [row[STOCK], row[BOND]].map(to_units),
                })
                .collect(),
            pools,
            lots,
            carried_losses: [[0; 3]; 2],
            usd_per_cad: 1.,
            tax_year: 2026,
            us_filing_status: FilingStatus::MarriedJoint,
            // 60 and 58 when the ledger opens in 2030.
            dates_of_birth: [1970, 1972].map(|year| Date::from_ymd(year, 3, 1).unwrap()),
            // A year before with no tax, nothing paid toward either year.
            tax_position: TaxPosition {
                tax: [0; 2],
                withheld: [0; 2],
                paid: [0; 2],
                next: [0; 2],
                base: [0; 2],
                paid_this_year: [0; 2],
                canada_owing: [0; 2],
            },
            // Nothing of the opening year before the opening.
            year_to_date: YearToDate {
                pay: [[0; 2]; 2],
                benefits: [[0; 4]; 2],
                leave: [[0; 2]; 2],
                withheld: [[0; 2]; 2],
                payouts: [[0; 2]; 2],
                gains: [[0; 3]; 2],
                rows: Default::default(),
            },
        }
    }

    /// An owner with nothing in the year, born on `born`, as the proved
    /// assessment reads them.
    fn nothing(born: Date) -> tax::engine::taxes::account::Owner {
        tax::engine::taxes::account::Owner {
            born: tax::engine::taxes::Date {
                year: born.year() as u128,
                month: born.month().into(),
                day: born.day().into(),
            },
            died: None,
            wages: (0, 0),
            interest: (0, 0),
            dividends: (0, 0),
            parental_ei: 0,
            top_up: 0,
            social_security: 0,
            cpp: 0,
            oas: 0,
            governmental: 0,
            us_short: 0,
            us_long: 0,
            canada_gain: 0,
            short_loss: 0,
            long_loss: 0,
            canada_loss: 0,
            withheld: 0,
            owing: 0,
            sales: vec![],
        }
    }

    /// The proved assessment of `owners`, all living, in `year` on 2026's
    /// tables at par.
    fn assess_owners(
        year: i32,
        owners: Vec<tax::engine::taxes::account::Owner>,
    ) -> tax::engine::taxes::account::Assessment {
        let (us, canada) = tax::engine::figures::tables_on(2026, year).unwrap();
        let year = tax::engine::taxes::account::Year {
            year: year as u128,
            owners,
            terminal: None,
            fx: RATE,
            per: RATE,
        };
        tax::engine::taxes::account::assess(&year, us, &canada).unwrap()
    }

    /// The two filers of the invented household, Ada and Ben.
    fn filers() -> [MemberId; 2] {
        [
            MemberId::from_path_local(1, 1),
            MemberId::from_path_local(1, 2),
        ]
    }

    /// The first filer owns every pretax plan.
    fn pretax_plans(o: &Opening, owner: MemberId) -> Vec<Option<MemberId>> {
        o.accounts
            .iter()
            .map(|t| (*t == Treatment::Pretax).then_some(owner))
            .collect()
    }

    /// Named owners as `facts` give them, in the household's configuration.
    fn configured(o: &Opening, rules: &Rules, facts: &OwnerOpening) -> Result<Ledger, String> {
        let plans = pretax_plans(o, facts.filers[0]);
        Ledger::open_with_owners(o, rules, facts, &plans)
    }

    /// Filer Ada owns every taxable stock and bond lot, purchases, cash
    /// interest, in the household's configuration.
    fn household(o: &Opening, rules: &Rules) -> Result<Ledger, String> {
        let [ada, _] = filers();
        let facts = OwnerOpening {
            filers: filers(),
            purchase_owner: TaxAttribution::SoleOwner(ada),
            cash_interest_owner: TaxAttribution::SoleOwner(ada),
            first_death: None,
            last_death: None,
        };
        configured(o, rules, &facts)
    }

    /// One explicit tax attribution across the taxable account. It exists to open lots held jointly, which the
    /// specification's worked examples need and `open_with_owners` cannot.
    #[derive(Debug, Clone)]
    struct Ownership {
        /// Same order as the dates of birth. Both spouses file jointly in the US.
        filers: [MemberId; 2],
        taxable: TaxAttribution,
        first_death: Option<FirstDeath>,
    }

    /// A ledger opened from an attribution of the taxable account as a whole,
    /// configured like the household's: monthly pay and the year's income,
    /// with the first filer the owner of every pretax plan.
    fn attributed(o: &Opening, rules: &Rules, facts: &Ownership) -> Result<Ledger, String> {
        let (mut filers, cash_weights) = owners::Filers::new(
            o,
            &OwnerOpening {
                filers: facts.filers,
                purchase_owner: facts.taxable.clone(),
                cash_interest_owner: facts.taxable.clone(),
                first_death: None,
                last_death: None,
            },
        )?;
        filers.titles = [filers.titles[lots::PURCHASE_HOLDING]; 3];
        let mut book = Ledger::open_book(o, rules, filers, cash_weights)?;
        book.own_plans(&pretax_plans(o, facts.filers[0]))?;
        book.state_deaths(facts.first_death, None)?;
        Ok(book)
    }

    fn ledger(positions: Vec<Position>) -> Ledger {
        household(&opening(positions), &rules()).unwrap()
    }

    /// A spending row with no wages or benefits in it, as the configured
    /// ledger demands one for every month.
    fn quiet_spending(
        income: f64,
        essential: f64,
        flexible: f64,
        extra: f64,
    ) -> crate::runner::accounts::Spending {
        crate::runner::accounts::Spending {
            income_tax: Some([IncomeTax::default(); 2]),
            wages: Some([Wages::default(); 2]),
            income,
            expected_income: income,
            essential,
            flexible,
            extra,
        }
    }

    /// The month's order for `spending` (essential, flexible, extra) less
    /// the `income` expected, at the stock share the book holds.
    fn raise(l: &mut Ledger, month: usize, spending: [f64; 3], income: f64) {
        let share = l.stock_share();
        l.trade(month, 1., share, spending, income).unwrap();
        assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
    }

    /// Continue a ledger as a path that already ran the months before `month`.
    fn resumed(mut book: Ledger, month: usize) -> Ledger {
        if let Some(last) = month.checked_sub(1) {
            book.pass_at_death(last, 1.);
        }
        book
    }

    #[test]
    fn reviews_refuse_unrepresentable_trades_before_reporting_a_balance() {
        let mut investing = rules();
        investing.rebalancing_rule.invest_cash = true;
        // Cash for more bond units than the books can count is a fault, not a
        // month without a trade; cash short of one share buys nothing.
        for (price, cash, fault) in [(0.0000005, 100_000., true), (150_000_000., 0.70, false)] {
            let mut l = household(&opening(vec![held(0, Asset::Cash, cash)]), &investing).unwrap();
            l.price[BOND] = price;
            let reviewed = l.order(0, 1., 0., Decimal::ZERO, true);
            assert_eq!(reviewed.is_err(), fault, "{reviewed:?}");
            assert_eq!(l.rule_month.refusal, None);
            assert!(l.books.pair[BOND].index.lots.is_empty());
        }
    }

    #[test]
    fn projection_keeps_the_calendar_and_pays_the_year_on_the_laws_days() {
        use crate::runner::accounts::{Allocation, Market, run};
        use std::ops::ControlFlow;

        let opening = ledger(vec![lot(Asset::Stock, 700_000., 0., 0.)]);
        let mut branch = resumed(opening.clone(), 11);
        let mut observed = Vec::new();
        // A look at the start of December. The proposal spends from a
        // copy, and can stop after April without a terminal close.
        let months = run(
            &mut branch,
            &mut observed,
            11..17,
            |_, book, m| {
                if m == 12 {
                    assert!(book.pending() > 0.);
                    assert_eq!(book.resources(), book.available() - book.pending());
                }
                Ok::<_, ()>(Allocation {
                    level: 1.,
                    target: 1.,
                    decision: book.pending(),
                })
            },
            |_, _, m, &bill| {
                (
                    quiet_spending(0., if m == 11 { 500_000. } else { 10. }, 0., 0.),
                    bill,
                )
            },
            |_, _| Market {
                returns: [0., 0.],
                closing_level: 1.,
            },
            |rows, book, m, receipt, bill| {
                rows.push((bill, receipt.estate, book.resources()));
                Ok(if m == 15 {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                })
            },
        )
        .unwrap();
        assert_eq!(months, 5);
        // The sale's tax is the year so far's from the month of the sale, so
        // December's resources are already net of it; the close leaves it
        // pending until its balance falls due in April, nothing of it paid
        // before.
        let tax = branch.realized_gain_tax;
        assert_eq!((observed[0].0, observed[0].1), (0., Some(0.)));
        assert!((observed[0].2 - (200_000. - tax)).abs() < 1e-6);
        // From March the year's instalments on account of the next fall due
        // too, each country's on its days, of the base the year's return
        // makes; but that year has no tax so far, so the household's
        // estimate holds each to nothing and nothing is demanded on account
        // of it. The resources change only by the spending, until April's
        // balance is paid and the sale that raised it has its tax, pending.
        assert!(branch.state.owing.this.base.iter().all(|&base| base > 0));
        assert_eq!(branch.state.owing.this.demanded, [0, 0]);
        for (k, row) in observed.iter().enumerate().skip(1) {
            assert!((row.0 - tax).abs() < 1e-6, "month {}", 11 + k);
            assert_eq!(row.1, None);
        }
        for (k, spent) in [(1, 10.), (2, 20.), (3, 30.)] {
            assert!((observed[k].2 - (200_000. - tax - spent)).abs() < 1e-6);
        }
        let april = branch.tax_on_gains_to_date(1.);
        assert!(april > 0.);
        assert!((branch.pending() - april).abs() < 0.02);
        assert!((observed[4].2 - (200_000. - tax - 40. - april)).abs() < 1e-6);
        assert_eq!(opening.total(), 700_000.);
        assert_eq!(opening.realized_gain_tax, 0.);
    }

    #[test]
    fn a_raise_takes_cash_then_bonds_then_stocks_then_later_accounts() {
        let mut l = ledger(vec![
            held(0, Asset::Cash, 10.),
            lot(Asset::Bond, 20., 20., 20.),
            lot(Asset::Stock, 30., 30., 30.),
            held(1, Asset::Bond, 100.),
            held(2, Asset::Stock, 50.),
        ]);
        assert_eq!(l.spend(25., 1., 0).unwrap(), 0.);
        assert_eq!(l.balances()[0], [30., 5., 0.]);
        // The rest of the taxable account, then pretax dollars worth 80
        // cents each: the governmental plan withholds a fifth of a withdrawal.
        assert_eq!(l.spend(35. + 30., 1., 0).unwrap(), 0.);
        assert_eq!(l.balances()[0], [0.; 3]);
        assert_eq!(l.balances()[1], [0., 62.5, 0.]);
        assert_eq!(l.pretax_withdrawal_tax, 7.5);
        // Roth last, at face value; an unmet remainder is reported.
        assert_eq!(l.spend(50. + 50. + 7., 1., 0).unwrap(), 7.);
        assert_eq!(l.total(), 0.);
    }

    #[test]
    fn available_counts_pretax_balances_after_their_tax() {
        let l = ledger(vec![
            held(0, Asset::Cash, 10.),
            held(1, Asset::Bond, 100.),
            held(2, Asset::Stock, 50.),
        ]);
        assert_eq!(l.total(), 160.);
        assert_eq!(l.available(), 135.);
    }

    #[test]
    fn a_raise_takes_the_lot_closest_to_its_cost_first_and_pools_the_canadian_cost() {
        // Two equal lots: one bought at 100, one at 20. Canadian pool cost 120 on 200 units.
        let mut l = ledger(vec![
            lot(Asset::Stock, 100., 20., 20.),
            lot(Asset::Stock, 100., 100., 100.),
        ]);
        assert_eq!(l.spend(100., 1., 0).unwrap(), 0.);
        // The lot bought at 100 leaves first: no US gain. Canada pools the cost at 60 per 100.
        assert!(l.gains()[0][0].abs() < 1e-9 && l.gains()[0][1].abs() < 1e-9);
        assert!((l.gains()[0][2] - 40.).abs() < 1e-9);
        assert_eq!(l.spend(100., 1., 0).unwrap(), 0.);
        assert!((l.gains()[0][1] - 80.).abs() < 1e-9);
        assert!((l.gains()[0][2] - 80.).abs() < 1e-9);
    }

    #[test]
    fn a_fund_the_rule_buys_is_a_pool_of_its_sleeve() {
        let o = opening(vec![lot(Asset::Stock, 100., 100., 100.)]);
        for fund in ["STOCKS", "UNKNOWN"] {
            let mut rules = rules();
            rules.rebalancing_rule.bond_fund = fund.into();
            assert!(household(&o, &rules).is_err());
        }
        let mut swapped = o.clone();
        swapped.pools.get_mut("BONDS").unwrap().asset = super::Asset::Stock;
        let why = household(&swapped, &rules()).unwrap_err();
        assert!(why.contains("other sleeve"), "{why}");
    }

    #[test]
    fn a_large_gain_falls_due_on_the_balance_day_after_the_tax_year_closes() {
        // What is left after the sale pays the bill: both countries' tax,
        // and the US's NIIT on top, which no credit reaches.
        let mut l = ledger(vec![
            lot(Asset::Stock, 700_000., 0., 0.),
            held(0, Asset::Cash, 100.),
        ]);
        assert_eq!(l.spend(500_100., 1., 0).unwrap(), 0.);
        // The sale's tax is pending from the sale, as the year so far's; the
        // close moves it to the closed year's balance, to the cent.
        let so_far = l.pending();
        assert!(!l.closes_tax_year(10) && l.closes_tax_year(11));
        assert_eq!(l.close_tax_year(11, 1., false), 0.);
        let bill = l.pending();
        assert_eq!(bill, so_far);
        // Both countries tax a gain of half a million well above 10% and below half.
        assert!(bill > 50_000. && bill < 250_000., "{bill}");
        assert_eq!(l.realized_gain_tax, bill);
        // Each month's order raises what falls due and the spending, and its
        // payment settles that before spending: nothing of the year's tax in
        // January and February, the next year's first Canadian instalment in
        // March, and in April the year's balances and the first US instalment.
        let before = l.total();
        for month in 12..16 {
            raise(&mut l, month, [10., 0., 0.], 0.);
            let paid = l.pay(month, 0., 10., 0., 0.).unwrap();
            assert_eq!((paid.essential, paid.unfunded), (10., 0.));
            // An instalment toward the next year, which has no tax so far,
            // is a prepayment of it.
            let instalments = l.state.owing.this.demanded.iter().sum::<u64>() as f64 / 100.;
            if month < 15 {
                assert!((l.pending() - (bill - instalments)).abs() < 1e-6);
            }
        }
        let instalments = l.state.owing.this.demanded.iter().sum::<u64>() as f64 / 100.;
        assert!((before - l.total() - bill - instalments - 40.).abs() < 1e-6);
        // What is pending is the next year so far: the tax on April's sale,
        // which raised the balance from the lots, less the instalments. With
        // no other income that is the tax its gains add, to a cent of each
        // country's rounding.
        let april = l.tax_on_gains_to_date(1.);
        assert!(april > 0.);
        assert!((l.pending() + instalments - april).abs() < 0.02);
    }

    #[test]
    fn a_tax_year_is_deflated_by_the_level_at_its_first_month() {
        let mut inflating = rules();
        inflating.inflation = 0.12;
        let mut o = opening(vec![lot(Asset::Stock, 700_000., 0., 0.)]);
        o.start = YearMonth::new(2030, 1).unwrap();
        let mut l = household(&o, &inflating).unwrap();
        assert_eq!(l.state.tallies.level, l.level());
        for month in 0..12 {
            l.pay(month, 0., 0., 0., 0.).unwrap();
            l.grow([0.; 2]);
        }
        let first = l.state.tallies.level;
        assert_eq!(first, rate_of(1.));
        l.close_tax_year(11, 1., false);
        // The next year opens at the level after December's inflation.
        assert_eq!(l.state.tallies.level, l.level());
        assert!(l.state.tallies.level > first);
    }

    #[test]
    fn unpaid_dues_keep_nominal_principal_and_report_each_shortfall_once() {
        let mut inflating = rules();
        inflating.inflation = 0.12;
        let inflation = (1. + inflating.inflation).powf(1. / 12.);
        // Stock bought at its value: its sale leaves the year no tax.
        let mut o = opening(vec![lot(Asset::Stock, 700_000., 700_000., 700_000.)]);
        o.start = YearMonth::new(2030, 12).unwrap();
        let mut l = household(&o, &inflating).unwrap();
        raise(&mut l, 0, [700_000., 0., 0.], 0.);
        l.pay(0, 0., 700_000., 0., 0.).unwrap();
        l.grow([0.; 2]);
        // A bill fallen due and left unpaid.
        l.set_pending(4_321.);
        let bill = l.pending();

        let january = l.pay(1, 0., 10., 0., 0.).unwrap();
        assert_eq!(january.essential, 0.);
        assert_eq!(january.unfunded, bill);
        assert_eq!(l.pending(), bill);

        // Every amount demanded keeps its nominal principal until paid, so a
        // month's inflation lowers what the bill is in real dollars; only the
        // debt not yet reported is reported unpaid.
        l.set_pending(l.pending() + 100.);
        l.grow([0.; 2]);
        let (old_due, fresh) = (bill / inflation, 100. / inflation);
        assert!((l.pending() - old_due - fresh).abs() < 1e-2);
        let february = l.pay(2, old_due / 2., 10., 0., 0.).unwrap();
        assert_eq!(february.essential, 0.);
        assert!((february.unfunded - fresh).abs() < 1e-2);
        assert!((l.pending() - old_due / 2. - fresh).abs() < 1e-2);
        assert!(l.pay(3, 0., 10., 0., 0.).unwrap().unfunded.abs() < 1e-8);

        let april = l.pay(4, l.pending() + 20., 10., 0., 0.).unwrap();
        assert!((april.essential - 10.).abs() < 1e-2);
        assert_eq!(april.unfunded, 0.);
        assert_eq!(l.pending(), 0.);
        assert!((l.resources() - 10.).abs() < 1e-2);

        l.set_pending(-5.);
        assert_eq!(l.pay(5, 0., 0., 0., 0.).unwrap().unfunded, 0.);
        assert_eq!(l.overdue(), 0.);
        assert!((l.resources() - 15.).abs() < 1e-2);
    }

    #[test]
    fn a_payment_made_in_full_is_reported_as_the_amount_asked() {
        let mut inflating = rules();
        inflating.inflation = 0.12;
        let mut l = household(
            &opening(vec![
                lot(Asset::Stock, 3_000_000., 3_000_000., 3_000_000.),
                held(0, Asset::Cash, 50_000.),
            ]),
            &inflating,
        )
        .unwrap();
        let (essential, flexible, extra) = (2_000.37, 1_111.113, 333.3333);
        let (mut dust, mut off_by_cents) = ([0.; 3], 0);
        for month in 0..240 {
            raise(&mut l, month, [essential, flexible, extra], 0.);
            let paid = l.pay(month, 0., essential, flexible, extra).unwrap();
            assert_eq!(
                (paid.essential, paid.flexible, paid.extra, paid.unfunded),
                (essential, flexible, extra, 0.)
            );
            for (k, (asked, got)) in [
                (essential, paid.essential),
                (flexible, paid.flexible),
                (extra, paid.extra),
            ]
            .into_iter()
            .enumerate()
            {
                dust[k] += (asked - got).max(0.);
                // The cents converted back would not have said so.
                off_by_cents += usize::from(l.real(l.nominal(asked)) != asked);
            }
            l.grow([0.; 2]);
        }
        assert_eq!(dust, [0.; 3]);
        assert!(l.price_level > 9., "{}", l.price_level);
        assert!(off_by_cents > 100, "{off_by_cents}");
    }

    #[test]
    fn a_payment_the_accounts_cannot_fund_reports_the_cents_actually_paid() {
        let mut inflating = rules();
        inflating.inflation = 0.12;
        let mut l = household(
            &opening(vec![
                held(0, Asset::Cash, 2_500.),
                held(2, Asset::Cash, 300.),
            ]),
            &inflating,
        )
        .unwrap();
        for _ in 0..30 {
            l.grow([0.; 2]);
        }
        let level = l.price_level;
        assert!(level > 1.3, "{level}");
        let cents = |real: f64| (real * level * 100.).round() as i64;
        // Essential is funded; flexible only in part; extra not at all.
        let had = cents(l.available());
        let (essential, flexible, extra) = (1_000.123, 2_000.456, 50.5);
        let paid = l.pay(30, 0., essential, flexible, extra).unwrap();
        assert_eq!(paid.essential, essential);
        let part = had - cents(essential);
        assert!(part > 0 && part < cents(flexible));
        assert_eq!(cents(paid.flexible), part);
        assert_eq!(paid.extra, 0.);
        let unpaid = |asked: f64, paid: f64| {
            (asked - paid) - (cents(asked) - cents(paid)) as f64 / 100. / level
        };
        for (asked, got) in [(flexible, paid.flexible), (extra, paid.extra)] {
            assert!(asked > got);
            assert!(unpaid(asked, got).abs() <= 0.005 / level + 1e-9);
        }
        assert_eq!(paid.unfunded, 0.);
    }

    #[test]
    fn a_sale_at_cost_is_not_taxed() {
        let mut l = ledger(vec![lot(Asset::Stock, 100_000., 100_000., 100_000.)]);
        l.spend(50_000., 1., 0).unwrap();
        l.close_tax_year(11, 1., false);
        assert!(l.pending().abs() < 1e-6);
    }

    #[test]
    fn inflation_alone_creates_a_taxable_gain() {
        let mut inflating = rules();
        inflating.inflation = 0.10;
        let mut l = household(
            &opening(vec![lot(Asset::Stock, 200_000., 200_000., 200_000.)]),
            &inflating,
        )
        .unwrap();
        for _ in 0..120 {
            l.grow([0., 0.]);
        }
        // Real value unchanged, nominal price up about 2.6 times.
        assert!((l.total() - 200_000.).abs() < 1e-3);
        l.spend(100_000., 1., 120).unwrap();
        assert!(l.gains()[0][1] > 100_000.);
        l.close_tax_year(131, 1., false);
        assert!(l.pending() > 0.);
    }

    #[test]
    fn one_year_is_still_short_term_at_assessment() {
        let bill = |acquired| {
            let mut stock = lot(Asset::Stock, 100_000., 0., 100_000.);
            stock.acquired = Some(acquired);
            let mut l = ledger(vec![stock]);
            l.spend(100_000., 1., 0).unwrap();
            l.close_tax_year(11, 1., false);
            l.pending()
        };
        // At this income a joint return pays no tax on long-term gains.
        let sold = ledger(vec![]).date(0);
        let anniversary = Date::from_ymd(sold.year() - 1, sold.month(), sold.day()).unwrap();
        assert!(bill(anniversary) > 0.);
        assert_eq!(bill(Date::from_ymd(2028, 12, 31).unwrap()), 0.);
    }

    #[test]
    fn carried_losses_shelter_gains_in_both_countries() {
        let gain = || vec![lot(Asset::Stock, 400_000., 0., 0.)];
        let bill = |us: f64, ca: f64| {
            let mut o = opening(gain());
            o.carried_losses[0][1] = to_cents(us);
            o.carried_losses[0][2] = to_cents(ca);
            let mut l = household(&o, &rules()).unwrap();
            l.spend(400_000., 1., 0).unwrap();
            l.close_tax_year(11, 1., false);
            l.pending()
        };
        let unsheltered = bill(0., 0.);
        assert!(unsheltered > 0.);
        // Each country's shelter lowers the bill; with both, what is left is
        // Canada's minimum tax (s. 127.52), which reads the whole gain and a
        // carried net capital loss at half.
        assert!(bill(400_000., 0.) <= unsheltered);
        let both = bill(400_000., 200_000.);
        assert!(
            both < bill(400_000., 0.) && both < bill(0., 200_000.),
            "{both}"
        );
    }

    #[test]
    fn a_running_quote_agrees_with_the_close_after_wages_stop() {
        let mut book = ledger(vec![lot(Asset::Stock, 500_000., 0., 0.)]);
        // A year of wages, nothing sold: its bill is the tax on the wages.
        let wages = Wages {
            usd: 300_000.,
            cad: 300_000.,
        };
        book.record_wages(0, 1., Some([wages, Wages::default()]));
        book.close_tax_year(11, 1., false);
        book.spend(200_000., 1., 12).unwrap();
        // The months of the second year pay nothing: what falls due is left
        // unpaid, the first year's balance and the second's instalments.
        for month in 12..23 {
            book.pay(month, 0., 0., 0., 0.).unwrap();
        }
        book.set_payouts(0, [10_000., 30_000.]);
        let quote = book.tax_on_gains_to_date(1.);
        book.close_tax_year(23, 1., false);
        assert!(quote > 0.);
        // The quote is the tax the sales add, which the close books as the
        // realized gain tax; what is pending is the whole return of both
        // years, fallen due or not.
        assert_eq!(quote, book.realized_gain_tax);
        assert!((book.pending() - (book.assessed_tax - book.income_withheld)).abs() < 1e-6);
    }

    #[test]
    fn a_wage_pushes_the_same_gain_into_higher_brackets() {
        let tax = |wage: f64| {
            let mut l = ledger(vec![lot(Asset::Stock, 200_000., 0., 0.)]);
            let wages = Wages {
                usd: wage,
                cad: wage,
            };
            l.record_wages(0, 1., Some([wages, Wages::default()]));
            l.spend(200_000., 1., 0).unwrap();
            l.close_tax_year(11, 1., false);
            l.realized_gain_tax
        };
        assert!(tax(300_000.) > tax(0.));
    }

    #[test]
    fn payouts_are_cash_and_only_the_taxable_account_records_them() {
        let mut paying = rules();
        paying.stock_payout_yield = 0.12;
        let positions = vec![
            lot(Asset::Stock, 100., 100., 100.),
            held(2, Asset::Stock, 100.),
        ];
        let mut l = household(&opening(positions), &paying).unwrap();
        l.grow([0.01, 0.]);
        // Each sleeve pays 1 and keeps its total return of 1%; only the taxable payout is recorded.
        assert!((l.balances()[0][STOCK] - 100.).abs() < 1e-9);
        assert!((l.balances()[0][CASH] - 1.).abs() < 1e-9);
        assert!((l.balances()[2][CASH] - 1.).abs() < 1e-9);
        assert!((l.payouts()[0][0] - 1.).abs() < 1e-9);
    }

    /// The month's order with no spending and no income, at the section's
    /// target.
    fn trade(l: &mut Ledger, month: usize, target: f64) {
        l.trade(month, 1., target, [0.; 3], 0.).unwrap();
    }

    #[test]
    fn a_review_trades_sheltered_accounts_before_the_taxable_lots() {
        // 90% stocks against a 60% target: the plan, then the Roth, exchange
        // toward 61%.
        let positions = vec![
            lot(Asset::Stock, 500., 100., 100.),
            held(1, Asset::Stock, 60.),
            held(2, Asset::Stock, 340.),
            lot(Asset::Bond, 100., 100., 100.),
        ];
        let mut l = ledger(positions);
        assert!(l.reviews(0) && !l.reviews(1) && l.reviews(6));
        trade(&mut l, 0, 0.6);
        assert!(l.rule_month.called && l.rule_month.refusal.is_none());
        assert!((l.stock_share() - 0.61).abs() < 1e-4, "{}", l.stock_share());
        assert_eq!(l.balances()[1], [0., 60., 0.]);
        assert!(l.balances()[2][BOND] > 200.);
        // The appreciated taxable lot is untouched.
        assert_eq!(l.balances()[0][STOCK], 500.);
        assert_eq!(l.gains(), [[0.; 3]; 2]);
        // Inside the band nothing trades, and a month that is not a review
        // with nothing to raise does not ask the rule.
        let before = l.balances().clone();
        trade(&mut l, 6, 0.6);
        assert_eq!(l.balances(), before);
        trade(&mut l, 7, 0.6);
        assert!(!l.rule_month.called);
    }

    #[test]
    fn a_household_that_holds_nothing_is_idle() {
        let mut l = ledger(vec![held(0, Asset::Cash, 37.)]);
        // The month asks the rule, which has nothing to sell, and the payment
        // takes every cent.
        l.trade(1, 1., 0.6, [52., 0., 0.], 0.).unwrap();
        assert!(l.rule_month.called);
        l.pay(1, 0., 52., 0., 0.).unwrap();
        assert_eq!(l.total(), 0.);
        // Then a review, and a month with spending to raise, are idle: the
        // rule is not asked and nothing is refused.
        for month in [6, 7] {
            l.trade(month, 1., 0.6, [52., 0., 0.], 0.).unwrap();
            assert!(!l.rule_month.called && l.rule_month.refusal.is_none());
        }
    }

    #[test]
    fn spare_cash_above_the_reserve_is_invested_when_the_section_says_so() {
        let mut investing = rules();
        investing.rebalancing_rule.invest_cash = true;
        investing.rebalancing_rule.min_cash_reserve = rust_decimal::Decimal::from(30);
        let positions = vec![
            held(0, Asset::Cash, 100.),
            lot(Asset::Stock, 400., 400., 400.),
            held(1, Asset::Cash, 10.),
        ];
        let mut l = household(&opening(positions), &investing).unwrap();
        // Not a review: the taxable account's spare cash is spent in whole
        // shares, and the plan's cash is invested too.
        trade(&mut l, 1, 0.6);
        assert!(l.rule_month.called);
        let cash = l.balances()[0][CASH];
        assert!((30. ..31.).contains(&cash), "{cash}");
        assert_eq!(l.balances()[1][CASH], 0.);
        // The bond fund's shares are a dollar, so the cash left is the
        // reserve: with no cash to invest and nothing to pay, the next month
        // that is not a review does not ask the rule.
        trade(&mut l, 2, 0.6);
        assert!(!l.rule_month.called);
    }

    #[test]
    fn the_fee_is_paid_from_cash_when_the_order_is_carried_out() {
        let mut costly = rules();
        costly.rebalancing_rule.fees.spread_rate = rust_decimal::Decimal::new(3, 3);
        costly.rebalancing_rule.fees.min_commission = rust_decimal::Decimal::new(17, 2);
        let mut l = household(
            &opening(vec![
                lot(Asset::Stock, 1_000., 500., 500.),
                held(0, Asset::Cash, 40.),
            ]),
            &costly,
        )
        .unwrap();
        let before = l.total();
        trade(&mut l, 0, 0.6);
        let fee = l.rule_month.fee;
        assert!(fee > 0, "{:?} {:?}", l.rule_month, l.balances());
        assert!((l.trading_costs - fee as f64 / 100.).abs() < 1e-9);
        assert!((before - l.total() - l.trading_costs).abs() < 1e-9);
        assert_eq!(l.pending(), 0.);
    }

    #[test]
    fn the_order_raises_the_months_spending_from_the_accounts_in_order() {
        // No taxable cash: the rule sells taxable bonds for the spending.
        let mut l = ledger(vec![
            lot(Asset::Bond, 300., 300., 300.),
            lot(Asset::Stock, 700., 700., 700.),
        ]);
        l.trade(1, 1., 0.6, [120., 0., 0.], 0.).unwrap();
        assert!(l.rule_month.called);
        assert!(l.balances()[0][CASH] >= 120.);
        assert_eq!(l.balances()[0][STOCK], 700.);
        let paid = l.pay(1, 0., 120., 0., 0.).unwrap();
        assert_eq!((paid.essential, paid.unfunded), (120., 0.));

        // An empty taxable account: the plan sells its bonds and withdraws
        // the gross whose net, after withholding, meets the spending.
        let mut l = ledger(vec![
            held(1, Asset::Bond, 500.),
            held(2, Asset::Stock, 500.),
        ]);
        l.trade(1, 1., 0.6, [90., 0., 0.], 0.).unwrap();
        assert!(l.balances()[0][CASH] >= 90. && l.balances()[0][CASH] < 90.02);
        assert_eq!(l.balances()[2], [500., 0., 0.]);
        // The governmental plan withholds a fifth of the gross.
        assert!(
            (l.pretax_withdrawal_tax - 22.5).abs() < 0.02,
            "{}",
            l.pretax_withdrawal_tax
        );
        assert_eq!(l.rule_month.cash_short, 0);
        // Income expected covers what is asked: nothing to raise.
        let mut l = ledger(vec![held(1, Asset::Bond, 500.)]);
        l.trade(1, 1., 0.6, [90., 0., 0.], 90.).unwrap();
        assert!(!l.rule_month.called);
    }

    #[test]
    fn a_reason_not_to_trade_is_a_month_without_trade_recorded_with_its_reason() {
        // The 50 dollars of spending call for sales, whose commission is more
        // than all the stock would bring: a loss, which nothing near bars.
        let mut dear = rules();
        dear.rebalancing_rule.fees.min_commission = Decimal::from(500);
        let stock = Position {
            pool: Some("STOCKS2".into()),
            ..lot(Asset::Stock, 100., 0., 0.)
        };
        let mut l = household(&opening(vec![stock]), &dear).unwrap();
        let before = l.balances().clone();
        l.trade(0, 1., 0.6, [50., 0., 0.], 0.).unwrap();
        let reason = l.rule_month.refusal.clone().unwrap();
        assert!(
            reason.starts_with("the sales' fees and the cash to keep exceed"),
            "{reason}"
        );
        assert_eq!(l.balances(), before);
    }

    #[test]
    fn a_fault_of_the_rule_ends_the_path_and_names_the_month() {
        let mut l = ledger(vec![lot(Asset::Stock, 100., 100., 100.)]);
        let fault = l.trade(0, 1., 1.5, [0.; 3], 0.).unwrap_err();
        assert!(
            fault.starts_with("the rebalancing rule failed in ") && fault.contains("-01: "),
            "{fault}"
        );
        assert!(fault.ends_with("is outside 0 to 1"), "{fault}");
        assert_eq!(l.rule_month.refusal, None);
    }

    #[test]
    fn the_last_year_reports_the_estate_after_a_deemed_disposition() {
        let mut l = ledger(vec![lot(Asset::Stock, 600_000., 0., 0.)]);
        let estate = l.close_tax_year(11, 1., true);
        assert!(estate > 300_000. && estate < 600_000., "{estate}");
        // Nothing was sold, so nothing is assessed to the living household.
        assert_eq!(l.pending(), 0.);
    }

    #[test]
    fn a_plan_reserves_the_tax_deferred_on_unrealized_gains() {
        // No gain, nothing to reserve.
        let flat = ledger(vec![lot(Asset::Stock, 1_000_000., 1_000_000., 1_000_000.)]);
        assert_eq!(flat.deferred_gain_tax(0, 1., 10), 0.);
        assert_eq!(flat.planning_resources(0, 1., 10), flat.resources());
        // A large gain: realized in one year it meets the top brackets, spread over ten it does not.
        let gain = ledger(vec![lot(Asset::Stock, 1_000_000., 100_000., 100_000.)]);
        let (at_once, spread) = (
            gain.deferred_gain_tax(0, 1., 1),
            gain.deferred_gain_tax(0, 1., 10),
        );
        assert!(
            spread > 30_000. && spread < at_once && at_once < 450_000.,
            "{spread} {at_once}"
        );
        assert_eq!(
            gain.planning_resources(0, 1., 10),
            gain.resources() - spread
        );
        // Carried losses in both countries shelter the gain once, not once a year.
        let mut o = opening(vec![lot(Asset::Stock, 1_000_000., 100_000., 100_000.)]);
        o.carried_losses[0][1] = 90_000_000;
        o.carried_losses[0][2] = 45_000_000;
        let sheltered = household(&o, &rules()).unwrap();
        assert!(sheltered.deferred_gain_tax(0, 1., 10) < 1e-6);
        o.carried_losses[0][1] = 45_000_000;
        o.carried_losses[0][2] = 22_500_000;
        let half = household(&o, &rules())
            .unwrap()
            .deferred_gain_tax(0, 1., 10);
        assert!(half > 0. && half < spread);
        // A paper loss is not an asset to spend.
        let loss = ledger(vec![lot(Asset::Stock, 100_000., 200_000., 200_000.)]);
        assert_eq!(loss.deferred_gain_tax(0, 1., 10), 0.);
        // Sheltered balances carry no deferred gain.
        let roth = ledger(vec![held(2, Asset::Stock, 500_000.)]);
        assert_eq!(roth.deferred_gain_tax(0, 1., 10), 0.);
    }

    #[test]
    fn the_calendar_follows_the_start_month() {
        let mut o = opening(vec![held(0, Asset::Cash, 1.)]);
        o.start = YearMonth::new(2030, 11).unwrap();
        let l = household(&o, &rules()).unwrap();
        assert!(!l.reviews(0) && l.reviews(2) && l.reviews(8));
        assert!(l.closes_tax_year(1) && l.closes_tax_year(13) && !l.closes_tax_year(11));
        assert_eq!(l.date(2), Date::from_ymd(2031, 1, 1).unwrap());
    }

    #[test]
    fn a_taxable_lot_opens_worth_its_shares_at_its_pools_price() {
        let mut o = opening(vec![lot(Asset::Stock, 5.5, 5., 5.)]);
        let other = Pool {
            asset: super::Asset::Stock,
            ticks: 40_004,
        };
        o.pools.insert("OTHER".into(), other);
        o.lots[0].pool = "OTHER".into();
        let l = household(&o, &rules()).unwrap();
        let id = l.pool_names.iter().position(|n| n == "OTHER").unwrap();
        assert_eq!(l.share_ticks[id], 40_004);
        assert_eq!(l.books.pair[STOCK].total_units(), 55_000 * 40_004);
        assert_eq!(l.books.pair[STOCK].lot_views().next().unwrap().pool, id);
    }

    #[test]
    fn an_opening_must_be_internally_consistent() {
        let bad = |change: fn(&mut Opening)| {
            let mut o = opening(vec![lot(Asset::Stock, 10., 10., 10.)]);
            change(&mut o);
            household(&o, &rules()).is_err()
        };
        assert!(bad(|o| o.accounts[1] = Treatment::Taxable));
        assert!(bad(|o| o.accounts[0] = Treatment::Roth));
        assert!(bad(|o| o.account_names[1] = "roth".into()));
        assert!(bad(|o| o.account_names[0] = "brokerage".into()));
        assert!(bad(|o| o.account_names[2] = "taxable".into()));
        assert!(bad(|o| o.account_funds[0] = Some(["A".into(), "B".into()])));
        assert!(bad(|o| o.account_funds[1] = Some(["A".into(), "A".into()])));
        assert!(bad(|o| o.account_funds[2] = None));
        for ticks in [0, MOST_TICKS + 1] {
            let mut o = opening(vec![]);
            o.pools.get_mut("BONDS").unwrap().ticks = ticks;
            assert!(household(&o, &rules()).is_err());
        }
        assert!(bad(|o| {
            o.balances.pop();
        }));
        assert!(bad(|o| o.balances[0].units = [1, 0]));
        assert!(bad(|o| o.lots[0].pool = "NOWHERE".into()));
        assert!(bad(|o| o.lots[0].owner = MemberId::from_path_local(1, 3)));
        assert!(bad(|o| o.lots[0].share_parts = 0));
        assert!(bad(|o| o.lots[0].share_parts = u64::MAX));
        assert!(bad(|o| o.lots[0].us_cost = u64::MAX));
        assert!(bad(|o| o.usd_per_cad = 0.));
        assert!(bad(|o| o.us_filing_status = FilingStatus::Single));
        let mut wide = rules();
        wide.rebalancing_rule.band.lower_destination = rust_decimal::Decimal::new(5, 1);
        assert!(household(&opening(vec![]), &wide).is_err());
        let mut month = rules();
        month.rebalancing_rule.review_months = vec![13];
        assert!(household(&opening(vec![]), &month).is_err());
        let mut unknown = rules();
        unknown.rebalancing_rule.cash_order.push("brokerage".into());
        assert!(household(&opening(vec![]), &unknown).is_err());
        // The planning estimate of the tax on a pretax dollar is a rate.
        let mut estimate = rules();
        estimate.pretax_withdrawal_tax_rate = 1.;
        assert!(household(&opening(vec![]), &estimate).is_err());
    }

    #[test]
    fn each_pretax_account_states_its_plan_and_withholds_what_the_law_requires() {
        // Each pretax account states its plan, and no other account does.
        let bad = |change: fn(&mut Opening)| household_with(change, 0.4).is_err();
        assert!(bad(|o| o.account_plans[1] = None));
        assert!(bad(|o| o.account_plans[2] = Some(Plan::Ira)));
        assert!(bad(|o| {
            o.account_plans.pop();
        }));
        // A withdrawal from the plan withholds the most the law requires
        // withheld from a withdrawal from it, toward the country that requires
        // it, whatever the planning estimate of the tax on a pretax dollar:
        // from an RRSP, Canada's highest bracket. (The IRA's is proved,
        // `most_withheld_percent_spec`.) The rule is told that rate.
        use books::paying::{CANADA, US};
        for (plan, percent, toward) in [
            (Plan::Ira, 10, US),
            (Plan::Elective, 20, US),
            (Plan::Governmental, 20, US),
            (Plan::RrspQuebec, 15, CANADA),
            (Plan::RrspOtherProvince, 20, CANADA),
            (Plan::RrspOutside, 30, CANADA),
        ] {
            for estimate in [0., 0.25, 0.9] {
                let o = Opening {
                    account_plans: vec![None, Some(plan), None],
                    ..opening(vec![held(1, Asset::Cash, 1_000.)])
                };
                let mut l = household_with_rate(&o, estimate);
                let facts = l
                    .rule_facts(
                        0,
                        1.,
                        &l.stated,
                        super::rule_facts::Offer::ALL,
                        &mut [None, None],
                    )
                    .unwrap();
                let stated: Vec<Decimal> = facts
                    .sheltered
                    .iter()
                    .map(|account| account.withholding_rate * Decimal::ONE_HUNDRED)
                    .collect();
                assert_eq!(stated, [Decimal::from(percent), Decimal::ZERO]);
                // A month that is not a review raises 100 dollars of spending
                // from the plan's cash: the gross whose net meets it.
                l.trade(1, 1., 0.6, [100., 0., 0.], 0.).unwrap();
                let rate = percent as f64 / 100.;
                let gross = 100. / (1. - rate);
                let withheld = l.pretax_withdrawal_tax;
                assert!(
                    (withheld - gross * rate).abs() < 0.02,
                    "{plan:?} {withheld}"
                );
                assert!((l.balances()[1][CASH] - (1_000. - gross)).abs() < 0.02);
                let mut by_country = [0.; 2];
                by_country[toward] = withheld;
                assert_eq!(
                    l.state.annual.withheld[0].map(|cents| cents as f64 / 100.),
                    by_country,
                    "{plan:?}"
                );
            }
        }
    }

    fn household_with_rate(o: &Opening, rate: f64) -> Ledger {
        household(
            o,
            &Rules {
                pretax_withdrawal_tax_rate: rate,
                ..rules()
            },
        )
        .unwrap()
    }

    fn household_with(change: fn(&mut Opening), rate: f64) -> Result<Ledger, String> {
        let mut o = opening(vec![]);
        change(&mut o);
        household(
            &o,
            &Rules {
                pretax_withdrawal_tax_rate: rate,
                ..rules()
            },
        )
    }
}

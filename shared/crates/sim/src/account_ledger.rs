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

use books::ledger::{
    self, Annual, Assessor, Cash, Owing, Pay, State, Tallies, Tax as TaxBill, Who,
};
use books::lots::{PURCHASE_HOLDING, Pick};
use books::postings::{Account, Fault, Lots, Rates};
use books::year::{self, Banks, Gains, Payouts, Rows, Weights};
use domain::{YearMonth, id::MemberId, time::Date};
use holdings::Holdings;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use tax::us::federal::FilingStatus;

use crate::portfolio_state::proved::{day, to_cents, to_units};

enum Assessment {
    Current(usize),
    Estate(usize),
}

/// The year's sale rows as the tax engine reads them, in real US cents.
type SaleRows = [Vec<tax::engine::Sale>; 2];

mod holdings;
mod income;
mod order;
mod owners;
mod rule_facts;
mod wages;
pub(crate) use books::postings::RATE;
pub use income::{IncomeTax, PriorIncome, Withheld};
pub use order::{RuleMonth, RuleTally};
pub use owners::{FirstDeath, LastDeath, OwnerOpening};
pub use rebalance::policy::RebalancingRule;
pub use wages::Wages;

type Shares = [f64; 2];

#[cfg(test)]
const DEFAULT_SHARES: [Shares; 3] = [[1., 0.], [0., 1.], [1., 0.]];

use books::postings::{BOND, CASH, STOCK};

/// Share units in one share, as the proved books count them.
const SHARE_UNITS: f64 = ledger::WHOLE as f64;
/// The most decimal places a taxable lot's share count may have.
pub const SHARE_PLACES: u32 = 4;
/// A pool's opening price is a whole number of ticks, hundredths of a cent.
const TICKS_PER_DOLLAR: f64 = 1e4;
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

/// The taxable account's lots, as the postings reach them: one book for each
/// sleeve, sold and bought at this month's exchange rate and date, realizing
/// into the year's tallies.
struct Taxable<'a> {
    books: &'a mut [Holdings; 2],
    fx: u64,
    date: Date,
    gains: &'a mut Gains,
    sales: &'a mut Rows,
}

impl Lots for Taxable<'_> {
    fn sell_listed(&mut self, sleeve: usize, picks: &[Pick], quote: u64) -> Option<u64> {
        self.books[sleeve].sell_listed(
            picks,
            quote,
            self.fx,
            self.date,
            (&mut *self.gains, &mut *self.sales),
        )
    }

    fn buy_units(
        &mut self,
        sleeve: usize,
        units: u64,
        quote: u64,
        charge: u64,
    ) -> Result<(), &'static str> {
        self.books[sleeve].buy_units(units, quote, charge, self.fx, self.date)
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Asset {
    Stock,
    Bond,
    Cash,
}

/// One opening lot or balance, in real opening US dollars.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Position {
    /// Index into [`Opening::accounts`].
    pub account: usize,
    pub asset: Asset,
    pub value: f64,
    /// Canadian identical-property pool of a taxable stock or bond lot: one
    /// security, of one sleeve.
    #[serde(default)]
    pub pool: Option<String>,
    /// The shares a taxable stock or bond lot holds, exact, in at most
    /// [`SHARE_PLACES`] decimal places. Every lot of a pool implies a
    /// price, `value` over `shares`, within a cent of the pool's; the lot
    /// opens worth its shares at the pool's price.
    #[serde(default)]
    pub shares: Option<Decimal>,
    /// Total US cost of a taxable lot, in US dollars.
    #[serde(default)]
    pub us_cost: f64,
    /// Total Canadian cost of a taxable lot, in Canadian dollars.
    #[serde(default)]
    pub ca_cost: f64,
    /// Start of the US holding period of a taxable lot.
    #[serde(default)]
    pub acquired: Option<Date>,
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
    /// The price of one share of the stock fund and of the bond fund the
    /// rule buys on the first month, in US dollars to the hundredth of a
    /// cent: their pools' prices. Every other pool's price is its lots' total
    /// value over their total shares, to the nearest hundredth of a cent.
    /// Each pool's price then moves with its sleeve's returns.
    pub share_price_usd: [f64; 2],
    pub positions: Vec<Position>,
    /// Nominal US dollars.
    pub us_short_term_loss_carryforward: f64,
    pub us_long_term_loss_carryforward: f64,
    /// Nominal Canadian dollars, at the inclusion rate.
    pub canadian_net_capital_loss: f64,
    /// US dollars per Canadian dollar on the first month.
    pub usd_per_cad: f64,
    /// Year of the tax schedules, held constant in real terms.
    pub tax_year: i32,
    pub us_filing_status: FilingStatus,
    /// The two filers' dates of birth, in filer order. The tax engine reads
    /// their ages at the end of each calendar year, so the ledger opens
    /// without them refused.
    #[serde(default)]
    pub dates_of_birth: Vec<Date>,
    /// Carried by requests and checked for nonnegative finiteness. The ledger
    /// takes wages month by month and does not
    /// compute from these three.
    pub wage_usd: f64,
    pub wage_cad: f64,
    pub working_months: usize,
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
    /// The tax owing as the run opens in `month` of the calendar, by the
    /// proved rule (`ledger::opening_owing`).
    fn owing(&self, month: u32) -> Result<Owing, String> {
        let position = ledger::Position {
            tax: self.tax,
            withheld: self.withheld,
            paid: self.paid,
            next: self.next,
            base: self.base,
            paid_this_year: self.paid_this_year,
        };
        ledger::opening_owing(month, &position).map_err(|_| {
            "the opening's tax position does not fit the ledger, or a January \
             opening has something paid toward its year"
                .to_string()
        })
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
    start: YearMonth,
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
    /// Each filer's date of birth, in filer order.
    born: [Date; 2],
    usd_per_cad: f64,
    /// The exchange rate, over `RATE`, the year so far is assessed at
    /// ([`Self::pending`]): the opening's, then that of the end of the last
    /// month the owners' ledger closed (`pass_at_death`), the rate a close
    /// in that month assesses the year at.
    fx: u64,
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
    books: [Holdings; 2],
    /// The name of each Canadian pool, by the index the books give it.
    pool_names: Vec<String>,
    /// The opening price of a share of each pool, in ticks, by the same
    /// index: a share holds this many times [`UNITS_PER_TICK`] units.
    share_ticks: Vec<u64>,
    /// The last day, as `day` counts it, on which each account bought each of
    /// its stock and bond sleeves: a rise in its share units after a trade.
    /// Only the sheltered accounts' are kept.
    last_bought: Vec<[Option<u64>; 2]>,
    owners: owners::Filers,
    /// The household's estimate of each country's tax on the open year, on
    /// its instalment base's footing, from the year's figures as the month
    /// began, which caps the month's instalments (`ledger::fall_due`): the
    /// tax so far toward the US, whose withholding counts as paid on account;
    /// toward Canada, less what was withheld toward it. Made in one place,
    /// as the month begins ([`Self::begin_month`]).
    estimate: [u64; 2],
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
    /// What this month's order did, and the totals since the opening.
    pub rule_month: RuleMonth,
    pub rule: RuleTally,
}

impl Ledger {
    fn open_book(
        opening: &Opening,
        rules: &Rules,
        owners: owners::Filers,
        cash_weights: [u64; 2],
        position_owners: Option<&[Option<MemberId>]>,
    ) -> Result<Self, String> {
        let n = opening.accounts.len();
        let taxable: Vec<usize> = (0..n)
            .filter(|&a| opening.accounts[a] == Treatment::Taxable)
            .collect();
        if taxable.len() != 1 {
            return Err("declare exactly one taxable account".into());
        }
        let taxable = taxable[0];
        if let Some(position_owners) = position_owners {
            if position_owners.len() != opening.positions.len() {
                return Err("give an ownership entry for every opening position".into());
            }
            for (position, owner) in opening.positions.iter().zip(position_owners) {
                if (position.account == taxable && position.asset != Asset::Cash) != owner.is_some()
                {
                    return Err("only taxable stock and bond positions need a named owner".into());
                }
            }
        }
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
        let filers = 2;
        if opening.dates_of_birth.len() != filers {
            return Err(format!(
                "give `dates_of_birth` for each of the {filers} filer(s) of a {:?} return \
                 (the holder's first): the tax engine reads their ages; {} given",
                opening.us_filing_status,
                opening.dates_of_birth.len()
            ));
        }
        let mut review = [false; 12];
        for &month in &section.review_months {
            review[month as usize - 1] = true;
        }
        let money = |x: f64| x.is_finite() && x >= 0.;
        if !(opening.usd_per_cad.is_finite()
            && opening.usd_per_cad > 0.
            && money(opening.wage_usd)
            && money(opening.wage_cad)
            && money(opening.us_short_term_loss_carryforward)
            && money(opening.us_long_term_loss_carryforward)
            && money(opening.canadian_net_capital_loss))
        {
            return Err("invalid exchange rate, wage or carried loss".into());
        }
        // Pools are indexed by name, so sums over them do not depend on the
        // order in which positions are listed.
        let names: BTreeSet<&String> = opening
            .positions
            .iter()
            .filter_map(|p| p.pool.as_ref())
            .chain([&section.stock_fund, &section.bond_fund])
            .collect();
        let pools: BTreeMap<&String, usize> = names.into_iter().zip(0..).collect();
        // The section refuses one fund for both, so the purchase pools differ.
        let mut pool_sleeves = vec![None; pools.len()];
        pool_sleeves[pools[&section.stock_fund]] = Some(STOCK);
        pool_sleeves[pools[&section.bond_fund]] = Some(BOND);
        let book = |purchase: &String| {
            Holdings::new(pools.len(), pools[purchase], &owners.shares)
                .ok_or("the owners' shares of the taxable holdings are not weights")
        };
        // A price in ticks, from a tick to a million dollars.
        let ticks = |usd: f64| {
            let t = (usd * TICKS_PER_DOLLAR).round();
            (usd.is_finite() && (1. ..=1e6 * TICKS_PER_DOLLAR).contains(&t)).then_some(t)
        };
        // The purchase funds' prices are whole ticks; every other pool's is
        // its lots' value over their shares.
        let purchase = opening.share_price_usd.map(|usd| {
            ticks(usd)
                .filter(|t| (usd * TICKS_PER_DOLLAR - t).abs() < 1e-6)
                .map(|t| t as u64)
                .ok_or(
                    "the two funds' share prices are whole hundredths of a cent from a hundredth \
                     of a cent to a million dollars",
                )
        });
        let purchase = [purchase[0]?, purchase[1]?];
        let mut totals = vec![[0f64; 2]; pools.len()];
        for p in &opening.positions {
            if p.account == taxable && p.asset != Asset::Cash && p.value > 0. {
                let (Some(pool), Some(shares)) = (&p.pool, p.shares) else {
                    continue;
                };
                let held = &mut totals[pools[pool]];
                held[0] += p.value;
                held[1] += shares.to_f64().unwrap_or(f64::NAN);
            }
        }
        let mut share_ticks: Vec<u64> = totals
            .iter()
            .map(|[value, shares]| ticks(value / shares).map_or(0, |t| t as u64))
            .collect();
        share_ticks[pools[&section.stock_fund]] = purchase[STOCK];
        share_ticks[pools[&section.bond_fund]] = purchase[BOND];
        let mut books = [book(&section.stock_fund)?, book(&section.bond_fund)?];
        let mut balances = vec![[0.; 3]; n];
        for (i, p) in opening.positions.iter().enumerate() {
            if p.account >= n || !p.value.is_finite() {
                return Err("a position names an unknown account or has no value".into());
            }
            let k = match p.asset {
                Asset::Stock => STOCK,
                Asset::Bond => BOND,
                Asset::Cash => CASH,
            };
            balances[p.account][k] += p.value;
            if p.account != taxable || k == CASH {
                continue;
            }
            if p.value < 0. {
                return Err("a taxable lot cannot have a negative value".into());
            }
            if p.value == 0. {
                continue;
            }
            let (Some(pool), Some(acquired)) = (&p.pool, p.acquired) else {
                return Err("a taxable lot needs its Canadian pool and acquisition date".into());
            };
            if !(money(p.us_cost) && money(p.ca_cost)) {
                return Err("a taxable lot needs nonnegative US and Canadian costs".into());
            }
            let book = &mut books[k];
            let id = pools[pool];
            if *pool_sleeves[id].get_or_insert(k) != k {
                return Err(format!(
                    "Canadian pool {pool:?} spans the stock and bond sleeves"
                ));
            }
            // The lot's shares in ten-thousandths, and its pool's price.
            let parts = p
                .shares
                .map(|shares| shares.normalize())
                .filter(|shares| *shares > Decimal::ZERO && shares.scale() <= SHARE_PLACES)
                .and_then(|shares| u64::try_from(shares * Decimal::from(UNITS_PER_TICK)).ok())
                .ok_or_else(|| {
                    format!(
                        "a taxable lot of Canadian pool {pool:?} needs its shares, more than \
                         none, in at most {SHARE_PLACES} decimal places"
                    )
                })?;
            let price = share_ticks[id];
            if price == 0 {
                return Err(format!(
                    "the lots of Canadian pool {pool:?} imply no price from a hundredth of a \
                     cent to a million dollars a share"
                ));
            }
            let implied = p.value / (parts as f64 / UNITS_PER_TICK as f64);
            let usd = price as f64 / TICKS_PER_DOLLAR;
            if (implied - usd).abs() > 0.01 + 1e-9 {
                return Err(format!(
                    "a lot of Canadian pool {pool:?} implies {implied} dollars a share, more \
                     than a cent from the pool's price of {usd}"
                ));
            }
            let units = parts
                .checked_mul(price)
                .ok_or("a taxable lot holds more units than the books count")?;
            let holding = position_owners
                .and_then(|positions| positions[i])
                .map_or(PURCHASE_HOLDING, |id| owners.index(id));
            book.acquire_units(holding, id, acquired, units, [p.us_cost, p.ca_cost])?;
        }
        if balances.iter().flatten().any(|&x| x < 0.) {
            return Err("an account sleeve opens below zero".into());
        }
        // A sheltered sleeve opens as its dollars in units, a unit a
        // hundred-millionth of a dollar, and its cash in cents.
        let accounts: Vec<Account> = balances
            .iter()
            .enumerate()
            .map(|(a, row)| Account {
                cash: to_cents(row[CASH]),
                units: if a == taxable {
                    [0; 2]
                } else {
                    [to_units(row[STOCK]), to_units(row[BOND])]
                },
            })
            .collect();
        let mut banks = [[0; 3]; 2];
        banks[owners.opening_loss_owner] = [
            to_cents(opening.us_short_term_loss_carryforward),
            to_cents(opening.us_long_term_loss_carryforward),
            to_cents(opening.canadian_net_capital_loss),
        ];
        let monthly_inflation = (1. + rules.inflation).powf(1. / 12.);
        let stated = rule_facts::Stated::new(
            &opening.accounts,
            taxable,
            opening.account_names.clone(),
            opening.account_funds.clone(),
        )?;
        let owing = opening.tax_position.owing(opening.start.month())?;
        let to_date = &opening.year_to_date;
        let payouts = to_date.payouts(opening.start.month())?;
        // What was withheld before the opening is reported as withheld, as a
        // month's withholding is.
        let withheld_to_date = (to_date.withheld.iter().flatten())
            .try_fold(0u64, |sum, cents| sum.checked_add(*cents))
            .ok_or("the opening's withholding to date does not fit")?;
        Ok(Self {
            start: opening.start,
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
            born: [opening.dates_of_birth[0], opening.dates_of_birth[1]],
            usd_per_cad: opening.usd_per_cad,
            fx: rate_of(opening.usd_per_cad),
            estimate: [0; 2],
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
            state: State {
                cash: Cash {
                    accounts,
                    bill: 0,
                    overdue: 0,
                },
                tallies: Tallies {
                    gains: to_date.gains,
                    rows: to_date.rows.clone(),
                    payouts,
                    banks,
                    canada_owing: opening.tax_position.canada_owing,
                    level: rate_of(1.),
                },
                who: Who {
                    tax_month: 0,
                    last_closed: None,
                    cash_weights,
                },
                pay: Pay { total: to_date.pay },
                annual: Annual {
                    benefits: to_date.benefits,
                    leave: to_date.leave,
                    withheld: to_date.withheld,
                },
                owing,
            },
            books,
            pool_names: pools.keys().map(|name| name.to_string()).collect(),
            share_ticks,
            last_bought: vec![[None; 2]; n],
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
            rule: RuleTally::default(),
        })
    }

    fn calendar_month(&self, month: usize) -> u32 {
        ((self.start.month() as usize - 1 + month) % 12) as u32 + 1
    }

    fn date(&self, month: usize) -> Date {
        let months = self.start.month() as usize - 1 + month;
        Date::from_ymd(
            self.start.year() + (months / 12) as i32,
            (months % 12) as u32 + 1,
            1,
        )
        .expect("a first of the month is a valid date")
    }

    /// Whether the allocation is reviewed in this modeled month.
    pub fn reviews(&self, month: usize) -> bool {
        self.review[self.calendar_month(month) as usize - 1]
    }

    /// Whether this modeled month closes a tax year.
    pub fn closes_tax_year(&self, month: usize) -> bool {
        self.calendar_month(month) == 12
    }

    /// The price level, an integer over `RATE`.
    fn level(&self) -> u64 {
        rate_of(self.price_level)
    }

    /// What divides the taxable account's payouts among the owners.
    fn weights(&self) -> Weights {
        Weights {
            stock: self.books[STOCK].owned(),
            bond: self.books[BOND].owned(),
            cash: self.state.who.cash_weights,
        }
    }

    /// The market's quotes: the integer price of a share of each sleeve.
    fn quotes(&self) -> [u64; 2] {
        self.price.map(quote_of)
    }

    /// The share units the taxable lots hold in each sleeve.
    fn lots(&self) -> [u64; 2] {
        self.books.each_ref().map(Holdings::total_units)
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
                self.books[k].total_units()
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
        self.assess_open().0
    }

    /// **The start of a month**, before anything of it: the household's
    /// estimate of the open year's tax ([`Self::estimate`]) is made from the
    /// year's figures as they stand.
    pub(crate) fn begin_month(&mut self) {
        self.estimate = self.assess_open().1;
    }

    /// The year so far (see [`Self::year_so_far`]) and the household's
    /// estimate of each country's tax on it (see [`Self::estimate`]), from
    /// one assessment of the open year.
    fn assess_open(&self) -> (i64, [u64; 2]) {
        let tax = self.assess_open_year(self.fx);
        let level = self.state.tallies.level;
        let this = &self.state.owing.this;
        let fits = "the year's tax fits";
        let mut total = 0i128;
        let mut estimate = [0u64; 2];
        for country in [books::paying::US, books::paying::CANADA] {
            let withheld = (self.state.annual.withheld.iter())
                .try_fold(0u64, |sum, owner| sum.checked_add(owner[country]))
                .expect(fits);
            let owed = year::post_bill(0, tax.due[country], level).expect(fits);
            let demanded = if this.closed.is_none() {
                this.demanded[country]
            } else {
                0
            };
            let left = year::due(owed, withheld);
            total += i128::from(left) - i128::from(demanded);
            let footing = if books::paying::of(country).counts_withheld {
                owed
            } else {
                left
            };
            estimate[country] = u64::try_from(footing.max(0)).expect(fits);
        }
        (i64::try_from(total).expect(fits), estimate)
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

    /// Each account's stock and bond share units; the taxable account's are
    /// its lots, so its row is zero.
    fn sheltered_units(&self) -> Vec<[u64; 2]> {
        self.state.cash.accounts.iter().map(|a| a.units).collect()
    }

    /// Date each sheltered sleeve whose share units rose since `before` as
    /// bought in `month`.
    fn note_purchases(&mut self, before: &[[u64; 2]], month: usize) {
        let today = day(self.date(month));
        for (a, units) in before.iter().enumerate() {
            for k in [STOCK, BOND] {
                if a != self.taxable && self.state.cash.accounts[a].units[k] > units[k] {
                    self.last_bought[a][k] = Some(today);
                }
            }
        }
    }

    /// The person each account's pretax withdrawals are the income of.
    fn withdrawal_people(&self) -> Vec<Option<usize>> {
        self.owners.people()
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
        let calendar = self.calendar_month(month);
        ledger::post_dues(
            &mut self.state.cash,
            &mut self.state.owing,
            &self.state.annual,
            calendar,
            self.estimate,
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
        self.rule.unpaid = self.rule.unpaid.saturating_add(unpaid);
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

    /// The tax on `gains` above the year's payouts and wage, both countries'
    /// returns assessed by the proved engine with
    /// the credits between them, and the losses carried forward. The gains,
    /// the losses, the payouts (fine units), the pay, the income figures and
    /// the Canadian net tax owing are cents of the price `level` (over
    /// `RATE`; real cents at `RATE`), each deflated by it once, and `fx` is
    /// the exchange rate over `RATE`.
    #[allow(clippy::too_many_arguments)]
    fn assess(
        &self,
        assessment: Assessment,
        gains: &Gains,
        sales: &SaleRows,
        payouts: &Payouts,
        banks: &Banks,
        owing: [u64; 2],
        pay: &Pay,
        annual: &Annual,
        level: u64,
        fx: u64,
    ) -> TaxBill {
        let (month, terminal) = match assessment {
            Assessment::Current(t) => (t, None),
            Assessment::Estate(t) => (t, Some(self.date(t))),
        };
        self.owners.assess(owners::Income {
            terminal,
            year: self.date(month).year(),
            born: self.born,
            gains: *gains,
            sales,
            payouts: *payouts,
            banks: *banks,
            owing,
            level,
            fx,
            pay,
            annual,
        })
    }

    /// Tax on the gains realized so far this year, as if the year closed now.
    pub fn tax_on_gains_to_date(&self, level: f64) -> f64 {
        let bill = self.assess_open_year(rate_of(self.usd_per_cad * level));
        bill.gains as f64 / 100.
    }

    /// The open tax year's return as a close now would assess it, at the
    /// exchange rate `fx`: its figures as they stand, at its price level.
    fn assess_open_year(&self, fx: u64) -> TaxBill {
        self.assess(
            Assessment::Current(self.state.who.tax_month),
            &self.state.tallies.gains,
            &self.realized_rows(fx),
            &self.state.tallies.payouts,
            &self.state.tallies.banks,
            self.state.tallies.canada_owing,
            &self.state.pay,
            &self.state.annual,
            self.state.tallies.level,
            fx,
        )
    }

    /// The year's sales as the engine's rows, in real US cents.
    fn realized_rows(&self, fx: u64) -> SaleRows {
        year::real_sales(&self.state.tallies.rows, self.state.tallies.level, fx)
            .expect("a sale fits the year")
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
                self.books
                    .iter()
                    .filter(|book| book.owned()[i] > 0)
                    .map(|book| book.index.lots.len())
                    .sum(),
            )
        });
        for (book, price) in self.books.iter().zip(self.price) {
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
        let (pay, annual) = owners::real_income(&self.state.pay, &self.state.annual, level);
        let owing = self
            .state
            .tallies
            .canada_owing
            .map(|c| year::real_us(c, level).expect("the year's amounts fit"));
        let bill = self
            .assess(
                Assessment::Current(month),
                &gains,
                &sales,
                &payouts,
                &banks,
                owing,
                &pay,
                &annual,
                RATE as u64,
                fx,
            )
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
        let rows = self.realized_rows(fx);
        let died = self.owners.last_died.is_some();
        let marks = if last && !died {
            let mut remaining = [[0.; 3]; 2];
            for (book, price) in self.books.iter().zip(self.price) {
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
        // The engine reads the state it is given, not the ledger's.
        let mut state = std::mem::take(&mut self.state);
        let closed = ledger::close(
            &mut state,
            &Engine {
                ledger: self,
                month,
                rows: &rows,
            },
            month,
            next_level,
            fx,
            marks,
        )
        .expect("the bill fits");
        if last {
            ledger::settle_up(&mut state.cash, &mut state.owing).expect("the bill fits");
        }
        self.state = state;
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

/// The tax engine for one year's close, behind the ledger's seam: the
/// ledger's setting, the year's sale rows, and whatever state it is given.
struct Engine<'a> {
    ledger: &'a Ledger,
    month: usize,
    rows: &'a SaleRows,
}

impl Assessor for Engine<'_> {
    fn assess(&self, estate: bool, state: &State, gains: &Gains, level: u64, fx: u64) -> TaxBill {
        self.ledger.assess(
            if estate {
                Assessment::Estate(self.month)
            } else {
                Assessment::Current(self.month)
            },
            gains,
            self.rows,
            &state.tallies.payouts,
            &state.tallies.banks,
            state.tallies.canada_owing,
            &state.pay,
            &state.annual,
            level,
            fx,
        )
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

    fn lot(asset: Asset, value: f64, us_cost: f64, ca_cost: f64) -> Position {
        Position {
            account: 0,
            asset,
            value,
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
            shares: None,
            us_cost: 0.,
            ca_cost: 0.,
            acquired: None,
        }
    }

    fn opening(positions: Vec<Position>) -> Opening {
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
            share_price_usd: [1., 1.],
            positions,
            us_short_term_loss_carryforward: 0.,
            us_long_term_loss_carryforward: 0.,
            canadian_net_capital_loss: 0.,
            usd_per_cad: 1.,
            tax_year: 2026,
            us_filing_status: FilingStatus::MarriedJoint,
            // 60 and 58 when the ledger opens in 2030.
            dates_of_birth: vec![
                Date::from_ymd(1970, 3, 1).unwrap(),
                Date::from_ymd(1972, 3, 1).unwrap(),
            ],
            wage_usd: 0.,
            wage_cad: 0.,
            working_months: 0,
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
            canada,
        };
        tax::engine::taxes::account::assess(&year, us).unwrap()
    }

    /// The two filers of the invented household, Ada and Ben.
    fn filers() -> [MemberId; 2] {
        [
            MemberId::from_path_local(1, 1),
            MemberId::from_path_local(1, 2),
        ]
    }

    /// Open as the household does: the named owners, monthly pay, and the
    /// year's figures with `plans` the owner of each pretax plan.
    fn open_configured(
        o: &Opening,
        rules: &Rules,
        facts: &OwnerOpening,
        plans: &[Option<MemberId>],
        history: Option<&[PriorIncome]>,
    ) -> Result<Ledger, String> {
        Ledger::open_with_owners(o, rules, facts, plans, history)
    }

    /// The months before an opening that starts after January, with no income.
    fn quiet_months(o: &Opening) -> Vec<PriorIncome> {
        let quiet = PriorIncome {
            level: 1.,
            wages: [Wages::default(); 2],
            income: [IncomeTax::default(); 2],
        };
        vec![quiet; o.start.month() as usize - 1]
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
        open_configured(o, rules, facts, &plans, Some(&quiet_months(o)))
    }

    /// Filer Ada owns every taxable stock and bond lot, purchases, cash
    /// interest and the opening losses, in the household's configuration.
    fn household(o: &Opening, rules: &Rules) -> Result<Ledger, String> {
        let [ada, _] = filers();
        let taxable = |p: &Position| {
            o.accounts.get(p.account) == Some(&Treatment::Taxable) && p.asset != Asset::Cash
        };
        let facts = OwnerOpening {
            filers: filers(),
            positions: o
                .positions
                .iter()
                .map(|p| taxable(p).then_some(ada))
                .collect(),
            purchase_owner: TaxAttribution::SoleOwner(ada),
            cash_interest_owner: TaxAttribution::SoleOwner(ada),
            wages_usd: [o.wage_usd, 0.],
            opening_loss_owner: ada,
            first_death: None,
            last_death: None,
        };
        configured(o, rules, &facts)
    }

    /// One explicit tax attribution across the taxable account and a single
    /// wage earner. It exists to open lots held jointly, which the
    /// specification's worked examples need and `open_with_owners` cannot.
    #[derive(Debug, Clone)]
    struct Ownership {
        /// Same order as the dates of birth. Both spouses file jointly in the US.
        filers: [MemberId; 2],
        taxable: TaxAttribution,
        wage_earner: MemberId,
        /// The opening losses all belong to one person.
        opening_loss_owner: MemberId,
        first_death: Option<FirstDeath>,
    }

    /// A ledger opened from an attribution of the taxable account as a whole,
    /// configured like the household's: monthly pay and the year's income,
    /// with the first filer the owner of every pretax plan.
    fn attributed(o: &Opening, rules: &Rules, facts: &Ownership) -> Result<Ledger, String> {
        if !facts.filers.contains(&facts.wage_earner) {
            return Err("the wage earner must be a joint filer".into());
        }
        let mut wages = [0.; 2];
        wages[usize::from(facts.wage_earner == facts.filers[1])] = o.wage_usd;
        let (filers, cash_weights) = owners::Filers::new(
            o,
            &OwnerOpening {
                filers: facts.filers,
                positions: vec![],
                purchase_owner: facts.taxable.clone(),
                cash_interest_owner: facts.taxable.clone(),
                wages_usd: wages,
                opening_loss_owner: facts.opening_loss_owner,
                first_death: facts.first_death,
                last_death: None,
            },
        )?;
        let mut book = Ledger::open_book(o, rules, filers, cash_weights, None)?;
        book.start_annual(&pretax_plans(o, facts.filers[0]), None)?;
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
        // Cash for more bond units than the books can count is refused; cash
        // short of one share buys nothing.
        for (price, cash, refused) in [(0.0000005, 100_000., true), (150_000_000., 0.70, false)] {
            let mut l = household(&opening(vec![held(0, Asset::Cash, cash)]), &investing).unwrap();
            l.price[BOND] = price;
            crate::runner::accounts::review(&mut l, 0, 1., 0.).unwrap();
            assert_eq!(
                l.rule_month.refusal.is_some(),
                refused,
                "{:?}",
                l.rule_month
            );
            assert!(l.books[BOND].index.lots.is_empty());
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
            |rows, m, receipt, bill| {
                rows.push((bill, receipt.estate, receipt.resources));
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
    fn a_canadian_pool_has_one_sleeve_price() {
        let mut stock = lot(Asset::Stock, 100., 100., 100.);
        let mut bond = lot(Asset::Bond, 100., 100., 100.);
        stock.pool = Some("SHARED".into());
        bond.pool = stock.pool.clone();
        let mut o = opening(vec![stock, bond]);
        assert!(household(&o, &rules()).unwrap_err().contains("SHARED"));

        // The section's bond fund is the pool taxable bond purchases join.
        o.positions.pop();
        let mut shared = rules();
        shared.rebalancing_rule.bond_fund = "SHARED".into();
        assert!(household(&o, &shared).unwrap_err().contains("SHARED"));

        o.positions.clear();
        shared.rebalancing_rule.stock_fund = "SHARED".into();
        assert!(household(&o, &shared).is_err());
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
            o.us_long_term_loss_carryforward = us;
            o.canadian_net_capital_loss = ca;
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
        assert_eq!((l.rule.months, l.rule.calls, l.rule.idle), (3, 2, 1));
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
        assert_eq!((l.rule.calls, l.rule.idle), (1, 2));
        assert!(l.rule.refusals.is_empty(), "{:?}", l.rule.refusals);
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
        costly.rebalancing_rule.fees.min_commission = rust_decimal::Decimal::new(17, 1);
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
        assert!(
            fee > 0 && l.rule.fees == fee,
            "{:?} {:?}",
            l.rule_month,
            l.balances()
        );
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
    fn a_refusal_is_a_month_without_trade_recorded_with_its_reason() {
        let mut l = ledger(vec![lot(Asset::Stock, 100., 100., 100.)]);
        let before = l.balances().clone();
        l.trade(0, 1., 1.5, [0.; 3], 0.).unwrap();
        let reason = l.rule_month.refusal.clone().unwrap();
        assert!(reason.contains("outside 0 to 1"), "{reason}");
        assert_eq!(l.balances(), before);
        assert_eq!(l.rule.refusals[&(1, reason)], 1);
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
        o.us_long_term_loss_carryforward = 900_000.;
        o.canadian_net_capital_loss = 450_000.;
        let sheltered = household(&o, &rules()).unwrap();
        assert!(sheltered.deferred_gain_tax(0, 1., 10) < 1e-6);
        o.us_long_term_loss_carryforward = 450_000.;
        o.canadian_net_capital_loss = 225_000.;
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
    fn a_taxable_lot_states_its_exact_shares_at_its_pools_one_price() {
        // A pool OTHER of two lots, of 3 and 2.5 shares, implying 4.004 and
        // 3.996 dollars: the pool is priced at its value over its shares.
        let other = |shares: &str, value: f64| Position {
            pool: Some("OTHER".into()),
            shares: Some(shares.parse().unwrap()),
            value,
            ..lot(Asset::Stock, 0., value, value)
        };
        let open = |positions: Vec<Position>, prices: [f64; 2]| {
            household(
                &Opening {
                    share_price_usd: prices,
                    ..opening(positions)
                },
                &rules(),
            )
        };
        let l = open(vec![other("3", 12.012), other("2.5", 9.99)], [1., 1.]).unwrap();
        let id = l.pool_names.iter().position(|n| n == "OTHER").unwrap();
        // 22.002 over 5.5 shares is 4.0004 dollars, 40,004 ticks.
        assert_eq!(l.share_ticks[id], 40_004);
        assert_eq!(l.books[STOCK].total_units(), 55_000 * 40_004);
        // A lot more than a cent a share from its pool's price, a share count
        // of five places, none or no shares, or a lot of a fund the rule buys
        // beside the fund's share price, is refused, by its pool's name.
        for refused in [
            open(vec![other("3", 12.012), other("2.5", 9.95)], [1., 1.]),
            open(vec![other("3.00001", 12.)], [1., 1.]),
            open(vec![other("0", 12.)], [1., 1.]),
            open(
                vec![Position {
                    shares: None,
                    ..other("3", 12.)
                }],
                [1., 1.],
            ),
            open(vec![lot(Asset::Stock, 10., 10., 10.)], [1.02, 1.]),
        ] {
            let why = refused.unwrap_err();
            assert!(why.contains("OTHER") || why.contains("STOCKS"), "{why}");
        }
        // The funds' prices are whole hundredths of a cent, and a lot of a
        // fund within a cent a share of its price opens at it.
        assert!(open(vec![lot(Asset::Stock, 10., 10., 10.)], [1.00005, 1.]).is_err());
        let l = open(vec![lot(Asset::Stock, 10., 10., 10.)], [1.0099, 1.]).unwrap();
        assert_eq!(l.books[STOCK].total_units(), 100_000 * 10_099);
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
        assert!(bad(|o| o.share_price_usd = [0., 1.]));
        assert!(bad(|o| o.share_price_usd = [1., f64::NAN]));
        assert!(bad(|o| o.share_price_usd = [2e6, 1.]));
        assert!(bad(|o| o.positions[0].account = 9));
        assert!(bad(|o| o.positions[0].pool = None));
        assert!(bad(|o| o.positions[0].us_cost = -1.));
        assert!(bad(|o| o.positions[0].value = -1.));
        assert!(bad(|o| o.usd_per_cad = 0.));
        assert!(bad(|o| o.positions.push(held(1, Asset::Bond, -5.))));
        // The engine reads both filers' ages: a joint return needs two dates
        // of birth, a single one one.
        assert!(bad(|o| o.dates_of_birth.clear()));
        assert!(bad(|o| o.dates_of_birth.truncate(1)));
        assert!(bad(|o| o.us_filing_status = FilingStatus::Single));
        let missing = household(
            &Opening {
                dates_of_birth: vec![],
                ..opening(vec![held(0, Asset::Cash, 1.)])
            },
            &rules(),
        )
        .unwrap_err();
        assert!(missing.contains("dates_of_birth"), "{missing}");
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

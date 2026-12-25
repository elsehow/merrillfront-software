//! The request, as JSON. Every field is required and no other is taken: what
//! may be nothing is `null`. Amounts are whole cents. Returns, shares, chances
//! and prices are whole billionths, a price of a US cent for one of an asset.
//! A month is `"2027-01"`. Names are the caller's.

use chrono::NaiveDate;
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

pub type Map<T> = BTreeMap<String, T>;

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(try_from = "String")]
pub struct Month(pub u32);

impl From<Month> for u32 {
    fn from(m: Month) -> u32 {
        m.0
    }
}

impl TryFrom<String> for Month {
    type Error = String;
    fn try_from(s: String) -> Result<Self, String> {
        let read = || {
            let (year, month) = s.split_once('-')?;
            let (y, m): (u32, u32) = (year.parse().ok()?, month.parse().ok()?);
            (year.len() == 4 && month.len() == 2 && (1..=12).contains(&m)).then(|| 12 * y + m - 1)
        };
        read()
            .map(Month)
            .ok_or(format!("{s:?} is not a month such as \"2027-01\""))
    }
}

impl Serialize for Month {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!("{:04}-{:02}", self.0 / 12, self.0 % 12 + 1))
    }
}

/// Serde takes a missing `Option` for nothing. Here nothing is said.
fn said<'d, D: Deserializer<'d>, T: Deserialize<'d>>(d: D) -> Result<Option<T>, D::Error> {
    Option::deserialize(d)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub lives: Lives,
    /// How many months to live.
    pub months: u32,
    pub wealth_at: Vec<Month>,
    pub world: World,
    pub policy: Policy,
    pub household: Household,
    /// By name, what differs from the world and the policy above: a place in
    /// the request, such as `/world/block_months`, and what stands there.
    pub cases: Map<Map<Value>>,
}

/// So many lives, numbered from the first. None asks for `today` alone.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Lives {
    pub first: u64,
    pub count: u64,
}

/// Something true or false of the household. A person's name is one: true
/// while they live.
pub type State = String;
/// What each state must be. All of them must.
pub type When = Map<bool>;

/// So much from each month on, until the next one named.
#[derive(Clone, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Schedule {
    From(BTreeMap<Month, u64>),
    /// Counted in months since a state last changed, or since today if it has not.
    Since(State, BTreeMap<u32, u64>),
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Money {
    Usd,
    Cad,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Amount {
    pub money: Money,
    /// In today's money: it grows with that country's prices.
    pub real: bool,
    pub monthly: Schedule,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct World {
    /// The first month of the history.
    pub from: Month,
    /// Columns of monthly returns, all of the same months.
    pub history: Map<Vec<i64>>,
    /// First and last months of what to leave out of it.
    pub leave_out: Vec<(Month, Month)>,
    /// Each column's average month, from each month on until the next one named.
    pub expected: Map<BTreeMap<Month, i64>>,
    pub block_months: u32,
    /// `usd`, `cad`, what living costs in each country (`us_prices` and
    /// `canadian_prices`), and whatever else can be owned.
    pub assets: Map<Asset>,
    /// What happens by chance, in this order.
    pub switches: Vec<Switch<Schedule>>,
    /// What comes in, and what is held back from it.
    pub money: Vec<Flow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Asset {
    /// The column its price follows. A fund's column is its whole return, what
    /// it pays out included.
    #[serde(deserialize_with = "said")]
    pub follows: Option<String>,
    /// The money its column is in, and that it pays out.
    pub money: Money,
    /// How much more one costs than it fetches.
    pub spread: u32,
    #[serde(deserialize_with = "said")]
    pub pays: Option<Pays>,
}

/// What an asset pays out each month, as a share of its price.
#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pays {
    pub item: Item,
    pub monthly: u32,
}

/// A state becomes `to`. The world's switches have a chance a month, and the
/// policy's a level of the household's own wealth.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Switch<T> {
    pub state: State,
    pub to: bool,
    pub when: When,
    pub on: T,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Flow {
    pub what: Arrives,
    /// By account. Pay that goes partly into an RRSP is one flow: the law reads all
    /// of an employer's pay together.
    pub amounts: Map<Amount>,
    pub when: When,
    /// An amount is for each month from today that this state has been true.
    #[serde(deserialize_with = "said")]
    pub per_month_of: Option<State>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Arrives {
    Received(Item, String),
    /// Income tax held back, toward a country,
    Withheld(Country, String),
    /// and what is held back for CPP and EI.
    Premiums(String),
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Item {
    Wages {
        in_us: bool,
        brief: bool,
    },
    Interest {
        us_payer: bool,
    },
    Dividends {
        us_payer: bool,
        eligible: bool,
        qualified: bool,
    },
    SocialSecurity,
    Cpp,
    Oas,
    /// A pension that a US employer's plan pays for life.
    UsPension,
    ParentalEi,
    QualifyingTopUp,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Country {
    Us,
    Canada,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// The lives this policy was fitted to. It is not judged on them.
    pub fitted_on: Vec<Lives>,
    pub rule: Rule,
    /// First things first.
    pub spending: Vec<Spend>,
    pub decides: Vec<Switch<Wealth>>,
}

/// The rebalancing rule's settings (`Program/Rule.lean`).
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub stock: String,
    pub bond: String,
    pub stocks: Vec<String>,
    /// The first of these whose states hold.
    pub target: Vec<Target>,
    pub drift: u32,
    pub bank: String,
    pub accounts: Vec<String>,
    pub givers: Vec<String>,
}

/// The share in stocks to bring the household back to.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub when: When,
    pub share: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Spend {
    pub what: String,
    pub charity: bool,
    pub amount: Amount,
    pub when: When,
}

/// What everything the household owns would fetch, before tax.
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Wealth {
    AtLeast(Amount),
    Below(Amount),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Household {
    pub people: Map<Person>,
    pub joint_return: bool,
    pub accounts: Map<Account>,
    /// The states that are not people, today.
    pub states: Map<bool>,
    /// The first tax year the history tells whole, and what each country's
    /// instalments for it are figured on, in US cents.
    pub first_tax_year: u32,
    pub instalments_on: PerCountry,
    /// Oldest first. The last month is today.
    pub history: Vec<Past>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PerCountry {
    pub us: u64,
    pub canada: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Person {
    pub born: NaiveDate,
    #[serde(deserialize_with = "said")]
    pub spouse: Option<String>,
    pub us_citizen: bool,
    pub resident_in_canada: bool,
    pub elects_out_of_rollover: bool,
    pub elects_us_residence: bool,
    pub common_law: bool,
    /// Into the first tax year.
    #[serde(deserialize_with = "said")]
    pub carried_in: Option<Carry>,
}

/// `taxes::returns::Carry`, in US cents. A list is by the year it is from, the
/// earliest first: ten of unused tax, seven of minimum tax, five of gifts.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Carry {
    pub passive: ForeignTax,
    pub general: ForeignTax,
    pub minimum: Vec<u64>,
    pub rrsp_room: u64,
    pub owing: u64,
    /// Short and long.
    pub us_losses: (u64, u64),
    pub canada_losses: u64,
    pub gifts: Vec<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForeignTax {
    pub us: Unused,
    pub canada: Unused,
    pub resourced: Unused,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unused {
    pub left: Vec<u64>,
    pub room: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Account {
    pub owners: Vec<String>,
    pub kind: Kind,
    /// What the US has already taxed of what is in it, as the first tax year
    /// begins, in US cents.
    pub investment: u64,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Ordinary,
    Rrsp,
    Tfsa,
    Ira,
    Plan529,
    Hsa,
    Elective,
    Governmental,
    /// The owner's treaty election is in force, nothing was put in while they
    /// lived in Canada, and the first contribution is five years old.
    Roth,
}

/// A month of the household's history.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Past {
    pub month: Month,
    /// Every asset's. They may be `null` before the first tax year, in a month of
    /// nothing but `had` and `other`: nobody asks the prices then.
    #[serde(deserialize_with = "said")]
    pub prices: Option<Map<u64>>,
    pub events: Vec<Event>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Event {
    pub what: Word,
    /// Account, asset, and how much came, or below zero, went.
    pub changes: Vec<(String, String, i64)>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Word {
    Received(Item, String),
    Withheld(Country, u32, String),
    Premiums(u32, String),
    Tax(Country, u32),
    Buy,
    /// Bought before the history begins: what it cost, in each country's cents.
    Had {
        us: u64,
        canada: u64,
    },
    /// Which event bought it, counted from 0 through the whole history.
    Sell(usize),
    Move,
    Gave,
    Died(String),
    /// Anything the law does not read, such as money that was there already.
    Other,
}

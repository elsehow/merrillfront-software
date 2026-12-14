//! Does production follow the step? `shared/spec/Merrillfront/Simulator/Step`
//! states one month on the books and the household: the basket, the spending
//! through a funding order (`Ledger.fund`), each death, and the settling of
//! matches on the first day of the next month, each country's books on the
//! proved books with the register and the record beside them. Its worked
//! example (`Step/Examples.lean`) runs an invented household for four months
//! from November 2026; the US books end at $4,100 and Canada's at $3,800, and
//! two baskets are refused.
//!
//! Three runs of that example here:
//!
//! * On the proved books crate (`books::Books`), one per country, with
//!   production's own rules where production has them: its matcher
//!   (`portfolio::replacement::match_all`) and each country's treatment
//!   (`tax::treatment::US` and `CANADA`: what it shelters, how it matches,
//!   how it counts a joint account at a death and what a death does). The
//!   step's order, its pricing from quotes, the register, the record and the
//!   funding order are transcribed from the spec. This is what production
//!   would do on the proved books; every number of the example comes out.
//! * Through production's proved books (`portfolio::HoldingsProjection`, with
//!   `tax::wash_sale::settle`), as far as they can express it: the trades, the
//!   match and the refusal of an oversold sale come out as the spec's.
//! * Through MCRunner's dated decision path. The runner receives timed
//!   quotes and the household sampler draws a death. Check the actual
//!   event log through the next month, including both refusals.
//!
//! Every input is invented.

// Amounts in cents, written as the spec writes them: `4_100_00` is $4,100.00.
#![allow(clippy::inconsistent_digit_grouping)]

use books::{Key, Part};
use domain::account_type::AccountType;
use domain::contribution_share::{ContributionShare, ContributionShares};
use domain::currency::{Currency, CurrencyFacet};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, Projection, SystemActor};
use portfolio::replacement::{Candidate, Loss, Matching, match_all};
use portfolio::{
    AccountEvent, Books, HoldingsProjection, TaxCountry, TradeEvent, build_account_event,
    build_trade_event, units,
};
use rust_decimal::Decimal;
use std::collections::BTreeSet;
use tax::treatment::{CANADA, Facts, Passing, TaxTreatment, US};

fn date(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

fn d(value: &str) -> Decimal {
    value.parse().unwrap()
}

// --- The household of `Household/Examples.lean` -----------------------------

const CHECKING: usize = 0;
const BROKERAGE: usize = 1;
const RRSP: usize = 2;
const TFSA: usize = 3;
const ACCOUNTS: usize = 4;

/// Checking and the brokerage are ordinary accounts; then an RRSP and a TFSA.
const WRAPPER: [AccountType; ACCOUNTS] = [
    AccountType::Cash,
    AccountType::Taxable,
    AccountType::Rrsp,
    AccountType::Tfsa,
];

const ADA: usize = 0;
const BEN: usize = 1;

/// Everyone is a US citizen resident in Canada, and no one elects out of the
/// rollover.
const US_CITIZEN_IN_CANADA: Facts = Facts {
    us_citizen: true,
    resident_in_canada: true,
    elects_out_of_rollover: false,
};

/// The one fund the household holds.
const INDEX: &str = "INDEX";

/// Ada and Ben, spouses, and how each account is held: checking jointly, half
/// each; the brokerage jointly, a quarter Ada's and three quarters Ben's; the
/// RRSP Ada's and the TFSA Ben's.
struct Household {
    members: [MemberId; 2],
    holdings: [TaxAttribution; ACCOUNTS],
}

fn joint(pairs: &[(MemberId, &str)]) -> TaxAttribution {
    TaxAttribution::joint(
        ContributionShares::new(
            pairs
                .iter()
                .map(|(member, share)| (*member, ContributionShare::new(d(share)).unwrap()))
                .collect(),
        )
        .unwrap(),
    )
    .unwrap()
}

fn household() -> Household {
    let members = [MemberId::new(), MemberId::new()];
    let [ada, ben] = members;
    Household {
        members,
        holdings: [
            joint(&[(ada, "0.5"), (ben, "0.5")]),
            joint(&[(ada, "0.25"), (ben, "0.75")]),
            TaxAttribution::SoleOwner(ada),
            TaxAttribution::SoleOwner(ben),
        ],
    }
}

impl Household {
    fn owners(&self, account: usize) -> BTreeSet<MemberId> {
        match &self.holdings[account] {
            TaxAttribution::SoleOwner(owner) => BTreeSet::from([*owner]),
            holding => holding.weights().into_iter().map(|(m, _)| m).collect(),
        }
    }
}

/// What each country is told (`told`): the fund is identical only to
/// itself, and an account's purchase counts against another's loss when every
/// owner of the one that sold owns the one that bought or is affiliated with
/// one of its owners (`Ownership.acquiresFor`). Ada and Ben are spouses, so
/// affiliated. What each country is told does not change at a death.
struct Told {
    owners: Vec<BTreeSet<MemberId>>,
    spouses: (MemberId, MemberId),
}

impl Matching<usize, &'static str> for Told {
    fn identical(&self, _: &&'static str, _: &&'static str) -> bool {
        false
    }

    fn acquires_for(&self, sold: &usize, bought: &usize) -> bool {
        self.owners[*sold].iter().all(|owner| {
            self.owners[*bought].iter().any(|other| {
                owner == other
                    || (*owner, *other) == self.spouses
                    || (*other, *owner) == self.spouses
            })
        })
    }
}

// --- The step on the proved books crate -------------------------------------

/// One country's records on the proved books, of one owner's accounts, kept
/// by lot: the operations this transcription calls on them.
struct Ledger(books::Books);

impl Ledger {
    fn new() -> Self {
        Ledger(books::Books::new(1))
    }

    fn open_account(&mut self) -> usize {
        self.0.open_account(
            vec![false],
            vec![Part {
                person: 0,
                shares: 1,
            }],
        )
    }

    fn deposit(&mut self, account: usize, amount: u64) {
        self.0.deposit(account, amount);
    }

    fn withdraw(&mut self, account: usize, amount: u64) -> bool {
        self.0.withdraw(account, amount)
    }

    fn cash(&self, account: usize) -> u64 {
        self.0.cash(account)
    }

    fn slots(&self, account: usize) -> usize {
        self.0.slots(account)
    }

    fn shares(&self, account: usize, slot: usize) -> u64 {
        self.0.shares(account, slot)
    }

    /// The cost the record holds for a lot.
    fn basis(&self, account: usize, slot: usize) -> u64 {
        self.0.entry(0, 0, Key::Lot(account, slot)).1
    }

    /// A purchase, paying its cost, at its cost.
    fn buy(&mut self, account: usize, shares: u64, cost: u64) -> bool {
        self.0.acquire(account, 0, 0, shares, cost, &vec![cost])
    }

    /// A sale, reporting the cost the record gave up.
    fn sell(&mut self, account: usize, slot: usize, shares: u64, proceeds: u64) -> Option<u64> {
        self.0
            .sell(account, slot, shares, proceeds)
            .map(|sold| sold.costs[0][0].shares)
    }

    /// The lot's shares given `value` as their cost: the cost they had.
    fn rebase(&mut self, account: usize, slot: usize, value: u64) -> Option<u64> {
        let held = self.0.shares(account, slot);
        self.0.rebase(0, 0, Key::Lot(account, slot), held, value)
    }

    /// A loss deferred into the lot.
    fn defer_loss(&mut self, account: usize, slot: usize, amount: u64) -> bool {
        self.0.defer(0, 0, Key::Lot(account, slot), amount)
    }
}

/// What a history on one country's books reported (`Report`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Report {
    gain: i64,
    stepped: i64,
    denied: i64,
}

impl std::ops::Add for Report {
    type Output = Report;
    fn add(self, other: Report) -> Report {
        Report {
            gain: self.gain + other.gain,
            stepped: self.stepped + other.stepped,
            denied: self.denied + other.denied,
        }
    }
}

/// A gain realized, where and when (`Realized`).
type Realized = (Date, usize, i64);

/// A lot as acquired, beside the books (`Acquisition`).
#[derive(Debug, Clone, Copy)]
struct Acquisition {
    account: usize,
    slot: usize,
    acquired: Date,
    shares: u64,
    used: u64,
}

/// One country's books: the proved books, the register beside them and the
/// record of every gain realized (`Kept`).
struct Kept {
    treatment: TaxTreatment,
    ledger: Ledger,
    acquisitions: Vec<Acquisition>,
    losses: Vec<Loss<usize, &'static str, AccountType, u64>>,
    realized: Vec<Realized>,
}

/// The books when the plan begins: $6,000 in checking, $3,000 in the
/// brokerage, $1,000 in the TFSA, and no lots.
fn opening(treatment: TaxTreatment) -> Kept {
    let mut ledger = Ledger::new();
    for cash in [6_000_00, 3_000_00, 0, 1_000_00] {
        let account = ledger.open_account();
        ledger.deposit(account, cash);
    }
    Kept {
        treatment,
        ledger,
        acquisitions: Vec::new(),
        losses: Vec::new(),
        realized: Vec::new(),
    }
}

/// A sale by slot, or a purchase by security, as a basket orders it.
#[derive(Debug, Clone, Copy)]
enum Order {
    Sell {
        account: usize,
        slot: usize,
        shares: u64,
    },
    Buy {
        account: usize,
        shares: u64,
    },
}

/// What the household chooses at the start of a month (`Action`).
#[derive(Debug, Clone)]
struct Action {
    date: Date,
    basket: Vec<Order>,
    due: u64,
    funding: Vec<usize>,
}

/// What comes from outside in a month (`Outside`): one quote for the month,
/// in cents a share, and who dies when.
#[derive(Debug, Clone, Copy)]
struct Outside {
    quote: u64,
    death: Option<Date>,
}

/// What a month did on one country's books (`Booked`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct Booked {
    report: Report,
    realized: Vec<Realized>,
    paid: u64,
    unpaid: u64,
}

impl Booked {
    /// What the month moved cash plus basis by, as reported.
    fn net(&self) -> i64 {
        self.report.stepped + self.report.gain - self.report.denied - self.paid as i64
    }
}

impl Kept {
    fn cash_and_basis(&self) -> i64 {
        let mut total = 0;
        for account in 0..ACCOUNTS {
            total += self.ledger.cash(account) as i64;
            for slot in 0..self.ledger.slots(account) {
                total += self.ledger.basis(account, slot) as i64;
            }
        }
        total
    }

    /// The lots of an account, slot by slot: shares and basis, or none once
    /// sold.
    fn lots(&self, account: usize) -> Vec<Option<(u64, u64)>> {
        (0..self.ledger.slots(account))
            .map(|slot| {
                let shares = self.ledger.shares(account, slot);
                (shares > 0).then(|| (shares, self.ledger.basis(account, slot)))
            })
            .collect()
    }

    /// Settle on `now` (`Kept.settle`): match each loss to what may replace
    /// it with production's matcher, and run each match on the ledger, a
    /// deferral or a denial. Each matched loss is realized back on its sale's
    /// date in its sale's account.
    fn settle(&mut self, told: &Told, now: Date) -> Report {
        let mut candidates: Vec<Candidate<usize, usize, &'static str, AccountType, u64>> = self
            .acquisitions
            .iter()
            .enumerate()
            .map(|(number, a)| Candidate {
                acquired: a.acquired,
                account: a.account,
                lot: number,
                security: INDEX,
                wrapper: WRAPPER[a.account],
                free: self.ledger.shares(a.account, a.slot).min(a.shares) - a.used,
            })
            .collect();
        let found = match_all(told, now, &mut self.losses, &mut candidates);
        let mut report = Report::default();
        for m in found {
            let acquisition = &mut self.acquisitions[m.bought];
            acquisition.used += m.shares;
            if m.denied {
                report.denied += m.amount as i64;
            } else {
                assert!(
                    self.ledger
                        .defer_loss(acquisition.account, acquisition.slot, m.amount),
                    "a matched lot takes its deferral"
                );
            }
            report.gain += m.amount as i64;
            let loss = &self.losses[m.sale];
            self.realized
                .push((loss.date, loss.account, m.amount as i64));
        }
        report
    }

    /// Whether these books accept a basket (`Kept.trade_isSome`): each sale
    /// names a listed lot that holds what all the basket's sales take out of
    /// it, and each purchase has shares and the cash for it after the sales.
    fn accepts(&self, quote: u64, basket: &[Order]) -> bool {
        let mut cash: Vec<u64> = (0..ACCOUNTS).map(|a| self.ledger.cash(a)).collect();
        let mut taken = std::collections::BTreeMap::new();
        for order in basket {
            match *order {
                Order::Sell {
                    account,
                    slot,
                    shares,
                } => {
                    let listed = self
                        .acquisitions
                        .iter()
                        .any(|a| a.account == account && a.slot == slot);
                    let sold = taken.entry((account, slot)).or_insert(0);
                    *sold += shares;
                    if !listed || shares == 0 || *sold > self.ledger.shares(account, slot) {
                        return false;
                    }
                    cash[account] += shares * quote;
                }
                Order::Buy { account, shares } => {
                    if shares == 0 || cash[account] < shares * quote {
                        return false;
                    }
                    cash[account] -= shares * quote;
                }
            }
        }
        true
    }

    /// Make the basket's trades on `date` at `quote`, settling before each
    /// (`Kept.run`). A sale at a loss in an account the country does not
    /// shelter is recorded as a loss; every sale's gain joins the record.
    fn trade(&mut self, told: &Told, date: Date, quote: u64, basket: &[Order]) -> Report {
        let mut report = Report::default();
        for order in basket {
            report = report + self.settle(told, date);
            match *order {
                Order::Sell {
                    account,
                    slot,
                    shares,
                } => {
                    let proceeds = shares * quote;
                    let basis = self
                        .ledger
                        .sell(account, slot, shares, proceeds)
                        .expect("an accepted sale");
                    let gain = proceeds as i64 - basis as i64;
                    report.gain += gain;
                    self.realized.push((date, account, gain));
                    if proceeds < basis && !self.treatment.shelters(WRAPPER[account]) {
                        let shelters: fn(AccountType) -> bool = if self.treatment.name == US.name {
                            |wrapper| US.shelters(wrapper)
                        } else {
                            |wrapper| CANADA.shelters(wrapper)
                        };
                        self.losses.push(Loss {
                            date,
                            account,
                            security: INDEX,
                            shares,
                            amount: basis - proceeds,
                            matched: 0,
                            replacing: self.treatment.replacing(),
                            shelters,
                        });
                    }
                }
                Order::Buy { account, shares } => {
                    let slot = self.ledger.slots(account);
                    assert!(self.ledger.buy(account, shares, shares * quote));
                    self.acquisitions.push(Acquisition {
                        account,
                        slot,
                        acquired: date,
                        shares,
                        used: 0,
                    });
                }
            }
        }
        report
    }

    /// Pay `due` from the accounts in `order`, in turn (`Ledger.fund`): each
    /// gives all its cash or what is still due. Gives what is left unpaid.
    fn fund(&mut self, order: &[usize], due: u64) -> u64 {
        let mut left = due;
        for &account in order {
            let paid = left.min(self.ledger.cash(account));
            if paid > 0 {
                assert!(self.ledger.withdraw(account, paid));
            }
            left -= paid;
        }
        left
    }

    /// Book `died`'s death on `on` at `quote` (`Death.history`): in each
    /// account the country does not shelter, the dead person's part of each
    /// lot, as the country counts the holding, is stepped up, deemed sold or
    /// carried over, as the country's treatment says. Their part of basis and
    /// of value are each rounded down to a cent.
    fn die(&mut self, household: &Household, died: usize, on: Date, quote: u64) -> Report {
        let spouse = household.members[1 - died];
        let mut report = Report::default();
        for (account, (wrapper, holding)) in WRAPPER.iter().zip(&household.holdings).enumerate() {
            if self.treatment.shelters(*wrapper) {
                continue;
            }
            let share = self.treatment.counted_share(
                holding,
                household.members[died],
                Some((spouse, US_CITIZEN_IN_CANADA)),
            );
            if share.is_zero() {
                continue;
            }
            let passing = self
                .treatment
                .at_death(US_CITIZEN_IN_CANADA, Some(US_CITIZEN_IN_CANADA));
            for slot in 0..self.ledger.slots(account) {
                let shares = self.ledger.shares(account, slot);
                if shares == 0 {
                    continue;
                }
                let basis = self.ledger.basis(account, slot);
                let part = |amount: u64| -> u64 {
                    (Decimal::from(amount) * share).floor().try_into().unwrap()
                };
                let (old, new) = (part(basis), part(shares * quote));
                let value = basis - old + new;
                let change = new as i64 - old as i64;
                match passing {
                    Passing::CarryOver => {}
                    Passing::StepUp => {
                        self.ledger.rebase(account, slot, value).unwrap();
                        report.stepped += change;
                    }
                    Passing::DeemSale => {
                        self.ledger.rebase(account, slot, value).unwrap();
                        report.gain += change;
                        self.realized.push((on, account, change));
                    }
                }
            }
        }
        report
    }

    /// What the country taxes for `year` of its record
    /// (`TaxTreatment.taxed`): the gains realized in that year in the
    /// accounts it does not shelter.
    fn taxed(&self, year: i32) -> i64 {
        self.realized
            .iter()
            .filter(|(on, account, _)| {
                on.year() == year && !self.treatment.shelters(WRAPPER[*account])
            })
            .map(|(_, _, gain)| gain)
            .sum()
    }
}

/// The state: each country's books, the US's first, and the household; and
/// what each country is told, once for the run.
struct State {
    books: [Kept; 2],
    household: Household,
    told: Told,
}

fn start() -> State {
    let household = household();
    let told = Told {
        owners: (0..ACCOUNTS).map(|acct| household.owners(acct)).collect(),
        spouses: (household.members[ADA], household.members[BEN]),
    };
    State {
        books: [opening(US), opening(CANADA)],
        household,
        told,
    }
}

/// The first day of the month after `on`'s.
fn next_month(on: Date) -> Date {
    if on.month() == 12 {
        date(on.year() + 1, 1, 1)
    } else {
        date(on.year(), on.month() + 1, 1)
    }
}

/// **The step** (`step`), for the month starting on `month`: the basket, if
/// it is dated in the month and every country's books accept it, and
/// otherwise nothing; the spending; each death; and the settling on the first
/// day of the next month. Gives each country's month and whether the basket
/// was refused.
fn step(s: &mut State, month: Date, a: &Action, o: Outside) -> Month {
    let told = &s.told;
    let recorded: [usize; 2] = [s.books[0].realized.len(), s.books[1].realized.len()];
    let dated = a.date.year() == month.year() && a.date.month() == month.month();
    let accepted = dated && s.books.iter().all(|k| k.accepts(o.quote, &a.basket));
    let mut reports = [Report::default(); 2];
    if accepted {
        for (country, k) in s.books.iter_mut().enumerate() {
            reports[country] = k.trade(told, a.date, o.quote, &a.basket);
        }
    }
    let mut unpaid = [0; 2];
    for (country, k) in s.books.iter_mut().enumerate() {
        unpaid[country] = k.fund(&a.funding, a.due);
    }
    if let Some(on) = o.death {
        for (country, k) in s.books.iter_mut().enumerate() {
            reports[country] = reports[country] + k.die(&s.household, ADA, on, o.quote);
        }
        // Ada's share of each account passes to Ben, her spouse.
        let ben = s.household.members[BEN];
        for holding in &mut s.household.holdings {
            *holding = TaxAttribution::SoleOwner(ben);
        }
    }
    let settled_on = next_month(month);
    for (country, k) in s.books.iter_mut().enumerate() {
        reports[country] = reports[country] + k.settle(told, settled_on);
    }
    let booked = [0, 1].map(|country| Booked {
        report: reports[country],
        realized: s.books[country].realized[recorded[country]..].to_vec(),
        paid: a.due - unpaid[country],
        unpaid: unpaid[country],
    });
    (booked, !accepted)
}

/// What the household does in month `t` (`plan`): spending from checking
/// alone, or from `funding` if given.
fn plan(t: usize, funding: &[usize]) -> Action {
    let (on, basket, due) = match t {
        0 => (
            date(2026, 11, 2),
            vec![Order::Buy {
                account: BROKERAGE,
                shares: 20,
            }],
            1_000_00,
        ),
        1 => (
            date(2026, 12, 14),
            vec![Order::Sell {
                account: BROKERAGE,
                slot: 0,
                shares: 10,
            }],
            1_000_00,
        ),
        2 => (
            date(2027, 1, 4),
            vec![Order::Buy {
                account: TFSA,
                shares: 10,
            }],
            1_000_00,
        ),
        3 => (date(2027, 2, 1), vec![], 3_500_00),
        _ => (date(2027, 3, 1), vec![], 0),
    };
    Action {
        date: on,
        basket,
        due,
        funding: funding.to_vec(),
    }
}

/// What comes from outside (`market`): a share's price each month, and Ada's
/// death on February 10, 2027, Ben surviving her.
fn market(t: usize) -> Outside {
    let quote = [100_00, 80_00, 85_00, 120_00][t.min(3)];
    let death = (t == 3).then(|| date(2027, 2, 10));
    Outside { quote, death }
}

/// The price holds at $100.00, and no one dies (`flat`).
fn flat(_: usize) -> Outside {
    Outside {
        quote: 100_00,
        death: None,
    }
}

fn first_of(t: usize) -> Date {
    [
        date(2026, 11, 1),
        date(2026, 12, 1),
        date(2027, 1, 1),
        date(2027, 2, 1),
    ][t]
}

/// A month as it went: each country's books, and whether the basket was
/// refused.
type Month = ([Booked; 2], bool);

/// Run four months from November 2026, giving each month as it went, each
/// country's cash plus basis at each month's start and at the end, and the
/// state at the end.
fn run(scenario: fn(usize) -> Outside, funding: &[usize]) -> (Vec<Month>, Vec<[i64; 2]>, State) {
    let mut s = start();
    let mut months = Vec::new();
    let mut totals = vec![[s.books[0].cash_and_basis(), s.books[1].cash_and_basis()]];
    for t in 0..4 {
        months.push(step(&mut s, first_of(t), &plan(t, funding), scenario(t)));
        totals.push([s.books[0].cash_and_basis(), s.books[1].cash_and_basis()]);
    }
    (months, totals, s)
}

const US_BOOKS: usize = 0;
const CA_BOOKS: usize = 1;

#[test]
fn each_month_reports_what_the_spec_reports() {
    let (months, _, s) = run(market, &[CHECKING]);
    let none = Report::default();
    // November: the purchase turns $2,000 of cash into basis, and realizes
    // nothing; $1,000 of spending is paid.
    assert_eq!(months[0].0[US_BOOKS].report, none);
    assert_eq!(months[0].0[US_BOOKS].paid, 1_000_00);
    assert!(!months[0].1);
    // December: the sale realizes a $200 loss in both countries, recorded on
    // December 14 in the brokerage.
    let december = vec![(date(2026, 12, 14), BROKERAGE, -200_00)];
    for country in [US_BOOKS, CA_BOOKS] {
        assert_eq!(months[1].0[country].report.gain, -200_00);
        assert_eq!(months[1].0[country].realized, december);
    }
    // January: settled on February 1, the loss is realized back on December
    // 14 in the brokerage; the US defers it into the TFSA's shares, $850 +
    // $200, and Canada, which shelters a TFSA, denies it.
    assert_eq!(
        months[2].0[US_BOOKS].report,
        Report {
            gain: 200_00,
            ..none
        }
    );
    assert_eq!(
        months[2].0[CA_BOOKS].report,
        Report {
            gain: 200_00,
            denied: 200_00,
            ..none
        }
    );
    assert_eq!(
        months[2].0[US_BOOKS].realized,
        vec![(date(2026, 12, 14), BROKERAGE, 200_00)]
    );
    // February: checking pays $3,000 of the $3,500 and $500 is left unpaid.
    // At Ada's death the US steps her half of the brokerage's lot up to half
    // its $1,000 basis plus half its $1,200 value; Canada rolls it over.
    assert_eq!(
        (months[3].0[US_BOOKS].paid, months[3].0[US_BOOKS].unpaid),
        (3_000_00, 500_00)
    );
    assert_eq!(
        months[3].0[US_BOOKS].report,
        Report {
            stepped: 100_00,
            ..none
        }
    );
    assert_eq!(months[3].0[CA_BOOKS].report, none);
    assert_eq!(s.books[US_BOOKS].lots(BROKERAGE), [Some((10, 1_100_00))]);
    assert_eq!(s.books[US_BOOKS].lots(TFSA), [Some((10, 1_050_00))]);
    assert_eq!(s.books[CA_BOOKS].lots(TFSA), [Some((10, 850_00))]);
    assert_eq!(s.books[CA_BOOKS].lots(BROKERAGE), [Some((10, 1_000_00))]);
    // Ben then holds every account alone.
    let ben = s.household.members[BEN];
    assert!(
        s.household
            .holdings
            .iter()
            .all(|h| *h == TaxAttribution::SoleOwner(ben))
    );
    assert_eq!(s.books[US_BOOKS].lots(RRSP), []);
}

#[test]
fn the_books_balance_month_by_month() {
    let (months, totals, _) = run(market, &[CHECKING]);
    let nets: Vec<i64> = months.iter().map(|m| m.0[US_BOOKS].net()).collect();
    assert_eq!(nets, [-1_000_00, -1_200_00, -800_00, -2_900_00]);
    // Each month moves each country's cash plus basis by what it reported
    // (`step_balances`), from $10,000.
    for country in [US_BOOKS, CA_BOOKS] {
        for (t, month) in months.iter().enumerate() {
            assert_eq!(
                totals[t + 1][country],
                totals[t][country] + month.0[country].net()
            );
        }
    }
    assert_eq!(totals[0], [10_000_00, 10_000_00]);
    // The US books end at $4,100; Canada's lose the denied loss as well.
    assert_eq!(totals[4], [4_100_00, 3_800_00]);
}

#[test]
fn each_country_taxes_its_record_in_the_sale_year() {
    let mut s = start();
    for t in 0..2 {
        step(&mut s, first_of(t), &plan(t, &[CHECKING]), market(t));
    }
    // At the start of January the December loss counts against 2026.
    assert_eq!(s.books[US_BOOKS].taxed(2026), -200_00);
    step(&mut s, first_of(2), &plan(2, &[CHECKING]), market(2));
    // Matched in January, it is realized back in December's year: 2026's gain
    // is nil in both countries, and nothing counts in 2027.
    for country in [US_BOOKS, CA_BOOKS] {
        assert_eq!(s.books[country].taxed(2026), 0);
        assert_eq!(s.books[country].taxed(2027), 0);
    }
}

#[test]
fn a_refused_basket_is_reported_and_changes_nothing() {
    let mut s = start();
    step(&mut s, first_of(0), &plan(0, &[CHECKING]), market(0));
    // In December, an order to sell 30 shares out of a lot of 20.
    let oversold = Action {
        basket: vec![Order::Sell {
            account: BROKERAGE,
            slot: 0,
            shares: 30,
        }],
        ..plan(1, &[CHECKING])
    };
    let (booked, refused) = step(&mut s, first_of(1), &oversold, market(1));
    assert!(refused);
    assert_eq!(booked[US_BOOKS].paid, 1_000_00);
    assert_eq!(booked[US_BOOKS].report, Report::default());
    assert_eq!(s.books[US_BOOKS].lots(BROKERAGE), [Some((20, 2_000_00))]);
    // A basket dated in another month is refused too.
    let mut s = start();
    step(&mut s, first_of(0), &plan(0, &[CHECKING]), market(0));
    let (_, refused) = step(&mut s, first_of(1), &plan(2, &[CHECKING]), market(1));
    assert!(refused);
    assert_eq!(s.books[US_BOOKS].lots(TFSA), []);
}

#[test]
fn candidates_are_scored_on_the_same_scenarios() {
    // Essential spending scored from what the US books paid and left unpaid.
    let essentials = |months: &[Month]| -> (u64, u64) {
        let paid = months.iter().map(|m| m.0[US_BOOKS].paid).sum();
        let due = months
            .iter()
            .map(|m| m.0[US_BOOKS].paid + m.0[US_BOOKS].unpaid)
            .sum();
        (paid, due)
    };
    // From checking alone, $500 of the $6,500 is unpaid in either scenario:
    // 12/13 funded. From checking then the brokerage, all of it.
    assert_eq!(
        essentials(&run(market, &[CHECKING]).0),
        (6_000_00, 6_500_00)
    );
    assert_eq!(essentials(&run(flat, &[CHECKING]).0), (6_000_00, 6_500_00));
    assert_eq!(
        essentials(&run(market, &[CHECKING, BROKERAGE]).0),
        (6_500_00, 6_500_00)
    );
}

// --- Through production's proved books --------------------------------------

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Production's books for the household, the trades made so far, and each
/// sale's event.
struct Production {
    books: Books,
    accounts: Vec<AccountId>,
    lots: Vec<(AccountId, LotId)>,
    sales: Vec<EventId>,
    told: tax::wash_sale::Told,
}

impl Production {
    fn open(household: &Household) -> Self {
        let mut run = Production {
            books: Books::default(),
            accounts: Vec::new(),
            lots: Vec::new(),
            sales: Vec::new(),
            told: tax::wash_sale::Told {
                affiliated: BTreeSet::from([(household.members[ADA], household.members[BEN])]),
                ..Default::default()
            },
        };
        let (log, accounts) = opening_log(household);
        run.accounts = accounts;
        run.books = events::project(&log, &HoldingsProjection, None).unwrap();
        run
    }

    fn apply(&mut self, env: &EventEnvelope) -> Result<(), portfolio::error::ProjectionError> {
        HoldingsProjection.apply(&mut self.books, env)
    }

    /// Settle on `now`, as `tax::wash_sale::settle` does before each trade:
    /// every match it finds runs through the books. Canada's proceeds are the
    /// same dollars as the US's, as the example's books trade at one quote.
    fn settle(&mut self, now: Date) {
        let books = &self.books;
        let proceeds = |sale| {
            books
                .sales()
                .find(|(id, _)| *id == sale)
                .map(|(_, s)| s.us_proceeds)
        };
        for event in tax::wash_sale::settle(books, &self.told, now, proceeds) {
            let env =
                build_trade_event(&event, EventId::new(), Timestamp::from_date(now), ingest());
            self.apply(&env).unwrap();
        }
    }

    /// Make one trade at `quote`, settling first. A refused trade changes
    /// nothing.
    fn trade(
        &mut self,
        on: Date,
        quote: u64,
        order: Order,
    ) -> Result<(), portfolio::error::ProjectionError> {
        self.settle(on);
        let id = EventId::new();
        let event = match order {
            Order::Buy { account, shares } => {
                let lot_id = LotId::new();
                self.lots.push((self.accounts[account], lot_id));
                TradeEvent::Buy {
                    account: self.accounts[account],
                    symbol: Symbol::new(INDEX),
                    lot_id,
                    quantity: Quantity::new(Decimal::from(shares)),
                    unit_cost: Currency::new(Decimal::new(quote as i64, 2)),
                    ca_cost: Currency::new(Decimal::new((shares * quote) as i64, 2)),
                }
            }
            Order::Sell { shares, .. } => {
                let (account, lot_id) = self.lots[0];
                TradeEvent::Sell {
                    account,
                    lot_id,
                    quantity: Quantity::new(Decimal::from(shares)),
                    unit_proceeds: Currency::new(Decimal::new(quote as i64, 2)),
                }
            }
        };
        let result = self.apply(&build_trade_event(
            &event,
            id,
            Timestamp::from_date(on),
            ingest(),
        ));
        if result.is_ok() && matches!(order, Order::Sell { .. }) {
            self.sales.push(id);
        }
        result
    }

    /// Pay what the funding order pays: production's books take a
    /// withdrawal, and refuse one larger than the account's cash.
    fn spend(&mut self, on: Date, account: usize, amount: u64) {
        self.apply(&build_account_event(
            &AccountEvent::Withdrew {
                id: self.accounts[account],
                amount: Currency::new(Decimal::new(amount as i64, 2)),
                target: None,
            },
            EventId::new(),
            Timestamp::from_date(on),
            ingest(),
        ))
        .unwrap();
    }

    /// Each country's cash plus basis, in cents. Production keeps cash once,
    /// in the US ledger: Canada's books hold the same cash and their own
    /// cost.
    fn cash_and_basis(&self) -> [i64; 2] {
        let holdings = self.books.holdings();
        let mut totals = [0; 2];
        for id in &self.accounts {
            let account = &holdings.per_account[id];
            let cash = units::to_cents(account.cash.amount()).unwrap() as i64;
            totals[0] += cash;
            totals[1] += cash;
            for lot in &account.lots {
                totals[0] += units::to_cents(lot.us_basis.amount()).unwrap() as i64;
                totals[1] += units::to_cents(lot.ca_cost.amount()).unwrap() as i64;
            }
        }
        totals
    }

    /// An account's lots in a country's books: whole shares and basis in
    /// cents, or none once sold.
    fn lots(&self, account: usize, country: TaxCountry) -> Vec<Option<(i64, i64)>> {
        self.books.holdings().per_account[&self.accounts[account]]
            .lots
            .iter()
            .map(|lot| {
                let basis = match country {
                    TaxCountry::Us => lot.us_basis.amount(),
                    TaxCountry::Canada => lot.ca_cost.amount(),
                };
                (!lot.quantity.amount().is_zero()).then(|| {
                    (
                        i64::try_from(lot.quantity.amount().trunc().mantissa()).unwrap(),
                        units::to_cents(basis).unwrap() as i64,
                    )
                })
            })
            .collect()
    }

    /// What a country's books realized in `year`: each sale's gain in the
    /// year of its sale, and each matched loss realized back in its sale's
    /// year.
    fn realized(&self, country: TaxCountry, year: i32) -> i64 {
        let sold: i64 = self
            .books
            .sales()
            .filter(|(_, s)| s.at.year() == year)
            .map(|(_, s)| match country {
                TaxCountry::Us => s.us_proceeds as i64 - s.us_basis as i64,
                TaxCountry::Canada => s.us_proceeds as i64 - s.ca_basis as i64,
            })
            .sum();
        let back: i64 = self
            .books
            .matches()
            .iter()
            .filter(|m| m.country == country && m.tax_year == year)
            .map(|m| m.amount as i64)
            .sum();
        sold + back
    }
}

/// November to January on production's books: the purchase, the sale at a
/// loss, the TFSA's purchase, and the spending the transcription's funding
/// order pays from checking; then the settling on February 1.
fn production_through_january() -> Production {
    let household = household();
    let mut run = Production::open(&household);
    for t in 0..3 {
        let action = plan(t, &[CHECKING]);
        for order in &action.basket {
            run.trade(action.date, market(t).quote, *order).unwrap();
        }
        run.spend(action.date, CHECKING, action.due);
    }
    run.settle(date(2027, 2, 1));
    run
}

#[test]
fn production_books_make_the_trades_and_the_match_the_spec_makes() {
    let run = production_through_january();
    // The loss is matched to the TFSA's ten shares in both countries: the US
    // defers $200 into them, and Canada, which shelters a TFSA, denies it.
    let mut matched: Vec<(TaxCountry, u64, u64, bool)> = run
        .books
        .matches()
        .iter()
        .map(|m| (m.country, m.shares, m.amount, m.denied))
        .collect();
    // Owner ids vary. Each jurisdiction matches 2½ and 7½ shares, with
    // the corresponding loss, before either quantity is rounded.
    matched.sort_by_key(|m| (m.3, m.1));
    let half = units::SHARE_UNITS / 2;
    assert_eq!(
        matched,
        [
            (TaxCountry::Us, 5 * half, 50_00, false),
            (TaxCountry::Us, 15 * half, 150_00, false),
            (TaxCountry::Canada, 5 * half, 50_00, true),
            (TaxCountry::Canada, 15 * half, 150_00, true)
        ]
    );
    assert_eq!(run.lots(TFSA, TaxCountry::Us), [Some((10, 1_050_00))]);
    assert_eq!(run.lots(TFSA, TaxCountry::Canada), [Some((10, 850_00))]);
    assert_eq!(run.lots(BROKERAGE, TaxCountry::Us), [Some((10, 1_000_00))]);
    // The books stand where the spec's do at the start of February: $7,000
    // in the US, and $6,800 in Canada, which lost the denied loss.
    assert_eq!(run.cash_and_basis(), [7_000_00, 6_800_00]);
    // The loss is realized back in 2026, its sale's year: 2026's gain is nil
    // in both countries.
    for country in [TaxCountry::Us, TaxCountry::Canada] {
        assert_eq!(run.realized(country, 2026), 0);
        assert_eq!(run.realized(country, 2027), 0);
    }
    assert_eq!(run.books.denied(TaxCountry::Canada), 200_00);
}

#[test]
fn production_books_refuse_an_oversold_sale_and_change_nothing() {
    let household = household();
    let mut run = Production::open(&household);
    let november = plan(0, &[CHECKING]);
    run.trade(november.date, 100_00, november.basket[0])
        .unwrap();
    let before = run.cash_and_basis();
    let oversold = Order::Sell {
        account: BROKERAGE,
        slot: 0,
        shares: 30,
    };
    assert!(run.trade(date(2026, 12, 14), 80_00, oversold).is_err());
    assert_eq!(run.cash_and_basis(), before);
    assert_eq!(run.lots(BROKERAGE, TaxCountry::Us), [Some((20, 2_000_00))]);
}

/// The exact checkpoint used by the private runtime death regression. This
/// checks February spending on HoldingsProjection; it is not a death event.
#[test]
fn production_books_reach_adas_death_checkpoint() {
    let mut run = production_through_january();
    run.spend(date(2027, 2, 1), CHECKING, 3_000_00);
    assert_eq!(run.cash_and_basis(), [4_000_00, 3_800_00]);
    let holdings = run.books.holdings();
    let cash: Decimal = holdings
        .per_account
        .values()
        .map(|account| account.cash.amount())
        .sum();
    assert_eq!(units::to_cents(cash), Some(1950_00));
    assert_eq!(run.lots(BROKERAGE, TaxCountry::Us), [Some((10, 1000_00))]);
    assert_eq!(run.lots(TFSA, TaxCountry::Us), [Some((10, 1050_00))]);
    assert_eq!(run.lots(TFSA, TaxCountry::Canada), [Some((10, 850_00))]);
}

fn opening_log(household: &Household) -> (events::EventLog, Vec<AccountId>) {
    with_cash(household, [6_000_00, 3_000_00, 0, 1_000_00])
}

fn with_cash(household: &Household, balances: [i64; 4]) -> (events::EventLog, Vec<AccountId>) {
    let mut log = events::EventLog::in_memory();
    let mut accounts = vec![];
    let at = Timestamp::from_date(date(2026, 11, 1));
    for (account, cash) in balances.into_iter().enumerate() {
        let id = AccountId::new();
        accounts.push(id);
        log.append(build_account_event(
            &AccountEvent::Opened {
                id,
                legal_owners: household.owners(account),
                tax_attribution: household.holdings[account].clone(),
                account_type: WRAPPER[account],
                brokerage: None,
                opened_at: date(2026, 11, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
        if cash > 0 {
            log.append(build_account_event(
                &AccountEvent::Contributed {
                    id,
                    amount: Currency::new(Decimal::new(cash, 2)),
                    source: None,
                },
                EventId::new(),
                at,
                ingest(),
            ))
            .unwrap();
        }
    }
    (log, accounts)
}

mod dated_runner {
    use super::*;
    use domain::{country::CountryCode, household::HouseholdRole, id::HouseholdId, sex::Sex};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use sim::runner::dated::{Decision, Order, ResultPath, Terms};
    use sim::{MCRunner, Sampler, SimView};

    struct World {
        household: HouseholdId,
        ada: MemberId,
    }
    impl Sampler for World {
        type PathState = ();
        fn init_path(&self, _: &SimView, _: u64) {}
        fn sample(
            &self,
            _: &SimView,
            _: &mut (),
            at: Timestamp,
            seed: u64,
            counter: &mut u64,
        ) -> Vec<EventEnvelope> {
            if at.date() != first_of(3) {
                return vec![];
            }
            let id = EventId::from_path_local(seed, *counter);
            *counter += 1;
            vec![build_event(
                &HouseholdEvent::MemberDeceased {
                    household: self.household,
                    member: self.ada,
                    wealth_at_death: Currency::zero(),
                },
                id,
                Timestamp::from_date(date(2027, 2, 10)),
                Actor::System(SystemActor::Sampler(events::SamplerId("mortality".into()))),
            )]
        }
    }

    fn family(prior: &mut events::EventLog, home: &Household) -> World {
        let [ada, ben] = home.members;
        let hh = HouseholdId::new();
        let at = Timestamp::from_date(first_of(0));
        for fact in [
            HouseholdEvent::Founded {
                id: hh,
                founding_member: ada,
            },
            HouseholdEvent::MemberAdded {
                household: hh,
                member: ben,
                role: HouseholdRole::Partner,
            },
            HouseholdEvent::MarriageRecorded {
                household: hh,
                members: (ada, ben),
            },
        ] {
            prior
                .append(build_event(&fact, EventId::new(), at, ingest()))
                .unwrap();
        }
        for (id, sex, dob) in [
            (ada, Sex::Female, date(1970, 1, 15)),
            (ben, Sex::Male, date(1968, 7, 1)),
        ] {
            prior
                .append(build_person_event(
                    &PersonEvent::Birthed {
                        id,
                        sex,
                        dob,
                        citizenship: vec![CountryCode::US],
                    },
                    EventId::new(),
                    at,
                    ingest(),
                ))
                .unwrap();
        }
        World { household: hh, ada }
    }

    /// Step.Examples.Rebalancing.monthWithFee. The last cent of the fee
    /// decides whether the transfer and the purchase can both stand.
    #[test]
    fn transfer_fee_and_purchase_commit_together() {
        let mut home = household();
        home.holdings[BROKERAGE] = home.holdings[CHECKING].clone();
        let (mut prior, ids) = with_cash(&home, [201_00, 0, 0, 0]);
        let month = first_of(0);
        let mut terms = Terms::default();
        terms.essentials.insert(month, 0);
        terms
            .allowed_transfers
            .insert((ids[CHECKING], ids[BROKERAGE]));
        terms
            .allowed_buys
            .insert((ids[BROKERAGE], Symbol::new(INDEX)));
        for day in [month, date(2026, 11, 30)] {
            terms.quotes.insert((day, Symbol::new(INDEX)), 100_00);
        }
        let world = family(&mut prior, &home);
        for (fee, shares, success) in [(1_00, 2, true), (1_01, 2, false), (1_00, 3, false)] {
            let runner = MCRunner::new(World { ..world }, vec![Timestamp::from_date(month)]);
            let path = runner
                .run_dated_path(&prior, 7, &terms, |_, _, _| Decision {
                    spending: Default::default(),
                    date: month,
                    fee,
                    funding: vec![ids[TFSA], ids[CHECKING]],
                    flexible: 0,
                    orders: vec![
                        Order::Transfer {
                            from: ids[CHECKING],
                            to: ids[BROKERAGE],
                            cents: 200_00,
                        },
                        Order::Buy {
                            account: ids[BROKERAGE],
                            symbol: Symbol::new(INDEX),
                            units: shares * units::SHARE_UNITS,
                        },
                    ],
                })
                .unwrap();
            let receipt = &path.months[0];
            assert_eq!(receipt.refusal.is_none(), success);
            assert_eq!(receipt.fee_paid, if success { 1_00 } else { 0 });
            let accounts = &receipt.closing.per_account;
            assert_eq!(
                accounts[&ids[CHECKING]].cash.amount(),
                if success { d("0") } else { d("201") }
            );
            assert_eq!(accounts[&ids[BROKERAGE]].cash.amount(), d("0"));
            assert_eq!(accounts[&ids[BROKERAGE]].lots.len(), usize::from(success));
        }
    }

    fn execute(
        count: usize,
        change: impl Fn(usize, &mut Decision),
        edit: impl Fn(&mut Terms),
    ) -> (ResultPath, Vec<AccountId>, MemberId) {
        execute_for(household(), count, change, edit)
    }

    fn execute_for(
        home: Household,
        count: usize,
        change: impl Fn(usize, &mut Decision),
        edit: impl Fn(&mut Terms),
    ) -> (ResultPath, Vec<AccountId>, MemberId) {
        let [ada, ben] = home.members;
        let (mut prior, ids) = opening_log(&home);
        let world = family(&mut prior, &home);
        let mut terms = Terms::default();
        terms.matching.affiliated.insert((ada, ben));
        terms.allowed_sales.insert((ids[BROKERAGE], 0));
        for i in [BROKERAGE, TFSA] {
            terms.allowed_buys.insert((ids[i], Symbol::new(INDEX)));
        }
        let mut turns = vec![];
        let mut month = first_of(0);
        for i in 0..count {
            terms.essentials.insert(
                month,
                match i {
                    3 => 3000_00,
                    4 => 0,
                    _ => 1000_00,
                },
            );
            let mark = [
                date(2026, 11, 30),
                date(2026, 12, 31),
                date(2027, 1, 31),
                date(2027, 2, 10),
                date(2027, 3, 31),
            ][i];
            for day in [plan(i, &[CHECKING]).date, mark] {
                terms
                    .quotes
                    .insert((day, Symbol::new(INDEX)), market(i).quote);
            }
            turns.push(Timestamp::from_date(month));
            month = next_month(month);
        }
        terms
            .quotes
            .insert((date(2027, 2, 28), Symbol::new(INDEX)), 125_00);
        edit(&mut terms);
        let result = MCRunner::new(world, turns)
            .run_dated_path(&prior, 123, &terms, |_, holdings, past| {
                let i = past.len();
                if let Some(report) = past.last() {
                    assert_eq!(holdings, &report.closing);
                }
                if i == 4 {
                    assert_eq!(
                        holdings.per_account[&ids[BROKERAGE]].lots[0]
                            .market_unit_price
                            .amount(),
                        d("125")
                    );
                }
                let action = plan(i, &[CHECKING]);
                let orders = action
                    .basket
                    .into_iter()
                    .map(|order| match order {
                        super::Order::Buy { account, shares } => Order::Buy {
                            account: ids[account],
                            symbol: Symbol::new(INDEX),
                            units: shares * units::SHARE_UNITS,
                        },
                        super::Order::Sell {
                            account,
                            slot,
                            shares,
                        } => Order::Sell {
                            account: ids[account],
                            lot: holdings.per_account[&ids[account]].lots[slot].id,
                            units: shares * units::SHARE_UNITS,
                        },
                    })
                    .collect();
                let mut decision = Decision {
                    spending: Default::default(),
                    date: action.date,
                    orders,
                    fee: 0,
                    funding: vec![ids[TFSA], ids[CHECKING]],
                    flexible: if i == 3 { 500_00 } else { 0 },
                };
                change(i, &mut decision);
                decision
            })
            .unwrap();
        (result, ids, ben)
    }

    #[test]
    fn sole_owners_lot_remains_visible_to_the_inheriting_spouse() {
        let mut home = household();
        home.holdings[BROKERAGE] = TaxAttribution::SoleOwner(home.members[ADA]);
        let (result, ids, ben) = execute_for(home, 4, |_, _| {}, |_| {});
        let lot = &result.months[3].closing.per_account[&ids[BROKERAGE]].lots[0];
        assert_eq!(lot.us_basis.amount(), d("1200"));
        assert_eq!(lot.ca_cost.amount(), d("1000"));
        let replay: Books = events::project(&result.log, &HoldingsProjection, None).unwrap();
        let pools = replay.canadian_pools();
        assert_eq!(pools.len(), 1);
        assert_eq!(pools[&(ben, INDEX.to_owned())].cost.amount(), d("1000"));
    }

    #[test]
    fn fractional_shares_allocate_the_december_sale_in_quarters() {
        let home = household();
        let [ada, ben] = home.members;
        let (result, _, _) = execute_for(home, 2, |_, _| {}, |_| {});
        let pools = result.books.canadian_pools();
        for (person, shares, cost) in [(ada, "2.5", "250"), (ben, "7.5", "750")] {
            let pool = pools[&(person, INDEX.to_owned())];
            assert_eq!(pool.shares.amount(), d(shares));
            assert_eq!(pool.cost.amount(), d(cost));
        }
    }

    #[test]
    fn second_sale_carries_the_first_sales_deferred_loss() {
        let home = household();
        let (mut prior, ids) = opening_log(&home);
        let world = family(&mut prior, &home);
        let account = ids[BROKERAGE];
        let mut terms = Terms::default();
        for month in [first_of(0), first_of(1)] {
            terms.essentials.insert(month, 0);
        }
        let buy = date(2026, 11, 30);
        let sell = date(2026, 12, 14);
        terms.quotes.insert((buy, Symbol::new(INDEX)), 100_00);
        terms.quotes.insert((sell, Symbol::new(INDEX)), 80_00);
        terms.allowed_buys.insert((account, Symbol::new(INDEX)));
        terms.allowed_sales.extend([(account, 0), (account, 1)]);
        let turns = [first_of(0), first_of(1)]
            .map(Timestamp::from_date)
            .to_vec();
        let units = 10 * units::SHARE_UNITS;
        let path = MCRunner::new(world, turns)
            .run_dated_path(&prior, 7, &terms, |_, held, past| {
                let (date, orders) = if past.is_empty() {
                    (
                        buy,
                        vec![
                            Order::Buy {
                                account,
                                units,
                                symbol: Symbol::new(INDEX)
                            };
                            2
                        ],
                    )
                } else {
                    (
                        sell,
                        held.per_account[&account]
                            .lots
                            .iter()
                            .map(|lot| Order::Sell {
                                account,
                                lot: lot.id,
                                units,
                            })
                            .collect(),
                    )
                };
                Decision {
                    spending: Default::default(),
                    date,
                    orders,
                    fee: 0,
                    flexible: 0,
                    funding: vec![],
                }
            })
            .unwrap();
        let sales: Vec<_> = path.books.sales().map(|(_, sale)| sale).collect();
        assert_eq!(sales.len(), 2);
        assert_eq!(sales[0].matched_loss[0], 200_00);
        assert_eq!(sales[1].us_basis, 1200_00);
        assert_eq!(sales[1].ca_basis, 1000_00);
    }

    #[test]
    fn the_example_through_the_simulators_runner() {
        let (result, ids, ben) = execute(5, |_, _| {}, |_| {});
        assert_eq!(result.months.len(), 5);
        assert!(result.months.iter().all(|m| m.refusal.is_none()));
        let feb = &result.months[3];
        assert_eq!(
            (feb.essential_paid, feb.flexible_paid, feb.unpaid),
            (3000_00, 0, 500_00)
        );
        let replay: Books = events::project(&result.log, &HoldingsProjection, None).unwrap();
        assert_eq!(replay.holdings(), result.books.holdings());
        assert_eq!(
            replay.account(&ids[BROKERAGE]).unwrap().1,
            &TaxAttribution::SoleOwner(ben)
        );
        let log_dates = |variant: &str| {
            result
                .log
                .iter()
                .filter(|e| e.variant == variant)
                .map(|e| e.occurred_at.date())
                .collect::<Vec<_>>()
        };
        assert_eq!(log_dates("TradeEvent::Sell"), [date(2026, 12, 14)]);
        assert_eq!(log_dates("TradeEvent::InheritedLot"), [date(2027, 2, 10)]);
        assert_eq!(log_dates("Funding::SpendingUnpaid"), [date(2027, 2, 1)]);
        let run = Production {
            books: replay,
            accounts: ids,
            lots: vec![],
            sales: vec![],
            told: Default::default(),
        };
        assert_eq!(run.cash_and_basis(), [4100_00, 3800_00]);
        assert_eq!(run.lots(TFSA, TaxCountry::Us), [Some((10, 1050_00))]);
        assert_eq!(run.lots(TFSA, TaxCountry::Canada), [Some((10, 850_00))]);
        assert_eq!(run.lots(BROKERAGE, TaxCountry::Us), [Some((10, 1100_00))]);
        assert_eq!(run.books.denied(TaxCountry::Canada), 200_00);
        for country in [TaxCountry::Us, TaxCountry::Canada] {
            assert_eq!(run.realized(country, 2026), 0);
        }
    }

    #[test]
    fn prohibition_overrides_permission_and_unpaid_fees_do_not_leak() {
        let (result, ids, _) = execute(
            1,
            |_, d| d.fee = 7,
            |terms| {
                terms.forbidden.insert(Symbol::new(INDEX));
            },
        );
        let receipt = &result.months[0];
        assert_eq!(receipt.refusal.as_deref(), Some("Purchase not permitted"));
        assert_eq!(receipt.fee_paid, 0);
        assert!(receipt.closing.per_account[&ids[BROKERAGE]].lots.is_empty());
        assert_eq!(
            receipt.closing.per_account[&ids[CHECKING]].cash.amount(),
            d("5000")
        );
    }

    #[test]
    fn permission_for_a_different_slot_does_not_authorize_this_sale() {
        let (result, _, _) = execute(
            2,
            |_, _| {},
            |terms| {
                let (id, _) = terms.allowed_sales.pop_first().unwrap();
                terms.allowed_sales.insert((id, 1));
            },
        );
        assert_eq!(
            result.months[1].refusal.as_deref(),
            Some("Sale not permitted")
        );
        assert_eq!(result.books.sales().count(), 0);
    }

    #[test]
    fn production_refuses_a_basket_dated_outside_its_month() {
        let (result, ids, _) = execute(
            2,
            |i, d| {
                if i == 1 {
                    d.date = date(2027, 1, 1)
                }
            },
            |_| {},
        );
        let dec = &result.months[1];
        assert_eq!(dec.refusal.as_deref(), Some("Basket outside its month"));
        assert_eq!(dec.essential_paid, 1000_00);
        assert_eq!(result.books.sales().count(), 0);
        assert_eq!(
            dec.closing.per_account[&ids[BROKERAGE]].lots[0]
                .quantity
                .amount(),
            d("20")
        );
    }

    #[test]
    fn refusal_rolls_back_earlier_sales_fees_and_all_events_but_spending_continues() {
        for late_fee in [false, true] {
            let (result, ids, _) = execute(
                2,
                |i, d| {
                    if i == 1 {
                        if late_fee {
                            d.fee = 5000_01;
                        } else {
                            d.orders.extend(vec![d.orders[0].clone(); 2]);
                        }
                    }
                },
                |_| {},
            );
            let dec = &result.months[1];
            assert!(dec.refusal.is_some());
            assert_eq!(dec.fee_paid, 0);
            assert_eq!(
                dec.closing.per_account[&ids[CHECKING]].cash.amount(),
                d("4000")
            );
            assert_eq!(
                dec.closing.per_account[&ids[BROKERAGE]].cash.amount(),
                d("1000")
            );
            assert_eq!(result.books.sales().count(), 0);
            assert!(result.log.iter().all(|e| e.variant != "TradeEvent::Sell"));
        }
    }
}

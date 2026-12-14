//! Does production match a loss to the shares that replace it the way
//! `shared/spec` says, and do the official examples come out as the official
//! numbers?
//!
//! `Merrillfront/Law/WashSale.lean` matches each loss to the acquisitions that
//! may replace it: the losses in the order of their sales, each to the
//! acquisitions in the order they were made, each share at most once, the
//! loss on matched shares rounded down to a cent with the rounding carried
//! (Treas. Reg. §1.1091-1(b) to (e)). `Simulator/Lots/Spec.lean` runs each
//! match on one country's ledger: added to the replacement's basis, or denied
//! when the country shelters the replacement's account. `Lots/Examples.lean`
//! pins the official examples: Treas. Reg. §1.1091-1(h) Examples 1 to 3,
//! §1.1091-2(a) Examples 1 and 2, Pub. 550 (2025) "Wash Sales", and Rev. Rul.
//! 2008-5, then an invented household under both countries.
//!
//! Production runs the same examples on the proved books. Each trade is a
//! `TradeEvent` folded by `portfolio::HoldingsProjection` into the ledgers
//! proved in `shared/spec`. Before each trade, and at the close,
//! `tax::wash_sale::settle` matches every loss with
//! `portfolio::replacement::match_all` under each country's treatment, and
//! each match is a `TradeEvent::LossMatched` the projection checks against
//! its sale and its lot and runs as `defer_loss`, or reports denied. The
//! examples use the spec's numbers in whole cents, and every match, every
//! amount realized and every replacement's basis is the official one.
//!
//! Every input beyond the official examples is invented.

// Amounts in cents, written as the spec writes them: `5_000_00` is $5,000.00.
#![allow(clippy::inconsistent_digit_grouping)]

use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, Projection, SystemActor};
use portfolio::{
    AccountEvent, Books, HoldingsProjection, TaxCountry, TradeEvent, build_account_event,
    build_trade_event, units,
};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::wash_sale::{Told, settle};

fn date(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// A trade, as `Lots/Spec.lean`'s `Trade` holds it: shares of a stock
/// acquired by purchase into a new lot of an account, for their cost in
/// cents, or shares sold out of the lot of acquisition number `bought`, for
/// their proceeds in cents.
#[derive(Clone, Copy)]
enum Trade {
    Acquire {
        account: usize,
        stock: &'static str,
        shares: i64,
        cost: i64,
    },
    Sell {
        bought: usize,
        shares: i64,
        proceeds: i64,
    },
}

fn acquire(account: usize, stock: &'static str, shares: i64, cost: i64) -> Trade {
    Trade::Acquire {
        account,
        stock,
        shares,
        cost,
    }
}

fn sell(bought: usize, shares: i64, proceeds: i64) -> Trade {
    Trade::Sell {
        bought,
        shares,
        proceeds,
    }
}

fn cents(amount: i64) -> Decimal {
    Decimal::new(amount, 2)
}

/// One account: its type and its owner.
#[derive(Clone, Copy)]
struct Opened {
    kind: AccountType,
    owner: usize,
}

/// The books after a run, and what names each account, acquisition and sale.
struct Run {
    books: Books,
    accounts: Vec<AccountId>,
    acquisitions: Vec<(AccountId, LotId)>,
    sales: Vec<EventId>,
}

impl Run {
    fn apply(&mut self, env: &EventEnvelope) {
        HoldingsProjection
            .apply(&mut self.books, env)
            .expect("the books accept every trade and match of an example");
    }

    /// Settle on `now`: run every match `settle` finds through the books. A
    /// country's proceeds are the same number of dollars as the US's, as the
    /// spec's examples run each country's books with the same costs.
    fn settle(&mut self, told: &Told, now: Date, canada: bool) {
        let books = &self.books;
        let proceeds = |sale| {
            canada.then(|| {
                books
                    .sales()
                    .find(|(id, _)| *id == sale)
                    .map(|(_, s)| s.us_proceeds)
            })?
        };
        let found = settle(books, told, now, proceeds);
        for event in found {
            let env =
                build_trade_event(&event, EventId::new(), Timestamp::from_date(now), ingest());
            self.apply(&env);
        }
    }

    /// The matches made in a country, as `Lots/Examples.lean` writes a
    /// `Match`: the sale's number, the acquisition's number, the shares and
    /// the loss on them, and whether it is denied.
    fn matches(&self, country: TaxCountry) -> Vec<(usize, usize, i64, i64, bool)> {
        self.books
            .matches()
            .iter()
            .filter(|m| m.country == country)
            .map(|m| {
                let sale = self.sales.iter().position(|s| *s == m.sale).unwrap();
                let bought = self
                    .acquisitions
                    .iter()
                    .position(|a| *a == (m.account, m.lot_id))
                    .unwrap();
                (
                    sale,
                    bought,
                    (m.shares / units::SHARE_UNITS) as i64,
                    m.amount as i64,
                    m.denied,
                )
            })
            .collect()
    }

    /// What a country's books report over the run, in cents: the gain
    /// realized, every matched loss realized back, and the loss denied.
    fn report(&self, country: TaxCountry) -> (i64, i64) {
        let sold: i64 = self
            .books
            .sales()
            .map(|(_, s)| match country {
                TaxCountry::Us => s.us_proceeds as i64 - s.us_basis as i64,
                TaxCountry::Canada => s.us_proceeds as i64 - s.ca_basis as i64,
            })
            .sum();
        let matched: i64 = self
            .books
            .matches()
            .iter()
            .filter(|m| m.country == country)
            .map(|m| m.amount as i64)
            .sum();
        (sold + matched, self.books.denied(country) as i64)
    }

    /// An account's lots in a country's books, in slot order: each lot's
    /// shares and basis in cents, or none once it has all been sold.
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
}

/// Open `opened`, each with $100,000 in cash, then run the dated trades in
/// order, settling on each trade's date before it is made, and settle on
/// `close`. `canada` runs Canada's matching too.
fn run_books(
    opened: &[Opened],
    members: &[MemberId],
    told: &Told,
    trades: &[(Date, Trade)],
    close: Date,
    canada: bool,
) -> Run {
    let mut run = Run {
        books: Books::default(),
        accounts: Vec::new(),
        acquisitions: Vec::new(),
        sales: Vec::new(),
    };
    let start = Timestamp::from_date(trades[0].0);
    for account in opened {
        let id = AccountId::new();
        let owner = members[account.owner];
        for event in [
            AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: account.kind,
                brokerage: None,
                opened_at: trades[0].0,
                currency: CurrencyFacet::Usd,
            },
            AccountEvent::Contributed {
                id,
                amount: Currency::new(cents(100_000_00)),
                source: None,
            },
        ] {
            run.apply(&build_account_event(
                &event,
                EventId::new(),
                start,
                ingest(),
            ));
        }
        run.accounts.push(id);
    }
    for &(at, trade) in trades {
        run.settle(told, at, canada);
        let event = match trade {
            Trade::Acquire {
                account,
                stock,
                shares,
                cost,
            } => {
                let lot_id = LotId::new();
                run.acquisitions.push((run.accounts[account], lot_id));
                TradeEvent::Buy {
                    account: run.accounts[account],
                    symbol: Symbol::new(stock),
                    lot_id,
                    quantity: Quantity::new(Decimal::from(shares)),
                    unit_cost: Currency::new(cents(cost) / Decimal::from(shares)),
                    ca_cost: Currency::new(cents(cost)),
                }
            }
            Trade::Sell {
                bought,
                shares,
                proceeds,
            } => {
                let (account, lot_id) = run.acquisitions[bought];
                TradeEvent::Sell {
                    account,
                    lot_id,
                    quantity: Quantity::new(Decimal::from(shares)),
                    unit_proceeds: Currency::new(cents(proceeds) / Decimal::from(shares)),
                }
            }
        };
        let id = EventId::new();
        if matches!(trade, Trade::Sell { .. }) {
            run.sales.push(id);
        }
        run.apply(&build_trade_event(
            &event,
            id,
            Timestamp::from_date(at),
            ingest(),
        ));
    }
    run.settle(told, close, canada);
    run
}

// --- The official examples, one taxpayer -------------------------------------

const TAXABLE: usize = 0;
const IRA: usize = 1;

/// One taxpayer, with an ordinary account and an IRA. No stock is
/// substantially identical to another (`Lots/Examples.lean`, `one`).
fn us(trades: &[(Date, Trade)], close: Date) -> Run {
    run_books(
        &[
            Opened {
                kind: AccountType::Taxable,
                owner: 0,
            },
            Opened {
                kind: AccountType::TraditionalIra,
                owner: 0,
            },
        ],
        &[MemberId::new()],
        &Told::default(),
        trades,
        close,
        false,
    )
}

const US: TaxCountry = TaxCountry::Us;
const CA: TaxCountry = TaxCountry::Canada;

fn reg1() -> Vec<(Date, Trade)> {
    vec![
        (date(1954, 12, 1), acquire(TAXABLE, "M", 100, 10_000_00)),
        (date(1954, 12, 15), acquire(TAXABLE, "M", 100, 9_000_00)),
        (date(1955, 1, 3), sell(0, 100, 9_000_00)),
    ]
}

/// Treas. Reg. §1.1091-1(h) Example 1: "no loss from the sale is allowable":
/// the $1,000 loss is matched in full to the shares bought on December 15,
/// whose basis becomes $10,000.
#[test]
fn reg_1091_1_h_example_1() {
    let run = us(&reg1(), date(1955, 1, 4));
    assert_eq!(run.matches(US), [(0, 1, 100, 1_000_00, false)]);
    assert_eq!(run.report(US), (0, 0));
    assert_eq!(run.lots(TAXABLE, US), [None, Some((100, 10_000_00))]);
}

fn reg2() -> Vec<(Date, Trade)> {
    vec![
        (date(1954, 9, 21), acquire(TAXABLE, "M", 100, 5_000_00)),
        (date(1954, 12, 21), acquire(TAXABLE, "M", 50, 2_750_00)),
        (date(1954, 12, 27), acquire(TAXABLE, "M", 25, 1_125_00)),
        (date(1955, 1, 3), sell(0, 100, 4_000_00)),
    ]
}

/// Example 2: the loss on 75 shares, $750, is not allowable, $500 to the 50
/// shares of December 21 and $250 to the 25 of December 27; the other $250 is
/// deductible. The bases are $3,250 and $1,375. Claiming the whole $1,000
/// disallowed fails.
#[test]
fn reg_1091_1_h_example_2() {
    let run = us(&reg2(), date(1955, 1, 4));
    assert_eq!(
        run.matches(US),
        [(0, 1, 50, 500_00, false), (0, 2, 25, 250_00, false)]
    );
    assert_eq!(run.report(US), (-250_00, 0));
    assert_ne!(run.report(US), (0, 0));
    assert_eq!(
        run.lots(TAXABLE, US),
        [None, Some((50, 3_250_00)), Some((25, 1_375_00))]
    );
}

/// Example 3: 100 shares sold on February 1, 1956 for a $1,000 loss, and 50
/// bought on each of February 15 to 18. The first 100 bought replace them,
/// $500 each; the shares of February 17 and 18 keep their cost.
#[test]
fn reg_1091_1_h_example_3() {
    let run = us(
        &[
            (date(1954, 9, 15), acquire(TAXABLE, "M", 100, 5_000_00)),
            (date(1956, 2, 1), sell(0, 100, 4_000_00)),
            (date(1956, 2, 15), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(1956, 2, 16), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(1956, 2, 17), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(1956, 2, 18), acquire(TAXABLE, "M", 50, 2_000_00)),
        ],
        date(1956, 2, 19),
    );
    assert_eq!(
        run.matches(US),
        [(0, 1, 50, 500_00, false), (0, 2, 50, 500_00, false)]
    );
    assert_eq!(run.report(US), (0, 0));
    assert_eq!(
        run.lots(TAXABLE, US),
        [
            None,
            Some((50, 2_500_00)),
            Some((50, 2_500_00)),
            Some((50, 2_000_00)),
            Some((50, 2_000_00))
        ]
    );
    // §1223(3): on February 15, 1956 the replacement has been held the 504
    // days of the shares sold, though bought that day.
    let naive = |y, m, d| chrono::NaiveDate::from_ymd_opt(y, m, d).unwrap();
    let start = tax::us::cap_gains::replacement_holding_start(
        naive(1954, 9, 15),
        naive(1956, 2, 1),
        naive(1956, 2, 15),
    )
    .unwrap();
    assert_eq!((naive(1956, 2, 15) - start).num_days(), 504);
}

/// Treas. Reg. §1.1091-2(a): a share bought in 1935 for $100, sold on January
/// 15, 1955 for $80, and a new share bought on February 1 for `price`.
fn reg2a(stock: &'static str, price: i64) -> Vec<(Date, Trade)> {
    vec![
        (date(1935, 7, 1), acquire(TAXABLE, stock, 1, 100_00)),
        (date(1955, 1, 15), sell(0, 1, 80_00)),
        (date(1955, 2, 1), acquire(TAXABLE, stock, 1, price)),
    ]
}

/// Example 1: bought again for $90, the new share's basis is $110; Example 2:
/// for $70, it is $90.
#[test]
fn reg_1091_2_a_examples() {
    let run = us(&reg2a("X", 90_00), date(1955, 2, 2));
    assert_eq!(run.lots(TAXABLE, US), [None, Some((1, 110_00))]);
    assert_eq!(run.report(US), (0, 0));
    let run = us(&reg2a("Y", 70_00), date(1955, 2, 2));
    assert_eq!(run.lots(TAXABLE, US), [None, Some((1, 90_00))]);
    assert_eq!(run.report(US), (0, 0));
}

/// Pub. 550, Wash Sales, Example 1: the loss of $250 added to the new
/// stock's cost, $800, for a basis of $1,050. Example 2: an award of stock
/// received within 30 days of a loss on an earlier award; the books record
/// it as acquired (the invented numbers of `Lots/Examples.lean`).
#[test]
fn pub_550_wash_sale_examples() {
    let run = us(
        &[
            (date(2025, 1, 2), acquire(TAXABLE, "X", 100, 1_000_00)),
            (date(2025, 3, 3), sell(0, 100, 750_00)),
            (date(2025, 3, 24), acquire(TAXABLE, "X", 100, 800_00)),
        ],
        date(2025, 3, 25),
    );
    assert_eq!(run.lots(TAXABLE, US), [None, Some((100, 1_050_00))]);
    assert_eq!(run.report(US), (0, 0));
    let run = us(
        &[
            (date(2025, 1, 2), acquire(TAXABLE, "X", 10, 1_000_00)),
            (date(2025, 3, 3), sell(0, 10, 800_00)),
            (date(2025, 3, 17), acquire(TAXABLE, "X", 10, 800_00)),
        ],
        date(2025, 3, 18),
    );
    assert_eq!(run.matches(US), [(0, 1, 10, 200_00, false)]);
    assert_eq!(run.report(US), (0, 0));
}

/// Pub. 550, "More or less stock bought than sold": Example 1, the loss on
/// 75 shares ($750) not deductible, $250 deductible, bases $3,250 and
/// $1,375; Example 2, half the $1,000 loss to the 50 shares bought on
/// February 3 and half to those of February 4.
#[test]
fn pub_550_more_or_less_stock() {
    let run = us(
        &[
            (date(2024, 9, 20), acquire(TAXABLE, "M", 100, 5_000_00)),
            (date(2024, 12, 13), acquire(TAXABLE, "M", 50, 2_750_00)),
            (date(2024, 12, 20), acquire(TAXABLE, "M", 25, 1_125_00)),
            (date(2025, 1, 3), sell(0, 100, 4_000_00)),
        ],
        date(2025, 1, 4),
    );
    assert_eq!(run.report(US), (-250_00, 0));
    assert_eq!(
        run.lots(TAXABLE, US),
        [None, Some((50, 3_250_00)), Some((25, 1_375_00))]
    );
    let run = us(
        &[
            (date(2024, 9, 16), acquire(TAXABLE, "M", 100, 5_000_00)),
            (date(2025, 1, 29), sell(0, 100, 4_000_00)),
            (date(2025, 2, 3), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(2025, 2, 4), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(2025, 2, 5), acquire(TAXABLE, "M", 50, 2_000_00)),
            (date(2025, 2, 6), acquire(TAXABLE, "M", 50, 2_000_00)),
        ],
        date(2025, 2, 7),
    );
    assert_eq!(
        run.matches(US),
        [(0, 1, 50, 500_00, false), (0, 2, 50, 500_00, false)]
    );
    assert_eq!(run.report(US), (0, 0));
}

/// Pub. 550, "Loss and gain on same day": three blocks bought at $158, $100
/// and $95 a share, all sold at $125, and 250 shares bought back. The $3,300
/// loss on the first block is matched to 100 of the 250 shares; the gains on
/// the other blocks, $2,500 and $3,000, are realized and not reduced. The
/// proved books add the $3,300 to the whole lot of 250, as the spec does.
#[test]
fn pub_550_loss_and_gain_on_same_day() {
    let run = us(
        &[
            (date(2019, 3, 1), acquire(TAXABLE, "X", 100, 15_800_00)),
            (date(2019, 6, 3), acquire(TAXABLE, "X", 100, 10_000_00)),
            (date(2019, 9, 3), acquire(TAXABLE, "X", 100, 9_500_00)),
            (date(2024, 12, 27), sell(0, 100, 12_500_00)),
            (date(2024, 12, 27), sell(1, 100, 12_500_00)),
            (date(2024, 12, 27), sell(2, 100, 12_500_00)),
            (date(2025, 1, 10), acquire(TAXABLE, "X", 250, 31_250_00)),
        ],
        date(2025, 1, 11),
    );
    assert_eq!(run.matches(US), [(0, 3, 100, 3_300_00, false)]);
    assert_eq!(run.report(US), (2_500_00 + 3_000_00, 0));
}

/// Pub. 550, "Short sales": the short sale of October 15 is taken as a sale
/// of the June 4 shares that day (Treas. Reg. §1.1091-1(g)), and the $250
/// loss is not deductible because identical stock was bought the next day.
#[test]
fn pub_550_short_sale() {
    let run = us(
        &[
            (date(2025, 6, 4), acquire(TAXABLE, "X", 100, 1_000_00)),
            (date(2025, 10, 15), sell(0, 100, 750_00)),
            (date(2025, 10, 16), acquire(TAXABLE, "X", 100, 750_00)),
        ],
        date(2025, 10, 17),
    );
    assert_eq!(run.matches(US), [(0, 1, 100, 250_00, false)]);
    assert_eq!(run.report(US), (0, 0));
}

fn rev_rul(account: usize) -> Vec<(Date, Trade)> {
    vec![
        (date(2007, 1, 2), acquire(TAXABLE, "X", 100, 1_000_00)),
        (date(2007, 12, 20), sell(0, 100, 600_00)),
        (date(2007, 12, 21), acquire(account, "X", 100, 600_00)),
    ]
}

/// Rev. Rul. 2008-5: bought back in the taxpayer's IRA, the loss is
/// disallowed and the IRA's basis not increased: $400 denied. Bought back in
/// the taxable account, it is deferred, and the new basis is $1,000.
/// Claiming the IRA's basis takes the loss fails.
#[test]
fn rev_rul_2008_5() {
    let run = us(&rev_rul(IRA), date(2007, 12, 22));
    assert_eq!(run.matches(US), [(0, 1, 100, 400_00, true)]);
    assert_eq!(run.report(US), (0, 400_00));
    assert_eq!(run.lots(IRA, US), [Some((100, 600_00))]);
    assert_ne!(run.lots(IRA, US), [Some((100, 1_000_00))]);
    let run = us(&rev_rul(TAXABLE), date(2007, 12, 22));
    assert_eq!(run.lots(TAXABLE, US), [None, Some((100, 1_000_00))]);
}

// --- The order of matching, and what is refused ------------------------------

/// Two losses and one purchase (Treas. Reg. §1.1091-1(b), (e)): the earlier
/// loss takes it, and the later is deducted.
#[test]
fn the_earlier_loss_takes_the_purchase() {
    let run = us(
        &[
            (date(2026, 1, 5), acquire(TAXABLE, "M", 10, 1_000_00)),
            (date(2026, 1, 6), acquire(TAXABLE, "M", 10, 1_000_00)),
            (date(2026, 3, 2), sell(0, 10, 800_00)),
            (date(2026, 3, 9), sell(1, 10, 700_00)),
            (date(2026, 3, 16), acquire(TAXABLE, "M", 10, 700_00)),
        ],
        date(2026, 3, 17),
    );
    assert_eq!(run.matches(US), [(0, 2, 10, 200_00, false)]);
    assert_eq!(run.report(US), (-300_00, 0));
}

/// The rest of the sold shares' own purchase replaces them; a loss inside the
/// IRA is no loss; 31 days after is outside the period.
#[test]
fn own_purchase_sheltered_loss_and_the_period() {
    let run = us(
        &[
            (date(2026, 3, 2), acquire(TAXABLE, "M", 10, 1_000_00)),
            (date(2026, 3, 9), sell(0, 4, 300_00)),
        ],
        date(2026, 3, 10),
    );
    assert_eq!(run.matches(US), [(0, 0, 4, 100_00, false)]);
    let run = us(
        &[
            (date(2026, 1, 5), acquire(IRA, "X", 100, 1_000_00)),
            (date(2026, 3, 2), sell(0, 100, 600_00)),
            (date(2026, 3, 3), acquire(TAXABLE, "X", 100, 600_00)),
        ],
        date(2026, 3, 4),
    );
    assert!(run.matches(US).is_empty());
    assert_eq!(run.lots(TAXABLE, US), [Some((100, 600_00))]);
    let run = us(
        &[
            (date(2026, 1, 5), acquire(TAXABLE, "M", 10, 1_000_00)),
            (date(2026, 3, 2), sell(0, 10, 800_00)),
            (date(2026, 4, 2), acquire(TAXABLE, "M", 10, 800_00)),
        ],
        date(2026, 4, 3),
    );
    assert!(run.matches(US).is_empty());
}

// --- A household, under each country's rules ---------------------------------

/// Ada and Ben, spouses, and their adult child Cy, each with an ordinary
/// account, and Ada with a TFSA. Ada and Ben are affiliated; Cy is affiliated
/// with neither.
const ADA: usize = 0;
const BEN: usize = 1;
const CY: usize = 2;
const ADA_TFSA: usize = 3;

fn household(trades: &[(Date, Trade)], close: Date) -> Run {
    let members = [MemberId::new(), MemberId::new(), MemberId::new()];
    let told = Told {
        affiliated: BTreeSet::from([(members[0], members[1])]),
        ..Told::default()
    };
    let ordinary = |owner| Opened {
        kind: AccountType::Taxable,
        owner,
    };
    run_books(
        &[
            ordinary(0),
            ordinary(1),
            ordinary(2),
            Opened {
                kind: AccountType::Tfsa,
                owner: 0,
            },
        ],
        &members,
        &told,
        trades,
        close,
        true,
    )
}

/// Ada buys 20 shares of M on January 5, 2026 for $1,300 and sells them on
/// March 2 for $800, a loss of $500; then `account` buys 20 on March 16 for
/// $800. The period ends on April 1.
fn replaced_in(account: usize) -> Vec<(Date, Trade)> {
    vec![
        (date(2026, 1, 5), acquire(ADA, "M", 20, 1_300_00)),
        (date(2026, 3, 2), sell(0, 20, 800_00)),
        (date(2026, 3, 16), acquire(account, "M", 20, 800_00)),
    ]
}

/// s. 54(a), (b), 40(2)(g)(i) and 53(1)(f): bought back by Ada and still
/// owned when the period ends, the loss is superficial on April 2 and added
/// to the substituted property's cost; settled on April 1, its last day,
/// nothing is decided yet.
#[test]
fn canada_decides_once_the_period_has_ended() {
    let run = household(&replaced_in(ADA), date(2026, 4, 2));
    assert_eq!(run.matches(CA), [(0, 1, 20, 500_00, false)]);
    assert_eq!(run.lots(ADA, CA), [None, Some((20, 1_300_00))]);
    let run = household(&replaced_in(ADA), date(2026, 4, 1));
    assert!(run.matches(CA).is_empty());
}

/// s. 54(b): sold again on April 1, the shares are not owned at the period's
/// end, and the loss is not superficial; the US has already deferred it.
#[test]
fn a_replacement_sold_before_the_period_ends() {
    let mut trades = replaced_in(ADA);
    trades.push((date(2026, 4, 1), sell(1, 20, 900_00)));
    let run = household(&trades, date(2026, 4, 2));
    assert!(run.matches(CA).is_empty());
    assert_eq!(run.matches(US), [(0, 1, 20, 500_00, false)]);
}

/// A spouse's purchase takes the loss into his cost; a child's does not, in
/// either country.
#[test]
fn whose_acquisitions_count() {
    let run = household(&replaced_in(BEN), date(2026, 4, 2));
    assert_eq!(run.lots(BEN, CA), [Some((20, 1_300_00))]);
    let run = household(&replaced_in(CY), date(2026, 4, 2));
    assert!(run.matches(CA).is_empty() && run.matches(US).is_empty());
}

/// Bought back in Ada's TFSA, Canada denies the loss and the US, which does
/// not shelter a TFSA, defers it into the TFSA's shares. A loss inside the
/// TFSA is none in Canada and deferred in the US.
#[test]
fn a_tfsa_on_each_side_of_the_border() {
    let run = household(&replaced_in(ADA_TFSA), date(2026, 4, 2));
    assert_eq!(run.report(CA), (0, 500_00));
    assert_eq!(run.report(US), (0, 0));
    assert_eq!(run.lots(ADA_TFSA, US), [Some((20, 1_300_00))]);
    let run = household(
        &[
            (date(2026, 1, 5), acquire(ADA_TFSA, "M", 20, 1_300_00)),
            (date(2026, 3, 2), sell(0, 20, 800_00)),
            (date(2026, 3, 16), acquire(ADA, "M", 20, 800_00)),
        ],
        date(2026, 4, 2),
    );
    assert!(run.matches(CA).is_empty());
    assert_eq!(run.matches(US), [(0, 1, 20, 500_00, false)]);
}

/// Fewer shares bought than sold: 5 of the 20 replace $125 of the $500, in
/// both countries.
#[test]
fn fewer_shares_bought_than_sold() {
    let run = household(
        &[
            (date(2026, 1, 5), acquire(ADA, "M", 20, 1_300_00)),
            (date(2026, 3, 2), sell(0, 20, 800_00)),
            (date(2026, 3, 16), acquire(ADA, "M", 5, 200_00)),
        ],
        date(2026, 4, 2),
    );
    assert_eq!(run.matches(CA), [(0, 1, 5, 125_00, false)]);
    assert_eq!(run.matches(US), [(0, 1, 5, 125_00, false)]);
}

/// The same owner-specific custody example checked in Register/Replacement.
/// Ada's loss consumes only part of her interest in a joint purchase. Ben's
/// basis and date are unchanged. Selling from the adjusted part creates a
/// second Ada loss even though the joint sale's aggregate gain is zero.
#[test]
fn a_joint_purchase_keeps_each_owners_replacement_basis_and_holding_start() {
    let (ada, ben) = (MemberId::new(), MemberId::new());
    let (ordinary, joint) = (AccountId::new(), AccountId::new());
    let mut run = Run {
        books: Books::default(),
        accounts: vec![ordinary, joint],
        acquisitions: vec![],
        sales: vec![],
    };
    let at = |y, m, d| Timestamp::from_date(date(y, m, d));
    let opened = at(2024, 1, 1);
    let fifty = domain::ContributionShare::new(Decimal::new(5, 1)).unwrap();
    let coowners =
        TaxAttribution::split_by_contribution(BTreeMap::from([(ada, fifty), (ben, fifty)]))
            .unwrap();
    for (account, legal_owners, tax_attribution) in [
        (
            ordinary,
            BTreeSet::from([ada]),
            TaxAttribution::SoleOwner(ada),
        ),
        (joint, BTreeSet::from([ada, ben]), coowners),
    ] {
        run.apply(&build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners,
                tax_attribution,
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: opened.date(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest(),
        ));
        run.apply(&build_account_event(
            &AccountEvent::Contributed {
                id: account,
                amount: Currency::new(Decimal::from(1_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest(),
        ));
    }
    let buy = |run: &mut Run, account, n: i64, quote: i64, when| {
        let id = LotId::new();
        run.apply(&build_trade_event(
            &TradeEvent::Buy {
                account,
                lot_id: id,
                symbol: Symbol::new("JOINT"),
                quantity: Quantity::new(Decimal::from(n)),
                unit_cost: Currency::new(Decimal::from(quote)),
                ca_cost: Currency::new(Decimal::from(n * quote)),
            },
            EventId::new(),
            when,
            ingest(),
        ));
        id
    };
    let sell = |run: &mut Run, account, lot_id, n, quote, when| {
        let id = EventId::new();
        run.apply(&build_trade_event(
            &TradeEvent::Sell {
                account,
                lot_id,
                quantity: Quantity::new(Decimal::from(n)),
                unit_proceeds: Currency::new(Decimal::from(quote)),
            },
            id,
            when,
            ingest(),
        ));
        id
    };
    let told = Told::default();
    buy(&mut run, ordinary, 2, 20, opened);
    let original = buy(&mut run, ordinary, 2, 15, at(2025, 6, 1));
    sell(&mut run, ordinary, original, 2i64, 5i64, at(2026, 6, 1));
    let replacement = buy(&mut run, joint, 8, 5, at(2026, 7, 1));
    run.settle(&told, date(2026, 7, 1), true);
    let us_parts = |run: &Run, owner, account, lot| {
        run.books
            .us_tax_lots(account, lot, owner)
            .unwrap()
            .into_iter()
            .map(|p| (p.shares / 100_000_000, p.basis, p.holding_start))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        us_parts(&run, ada, joint, replacement),
        [(2, 30_00, date(2025, 7, 1)), (2, 10_00, date(2026, 7, 1))]
    );
    assert_eq!(
        us_parts(&run, ben, joint, replacement),
        [(4, 20_00, date(2026, 7, 1))]
    );
    run.settle(&told, date(2026, 8, 1), true);
    let pools = run.books.canadian_pools();
    assert_eq!(
        pools[&(ada, "JOINT".into())].cost.amount(),
        Decimal::from(80)
    );
    assert_eq!(
        pools[&(ben, "JOINT".into())].cost.amount(),
        Decimal::from(20)
    );

    let second = sell(&mut run, joint, replacement, 4i64, 10i64, at(2026, 8, 2));
    let rows = run.books.owner_portions(second, US);
    assert_eq!(
        rows.iter()
            .find(|r| r.owner == ada)
            .map(|r| (r.basis, r.proceeds, r.holding_start)),
        Some((30_00, 20_00, date(2025, 7, 1)))
    );
    assert_eq!(
        rows.iter()
            .find(|r| r.owner == ben)
            .map(|r| (r.basis, r.proceeds, r.holding_start)),
        Some((10_00, 20_00, date(2026, 7, 1)))
    );
    let third = buy(&mut run, ordinary, 2, 15, at(2026, 8, 10));
    run.settle(&told, date(2026, 8, 10), true);
    assert_eq!(
        us_parts(&run, ada, ordinary, third),
        [(2, 40_00, date(2025, 7, 9))]
    );
    assert_eq!(
        us_parts(&run, ada, joint, replacement),
        [(2, 10_00, date(2026, 7, 1))]
    );
}

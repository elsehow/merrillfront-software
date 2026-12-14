//! Does `HoldingsProjection` turn production's events into the operations of
//! the books proved in `shared/spec`?
//!
//! The projection keeps its accounts in `books::Books`, the Rust books proved
//! in Lean to meet the specification: the holdings once, each account's cash
//! and blocks, and each owner's record of their cost in each country, the
//! US's by lot and Canada's by the fund's pool in every account it does not
//! shelter (ITA s. 47(1)), so here in all three. So the
//! arithmetic is proved. What is left is the boundary, and this test checks
//! it: that each event becomes the operations it means, that amounts convert
//! to the books' units exactly or the event is refused, and that the
//! holdings the projection reports are what the books hold.
//!
//! | Event | Proved books |
//! | --- | --- |
//! | `Opened` | `open_account`, each owner with their weight |
//! | `OpeningCash`, `Contributed` | `deposit` |
//! | `Withdrew` | `withdraw` |
//! | `Transferred` | `transfer` |
//! | `OpeningLot` | `acquire`, paying nothing, at its US basis and its Canadian cost |
//! | `OpeningLotBasis` | `rebase` of each owner's entry under the lot's key in each country (in Canada, the pool), by the cost restated less the cost stated before |
//! | `Buy` | `acquire`, paying its cost, at its cost and its Canadian cost |
//! | `Sell` | `sell` |
//!
//! Money converts to whole cents and shares to hundred-millionths of a share,
//! each a `u64`, or the event is refused: nothing is rounded in the
//! projection. Opening cash, an opening lot and restating an opening lot's
//! cost are refused once the account has had activity, and a lot id is used
//! once in an account.
//!
//! The invented accounts here are taxable and have one owner. The test drives
//! the books directly with the operations each event is to mean, and the
//! projection with the events, and compares them after every step: which
//! events are accepted, every account's cash, and every lot's shares, US
//! basis and Canadian cost, which is the lot's part of the owner's pool, and
//! the pool itself. At the end of each sequence the
//! US books must balance the way the specification's theorem `run_balances`
//! says: cash plus basis is the opening's, plus deposits, less withdrawals,
//! plus realized gains. This is a test of the boundary, not a proof of it.

use books::{Key, Part};
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Timestamp;
use events::{Actor, Projection, SystemActor};
use portfolio::{
    AccountEvent, Books, Holdings, HoldingsProjection, TradeEvent, build_account_event,
    build_trade_event, events::OpeningBasisProvenance,
};
use proptest::prelude::*;
use rust_decimal::Decimal;
use std::collections::BTreeSet;
use test_support::ymd;

const ACCOUNTS: usize = 3;

/// The US's records, then Canada's; the one owner and the one fund.
const US: usize = 0;
const CANADA: usize = 1;
const OWNER: usize = 0;
const FUND: usize = 0;
/// 1 January 2026, as the books count days.
const DAY: u64 = 739_982;

/// Hundred-millionths of a share in a share.
const SHARE: u64 = 100_000_000;

/// One event after the opening, in the books' units: amounts in cents,
/// shares in hundred-millionths of a share, prices in cents a share.
#[derive(Debug, Clone, Copy)]
enum Op {
    Deposit {
        account: usize,
        amount: u64,
    },
    Withdraw {
        account: usize,
        amount: u64,
    },
    Transfer {
        source: usize,
        target: usize,
        amount: u64,
    },
    /// Costs `shares * unit_cost / SHARE` cents, refused unless that is whole.
    Buy {
        account: usize,
        shares: u64,
        unit_cost: u64,
        ca_cost: u64,
    },
    /// Sells out of the account's lot number `lot` for
    /// `shares * unit_proceeds / SHARE` cents, refused unless that is whole.
    Sell {
        account: usize,
        lot: usize,
        shares: u64,
        unit_proceeds: u64,
    },
}

/// What the generator draws. Random amounts almost never land exactly on a
/// balance or a lot's size, which is where an off-by-one would hide, so some
/// draws are placed there on purpose: `extra` is 0 for exactly all of it and 1
/// for one unit more than there is.
#[derive(Debug, Clone, Copy)]
enum Planned {
    Exactly(Op),
    WithdrawBalance {
        account: usize,
        extra: u64,
    },
    TransferBalance {
        source: usize,
        target: usize,
        extra: u64,
    },
    /// One share, priced at the account's cash.
    BuyWithBalance {
        account: usize,
        extra: u64,
    },
    SellLot {
        account: usize,
        lot: usize,
        extra: u64,
        unit_proceeds: u64,
    },
}

impl Planned {
    /// The operation this comes to, given what the books hold now.
    fn resolve(self, us: &books::Books) -> Op {
        match self {
            Planned::Exactly(op) => op,
            Planned::WithdrawBalance { account, extra } => Op::Withdraw {
                account,
                amount: us.cash(account) + extra,
            },
            Planned::TransferBalance {
                source,
                target,
                extra,
            } => Op::Transfer {
                source,
                target,
                amount: us.cash(source) + extra,
            },
            Planned::BuyWithBalance { account, extra } => Op::Buy {
                account,
                shares: SHARE,
                unit_cost: us.cash(account) + extra,
                ca_cost: us.cash(account),
            },
            Planned::SellLot {
                account,
                lot,
                extra,
                unit_proceeds,
            } => Op::Sell {
                account,
                lot,
                shares: us.shares(account, lot) + extra,
                unit_proceeds,
            },
        }
    }
}

/// A lot held at the opening: its shares, US basis and Canadian cost, and,
/// if the opening restates its cost, the US basis and Canadian cost it is
/// restated to.
#[derive(Debug, Clone, Copy)]
struct OpeningLot {
    shares: u64,
    us_basis: u64,
    ca_cost: u64,
    restated: Option<(u64, u64)>,
}

/// What the accounts hold when a comparison starts: each account's cash in
/// cents, and its lots.
#[derive(Debug, Clone)]
struct Opening {
    cash: Vec<u64>,
    lots: Vec<Vec<OpeningLot>>,
}

impl Opening {
    fn empty() -> Self {
        Opening {
            cash: vec![0; ACCOUNTS],
            lots: vec![Vec::new(); ACCOUNTS],
        }
    }
}

fn cents(amount: u64) -> Currency<USD> {
    Currency::new(Decimal::from_i128_with_scale(i128::from(amount), 2))
}

fn cad_cents(amount: u64) -> Currency<CAD> {
    Currency::new(cents(amount).amount())
}

fn shares(units: u64) -> Quantity<Share> {
    Quantity::new(Decimal::from_i128_with_scale(i128::from(units), 8))
}

/// `shares * price / SHARE` cents, if that is a whole number of cents.
fn exact_total(shares: u64, price: u64) -> Option<u64> {
    let product = u128::from(shares) * u128::from(price);
    (product % u128::from(SHARE) == 0)
        .then(|| u64::try_from(product / u128::from(SHARE)).ok())
        .flatten()
}

/// The books, driven directly with the operations each event is to mean.
struct Proved {
    books: books::Books,
}

impl Proved {
    /// The books holding the opening, built from books with no accounts:
    /// open each account, taxable and the one owner's, so pooled in Canada,
    /// deposit its cash, acquire each lot paying nothing at its US basis and
    /// Canadian cost, and restate a restated lot's cost.
    fn open(opening: &Opening) -> Self {
        let mut books = books::Books::new(2);
        for (&cash, lots) in opening.cash.iter().zip(&opening.lots) {
            let account = books.open_account(
                vec![false, true],
                vec![Part {
                    person: OWNER,
                    shares: 1,
                }],
            );
            books.deposit(account, cash);
            for lot in lots {
                assert!(books.acquire(
                    account,
                    FUND,
                    DAY,
                    lot.shares,
                    0,
                    &vec![lot.us_basis, lot.ca_cost]
                ));
            }
            for (slot, lot) in lots.iter().enumerate() {
                if let Some((us_basis, ca_cost)) = lot.restated {
                    Proved::restate(
                        &mut books,
                        US,
                        Key::Lot(account, slot),
                        lot.us_basis,
                        us_basis,
                    );
                    Proved::restate(&mut books, CANADA, Key::Pool(FUND), lot.ca_cost, ca_cost);
                }
            }
        }
        Proved { books }
    }

    /// Restate a lot's cost from `stated` to `restated`: the owner's entry
    /// under its key given its cost less the one, plus the other.
    fn restate(books: &mut books::Books, country: usize, key: Key, stated: u64, restated: u64) {
        let (shares, cost) = books.entry(country, OWNER, key);
        assert!(
            books
                .rebase(country, OWNER, key, shares, cost - stated + restated)
                .is_some()
        );
    }

    /// Apply the operation the event means. `None` if it is refused, which
    /// leaves the books as they were; otherwise, for a sale, the US basis of
    /// the shares sold.
    fn apply(&mut self, op: Op) -> Option<Option<u64>> {
        match op {
            Op::Deposit { account, amount } => {
                self.books.deposit(account, amount);
                Some(None)
            }
            Op::Withdraw { account, amount } => {
                self.books.withdraw(account, amount).then_some(None)
            }
            Op::Transfer {
                source,
                target,
                amount,
            } => self.books.transfer(source, target, amount).then_some(None),
            Op::Buy {
                account,
                shares,
                unit_cost,
                ca_cost,
            } => {
                let cost = exact_total(shares, unit_cost)?;
                self.books
                    .acquire(account, FUND, DAY, shares, cost, &vec![cost, ca_cost])
                    .then_some(None)
            }
            Op::Sell {
                account,
                lot,
                shares,
                unit_proceeds,
            } => {
                let proceeds = exact_total(shares, unit_proceeds)?;
                let sold = self.books.sell(account, lot, shares, proceeds)?;
                Some(Some(sold.costs[US].iter().map(|part| part.shares).sum()))
            }
        }
    }
}

/// The projection's side: its state, and the ids that stand for the
/// books' account numbers and slots.
struct Production {
    books: Books,
    accounts: Vec<AccountId>,
    lots: Vec<Vec<LotId>>,
}

impl Production {
    fn holdings(&self) -> Holdings {
        self.books.holdings()
    }

    fn new() -> Self {
        let owner = MemberId::new();
        let accounts: Vec<AccountId> = (0..ACCOUNTS).map(|_| AccountId::new()).collect();
        let mut production = Production {
            books: Books::default(),
            accounts: accounts.clone(),
            lots: vec![Vec::new(); ACCOUNTS],
        };
        for id in accounts {
            let opened = production.account_event(&AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: ymd(2026, 1, 1),
                currency: CurrencyFacet::Usd,
            });
            assert!(opened, "opening an invented account");
        }
        production
    }

    /// Open the accounts and seed them with what the opening holds, as
    /// opening events: its cash, its lots each quoted at a price that has
    /// nothing to do with its basis, and the restatements.
    fn open(opening: &Opening) -> Self {
        let mut production = Production::new();
        for (account, &cash) in opening.cash.iter().enumerate() {
            assert!(production.account_event(&AccountEvent::OpeningCash {
                id: production.accounts[account],
                amount: cents(cash),
            }));
        }
        for (account, lots) in opening.lots.iter().enumerate() {
            for lot in lots {
                let lot_id = LotId::new();
                assert!(production.opening_lot(account, lot_id, lot));
                production.lots[account].push(lot_id);
            }
            for (slot, lot) in lots.iter().enumerate() {
                if let Some((us_basis, ca_cost)) = lot.restated {
                    assert!(production.restate(account, slot, us_basis, ca_cost));
                }
            }
        }
        production
    }

    fn opening_lot(&mut self, account: usize, lot_id: LotId, lot: &OpeningLot) -> bool {
        self.trade_event(&TradeEvent::OpeningLot {
            account: self.accounts[account],
            symbol: Symbol::new("FUND"),
            lot_id,
            quantity: shares(lot.shares),
            us_basis: cents(lot.us_basis),
            ca_cost: cad_cents(lot.ca_cost),
            market_unit_price: cents(2 * lot.us_basis + 1),
        })
    }

    fn restate(&mut self, account: usize, slot: usize, us_basis: u64, ca_cost: u64) -> bool {
        self.trade_event(&TradeEvent::OpeningLotBasis {
            account: self.accounts[account],
            lot_id: self.lots[account][slot],
            us_basis: cents(us_basis),
            ca_cost: cad_cents(ca_cost),
            market_unit_price: cents(7),
            provenance: OpeningBasisProvenance("invented restatement".into()),
        })
    }

    fn account_event(&mut self, event: &AccountEvent) -> bool {
        let envelope = build_account_event(event, EventId::new(), now(), actor());
        HoldingsProjection.apply(&mut self.books, &envelope).is_ok()
    }

    fn trade_event(&mut self, event: &TradeEvent) -> bool {
        let envelope = build_trade_event(event, EventId::new(), now(), actor());
        HoldingsProjection.apply(&mut self.books, &envelope).is_ok()
    }

    /// Apply the operation as the event that means it. `true` if the
    /// projection accepted it.
    fn apply(&mut self, op: Op) -> bool {
        match op {
            Op::Deposit { account, amount } => self.account_event(&AccountEvent::Contributed {
                id: self.accounts[account],
                amount: cents(amount),
                source: None,
            }),
            Op::Withdraw { account, amount } => self.account_event(&AccountEvent::Withdrew {
                id: self.accounts[account],
                amount: cents(amount),
                target: None,
            }),
            Op::Transfer {
                source,
                target,
                amount,
            } => self.account_event(&AccountEvent::Transferred {
                from: self.accounts[source],
                to: self.accounts[target],
                amount: cents(amount),
            }),
            Op::Buy {
                account,
                shares: units,
                unit_cost,
                ca_cost,
            } => {
                let lot_id = LotId::new();
                let accepted = self.trade_event(&TradeEvent::Buy {
                    account: self.accounts[account],
                    symbol: Symbol::new("FUND"),
                    lot_id,
                    quantity: shares(units),
                    unit_cost: cents(unit_cost),
                    ca_cost: cad_cents(ca_cost),
                });
                if accepted {
                    self.lots[account].push(lot_id);
                }
                accepted
            }
            Op::Sell {
                account,
                lot,
                shares: units,
                unit_proceeds,
            } => {
                // A lot number nobody has made yet is a lot id nobody has used.
                let lot_id = self.lots[account]
                    .get(lot)
                    .copied()
                    .unwrap_or_else(LotId::new);
                self.trade_event(&TradeEvent::Sell {
                    account: self.accounts[account],
                    lot_id,
                    quantity: shares(units),
                    unit_proceeds: cents(unit_proceeds),
                })
            }
        }
    }
}

fn now() -> Timestamp {
    Timestamp::from_date(ymd(2026, 1, 2))
}

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Each lot's part of the owner's Canadian pool, by account and slot: the
/// pool's cost divided among the lots that hold its shares by their shares,
/// in the order of the accounts and then of their slots, the rounding carried
/// from one lot to the next.
fn pool_parts(books: &books::Books) -> Vec<Vec<u64>> {
    let mut held = Vec::new();
    for account in 0..ACCOUNTS {
        for slot in 0..books.slots(account) {
            held.push(Part {
                person: held.len(),
                shares: books.shares(account, slot),
            });
        }
    }
    let (_, cost) = books.entry(CANADA, OWNER, Key::Pool(FUND));
    let mut parts = if held.iter().any(|lot| lot.shares > 0) {
        books::divide(&held, cost).into_iter()
    } else {
        Vec::new().into_iter()
    };
    (0..ACCOUNTS)
        .map(|account| {
            (0..books.slots(account))
                .map(|_| parts.next().map_or(0, |part| part.shares))
                .collect()
        })
        .collect()
}

/// Every account's cash, and every lot's shares, US basis and Canadian cost,
/// are what the books hold, and so is the owner's Canadian pool.
fn same_holdings(proved: &Proved, production: &Production) -> Result<(), String> {
    let holdings = production.holdings();
    let parts = pool_parts(&proved.books);
    let (pooled, pool_cost) = proved.books.entry(CANADA, OWNER, Key::Pool(FUND));
    let pools = production.books.canadian_pools();
    let expected: Vec<_> = (pooled > 0)
        .then(|| (shares(pooled), cad_cents(pool_cost)))
        .into_iter()
        .collect();
    let reported: Vec<_> = pools
        .values()
        .map(|pool| (pool.shares, pool.cost))
        .collect();
    if reported != expected {
        return Err(format!(
            "the owner's pool is {expected:?} in the books, {reported:?} in the projection"
        ));
    }
    for (account, id) in production.accounts.iter().enumerate() {
        let held = &holdings.per_account[id];
        if held.cash != cents(proved.books.cash(account)) {
            return Err(format!(
                "account {account}: cash is {} cents in the books, {:?} in the projection",
                proved.books.cash(account),
                held.cash
            ));
        }
        if proved.books.slots(account) != held.lots.len() {
            return Err(format!(
                "account {account}: {} slots in the books, {} lots in the projection",
                proved.books.slots(account),
                held.lots.len()
            ));
        }
        for (slot, lot) in held.lots.iter().enumerate() {
            // A lot all sold stays, with no shares and no basis.
            let expected = (
                shares(proved.books.shares(account, slot)),
                cents(proved.books.entry(US, OWNER, Key::Lot(account, slot)).1),
                cad_cents(parts[account][slot]),
            );
            if (lot.quantity, lot.us_basis, lot.ca_cost) != expected {
                return Err(format!(
                    "account {account}, slot {slot}: {expected:?} in the books, {:?} in the \
                     projection",
                    (lot.quantity, lot.us_basis, lot.ca_cost)
                ));
            }
        }
    }
    Ok(())
}

/// Cash plus US basis across the projection's accounts.
fn books(production: &Production) -> Currency<USD> {
    production
        .holdings()
        .per_account
        .values()
        .fold(Currency::zero(), |total, held| {
            held.lots
                .iter()
                .fold(total + held.cash, |total, lot| total + lot.us_basis)
        })
}

/// The books and the projection, side by side, and what the operations
/// both accepted brought in, sent out and realized.
struct Both {
    proved: Proved,
    production: Production,
    deposited: Currency<USD>,
    withdrawn: Currency<USD>,
    realized: Currency<USD>,
}

impl Both {
    fn new() -> Self {
        Both::open(&Opening::empty())
    }

    fn open(opening: &Opening) -> Self {
        Both {
            proved: Proved::open(opening),
            production: Production::open(opening),
            deposited: Currency::zero(),
            withdrawn: Currency::zero(),
            realized: Currency::zero(),
        }
    }

    /// Apply the operation to both. They must accept or refuse together, a
    /// sale must take the same basis out of the projection's lot as the
    /// books report, and the holdings must match afterwards. `true` if both
    /// accepted it.
    fn step(&mut self, op: Op) -> Result<bool, String> {
        // The US basis of the lot a sale names, before and after it.
        let lot_basis = |production: &Production| match op {
            Op::Sell { account, lot, .. } => production.lots[account].get(lot).map(|id| {
                let holdings = production.holdings();
                let held = &holdings.per_account[&production.accounts[account]];
                held.lots
                    .iter()
                    .find(|l| l.id == *id)
                    .expect("a lot it made")
                    .us_basis
            }),
            _ => None,
        };
        let before = lot_basis(&self.production);
        let result = self.proved.apply(op);
        let accepted = self.production.apply(op);
        let sold = before.zip(lot_basis(&self.production)).map(|(b, a)| b - a);
        if result.is_some() != accepted {
            return Err(format!(
                "the books {} and the projection {}",
                if result.is_some() {
                    "accepts"
                } else {
                    "refuses"
                },
                if accepted { "accepts" } else { "refuses" },
            ));
        }
        if let Some(reported) = result {
            if let (Some(reported), Some(sold)) = (reported, sold) {
                if cents(reported) != sold {
                    return Err(format!(
                        "the sale's basis is {reported} cents in the books, {sold:?} in the \
                         projection"
                    ));
                }
            }
            match op {
                Op::Deposit { amount, .. } => self.deposited = self.deposited + cents(amount),
                Op::Withdraw { amount, .. } => self.withdrawn = self.withdrawn + cents(amount),
                Op::Sell {
                    shares,
                    unit_proceeds,
                    ..
                } => {
                    let proceeds = exact_total(shares, unit_proceeds).expect("an accepted sale");
                    let basis = sold.expect("an accepted sale names a lot");
                    self.realized = self.realized + cents(proceeds) - basis;
                }
                Op::Transfer { .. } | Op::Buy { .. } => {}
            }
        }
        same_holdings(&self.proved, &self.production).map(|()| accepted)
    }
}

/// Run the plan through both from the opening, compare after each operation,
/// and check that the projection's books balance at the end.
fn run(opening: &Opening, plan: &[Planned]) -> Result<(), String> {
    let mut both = Both::open(opening);
    same_holdings(&both.proved, &both.production)?;
    let opened = books(&both.production);
    for (step, planned) in plan.iter().enumerate() {
        let op = planned.resolve(&both.proved.books);
        both.step(op)
            .map_err(|why| format!("step {step}, {op:?}: {why}"))?;
    }
    let expected = opened + both.deposited - both.withdrawn + both.realized;
    if books(&both.production) != expected {
        return Err(format!(
            "cash plus basis is {:?}, but the opening, deposits, withdrawals and realized \
             gains come to {expected:?}",
            books(&both.production)
        ));
    }
    Ok(())
}

/// After `setup`, both the books and the projection refuse `op`, and
/// refusing it changes nothing.
fn refused_by_both(setup: &[Op], op: Op) {
    let mut both = Both::new();
    for &earlier in setup {
        assert!(both.step(earlier).expect("the setup agrees"));
    }
    let before = both.production.holdings();
    let accepted = both.step(op).expect("the two agree");
    assert!(!accepted, "both refuse");
    assert_eq!(both.production.holdings(), before);
}

fn lot(shares: u64, us_basis: u64, ca_cost: u64) -> OpeningLot {
    OpeningLot {
        shares,
        us_basis,
        ca_cost,
        restated: None,
    }
}

/// One hand-written sequence that takes every path at least once, so the
/// comparison is known to have covered them whatever the generator draws.
#[test]
fn a_worked_sequence_agrees() {
    let ops = [
        Op::Deposit {
            account: 0,
            amount: 500_000,
        },
        Op::Withdraw {
            account: 0,
            amount: 500_001,
        }, // refused: not that much cash
        Op::Transfer {
            source: 0,
            target: 1,
            amount: 300_000,
        },
        Op::Transfer {
            source: 2,
            target: 0,
            amount: 1,
        }, // refused: account 2 is empty
        Op::Withdraw {
            account: 0,
            amount: 40_000,
        },
        Op::Withdraw {
            account: 0,
            amount: 160_000,
        }, // all that is left
        Op::Buy {
            account: 1,
            shares: 30 * SHARE,
            unit_cost: 3_333,
            ca_cost: 136_973,
        },
        Op::Buy {
            account: 1,
            shares: 20 * SHARE,
            unit_cost: 4_500,
            ca_cost: 123_288,
        },
        Op::Buy {
            account: 1,
            shares: SHARE / 3,
            unit_cost: 4_500,
            ca_cost: 2_055,
        }, // refused: a third of a share at $45 is not whole cents
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 31 * SHARE,
            unit_proceeds: 4_000,
        }, // refused: too many
        Op::Sell {
            account: 1,
            lot: 2,
            shares: SHARE,
            unit_proceeds: 4_000,
        }, // refused: no such lot
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 7 * SHARE,
            unit_proceeds: 4_000,
        }, // part of a lot: its basis share rounds down in both
        Op::Sell {
            account: 1,
            lot: 0,
            shares: SHARE / 4,
            unit_proceeds: 4_002,
        }, // refused: a quarter share at $40.02 is not whole cents
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 23 * SHARE,
            unit_proceeds: 2_000,
        }, // the rest of it
        Op::Sell {
            account: 1,
            lot: 0,
            shares: SHARE,
            unit_proceeds: 2_000,
        }, // refused: sold out
        Op::Sell {
            account: 1,
            lot: 1,
            shares: 20 * SHARE,
            unit_proceeds: 5_000,
        },
        Op::Transfer {
            source: 1,
            target: 2,
            amount: 284_011,
        }, // refused: one cent short
        Op::Transfer {
            source: 1,
            target: 2,
            amount: 284_010,
        }, // all of it
    ];
    run(&Opening::empty(), &ops.map(Planned::Exactly)).expect("the two agree");
}

/// The same kind of sequence, starting from accounts that already hold cash
/// and lots, some of them in fractions of a share and one with its cost
/// restated. Selling an opening lot realizes its gain against the basis it
/// opened with, and the opening itself is never counted as a deposit.
#[test]
fn a_worked_sequence_from_an_opening_agrees() {
    let opening = Opening {
        cash: vec![100_000, 50_000, 0],
        lots: vec![
            vec![],
            vec![
                OpeningLot {
                    restated: Some((60_100, 82_330)),
                    ..lot(10 * SHARE, 60_000, 82_192)
                },
                lot(5 * SHARE + 1, 1, 1),
            ],
            vec![lot(3 * SHARE / 2, 0, 0)],
        ],
    };
    let ops = [
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 11 * SHARE,
            unit_proceeds: 9_000,
        }, // refused: the opening lot has 10
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 10 * SHARE,
            unit_proceeds: 9_000,
        }, // all of an opening lot, at a gain over its restated basis
        Op::Sell {
            account: 2,
            lot: 0,
            shares: 3 * SHARE / 2,
            unit_proceeds: 100,
        }, // a lot with no basis, in a share and a half
        Op::Buy {
            account: 1,
            shares: 30 * SHARE,
            unit_cost: 4_000,
            ca_cost: 164_384,
        },
        Op::Sell {
            account: 1,
            lot: 2,
            shares: 7 * SHARE,
            unit_proceeds: 3_000,
        }, // part of a purchase, at a loss
        Op::Sell {
            account: 1,
            lot: 1,
            shares: 1,
            unit_proceeds: 0,
        }, // a hundred-millionth of a share, for nothing
        Op::Withdraw {
            account: 0,
            amount: 100_001,
        }, // refused: the opening cash is all there is
        Op::Transfer {
            source: 0,
            target: 2,
            amount: 100_000,
        },
        Op::Withdraw {
            account: 2,
            amount: 100_150,
        },
    ];
    run(&opening, &ops.map(Planned::Exactly)).expect("the two agree");
}

/// An opening lot is held, not bought: it moves no cash, and the account is
/// worth its cash plus the lot at its quote, whatever the basis. Each
/// jurisdiction keeps its own basis for it.
#[test]
fn an_opening_lot_moves_no_cash_and_keeps_each_basis() {
    let opening = Opening {
        cash: vec![0, 2_500, 0],
        lots: vec![vec![], vec![lot(4 * SHARE, 4_000, 5_479)], vec![]],
    };
    let production = Production::open(&opening);
    let holdings = production.holdings();
    let held = &holdings.per_account[&production.accounts[1]];
    assert_eq!(held.cash, cents(2_500));
    assert_eq!(held.lots[0].us_basis, cents(4_000));
    assert_eq!(held.lots[0].ca_cost, cad_cents(5_479));
    assert_eq!(held.value(), cents(2_500 + 4 * 8_001));
}

/// A lot all sold keeps its place, with no shares and no basis in either
/// jurisdiction, and the lots after it keep theirs. In Canada the two lots
/// are one pool of 3 shares at $4.20 (s. 47(1)): the sale takes 2 of them at
/// the average, $2.80, and the share left costs $1.40, not the $0.09 its lot
/// was acquired at.
#[test]
fn a_sold_out_lot_stays_with_no_shares_and_no_basis() {
    let opening = Opening {
        cash: vec![0; ACCOUNTS],
        lots: vec![
            vec![lot(2 * SHARE, 300, 411), lot(SHARE, 7, 9)],
            vec![],
            vec![],
        ],
    };
    let mut both = Both::open(&opening);
    assert!(
        both.step(Op::Sell {
            account: 0,
            lot: 0,
            shares: 2 * SHARE,
            unit_proceeds: 250,
        })
        .unwrap()
    );
    let holdings = both.production.holdings();
    let lots = &holdings.per_account[&both.production.accounts[0]].lots;
    assert_eq!(lots.len(), 2);
    assert_eq!(lots[0].id, both.production.lots[0][0]);
    assert_eq!(
        (lots[0].quantity, lots[0].us_basis, lots[0].ca_cost),
        (shares(0), cents(0), cad_cents(0))
    );
    assert_eq!(
        (lots[1].quantity, lots[1].us_basis, lots[1].ca_cost),
        (shares(SHARE), cents(7), cad_cents(140))
    );
}

/// An opening is what an account held before anything happened to it. Once
/// cash has moved, or shares been bought or sold, in an account, opening cash,
/// opening lots and restating an opening lot's cost are refused there, but
/// still accepted in another account. Except after a sale: it took its part
/// of the owner's Canadian pool at the cost then stated, so restating any
/// lot in that pool is refused, in every account.
#[test]
fn an_opening_is_refused_once_an_account_has_had_activity() {
    let activity = [
        Op::Deposit {
            account: 0,
            amount: 1_000,
        },
        Op::Withdraw {
            account: 0,
            amount: 0,
        },
        Op::Transfer {
            source: 1,
            target: 0,
            amount: 0,
        },
        Op::Buy {
            account: 0,
            shares: SHARE,
            unit_cost: 0,
            ca_cost: 0,
        },
        Op::Sell {
            account: 0,
            lot: 0,
            shares: SHARE,
            unit_proceeds: 100,
        },
    ];
    for op in activity {
        let mut production = Production::open(&Opening {
            cash: vec![0, 500, 0],
            lots: vec![
                vec![lot(2 * SHARE, 100, 137)],
                vec![],
                vec![lot(SHARE, 1, 1)],
            ],
        });
        assert!(production.apply(op), "{op:?} is accepted");
        let id = production.accounts[0];
        let before = production.holdings();
        assert!(!production.account_event(&AccountEvent::OpeningCash {
            id,
            amount: cents(100),
        }));
        assert!(!production.opening_lot(0, LotId::new(), &lot(SHARE, 100, 137)));
        assert!(!production.restate(0, 0, 200, 274));
        assert_eq!(production.holdings(), before);
        assert!(production.account_event(&AccountEvent::OpeningCash {
            id: production.accounts[2],
            amount: cents(100),
        }));
        let sold = matches!(op, Op::Sell { .. });
        assert_eq!(production.restate(2, 0, 2, 3), !sold);
    }
}

/// A lot id is used once in an account: an opening lot or a purchase that
/// reuses one is refused there, and changes nothing. Another account may use
/// it.
#[test]
fn a_lot_id_is_used_once_in_an_account() {
    let mut production = Production::open(&Opening {
        cash: vec![10_000, 0, 0],
        lots: vec![vec![lot(SHARE, 100, 137)], vec![], vec![]],
    });
    let used = production.lots[0][0];
    let before = production.holdings();
    assert!(!production.opening_lot(0, used, &lot(SHARE, 5, 7)));
    assert!(!production.trade_event(&TradeEvent::Buy {
        account: production.accounts[0],
        symbol: Symbol::new("FUND"),
        lot_id: used,
        quantity: shares(SHARE),
        unit_cost: cents(100),
        ca_cost: cad_cents(137),
    }));
    assert_eq!(production.holdings(), before);
    assert!(production.opening_lot(1, used, &lot(SHARE, 5, 7)));
}

#[test]
fn a_purchase_of_no_shares_is_refused() {
    refused_by_both(
        &[Op::Deposit {
            account: 0,
            amount: 1_000,
        }],
        Op::Buy {
            account: 0,
            shares: 0,
            unit_cost: 500,
            ca_cost: 0,
        },
    );
}

#[test]
fn a_purchase_the_account_cannot_pay_for_is_refused() {
    refused_by_both(
        &[Op::Deposit {
            account: 0,
            amount: 1_000,
        }],
        Op::Buy {
            account: 0,
            shares: 3 * SHARE,
            unit_cost: 500,
            ca_cost: 2_055,
        },
    );
}

#[test]
fn a_sale_of_no_shares_is_refused() {
    refused_by_both(
        &[
            Op::Deposit {
                account: 0,
                amount: 1_000,
            },
            Op::Buy {
                account: 0,
                shares: 2 * SHARE,
                unit_cost: 500,
                ca_cost: 1_370,
            },
        ],
        Op::Sell {
            account: 0,
            lot: 0,
            shares: 0,
            unit_proceeds: 700,
        },
    );
}

/// The books' amounts cannot be negative, so the projection refuses
/// negative ones when it converts them: each would otherwise make cash or
/// shares out of nothing.
#[test]
fn negative_amounts_are_refused() {
    let mut production = Production::new();
    let id = production.accounts[0];
    let other = production.accounts[1];
    let minus = |cents: i64| Currency::new(Decimal::new(cents, 2));
    assert!(production.apply(Op::Deposit {
        account: 0,
        amount: 2_000
    }));
    assert!(production.apply(Op::Buy {
        account: 0,
        shares: 2 * SHARE,
        unit_cost: 500,
        ca_cost: 1_370,
    }));
    let lot_id = production.lots[0][0];
    let before = production.holdings();

    assert!(!production.account_event(&AccountEvent::Contributed {
        id,
        amount: minus(-1_000),
        source: None,
    }));
    assert!(!production.account_event(&AccountEvent::OpeningCash {
        id: production.accounts[2],
        amount: minus(-1_000),
    }));
    assert!(!production.account_event(&AccountEvent::Withdrew {
        id,
        amount: minus(-1_000),
        target: None,
    }));
    assert!(!production.account_event(&AccountEvent::Transferred {
        from: id,
        to: other,
        amount: minus(-1_000),
    }));
    for (quantity, unit_cost, ca_cost) in [
        (-3, minus(100), minus(0)),
        (3, minus(-100), minus(0)),
        (3, minus(100), minus(-1)),
    ] {
        assert!(!production.trade_event(&TradeEvent::Buy {
            account: id,
            symbol: Symbol::new("FUND"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(quantity)),
            unit_cost,
            ca_cost: Currency::new(ca_cost.amount()),
        }));
    }
    for (quantity, unit_proceeds) in [(-1, minus(100)), (1, minus(-100))] {
        assert!(!production.trade_event(&TradeEvent::Sell {
            account: id,
            lot_id,
            quantity: Quantity::new(Decimal::from(quantity)),
            unit_proceeds,
        }));
    }
    for (quantity, us_basis, ca_cost, market_unit_price) in [
        (-3, minus(100), minus(100), minus(100)),
        (0, minus(100), minus(100), minus(100)),
        (3, minus(-100), minus(100), minus(100)),
        (3, minus(100), minus(-100), minus(100)),
        (3, minus(100), minus(100), minus(-100)),
    ] {
        // In an account with no activity, so only the amounts are at fault.
        assert!(!production.trade_event(&TradeEvent::OpeningLot {
            account: production.accounts[2],
            symbol: Symbol::new("FUND"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(quantity)),
            us_basis,
            ca_cost: Currency::new(ca_cost.amount()),
            market_unit_price,
        }));
    }
    assert_eq!(production.holdings(), before);
}

/// Nothing is rounded in the projection. An amount finer than a cent, or a
/// quantity finer than a hundred-millionth of a share, is refused, as is a
/// purchase or sale whose total is not whole cents; values are rounded where
/// they are created.
#[test]
fn amounts_finer_than_the_books_count_are_refused() {
    let mut production = Production::new();
    let id = production.accounts[0];
    let fine = |amount: &str| Currency::<USD>::new(amount.parse().unwrap());
    assert!(production.apply(Op::Deposit {
        account: 0,
        amount: 2_000
    }));
    assert!(production.apply(Op::Buy {
        account: 0,
        shares: 2 * SHARE,
        unit_cost: 500,
        ca_cost: 1_370,
    }));
    let lot_id = production.lots[0][0];
    let before = production.holdings();

    for amount in ["0.001", "10.005"] {
        assert!(!production.account_event(&AccountEvent::Contributed {
            id,
            amount: fine(amount),
            source: None,
        }));
        assert!(!production.account_event(&AccountEvent::Withdrew {
            id,
            amount: fine(amount),
            target: None,
        }));
        assert!(!production.account_event(&AccountEvent::OpeningCash {
            id: production.accounts[2],
            amount: fine(amount),
        }));
    }
    let lots = [
        ("1.000000001", "1", "1"),
        ("1", "0.001", "1"),
        ("1", "1", "0.001"),
    ];
    for (quantity, us_basis, ca_cost) in lots {
        assert!(!production.trade_event(&TradeEvent::OpeningLot {
            account: production.accounts[2],
            symbol: Symbol::new("FUND"),
            lot_id: LotId::new(),
            quantity: Quantity::new(quantity.parse().unwrap()),
            us_basis: fine(us_basis),
            ca_cost: Currency::new(ca_cost.parse().unwrap()),
            market_unit_price: fine("1"),
        }));
    }
    // A third of a share at $1.00, and a share at $1.005.
    for (quantity, unit_cost) in [("0.33333333", "1"), ("1", "1.005")] {
        assert!(!production.trade_event(&TradeEvent::Buy {
            account: id,
            symbol: Symbol::new("FUND"),
            lot_id: LotId::new(),
            quantity: Quantity::new(quantity.parse().unwrap()),
            unit_cost: fine(unit_cost),
            ca_cost: Currency::zero(),
        }));
    }
    for (quantity, unit_proceeds) in [("0.5", "0.01"), ("0.000000001", "0")] {
        assert!(!production.trade_event(&TradeEvent::Sell {
            account: id,
            lot_id,
            quantity: Quantity::new(quantity.parse().unwrap()),
            unit_proceeds: fine(unit_proceeds),
        }));
    }
    assert_eq!(production.holdings(), before);
}

/// The proof of a deposit, a transfer and a sale holds while the account's
/// cash stays within a `u64` of cents. The projection checks that before it
/// calls the books, and refuses what would go past them, rather than let the
/// books panic. It refuses an amount or a quantity no `u64` holds too.
#[test]
fn amounts_past_what_the_books_hold_are_refused() {
    let mut production = Production::new();
    let most = Currency::<USD>::new(Decimal::from_i128_with_scale(i128::from(u64::MAX), 2));
    // Account 0 holds all the cents a `u64` does, and a share.
    assert!(production.account_event(&AccountEvent::OpeningCash {
        id: production.accounts[0],
        amount: most,
    }));
    let share = LotId::new();
    assert!(production.opening_lot(0, share, &lot(SHARE, 0, 0)));
    production.lots[0].push(share);
    assert!(production.apply(Op::Deposit {
        account: 1,
        amount: 1,
    }));
    let before = production.holdings();
    // A cent more, deposited, transferred in or from a sale, would not fit.
    assert!(!production.apply(Op::Deposit {
        account: 0,
        amount: 1,
    }));
    assert!(!production.apply(Op::Transfer {
        source: 1,
        target: 0,
        amount: 1,
    }));
    assert!(!production.apply(Op::Sell {
        account: 0,
        lot: 0,
        shares: SHARE,
        unit_proceeds: 1,
    }));
    // Nor does a cent more than a `u64` holds, or a quantity past it.
    assert!(!production.account_event(&AccountEvent::Contributed {
        id: production.accounts[2],
        amount: most + cents(1),
        source: None,
    }));
    assert!(!production.trade_event(&TradeEvent::OpeningLot {
        account: production.accounts[2],
        symbol: Symbol::new("FUND"),
        lot_id: LotId::new(),
        quantity: Quantity::new(Decimal::from(u64::MAX)),
        us_basis: cents(0),
        ca_cost: Currency::zero(),
        market_unit_price: cents(0),
    }));
    assert_eq!(production.holdings(), before);
}

fn account() -> impl Strategy<Value = usize> {
    0..ACCOUNTS
}

/// Whole shares most of the time, and sometimes a fraction of one, so that
/// some purchases and sales come to a total in whole cents and some do not.
fn some_shares() -> impl Strategy<Value = u64> {
    prop_oneof![
        3 => (0..40u64).prop_map(|n| n * SHARE),
        1 => 0..40 * SHARE,
    ]
}

/// Small enough that nothing can approach `u64::MAX` cents, which the proof
/// about the books requires, and that cash, purchases and sales are refused
/// often as well as accepted often.
fn op() -> impl Strategy<Value = Op> {
    prop_oneof![
        3 => (account(), 0..2_000_000u64).prop_map(|(account, amount)| Op::Deposit { account, amount }),
        2 => (account(), 0..500_000u64).prop_map(|(account, amount)| Op::Withdraw { account, amount }),
        2 => (account(), account(), 0..500_000u64)
            .prop_map(|(source, target, amount)| Op::Transfer { source, target, amount }),
        4 => (account(), some_shares(), 0..5_000u64, 0..300_000u64).prop_map(
            |(account, shares, unit_cost, ca_cost)| Op::Buy { account, shares, unit_cost, ca_cost }
        ),
        6 => (account(), 0..4usize, some_shares(), 0..5_000u64).prop_map(
            |(account, lot, shares, unit_proceeds)| Op::Sell { account, lot, shares, unit_proceeds }
        ),
    ]
}

/// Accounts that start with some cash and up to three lots each, or nothing.
/// Some lots' costs are restated at the opening.
fn opening() -> impl Strategy<Value = Opening> {
    let restated = prop::option::of((0..300_000u64, 0..400_000u64));
    let lots = prop::collection::vec(
        (1..40 * SHARE, 0..300_000u64, 0..400_000u64, restated),
        0..3,
    )
    .prop_map(|lots| {
        lots.into_iter()
            .map(|(shares, us_basis, ca_cost, restated)| OpeningLot {
                shares,
                us_basis,
                ca_cost,
                restated,
            })
            .collect::<Vec<_>>()
    });
    (
        prop::collection::vec(0..2_000_000u64, ACCOUNTS),
        prop::collection::vec(lots, ACCOUNTS),
    )
        .prop_map(|(cash, lots)| Opening { cash, lots })
}

fn planned() -> impl Strategy<Value = Planned> {
    prop_oneof![
        12 => op().prop_map(Planned::Exactly),
        1 => (account(), 0..2u64)
            .prop_map(|(account, extra)| Planned::WithdrawBalance { account, extra }),
        1 => (account(), account(), 0..2u64)
            .prop_map(|(source, target, extra)| Planned::TransferBalance { source, target, extra }),
        1 => (account(), 0..2u64)
            .prop_map(|(account, extra)| Planned::BuyWithBalance { account, extra }),
        2 => (account(), 0..4usize, 0..2u64, 0..5_000u64).prop_map(
            |(account, lot, extra, unit_proceeds)| Planned::SellLot { account, lot, extra, unit_proceeds }
        ),
    ]
}

proptest! {
    // Failures print their own minimal case; keep no regression file.
    #![proptest_config(ProptestConfig {
        cases: 256,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn projection_means_the_proved_operations(plan in prop::collection::vec(planned(), 0..60)) {
        if let Err(disagreement) = run(&Opening::empty(), &plan) {
            prop_assert!(false, "{disagreement}");
        }
    }

    #[test]
    fn projection_means_the_proved_operations_from_an_opening(
        opening in opening(),
        plan in prop::collection::vec(planned(), 0..60),
    ) {
        if let Err(disagreement) = run(&opening, &plan) {
            prop_assert!(false, "{disagreement}");
        }
    }
}

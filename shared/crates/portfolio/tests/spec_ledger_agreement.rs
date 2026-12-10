//! Does `HoldingsProjection` agree with the ledger proved in `shared/spec`?
//!
//! `shared/spec/rust` is a small ledger proved, in Lean, to conserve cash,
//! shares and basis and to refuse an operation exactly when the cash or the
//! shares are not there. This test feeds the same invented operations to that
//! ledger and to the projection and compares them after every step: which
//! operations each accepts, every account's cash, and every lot's shares and
//! basis.
//!
//! Agreement here is evidence, not proof: it covers the generated sequences
//! and nothing else. The specification works in whole cents and whole shares
//! and gives a lot one total basis. The projection works in decimals and
//! gives a lot a basis per share. So every amount generated is a whole number
//! of cents and every purchase costs a whole number of cents per share, where
//! the two models can be compared exactly.
//!
//! The places where the two are known to disagree are listed in
//! `KnownDisagreement`, each pinned by its own test below.

use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Timestamp;
use events::{Actor, Projection, SystemActor};
use portfolio::{
    AccountEvent, Holdings, HoldingsProjection, TradeEvent, build_account_event, build_trade_event,
};
use proptest::prelude::*;
use rust_decimal::Decimal;
use std::collections::BTreeSet;
use test_support::ymd;

const ACCOUNTS: usize = 3;

/// One operation of the specification. Amounts are in cents.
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
    /// Costs `shares * unit_cost` in all.
    Buy {
        account: usize,
        shares: u64,
        unit_cost: u64,
    },
    /// Sells out of the account's purchase number `lot` for
    /// `shares * unit_proceeds` in all.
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
/// for one more than there is.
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
    /// The operation this comes to, given what the ledger holds now.
    fn resolve(self, spec: &spec_ledger::Ledger) -> Op {
        match self {
            Planned::Exactly(op) => op,
            Planned::WithdrawBalance { account, extra } => Op::Withdraw {
                account,
                amount: spec.cash[account] + extra,
            },
            Planned::TransferBalance {
                source,
                target,
                extra,
            } => Op::Transfer {
                source,
                target,
                amount: spec.cash[source] + extra,
            },
            Planned::BuyWithBalance { account, extra } => Op::Buy {
                account,
                shares: 1,
                unit_cost: spec.cash[account] + extra,
            },
            Planned::SellLot {
                account,
                lot,
                extra,
                unit_proceeds,
            } => {
                let held = match spec.lots[account].get(lot) {
                    Some(Some(held)) => held.shares,
                    _ => 0,
                };
                Op::Sell {
                    account,
                    lot,
                    shares: held + extra,
                    unit_proceeds,
                }
            }
        }
    }
}

/// Where the projection is known to accept what the specification refuses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KnownDisagreement {
    /// A purchase of no shares.
    BuyOfNoShares,
    /// A purchase that costs more cash than the account holds.
    BuyWithoutTheCash,
    /// A sale of no shares out of a purchase that was made.
    SaleOfNoShares,
}

fn known_disagreement(spec: &spec_ledger::Ledger, op: Op) -> Option<KnownDisagreement> {
    match op {
        Op::Buy { shares: 0, .. } => Some(KnownDisagreement::BuyOfNoShares),
        Op::Buy {
            account,
            shares,
            unit_cost,
        } if shares * unit_cost > spec.cash[account] => Some(KnownDisagreement::BuyWithoutTheCash),
        Op::Sell {
            account,
            lot,
            shares: 0,
            ..
        } if lot < spec.lots[account].len() => Some(KnownDisagreement::SaleOfNoShares),
        _ => None,
    }
}

fn cents(amount: u64) -> Currency<USD> {
    Currency::new(Decimal::new(
        i64::try_from(amount).expect("small amount"),
        2,
    ))
}

fn whole_shares(shares: u64) -> Quantity<domain::quantity::Share> {
    Quantity::new(Decimal::from(shares))
}

/// The proved ledger's operations consume the ledger, including when they
/// refuse. Keep a copy so a refusal leaves something to compare.
fn copy(ledger: &spec_ledger::Ledger) -> spec_ledger::Ledger {
    spec_ledger::Ledger {
        cash: ledger.cash.clone(),
        lots: ledger
            .lots
            .iter()
            .map(|slots| {
                slots
                    .iter()
                    .map(|slot| {
                        slot.as_ref().map(|lot| spec_ledger::Lot {
                            shares: lot.shares,
                            basis: lot.basis,
                        })
                    })
                    .collect()
            })
            .collect(),
    }
}

/// The projection's side: its state, and the ids that stand for the
/// specification's account numbers and purchase numbers.
struct Production {
    holdings: Holdings,
    accounts: Vec<AccountId>,
    lots: Vec<Vec<LotId>>,
}

impl Production {
    fn new() -> Self {
        let owner = MemberId::new();
        let accounts: Vec<AccountId> = (0..ACCOUNTS).map(|_| AccountId::new()).collect();
        let mut production = Production {
            holdings: Holdings::default(),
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

    fn account_event(&mut self, event: &AccountEvent) -> bool {
        let envelope = build_account_event(event, EventId::new(), now(), actor());
        HoldingsProjection
            .apply(&mut self.holdings, &envelope)
            .is_ok()
    }

    fn trade_event(&mut self, event: &TradeEvent) -> bool {
        let envelope = build_trade_event(event, EventId::new(), now(), actor());
        HoldingsProjection
            .apply(&mut self.holdings, &envelope)
            .is_ok()
    }

    /// Apply the operation as the event that means the same thing. `true` if
    /// the projection accepted it.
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
                shares,
                unit_cost,
            } => {
                let lot_id = LotId::new();
                let accepted = self.trade_event(&TradeEvent::Buy {
                    account: self.accounts[account],
                    symbol: Symbol::new("FUND"),
                    lot_id,
                    quantity: whole_shares(shares),
                    unit_cost: cents(unit_cost),
                });
                if accepted {
                    self.lots[account].push(lot_id);
                }
                accepted
            }
            Op::Sell {
                account,
                lot,
                shares,
                unit_proceeds,
            } => {
                // A purchase number nobody has made yet is a lot id nobody has used.
                let lot_id = self.lots[account]
                    .get(lot)
                    .copied()
                    .unwrap_or_else(LotId::new);
                self.trade_event(&TradeEvent::Sell {
                    account: self.accounts[account],
                    lot_id,
                    quantity: whole_shares(shares),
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

/// Apply the operation to the proved ledger. `None` if it refuses; otherwise
/// the new ledger and, for a sale, the basis of the shares sold.
fn apply_spec(ledger: spec_ledger::Ledger, op: Op) -> Option<(spec_ledger::Ledger, Option<u64>)> {
    match op {
        Op::Deposit { account, amount } => {
            Some((spec_ledger::deposit(ledger, account, amount), None))
        }
        Op::Withdraw { account, amount } => {
            spec_ledger::withdraw(ledger, account, amount).map(|l| (l, None))
        }
        Op::Transfer {
            source,
            target,
            amount,
        } => spec_ledger::transfer(ledger, source, target, amount).map(|l| (l, None)),
        Op::Buy {
            account,
            shares,
            unit_cost,
        } => spec_ledger::buy(ledger, account, shares, shares * unit_cost).map(|l| (l, None)),
        Op::Sell {
            account,
            lot,
            shares,
            unit_proceeds,
        } => spec_ledger::sell(ledger, account, lot, shares, shares * unit_proceeds)
            .map(|(l, basis)| (l, Some(basis))),
    }
}

/// Every account's cash and every lot's shares and basis are the same.
fn same_holdings(spec: &spec_ledger::Ledger, production: &Production) -> Result<(), String> {
    for (account, id) in production.accounts.iter().enumerate() {
        let held = &production.holdings.per_account[id];
        if held.balance != cents(spec.cash[account]) {
            return Err(format!(
                "account {account}: cash is {} cents in the specification, {:?} in the projection",
                spec.cash[account], held.balance
            ));
        }
        let slots = &spec.lots[account];
        if slots.len() != held.lots.len() {
            return Err(format!(
                "account {account}: {} purchases in the specification, {} lots in the projection",
                slots.len(),
                held.lots.len()
            ));
        }
        for (number, (slot, lot)) in slots.iter().zip(&held.lots).enumerate() {
            // The projection keeps a sold-out lot with no shares; the
            // specification keeps the purchase's slot, empty.
            let (shares, basis) = slot.as_ref().map_or((0, 0), |lot| (lot.shares, lot.basis));
            let projected_basis = lot.basis.us_per_unit * lot.quantity;
            if lot.quantity != whole_shares(shares) || projected_basis != cents(basis) {
                return Err(format!(
                    "account {account}, purchase {number}: {shares} shares with basis {basis} \
                     cents in the specification, {:?} with basis {projected_basis:?} in the \
                     projection",
                    lot.quantity
                ));
            }
        }
    }
    Ok(())
}

/// The proved ledger and the projection, side by side.
struct Both {
    spec: spec_ledger::Ledger,
    production: Production,
}

impl Both {
    fn new() -> Self {
        Both {
            spec: spec_ledger::Ledger {
                cash: vec![0; ACCOUNTS],
                lots: (0..ACCOUNTS).map(|_| Vec::new()).collect(),
            },
            production: Production::new(),
        }
    }

    /// Apply the operation to both. They must accept or refuse together, a
    /// sale must have the same basis, and the holdings must match afterwards.
    fn step(&mut self, op: Op) -> Result<(), String> {
        // What the per-share model says the basis of a sale is.
        let per_share_basis = match op {
            Op::Sell {
                account,
                lot,
                shares,
                ..
            } => self.production.lots[account].get(lot).map(|id| {
                let held =
                    &self.production.holdings.per_account[&self.production.accounts[account]];
                let lot = held
                    .lots
                    .iter()
                    .find(|l| l.id == *id)
                    .expect("a lot it made");
                lot.basis.us_per_unit * whole_shares(shares)
            }),
            _ => None,
        };
        let spec_result = apply_spec(copy(&self.spec), op);
        let accepted = self.production.apply(op);
        if spec_result.is_some() != accepted {
            return Err(format!(
                "the specification {} and the projection {}",
                if spec_result.is_some() {
                    "accepts"
                } else {
                    "refuses"
                },
                if accepted { "accepts" } else { "refuses" },
            ));
        }
        if let Some((after, sold_basis)) = spec_result {
            if let (Some(sold), Some(per_share)) = (sold_basis, per_share_basis) {
                if cents(sold) != per_share {
                    return Err(format!(
                        "the sale's basis is {sold} cents in the specification, {per_share:?} \
                         per share in the projection"
                    ));
                }
            }
            self.spec = after;
        }
        same_holdings(&self.spec, &self.production)
    }
}

/// Run the plan through both and compare after each operation. A known
/// disagreement is counted and applied to neither.
fn run(plan: &[Planned]) -> Result<Vec<KnownDisagreement>, String> {
    let mut both = Both::new();
    let mut known = Vec::new();
    for (step, planned) in plan.iter().enumerate() {
        let op = planned.resolve(&both.spec);
        match known_disagreement(&both.spec, op) {
            Some(disagreement) => known.push(disagreement),
            None => both
                .step(op)
                .map_err(|why| format!("step {step}, {op:?}: {why}"))?,
        }
    }
    Ok(known)
}

/// Check that a known disagreement is real: after `setup`, the specification
/// refuses `op` and the projection accepts it. Returns the projection's
/// holdings of account 0 afterwards.
fn pinned(setup: &[Op], op: Op, expected: KnownDisagreement) -> portfolio::AccountHoldings {
    let mut both = Both::new();
    for &earlier in setup {
        assert_eq!(known_disagreement(&both.spec, earlier), None);
        both.step(earlier).expect("the setup is uncontroversial");
    }
    assert_eq!(known_disagreement(&both.spec, op), Some(expected));
    assert!(
        apply_spec(copy(&both.spec), op).is_none(),
        "the specification refuses"
    );
    assert!(both.production.apply(op), "the projection accepts");
    both.production.holdings.per_account[&both.production.accounts[0]].clone()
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
            shares: 30,
            unit_cost: 3_333,
        },
        Op::Buy {
            account: 1,
            shares: 20,
            unit_cost: 4_500,
        },
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 31,
            unit_proceeds: 4_000,
        }, // refused: too many
        Op::Sell {
            account: 1,
            lot: 2,
            shares: 1,
            unit_proceeds: 4_000,
        }, // refused: no such lot
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 7,
            unit_proceeds: 4_000,
        }, // part of a lot
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 23,
            unit_proceeds: 2_000,
        }, // the rest of it
        Op::Sell {
            account: 1,
            lot: 0,
            shares: 1,
            unit_proceeds: 2_000,
        }, // refused: sold out
        Op::Sell {
            account: 1,
            lot: 1,
            shares: 20,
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
    let known = run(&ops.map(Planned::Exactly)).expect("the two agree");
    assert!(known.is_empty());
}

#[test]
fn the_projection_accepts_a_purchase_of_no_shares() {
    let held = pinned(
        &[Op::Deposit {
            account: 0,
            amount: 1_000,
        }],
        Op::Buy {
            account: 0,
            shares: 0,
            unit_cost: 500,
        },
        KnownDisagreement::BuyOfNoShares,
    );
    // It records a lot with nothing in it.
    assert_eq!(held.lots.len(), 1);
    assert_eq!(held.lots[0].quantity, whole_shares(0));
}

#[test]
fn the_projection_accepts_a_purchase_the_account_cannot_pay_for() {
    let held = pinned(
        &[Op::Deposit {
            account: 0,
            amount: 1_000,
        }],
        Op::Buy {
            account: 0,
            shares: 3,
            unit_cost: 500,
        },
        KnownDisagreement::BuyWithoutTheCash,
    );
    // The account is left owing $5.00.
    assert_eq!(held.balance, Currency::new(Decimal::new(-500, 2)));
}

/// Not a disagreement the comparison can reach, because the specification's
/// amounts are natural numbers: the projection's are signed, and it accepts
/// negative ones.
#[test]
fn the_projection_accepts_negative_amounts() {
    let mut production = Production::new();
    let id = production.accounts[0];
    // Withdrawing a negative amount adds cash.
    assert!(production.account_event(&AccountEvent::Withdrew {
        id,
        amount: Currency::new(Decimal::new(-1_000, 2)),
        target: None,
    }));
    assert_eq!(production.holdings.per_account[&id].balance, cents(1_000));
    // Selling a negative number of shares adds shares and takes cash.
    assert!(production.apply(Op::Buy {
        account: 0,
        shares: 2,
        unit_cost: 500
    }));
    let lot_id = production.lots[0][0];
    assert!(production.trade_event(&TradeEvent::Sell {
        account: id,
        lot_id,
        quantity: Quantity::new(Decimal::from(-3)),
        unit_proceeds: cents(100),
    }));
    let held = &production.holdings.per_account[&id];
    assert_eq!(held.lots[0].quantity, whole_shares(5));
    assert_eq!(held.balance, Currency::new(Decimal::new(-300, 2)));
}

#[test]
fn the_projection_accepts_a_sale_of_no_shares() {
    let held = pinned(
        &[
            Op::Deposit {
                account: 0,
                amount: 1_000,
            },
            Op::Buy {
                account: 0,
                shares: 2,
                unit_cost: 500,
            },
        ],
        Op::Sell {
            account: 0,
            lot: 0,
            shares: 0,
            unit_proceeds: 700,
        },
        KnownDisagreement::SaleOfNoShares,
    );
    // Nothing changes.
    assert_eq!(held.balance, cents(0));
    assert_eq!(held.lots[0].quantity, whole_shares(2));
}

fn account() -> impl Strategy<Value = usize> {
    0..ACCOUNTS
}

/// Small enough that nothing can approach `u64::MAX` cents, which the proof
/// about the specification ledger requires, and that cash, purchases and
/// sales are refused often as well as accepted often.
fn op() -> impl Strategy<Value = Op> {
    prop_oneof![
        3 => (account(), 0..2_000_000u64).prop_map(|(account, amount)| Op::Deposit { account, amount }),
        2 => (account(), 0..500_000u64).prop_map(|(account, amount)| Op::Withdraw { account, amount }),
        2 => (account(), account(), 0..500_000u64)
            .prop_map(|(source, target, amount)| Op::Transfer { source, target, amount }),
        4 => (account(), 0..40u64, 0..5_000u64)
            .prop_map(|(account, shares, unit_cost)| Op::Buy { account, shares, unit_cost }),
        6 => (account(), 0..4usize, 0..25u64, 0..5_000u64).prop_map(
            |(account, lot, shares, unit_proceeds)| Op::Sell { account, lot, shares, unit_proceeds }
        ),
    ]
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
    fn projection_agrees_with_the_proved_ledger(plan in prop::collection::vec(planned(), 0..60)) {
        if let Err(disagreement) = run(&plan) {
            prop_assert!(false, "{disagreement}");
        }
    }
}

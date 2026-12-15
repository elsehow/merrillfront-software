//! Are the opening trades a basket `shared/spec` accepts?
//!
//! `Merrillfront/Simulator/Rebalance/Spec.lean` says a basket of trades is feasible when
//! the books accept it as a history: every sale, then every purchase, each in
//! an account the basket may trade in. It proves that happens exactly when no
//! lot is sold more shares than it held, over the whole basket, and no
//! account's purchases cost more than its cash plus what its own sales bring in
//! (`run_basket_isSome`). Each account's cash then moves by its sales' proceeds
//! less its purchases' cost (`cash_basket`), every other account is left as it
//! was (`basket_outside`), and cash plus basis moves by exactly the gain
//! realized (`basket_balances`). A commission is part of the trade it is paid
//! on, and a basket has no other fee.
//!
//! An opening-trade candidate is a basket in one taxable account: sales of a
//! fraction of a lot, purchases of a number of shares for a value, and a fee.
//! `Request::fractions` decides whether it may be executed and
//! `Request::apply` executes it. Here a lot of `q` shares sold at fraction
//! `k / q` is a sale of `k` shares for the lot's value times the fraction, and
//! a purchase is a purchase of its shares for its value. The fee is the
//! commission on the trades: production splits it over them in proportion to
//! their value, in cents, carrying each part's fraction of a cent into the
//! next as the spec's `Shares.divide` does, and takes each part out of a
//! sale's proceeds or adds it to a purchase's cost. Amounts are whole cents
//! and shares whole, where the two can be compared exactly. Each basket is run
//! through the books proved in `shared/spec/rust`, one owner's account in one
//! country that keeps cost by lot.
//!
//! On those amounts, with at most one sale per lot, the two accept and refuse
//! the same baskets, and an executed basket, with or without a fee, moves the
//! account's cash and lots as the spec says and leaves the other account
//! alone. Where they differ, a test below pins what production does. Every
//! input is invented.

use super::{Buy, Candidate, Lot, Request, Sale};
use domain::id::AccountId;
use proptest::prelude::*;
use rust_decimal::prelude::ToPrimitive;

/// One country's records on the proved books, of one owner's account, kept
/// by lot: the operations these tests call on them.
struct Ledger(books::Books);

impl Ledger {
    fn new() -> Self {
        Ledger(books::Books::new(1))
    }

    fn open_account(&mut self) -> usize {
        self.0.open_account(
            vec![false],
            vec![books::Part {
                person: 0,
                shares: 1,
            }],
        )
    }

    fn deposit(&mut self, account: usize, amount: u64) {
        self.0.deposit(account, amount);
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
        self.0.entry(0, 0, books::Key::Lot(account, slot)).1
    }

    /// A lot held, paying nothing, at its cost.
    fn receive(&mut self, account: usize, shares: u64, cost: u64) -> bool {
        self.0.acquire(account, 0, 0, shares, 0, &vec![cost])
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
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.0
}

fn day(y: i32, m: u32, d: u32) -> chrono::NaiveDate {
    chrono::NaiveDate::from_ymd_opt(y, m, d).unwrap()
}

/// What the account holds: cash, and lots as shares, value per share and
/// basis per share, in cents.
#[derive(Debug, Clone)]
struct Opening {
    cash: u64,
    lots: Vec<(u64, u64, u64)>,
}

/// A proposed basket: sales as a lot's row and a number of shares, purchases as
/// a number of shares and a cost per share in cents.
#[derive(Debug, Clone)]
struct Proposal {
    sales: Vec<(usize, u64)>,
    purchases: Vec<(u64, u64)>,
}

impl Opening {
    fn lots(&self) -> Vec<Lot> {
        self.lots
            .iter()
            .enumerate()
            .map(|(row, &(shares, unit_value, unit_basis))| Lot {
                symbol: ["ABC", "DEF", "GHI", "JKL"][row].into(),
                quantity: shares as f64,
                value_usd: dollars(shares * unit_value),
                basis_usd: dollars(shares * unit_basis),
                // As the household's lot file is read: the US basis over 0.73.
                basis_cad: dollars(shares * unit_basis) / 0.73,
                acquired: day(2020, 1, 2),
            })
            .collect()
    }

    /// The candidate production is asked about. A sale of a row there is no
    /// lot for asks for all of it.
    fn candidate(&self, proposal: &Proposal) -> Candidate {
        Candidate {
            id: "proposal".into(),
            sales: proposal
                .sales
                .iter()
                .map(|&(lot, shares)| Sale {
                    lot,
                    fraction: self
                        .lots
                        .get(lot)
                        .map_or(1.0, |&(held, _, _)| shares as f64 / held as f64),
                })
                .collect(),
            buys: proposal
                .purchases
                .iter()
                .enumerate()
                .map(|(i, &(shares, unit_cost))| Buy {
                    symbol: format!("NEW{i}"),
                    quantity: shares as f64,
                    value_usd: dollars(shares * unit_cost),
                })
                .collect(),
            fees_usd: 0.0,
            fee_breakdown: None,
            cash_topup_usd: 0.0,
        }
    }

    fn request(&self, candidate: Candidate) -> Request {
        Request {
            schema_version: 2,
            account: "broker".into(),
            as_of: day(2026, 10, 5),
            source_revision: "a".repeat(64),
            cash_usd: dollars(self.cash),
            cad_per_usd: 1.5,
            lots: self.lots(),
            candidates: vec![candidate],
        }
    }

    /// The account as the proved books hold it, built through proved
    /// operations: the account opened, its cash deposited and each lot
    /// received with its basis.
    fn ledger(&self) -> Ledger {
        let mut ledger = Ledger::new();
        let account = ledger.open_account();
        ledger.deposit(account, self.cash);
        for &(shares, _, unit_basis) in &self.lots {
            assert!(ledger.receive(account, shares, shares * unit_basis));
        }
        ledger
    }

    /// Run the proposal through the proved books: every sale, then every
    /// purchase. `None` if it refuses any of them.
    fn run(&self, proposal: &Proposal) -> Option<Ledger> {
        let mut ledger = self.ledger();
        for &(lot, shares) in &proposal.sales {
            let unit_value = self.lots.get(lot).map_or(0, |&(_, value, _)| value);
            ledger.sell(0, lot, shares, shares * unit_value)?;
        }
        for &(shares, unit_cost) in &proposal.purchases {
            if !ledger.buy(0, shares, shares * unit_cost) {
                return None;
            }
        }
        Some(ledger)
    }

    /// Whether production would execute the proposal.
    fn accepts(&self, proposal: &Proposal) -> bool {
        let request = self.request(self.candidate(proposal));
        request.fractions(&request.candidates[0]).is_ok()
    }
}

fn compare(opening: &Opening, proposal: &Proposal) -> Result<(), String> {
    let spec = opening.run(proposal).is_some();
    let production = opening.accepts(proposal);
    if spec != production {
        return Err(format!(
            "the spec {} and production {}",
            if spec { "accepts" } else { "refuses" },
            if production { "accepts" } else { "refuses" },
        ));
    }
    Ok(())
}

/// What the generator draws. A random proposal seldom lands exactly on a lot's
/// size or the account's budget, which is where an off-by-one would hide, so
/// those are placed on purpose: `extra` is 0 for exactly all of it and 1 for
/// one more than there is.
#[derive(Debug, Clone)]
struct Planned {
    opening: Opening,
    proposal: Proposal,
    /// Sell this lot's every share, plus `extra`.
    whole_lot: Option<(usize, u64)>,
    /// Finish with one share costing whatever is left, plus `extra` cents.
    rest_of_budget: Option<u64>,
}

impl Planned {
    fn resolve(&self) -> Proposal {
        let mut proposal = self.proposal.clone();
        if let Some((lot, extra)) = self.whole_lot {
            proposal.sales.retain(|&(row, _)| row != lot);
            let held = self
                .opening
                .lots
                .get(lot)
                .map_or(0, |&(shares, _, _)| shares);
            if held + extra > 0 {
                proposal.sales.push((lot, held + extra));
            }
        }
        // Production refuses a second sale out of the same lot; that has its
        // own test below. Keep each lot's first.
        let mut seen = std::collections::BTreeSet::new();
        proposal.sales.retain(|&(row, _)| seen.insert(row));
        if let Some(extra) = self.rest_of_budget {
            let proceeds: u64 = proposal
                .sales
                .iter()
                .map(|&(lot, shares)| {
                    self.opening
                        .lots
                        .get(lot)
                        .filter(|&&(held, _, _)| shares <= held)
                        .map_or(0, |&(_, value, _)| shares * value)
                })
                .sum();
            let spent: u64 = proposal.purchases.iter().map(|&(s, c)| s * c).sum();
            let left = (self.opening.cash + proceeds).saturating_sub(spent) + extra;
            if left > 0 {
                proposal.purchases.push((1, left));
            }
        }
        proposal
    }
}

fn opening() -> impl Strategy<Value = Opening> {
    (
        0..2_000_000u64,
        prop::collection::vec((1..100u64, 1..20_000u64, 0..20_000u64), 0..4),
    )
        .prop_map(|(cash, lots)| Opening { cash, lots })
}

fn planned() -> impl Strategy<Value = Planned> {
    opening().prop_flat_map(|opening| {
        let rows = opening.lots.len() + 1;
        let sales = prop::collection::vec((0..rows, 1..120u64), 0..4);
        let purchases = prop::collection::vec((1..50u64, 1..20_000u64), 0..4);
        (
            Just(opening),
            sales,
            purchases,
            prop::option::of((0..rows, 0..2u64)),
            prop::option::of(0..2u64),
        )
            .prop_map(
                |(opening, sales, purchases, whole_lot, rest_of_budget)| Planned {
                    opening,
                    proposal: Proposal { sales, purchases },
                    whole_lot,
                    rest_of_budget,
                },
            )
    })
}

proptest! {
    // Failures print their own minimal case; keep no regression file.
    #![proptest_config(ProptestConfig {
        cases: 1024,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn opening_trades_are_accepted_exactly_when_the_spec_accepts_them(planned in planned()) {
        let proposal = planned.resolve();
        if let Err(disagreement) = compare(&planned.opening, &proposal) {
            prop_assert!(false, "{proposal:?}: {disagreement}");
        }
    }
}

/// The generator draws plenty of baskets each way, so agreement is not
/// agreement on refusals alone, or on acceptances alone.
#[test]
fn the_generator_draws_baskets_both_accepted_and_refused() {
    use proptest::strategy::ValueTree;
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let accepted = (0..1_000)
        .filter(|_| {
            let planned = planned().new_tree(&mut runner).unwrap().current();
            planned.opening.run(&planned.resolve()).is_some()
        })
        .count();
    assert!(
        (200..=800).contains(&accepted),
        "{accepted} of 1000 accepted"
    );
}

/// An opening of two lots and $100.00 of cash, and proposals that take each
/// path: all of a lot, one share too many, a lot that is not there, spending
/// exactly what there is, and a cent more.
#[test]
fn worked_baskets_agree() {
    let opening = Opening {
        cash: 10_000,
        lots: vec![(30, 3_000, 2_000), (20, 5_000, 6_000)],
    };
    let agreed = [
        (vec![(0, 10)], vec![(4, 10_000)], true), // $300 of sales and $100 of cash
        (vec![(0, 10)], vec![(4, 10_000), (1, 1)], false), // a cent short
        (vec![(0, 30), (1, 20)], vec![], true),   // every share
        (vec![(0, 31)], vec![], false),           // one share too many
        (vec![(2, 1)], vec![], false),            // no such lot
        (vec![], vec![(1, 10_000)], true),        // all the cash
        (vec![], vec![(1, 10_001)], false),       // a cent more
        (vec![], vec![], true),                   // no trade
    ];
    for (sales, purchases, accepted) in agreed {
        let proposal = Proposal { sales, purchases };
        assert_eq!(opening.run(&proposal).is_some(), accepted, "{proposal:?}");
        compare(&opening, &proposal).unwrap_or_else(|why| panic!("{proposal:?}: {why}"));
    }
}

/// Production refuses two sales out of the same lot, even when together they
/// sell no more than it holds. The spec accepts them: what matters is the total
/// sold out of each lot. Production refuses them on purpose, and the candidate
/// can say the same thing with one sale of the total.
#[test]
fn two_sales_out_of_one_lot_are_refused() {
    let opening = Opening {
        cash: 0,
        lots: vec![(30, 3_000, 2_000)],
    };
    let twice = Proposal {
        sales: vec![(0, 10), (0, 20)],
        purchases: vec![],
    };
    assert!(opening.run(&twice).is_some());
    assert!(!opening.accepts(&twice));
    let once = Proposal {
        sales: vec![(0, 30)],
        purchases: vec![],
    };
    assert!(opening.accepts(&once));
}

/// Production refuses a purchase that costs nothing. The spec accepts one:
/// nothing says a purchase must cost something.
#[test]
fn a_purchase_that_costs_nothing_is_refused() {
    let opening = Opening {
        cash: 10_000,
        lots: vec![],
    };
    let free = Proposal {
        sales: vec![],
        purchases: vec![(5, 0)],
    };
    assert!(opening.run(&free).is_some());
    assert!(!opening.accepts(&free));
}

/// Production's budget allows the purchases to cost up to half a cent more
/// than the cash and the proceeds. The spec allows not a cent more. Only
/// amounts that are not whole cents reach this, so the comparison above cannot.
#[test]
fn a_purchase_may_overspend_by_less_than_half_a_cent() {
    let opening = Opening {
        cash: 0,
        lots: vec![(100, 10_000, 8_000)],
    };
    let mut request = opening.request(opening.candidate(&Proposal {
        sales: vec![(0, 50)],
        purchases: vec![],
    }));
    request.candidates[0].buys = vec![Buy {
        symbol: "NEW".into(),
        quantity: 10.0,
        value_usd: 5_000.004,
    }];
    assert!(request.fractions(&request.candidates[0]).is_ok());
    request.candidates[0].buys[0].value_usd = 5_000.006;
    assert!(request.fractions(&request.candidates[0]).is_err());
}

/// An invented household: a taxable brokerage account holding 100 shares
/// worth $10,000.00 with a basis of $8,000.00 and no cash, and a second taxable
/// account.
struct Household {
    _dir: tempfile::TempDir,
    loaded: plan_loader::LoadedPlan,
    broker: AccountId,
    other: AccountId,
}

/// Write the invented household's plan and lot file into `dir`, with the
/// brokerage account of type `kind`, and load it.
fn load(dir: &std::path::Path, kind: &str) -> plan_loader::LoadedPlan {
    std::fs::write(
        dir.join("lots.csv"),
        "Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass,OriginatingTransactionID,OriginatingOrderID\nABC,100,10000,8000,20261001;120000,20200102;120000,STK,transaction-1,order-1\n",
    )
    .unwrap();
    let path = dir.join("plan.yaml");
    std::fs::write(
        &path,
        r#"
evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: KIND, lots_file: lots.csv}
  - {name: other, owner: alice, type: taxable, balance: 10000}
income: []
expenses: {essential: [], flexible: []}
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#
        .replace("KIND", kind),
    )
    .unwrap();
    plan_loader::load_for_scoring(&path, Some(dir), None, 0, None).unwrap()
}

fn household() -> Household {
    let dir = tempfile::tempdir().unwrap();
    let loaded = load(dir.path(), "taxable");
    let broker = opening_of_household()
        .request(opening_of_household().candidate(&Proposal {
            sales: vec![],
            purchases: vec![],
        }))
        .validate(&loaded)
        .unwrap();
    let holdings = portfolio::project_holdings(&loaded.compiled.log).unwrap();
    let other = *holdings
        .per_account
        .keys()
        .find(|&&id| id != broker)
        .unwrap();
    Household {
        _dir: dir,
        loaded,
        broker,
        other,
    }
}

/// The brokerage account, written as the property test's openings are.
fn opening_of_household() -> Opening {
    Opening {
        cash: 0,
        lots: vec![(100, 10_000, 8_000)],
    }
}

/// What an executed candidate left: the brokerage account's cash, which
/// production holds as a `SYNTH_BONDS` lot of one dollar a share, its other
/// lots as shares and basis in cents, its cash plus basis, and the gain the
/// sales realized, all in cents.
struct Executed {
    cash: u64,
    lots: Vec<(String, u64, u64)>,
    books: u64,
    gain: i64,
}

fn whole_cents(amount: f64) -> u64 {
    let cents = (amount * 100.0).round();
    assert!(
        (amount * 100.0 - cents).abs() < 1e-6,
        "{amount} is a whole cent"
    );
    cents as u64
}

fn execute(household: &Household, candidate: Candidate) -> (Executed, events::EventLog) {
    let request = opening_of_household().request(candidate);
    assert_eq!(
        request.validate(&household.loaded).unwrap(),
        household.broker
    );
    let log = request
        .apply(
            &household.loaded.compiled.log,
            household.broker,
            &request.candidates[0],
        )
        .unwrap();
    let holdings = portfolio::project_holdings(&log).unwrap();
    let held = &holdings.per_account[&household.broker];
    let mut cash = whole_cents(held.cash.amount().to_f64().unwrap());
    let mut lots = Vec::new();
    let mut books = cash;
    for lot in &held.lots {
        let shares = lot.quantity.amount().to_f64().unwrap();
        let basis = whole_cents(lot.us_basis.amount().to_f64().unwrap());
        books += basis;
        if lot.symbol.as_str() == "SYNTH_BONDS" {
            cash += whole_cents(shares);
        } else {
            // A sale of a fraction can leave float noise in the shares kept:
            // 81 of 100 sold leaves 18.999999999999996.
            assert!((shares - shares.round()).abs() < 1e-6, "{shares} is whole");
            lots.push((lot.symbol.as_str().to_owned(), shares.round() as u64, basis));
        }
    }
    let audit = request.audit(&log, household.broker).unwrap();
    let gain = audit["opening_sales"]
        .as_array()
        .unwrap()
        .iter()
        .map(|sale| {
            let gain = sale["line"]["tax"]["us_gain"].as_f64().unwrap();
            whole_cents(gain.abs()) as i64 * gain.signum() as i64
        })
        .sum();
    (
        Executed {
            cash,
            lots,
            books,
            gain,
        },
        log,
    )
}

/// Sell half the lot for $5,000.00 and buy 10 shares for $1,000.00, with no
/// fee. The spec leaves $4,000.00 of cash, 50 shares with a basis of
/// $4,000.00, and the new lot. It realizes $1,000.00, and cash plus basis is
/// the opening's $8,000.00 plus that. Production does the same, and the other
/// account is untouched.
#[test]
fn an_executed_basket_moves_the_account_as_the_spec_says() {
    let household = household();
    let opening = opening_of_household();
    let proposal = Proposal {
        sales: vec![(0, 50)],
        purchases: vec![(10, 10_000)],
    };
    let spec = opening.run(&proposal).expect("the spec accepts");
    assert_eq!(spec.cash(0), 400_000);
    let (executed, log) = execute(&household, opening.candidate(&proposal));
    assert_eq!(executed.cash, spec.cash(0));
    let spec_lots: Vec<_> = (0..spec.slots(0))
        .filter(|&slot| spec.shares(0, slot) > 0)
        .map(|slot| (spec.shares(0, slot), spec.basis(0, slot)))
        .collect();
    let production_lots: Vec<_> = executed
        .lots
        .iter()
        .map(|&(_, shares, basis)| (shares, basis))
        .collect();
    assert_eq!(production_lots, spec_lots);
    assert_eq!(executed.gain, 100_000);
    assert_eq!(executed.books as i64, 800_000 + executed.gain);

    let before = portfolio::project_holdings(&household.loaded.compiled.log).unwrap();
    let after = portfolio::project_holdings(&log).unwrap();
    assert_eq!(
        after.per_account[&household.other],
        before.per_account[&household.other]
    );
}

/// Which accounts a basket may trade in is policy, given to the spec as
/// `permitted`. Production's is that opening trades are made in one taxable
/// account. It refuses the same candidate in a Roth IRA.
#[test]
fn opening_trades_are_permitted_only_in_a_taxable_account() {
    let request = opening_of_household().request(opening_of_household().candidate(&Proposal {
        sales: vec![(0, 50)],
        purchases: vec![(10, 10_000)],
    }));
    let taxable = household();
    assert_eq!(request.validate(&taxable.loaded).unwrap(), taxable.broker);
    let dir = tempfile::tempdir().unwrap();
    let loaded = load(dir.path(), "roth_ira");
    let refused = request.validate(&loaded).unwrap_err().to_string();
    assert!(refused.contains("taxable accounts only"), "{refused}");
}

/// The spec's `Shares.divide`, transcribed: split `amount` in proportion to
/// `weights`, each part the amount up to the end of its weight, rounded down,
/// less the amount up to its start, rounded down.
fn divide(amount: u64, weights: &[u64]) -> Vec<u64> {
    let total: u64 = weights.iter().sum();
    let mut before = 0;
    weights
        .iter()
        .map(|weight| {
            let part = amount * (before + weight) / total - amount * before / total;
            before += weight;
            part
        })
        .collect()
}

/// The household's opening with a sale of `sold` shares and the purchases,
/// with a fee of `fee` cents, as the spec's books run it: the fee split over
/// the trades by value, sales first, each part out of the sale's proceeds or
/// into the purchase's cost.
fn run_with_fee(
    opening: &Opening,
    sold: u64,
    purchases: &[(u64, u64)],
    fee: u64,
) -> Option<(Ledger, i64)> {
    let (held, unit_value, unit_basis) = opening.lots[0];
    let gross = sold * unit_value;
    let weights: Vec<u64> = std::iter::once(gross)
        .chain(
            purchases
                .iter()
                .map(|&(shares, unit_cost)| shares * unit_cost),
        )
        .collect();
    let parts = divide(fee, &weights);
    let proceeds = gross.checked_sub(parts[0]).filter(|&p| p > 0)?;
    let mut ledger = opening.ledger();
    ledger.sell(0, 0, sold, proceeds)?;
    for (&(shares, unit_cost), part) in purchases.iter().zip(&parts[1..]) {
        if !ledger.buy(0, shares, shares * unit_cost + part) {
            return None;
        }
    }
    assert!(sold <= held);
    Some((ledger, proceeds as i64 - (sold * unit_basis) as i64))
}

fn candidate_with_fee(
    opening: &Opening,
    sold: u64,
    purchases: &[(u64, u64)],
    fee: u64,
) -> Candidate {
    let mut candidate = opening.candidate(&Proposal {
        sales: vec![(0, sold)],
        purchases: purchases.to_vec(),
    });
    candidate.fees_usd = dollars(fee);
    candidate
}

/// Compare an executed candidate with what the spec's books leave.
fn executed_as_the_spec_says(executed: &Executed, spec: &Ledger, gain: i64) -> Result<(), String> {
    // A slot with no shares holds nothing: what is left of a sold-out lot.
    let spec_lots: Vec<_> = (0..spec.slots(0))
        .filter(|&slot| spec.shares(0, slot) > 0)
        .map(|slot| (spec.shares(0, slot), spec.basis(0, slot)))
        .collect();
    let production_lots: Vec<_> = executed
        .lots
        .iter()
        .map(|&(_, shares, basis)| (shares, basis))
        .collect();
    if executed.cash != spec.cash(0) || production_lots != spec_lots || executed.gain != gain {
        return Err(format!(
            "production leaves cash {}, lots {production_lots:?} and gain {}; the spec {}, {spec_lots:?} and {gain}",
            executed.cash,
            executed.gain,
            spec.cash(0)
        ));
    }
    if executed.books as i64 != 800_000 + gain {
        return Err(format!(
            "the books are {}, not the opening plus the gain",
            executed.books
        ));
    }
    Ok(())
}

/// A candidate's fee is the commission on its trades. Selling half the lot
/// for $5,000.00 and buying 10 shares for $1,000.00 with a $100.00 fee splits
/// the fee five to one by value: $83.33 out of the sale's proceeds and $16.67
/// into the purchase's cost, with the third of a cent carried from the sale to
/// the purchase. The sale realizes $916.67, the new lot's basis is $1,016.67,
/// and the account ends with $3,900.00 of cash. Cash plus basis is the
/// opening's $8,000.00 plus the gain, as the spec's `basket_balances` says.
/// The fee used to leave cash and go nowhere else, $100.00 short.
#[test]
fn a_fee_is_paid_on_the_trades_and_the_books_move_by_the_gain() {
    let household = household();
    let opening = opening_of_household();
    assert_eq!(divide(10_000, &[500_000, 100_000]), vec![8_333, 1_667]);
    let (spec, gain) =
        run_with_fee(&opening, 50, &[(10, 10_000)], 10_000).expect("the spec accepts");
    assert_eq!(spec.cash(0), 390_000);
    assert_eq!(gain, 91_667);
    let (executed, _) = execute(
        &household,
        candidate_with_fee(&opening, 50, &[(10, 10_000)], 10_000),
    );
    assert_eq!(executed.cash, 390_000);
    assert_eq!(
        executed.lots,
        vec![
            ("ABC".to_owned(), 50, 400_000),
            ("NEW0".to_owned(), 10, 101_667)
        ]
    );
    assert_eq!(executed.gain, 91_667);
    assert_eq!(executed.books as i64, 800_000 + executed.gain);
    executed_as_the_spec_says(&executed, &spec, gain).unwrap();
}

/// A fee on a candidate with no trade is not a commission, and the spec's
/// basket has no other fee. Production takes it from the account's cash, as a
/// withdrawal, as before. It refuses a fee that is not whole cents, which
/// cannot be split exactly.
#[test]
fn a_fee_with_no_trade_is_a_withdrawal_and_one_not_in_whole_cents_is_refused() {
    let opening = Opening {
        cash: 10_000,
        lots: vec![(100, 10_000, 8_000)],
    };
    let mut nothing = opening.candidate(&Proposal {
        sales: vec![],
        purchases: vec![],
    });
    nothing.fees_usd = 1.0;
    let request = opening.request(nothing);
    assert!(request.fractions(&request.candidates[0]).is_ok());
    let mut candidate = candidate_with_fee(&opening, 50, &[], 0);
    candidate.fees_usd = 1.005;
    assert!(request.fractions(&candidate).is_err());
    candidate.fees_usd = 1.01;
    assert!(request.fractions(&candidate).is_ok());
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 64,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    /// With a fee, production accepts the candidate exactly when the spec's
    /// ledger accepts the basket with the fee split over its trades, and an
    /// executed one leaves the account the cash, lots, basis and gain the spec
    /// leaves it, with cash plus basis moved by exactly the gain.
    #[test]
    fn an_executed_basket_with_a_fee_moves_the_account_as_the_spec_says(
        sold in 1..=100u64,
        purchases in prop::collection::vec((1..20u64, 1..20_000u64), 0..3),
        fee in prop_oneof![Just(0u64), 1..20_000u64],
    ) {
        let opening = opening_of_household();
        let spec = run_with_fee(&opening, sold, &purchases, fee);
        let candidate = candidate_with_fee(&opening, sold, &purchases, fee);
        let request = opening.request(candidate_with_fee(&opening, sold, &purchases, fee));
        let accepted = request.fractions(&request.candidates[0]).is_ok();
        prop_assert_eq!(accepted, spec.is_some(), "{:?} {:?} {}", sold, purchases, fee);
        if let Some((spec, gain)) = spec {
            let (executed, _) = execute(&household(), candidate);
            if let Err(why) = executed_as_the_spec_says(&executed, &spec, gain) {
                prop_assert!(false, "{} {:?} {}: {}", sold, purchases, fee, why);
            }
        }
    }
}

/// Executing a candidate that overspends by $0.004 leaves no cash and no debt:
/// the account's residual cash is negative, and production records cash only
/// when it is positive. Half the lot is sold for $5,000.00 and a purchase costs
/// $5,000.004, so the account ends worth $10,000.004, from the $10,000.00 it
/// held.
#[test]
fn an_overspend_of_less_than_half_a_cent_is_not_recorded() {
    let household = household();
    let opening = opening_of_household();
    let mut candidate = opening.candidate(&Proposal {
        sales: vec![(0, 50)],
        purchases: vec![],
    });
    candidate.buys = vec![Buy {
        symbol: "NEW".into(),
        quantity: 10.0,
        value_usd: 5_000.004,
    }];
    let request = opening_of_household().request(candidate);
    let log = request
        .apply(
            &household.loaded.compiled.log,
            household.broker,
            &request.candidates[0],
        )
        .unwrap();
    let holdings = portfolio::project_holdings(&log).unwrap();
    let held = &holdings.per_account[&household.broker];
    assert!(
        held.lots
            .iter()
            .all(|lot| lot.symbol.as_str() != "SYNTH_BONDS")
    );
    assert_eq!(held.cash.amount().to_f64().unwrap(), 0.0);
    let value: f64 = held
        .lots
        .iter()
        .map(|lot| {
            lot.quantity.amount().to_f64().unwrap()
                * lot.market_unit_price.amount().to_f64().unwrap()
        })
        .sum();
    assert!((value - 10_000.004).abs() < 1e-6, "{value}");
}

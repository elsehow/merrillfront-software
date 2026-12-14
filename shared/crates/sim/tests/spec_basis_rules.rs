//! Does the simulator set a lot's basis the way `shared/spec` says?
//!
//! The Lean spec proves what the rules that set a lot's basis do to one
//! jurisdiction's books. Whether a rule applies is decided outside the
//! ledger; the ledger does the arithmetic:
//!
//! * A **step-up** (`Op.stepUp`) gives a lot its market value as its basis
//!   and realizes nothing.
//! * A **deemed sale** (`Op.deemSale`) gives a lot its market value as its
//!   basis and realizes the value less the basis it had.
//! * A **carryover** is no operation at all: the lot keeps its basis.
//! * A **deferred loss** (`Op.deferLoss`) realizes back an amount of a loss a
//!   sale realized and adds exactly that amount to a replacement lot's basis.
//!
//! None of them moves cash or shares (`rebase_only_basis`,
//! `deferLoss_only_basis`), and over a whole history the books balance
//! (`run_balances`): cash plus basis at the end is the opening's, plus
//! deposits, less withdrawals, plus basis received, plus what step-ups added,
//! plus the gain realized, deferrals included.
//!
//! The US and Canada apply different rules to the same event. The spec keeps
//! one ledger per jurisdiction and runs the same trades through each with its
//! own rules. The simulator keeps two bases on every lot instead, a US basis
//! (`us_per_unit`) and a Canadian cost base (`ca_per_unit`). So each
//! jurisdiction's ledger is read here as every lot's shares times that
//! jurisdiction's per-share basis. These tests run the simulator without a
//! pooled Canadian cost book, where each lot keeps its own Canadian cost; the
//! pooled book is compared in `tax`'s tests.
//!
//! The simulator works in `f64` and the spec in whole cents, so amounts are
//! compared to a tolerance of a hundredth of a cent. Every input is invented.
//!
//! Production agrees with the spec on every rule tested here. A deemed sale
//! at death used to leave each lot's cost where it was, and cash beside lots
//! at the opening used to become value with no basis; the tests that pinned
//! those now test the corrected rules.

use cashflow::{CashflowEvent, TaxFacet};
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::household::HouseholdRole;
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::portfolio_state::{RuntimeAccount, RuntimeLot, Sleeve};
use sim::{
    Action, ActionKind, AllocationDecision, MCRunner, MockSampler, MockStrategy, PathResult,
    Strategy, StrategyView, WithdrawalDecision,
};
use std::collections::{BTreeMap, BTreeSet};

/// A hundredth of a cent.
const TOLERANCE: f64 = 1e-4;

/// The Canadian cost an opening lot of `shares` at `basis` a share holds: its
/// US basis at the reference rate, rounded to a cent where it was made.
fn opening_cost(shares: i64, basis: i64) -> f64 {
    portfolio::units::reference_cad_cost(Currency::new(Decimal::from(shares * basis)))
        .to_f64_lossy()
}

fn close(a: f64, b: f64) -> bool {
    (a - b).abs() <= TOLERANCE
}

/// Within a cent: the books hold Canada's cost of a purchase as its price
/// converted at the day's rate and rounded to a cent, where the measurement
/// converts the price itself.
fn within_a_cent(a: f64, b: f64) -> bool {
    within_cents(a, b, 1)
}

/// Within a cent for each of `lots`: the books hold each lot's cost, and
/// value a death's step-up or deemed sale, in whole cents.
fn within_cents(a: f64, b: f64, lots: usize) -> bool {
    (a - b).abs() <= 0.01 * lots as f64 + TOLERANCE
}

fn day(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// An invented household: one adult, and optionally a spouse or a child.
struct Household {
    log: EventLog,
    id: HouseholdId,
    owner: MemberId,
    other: Option<MemberId>,
}

#[derive(Clone, Copy, PartialEq)]
enum Other {
    Nobody,
    Spouse,
    Child,
}

fn household(other: Other) -> Household {
    let mut log = EventLog::in_memory();
    let id = HouseholdId::new();
    let owner = MemberId::new();
    let at = day(2026, 1, 1);
    let mut append = |envelope| log.append(envelope).unwrap();
    append(build_event(
        &HouseholdEvent::Founded {
            id,
            founding_member: owner,
        },
        EventId::new(),
        at,
        ingest(),
    ));
    append(build_person_event(
        &PersonEvent::Birthed {
            id: owner,
            dob: Date::from_ymd(1960, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        at,
        ingest(),
    ));
    let other_member = (other != Other::Nobody).then(MemberId::new);
    if let Some(member) = other_member {
        let (role, dob, sex) = match other {
            Other::Spouse => (HouseholdRole::Partner, (1962, 1, 1), Sex::Female),
            _ => (HouseholdRole::Child, (2010, 1, 1), Sex::Female),
        };
        append(build_event(
            &HouseholdEvent::MemberAdded {
                household: id,
                member,
                role,
            },
            EventId::new(),
            at,
            ingest(),
        ));
        append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(dob.0, dob.1, dob.2).unwrap(),
                citizenship: vec![],
                sex,
            },
            EventId::new(),
            at,
            ingest(),
        ));
        if other == Other::Spouse {
            append(build_event(
                &HouseholdEvent::MarriageRecorded {
                    household: id,
                    members: (owner, member),
                },
                EventId::new(),
                at,
                ingest(),
            ));
        }
    }
    Household {
        log,
        id,
        owner,
        other: other_member,
    }
}

/// Open a taxable account for `owner` holding, at the opening, one lot per
/// `(shares, basis per share, quote)` of the same fund, and no cash.
fn open_account(log: &mut EventLog, owner: MemberId, lots: &[(i64, i64, i64)]) -> AccountId {
    let account = AccountId::new();
    let at = day(2026, 1, 1);
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([owner]),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    for &(shares, basis, quote) in lots {
        log.append(build_trade_event(
            &TradeEvent::OpeningLot {
                account,
                symbol: Symbol::new("SYNTH_STOCKS"),
                lot_id: LotId::new(),
                quantity: Quantity::<Share>::new(Decimal::from(shares)),
                us_basis: Currency::new(Decimal::from(shares * basis)),
                ca_cost: portfolio::units::reference_cad_cost(Currency::new(Decimal::from(
                    shares * basis,
                ))),
                market_unit_price: Currency::new(Decimal::from(quote)),
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    }
    account
}

fn deceased(member: MemberId, household: HouseholdId, at: Timestamp) -> events::EventEnvelope {
    build_event(
        &HouseholdEvent::MemberDeceased {
            household,
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        at,
        Actor::System(SystemActor::Sampler(SamplerId("mortality".into()))),
    )
}

/// Spend `amount` each turn, or nothing.
fn spending(amount: i64) -> MockStrategy {
    let zero = Currency::new(Decimal::ZERO);
    MockStrategy::new(
        StrategyId("spec-basis".into()),
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::new(Decimal::from(amount)),
            zero,
            zero,
        )),
    )
}

/// Run the household over `turns` with the given deaths and no market
/// movement.
fn run(prior: &EventLog, deaths: Vec<events::EventEnvelope>, turns: Vec<Timestamp>) -> PathResult {
    run_with(prior, deaths, turns, spending(0))
}

fn run_with<S: Strategy>(
    prior: &EventLog,
    deaths: Vec<events::EventEnvelope>,
    turns: Vec<Timestamp>,
    strategy: S,
) -> PathResult {
    MCRunner::with_strategy_from_log(MockSampler::new(deaths), strategy, turns, prior)
        .expect("an invented household runs")
        .run_path(prior, 0)
}

fn incomes(log: &EventLog) -> Vec<CashflowEvent> {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .map(|e| cashflow::codec::decode(e).unwrap())
        .collect()
}

/// Every income line taxed as one of `facets`, summed, optionally only those
/// with the given id.
fn realized(log: &EventLog, facets: &[TaxFacet], id: Option<&str>) -> f64 {
    incomes(log)
        .into_iter()
        .filter_map(|event| match event {
            CashflowEvent::IncomeObserved {
                id: line,
                amount,
                facets: bag,
                ..
            } if facets.contains(&bag.tax) && id.is_none_or(|id| line.as_str() == id) => {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}

const US_GAINS: [TaxFacet; 2] = [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedSTCGUS];
const CA_GAINS: [TaxFacet; 1] = [TaxFacet::RealizedGainCA];

/// What one share of a lot is worth in US dollars today.
fn unit_price(sleeve: &Sleeve, lot: &RuntimeLot) -> f64 {
    sleeve.value() / sleeve.pricing_units() * lot.price_weight
}

fn sleeves(account: &RuntimeAccount) -> [&Sleeve; 2] {
    [&account.equity, &account.bond]
}

/// Each lot, with its sleeve, in order.
fn lots(account: &RuntimeAccount) -> impl Iterator<Item = (&Sleeve, &RuntimeLot)> {
    sleeves(account)
        .into_iter()
        .flat_map(|sleeve| sleeve.lots.iter().map(move |lot| (sleeve, lot)))
}

/// One jurisdiction's books for an account: its shares times its basis per
/// share. Cash beside lots is held as a lot of $1 units, so it is counted.
fn us_basis(account: &RuntimeAccount) -> f64 {
    account
        .lots_iter()
        .map(|lot| lot.quantity * lot.basis.us_per_unit)
        .sum()
}

fn ca_basis(account: &RuntimeAccount) -> f64 {
    account
        .lots_iter()
        .map(|lot| lot.quantity * lot.basis.ca_per_unit)
        .sum()
}

/// Two runs hold the same shares of every security and the same value: the
/// rules that differ between them moved no cash and no shares. Shares are
/// counted by security, not lot: lots a death gives one basis per share in
/// each country (a step-up to their value, Canada's pool) are one cohort,
/// which the floating-point book coalesces, a no-op on the books.
fn same_trades(a: &RuntimeAccount, b: &RuntimeAccount) {
    let shares = |account: &RuntimeAccount| {
        let mut held = BTreeMap::<String, f64>::new();
        for lot in account.lots_iter() {
            *held.entry(lot.symbol.as_str().to_string()).or_default() += lot.quantity;
        }
        held.into_iter().collect::<Vec<_>>()
    };
    assert_eq!(shares(a), shares(b), "the same shares of every security");
    assert_eq!(a.balance(), b.balance(), "the same value");
}

// --- A death: step-up, carryover, deemed sale --------------------------------

/// Two lots of the same fund quoted at $90: one bought at $60 (a gain) and
/// one at $120 (a loss).
const TWO_LOTS: [(i64, i64, i64); 2] = [(10, 60, 90), (20, 120, 90)];

/// At a spousal death the US steps every inherited lot's basis up (or down)
/// to its value, and Canada carries the cost base over to the spouse. The
/// spec's `stepUp` in the US ledger and no operation in the Canadian one.
/// Compared with the same household when nobody dies: the same shares, the
/// same value, the same Canadian cost, each US basis equal to its lot's value,
/// and nothing realized in either jurisdiction.
#[test]
fn a_spousal_death_steps_up_the_us_basis_and_carries_the_canadian_cost_over() {
    let mut household = household(Other::Spouse);
    let account = open_account(&mut household.log, household.owner, &TWO_LOTS);
    let turns = vec![day(2026, 2, 1), day(2026, 3, 1), day(2026, 4, 1)];
    let alive = run(&household.log, vec![], turns.clone());
    let died = run(
        &household.log,
        vec![deceased(household.owner, household.id, day(2026, 3, 1))],
        turns,
    );
    let before = alive.portfolio_state.account(&account).unwrap();
    let after = died.portfolio_state.account(&account).unwrap();
    same_trades(before, after);

    // Stepped to one value a share in the US and at one cost a share in
    // Canada's pool, the two lots are one cohort, which the floating-point
    // book coalesces; Canada's cost carries over in total (below).
    for (sleeve, new) in lots(after) {
        let value = unit_price(sleeve, new);
        assert!(
            within_a_cent(new.quantity * new.basis.us_per_unit, new.quantity * value),
            "the US basis is the lot's value: {} against {value}",
            new.basis.us_per_unit
        );
    }
    let stepped: f64 = lots(before)
        .map(|(sleeve, old)| old.quantity * (unit_price(sleeve, old) - old.basis.us_per_unit))
        .sum();
    // One lot stepped up and one stepped down; the books moved by the sum,
    // each lot's value in whole cents.
    assert!(within_cents(us_basis(after) - us_basis(before), stepped, 2));
    assert!(within_cents(us_basis(after), after.balance(), 2));
    assert!(within_cents(ca_basis(after), ca_basis(before), 2));

    for facets in [&US_GAINS[..], &CA_GAINS, &[TaxFacet::DeemedDispositionGain]] {
        assert_eq!(
            realized(&died.log, facets, None),
            0.0,
            "nothing is realized"
        );
    }
}

/// At the last death Canada deems every non-registered lot sold at its value.
/// The spec's `deemSale` realizes the value less the basis. Measured in
/// Canadian dollars at the simulator's tax rate, the gain production reports
/// is that, summed over a gain lot and a loss lot, to the cent of each: the
/// books value the shares, and hold their cost, in whole cents.
#[test]
fn a_last_death_realizes_value_less_canadian_cost() {
    let mut household = household(Other::Nobody);
    let account = open_account(&mut household.log, household.owner, &TWO_LOTS);
    let turns = vec![day(2026, 2, 1), day(2026, 3, 1)];
    let alive = run(&household.log, vec![], turns.clone());
    let died = run(
        &household.log,
        vec![deceased(household.owner, household.id, day(2026, 3, 1))],
        turns,
    );
    let before = alive.portfolio_state.account(&account).unwrap();
    let fx = died.portfolio_state.tax_cad_to_usd();
    let expected: f64 = lots(before)
        .map(|(sleeve, lot)| lot.quantity * (unit_price(sleeve, lot) / fx - lot.basis.ca_per_unit))
        .sum();
    let reported = realized(&died.log, &[TaxFacet::DeemedDispositionGain], None);
    assert!(
        within_cents(reported, expected, 2),
        "deemed gain {reported}, value less cost {expected}"
    );
    assert!(expected != 0.0, "the example has something to realize");
    assert_eq!(realized(&died.log, &US_GAINS, None), 0.0);
}

/// The spec's deemed sale gives each lot its value as its basis, so the gain
/// it realized is not realized again. Production reports the gain at the
/// cost the lots had, then gives each lot its value as its Canadian cost and,
/// by the US step-up, as its US basis. Canada's books move by exactly the
/// gain reported, and nothing is realized in the US. This holds at the last
/// death too, where the path then ends.
#[test]
fn a_deemed_sale_gives_each_lot_its_value_as_its_cost_and_basis() {
    let mut household = household(Other::Nobody);
    let account = open_account(&mut household.log, household.owner, &TWO_LOTS);
    let turns = vec![day(2026, 2, 1), day(2026, 3, 1)];
    let alive = run(&household.log, vec![], turns.clone());
    let died = run(
        &household.log,
        vec![deceased(household.owner, household.id, day(2026, 3, 1))],
        turns,
    );
    let before = alive.portfolio_state.account(&account).unwrap();
    let after = died.portfolio_state.account(&account).unwrap();
    same_trades(before, after);
    let fx = died.portfolio_state.tax_cad_to_usd();
    for (sleeve, lot) in lots(after) {
        let value = unit_price(sleeve, lot);
        assert!(
            close(lot.basis.ca_per_unit, value / fx),
            "the Canadian cost is the lot's value: {} against {}",
            lot.basis.ca_per_unit,
            value / fx
        );
        assert!(
            close(lot.basis.us_per_unit, value),
            "the US basis is the lot's value"
        );
    }
    let deemed = realized(&died.log, &[TaxFacet::DeemedDispositionGain], None);
    assert!(deemed != 0.0, "the example has something to realize");
    assert!(
        within_a_cent(ca_basis(after) - ca_basis(before), deemed),
        "Canada's books move by the gain the deemed sale reports: {} against {deemed}",
        ca_basis(after) - ca_basis(before)
    );
    assert!(within_cents(ca_basis(after) * fx, after.balance(), 2));
    assert!(within_cents(us_basis(after), after.balance(), 2));
    assert_eq!(realized(&died.log, &US_GAINS, None), 0.0);
}

/// When the owner dies with no spouse but someone else in the household is
/// alive, production deems the owner's lots sold and carries on, spending
/// from the account, which has passed to the child, the household's heir by
/// default. The death comes after the month's spending, as the step orders:
/// the shares sold that month are the owner's, sold at $90 against the $60
/// paid, and the death deems only the shares left, at their value at the
/// month's close. Each of those lots' cost and US basis is then that value.
/// So every share sold afterwards realizes only what its price moved since
/// the death: the value at the death less the $60 a share paid, less, in
/// each jurisdiction, than the same sale with nobody dead.
///
/// The mock strategy leaves the account's value where it was after each
/// withdrawal, so the price drifts up as shares are sold; it does so with or
/// without the death, and the comparison is between the two.
#[test]
fn a_later_sale_realizes_only_what_the_price_moved_after_a_deemed_sale() {
    let mut household = household(Other::Child);
    assert!(household.other.is_some());
    // 100 shares bought at $60, quoted at $90.
    let account = open_account(&mut household.log, household.owner, &[(100, 60, 90)]);
    let turns = vec![day(2026, 2, 1), day(2026, 3, 1), day(2026, 4, 1)];
    let death = || vec![deceased(household.owner, household.id, day(2026, 2, 1))];
    let alive = run_with(&household.log, vec![], turns.clone(), spending(1_000));
    let died = run_with(&household.log, death(), turns.clone(), spending(1_000));
    // The month of the death alone: what the death found.
    let that_month = run_with(
        &household.log,
        death(),
        turns[..1].to_vec(),
        spending(1_000),
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let at_death = that_month.portfolio_state.account(&account).unwrap();
    let left: f64 = at_death.lots_iter().map(|lot| lot.quantity).sum();
    assert!(
        left < 100.0,
        "the death month's spending sold shares before it"
    );
    let value_at_death = at_death.balance() / left;
    // The death deems the shares left after the month's spending sold.
    let deemed = realized(&died.log, &[TaxFacet::DeemedDispositionGain], None);
    assert!(
        within_a_cent(
            deemed,
            left * value_at_death / fx - opening_cost(100, 60) * left / 100.0
        ),
        "deemed gain {deemed}"
    );
    // The path goes on, and shares are sold after the death.
    let held = died.portfolio_state.account(&account).unwrap();
    let sold_after: f64 = left - held.lots_iter().map(|lot| lot.quantity).sum::<f64>();
    assert!(sold_after > 1.0);
    same_trades(alive.portfolio_state.account(&account).unwrap(), held);
    // The shares still held carry the value at the death.
    assert!(
        held.lots_iter().all(|lot| within_a_cent(
            lot.quantity * lot.basis.ca_per_unit * fx,
            lot.quantity * value_at_death
        ) && within_a_cent(
            lot.quantity * lot.basis.us_per_unit,
            lot.quantity * value_at_death
        )),
        "the cost and the US basis are the value at the death"
    );
    // Those sales realize less than without the death: in Canada, by the
    // value at the death less the cost a share opened with, each run's sales
    // and the death's value in whole cents on the books.
    let ca = realized(&died.log, &CA_GAINS, None);
    let ca_alive = realized(&alive.log, &CA_GAINS, None);
    assert!(
        within_cents(
            ca,
            ca_alive - sold_after * (value_at_death / fx - opening_cost(100, 60) / 100.0),
            2
        ),
        "Canada: {ca} realized, {ca_alive} without the death"
    );
    let us = realized(&died.log, &US_GAINS, None);
    let us_alive = realized(&alive.log, &US_GAINS, None);
    assert!(
        within_cents(us, us_alive - sold_after * (value_at_death - 60.0), 2),
        "US: {us} realized, {us_alive} without the death"
    );
}

/// Cash an account holds beside its lots at the opening stays cash. In the
/// spec, cash is cash and a purchase turns cash into basis one for one
/// (`buy_conserves`), so the opening's books are $9,000 of cash plus $9,000
/// of basis. Production holds the cash in the safe sleeve as 90 shares
/// at $100 each with a $100 basis, so its books are $18,000 of
/// basis on $18,000 of value. The stock lot keeps its quote, and at the last
/// death the deemed sale of lots worth their basis realizes nothing, as the
/// spec's does.
#[test]
fn opening_cash_beside_a_lot_stays_cash_with_its_amount_as_basis() {
    let mut household = household(Other::Nobody);
    // 100 shares bought at $90 and quoted at $90: no gain in them.
    let account = open_account(&mut household.log, household.owner, &[(100, 90, 90)]);
    household
        .log
        .append(build_account_event(
            &AccountEvent::OpeningCash {
                id: account,
                amount: Currency::new(Decimal::from(9_000)),
            },
            EventId::new(),
            day(2026, 1, 1),
            ingest(),
        ))
        .unwrap();
    let turns = vec![day(2026, 2, 1), day(2026, 3, 1)];
    let alive = run(&household.log, vec![], turns.clone());
    let held = alive.portfolio_state.account(&account).unwrap();
    let fx = alive.portfolio_state.tax_cad_to_usd();
    assert!(close(held.balance(), 18_000.0));
    assert!(
        close(held.bond.value(), 9_000.0),
        "the cash is in the safe sleeve"
    );
    for (sleeve, lot) in lots(held) {
        let (shares, price) = match lot.symbol.as_str() {
            "SYNTH_STOCKS" => (100.0, 90.0),
            "SYNTH_BONDS" => (90.0, 100.0),
            other => panic!("unexpected opening security {other}"),
        };
        assert!(close(lot.quantity, shares));
        assert!(close(lot.basis.us_per_unit, price));
        assert!(
            close(unit_price(sleeve, lot), price),
            "each lot keeps its quote"
        );
    }
    assert!(
        close(us_basis(held), 18_000.0),
        "the cash has its amount as basis"
    );
    assert!(
        within_a_cent(ca_basis(held), opening_cost(100, 90) + 9_000.0 / fx),
        "{} against {}",
        ca_basis(held),
        opening_cost(100, 90) + 9_000.0 / fx
    );
    let died = run(
        &household.log,
        vec![deceased(household.owner, household.id, day(2026, 3, 1))],
        turns,
    );
    // The lot is worth its basis, so the deemed sale realizes only its
    // Canadian cost's rounding to a cent, and nothing on the cash.
    let deemed = realized(&died.log, &[TaxFacet::DeemedDispositionGain], None);
    assert!(
        within_a_cent(deemed, 9_000.0 / fx - opening_cost(100, 90)),
        "the cash is not deemed a gain: {deemed}"
    );
}

// --- A sale inside a window: a deferred loss ---------------------------------

/// Sell at a loss on the first turn by halving the stock fraction, then buy
/// back on every later turn by raising it again.
struct SellThenBuyBack {
    emits: Vec<ActionKind>,
    first: Timestamp,
    buy_back_to: f32,
}

impl SellThenBuyBack {
    fn new(first: Timestamp, buy_back_to: f32) -> Self {
        SellThenBuyBack {
            emits: vec![ActionKind::Allocation],
            first,
            buy_back_to,
        }
    }
}

impl Strategy for SellThenBuyBack {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("sell-then-buy-back".into())
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let stock_fraction = if t == self.first {
            0.5
        } else {
            self.buy_back_to
        };
        vec![Action::Allocation(AllocationDecision {
            stock_fraction,
            per_account: BTreeMap::new(),
        })]
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

/// 100 shares bought at $500 and quoted at $400. Half are sold on June 1 at
/// a loss of $5,000, and shares are bought back on `buy_back`. The US matches
/// the loss as soon as the shares are bought back; Canada once the period has
/// ended, from what is held then (ITA s. 54(b)), at the first turn after its
/// last day, July 1, which is added when the buy-back is before it.
fn washed(buy_back: Timestamp, buy_back_to: f32) -> (PathResult, PathResult, AccountId) {
    let mut household = household(Other::Nobody);
    let account = open_account(&mut household.log, household.owner, &[(100, 500, 400)]);
    let first = day(2027, 6, 1);
    let opening = run(&household.log, vec![], vec![day(2027, 5, 1)]);
    let closed = day(2027, 7, 2);
    let mut turns = vec![first, buy_back];
    if buy_back < closed {
        turns.push(closed);
    }
    let result = run_with(
        &household.log,
        vec![],
        turns,
        SellThenBuyBack::new(first, buy_back_to),
    );
    (opening, result, account)
}

/// The deferred loss in each jurisdiction, and the basis the replacement lots
/// gained above what was paid for them. Canada averages the cost of identical
/// shares (ITA s. 47(1)): where it pools, the shares held from the opening and
/// the replacement share one cost per share, so its addition is the account's
/// whole Canadian cost less the opening's cost of the shares still held from
/// it and what the replacement cost.
struct Deferral {
    us_reversed: f64,
    ca_reversed: f64,
    us_added: f64,
    ca_added: f64,
}

fn deferral(
    opening: &PathResult,
    result: &PathResult,
    account: AccountId,
    bought: Date,
) -> Deferral {
    let state = &result.portfolio_state;
    let fx = state.tax_cad_to_usd();
    let held = state.account(&account).unwrap();
    let opened = opening.portfolio_state.account(&account).unwrap();
    let equity = |lot: &&RuntimeLot| lot.asset_class == domain::asset_class::AssetClass::Equity;
    let (mut us_added, mut ca_added) = (0.0, 0.0);
    for (sleeve, lot) in lots(held).filter(|(_, lot)| equity(lot)) {
        ca_added += lot.quantity * lot.basis.ca_per_unit;
        if lot.purchased_at == Some(bought) {
            let paid = unit_price(sleeve, lot);
            us_added += lot.quantity * (lot.basis.us_per_unit - paid);
            ca_added -= lot.quantity * paid / fx;
        } else if let Some(was) = opened.lots_iter().find(|was| was.id == lot.id) {
            ca_added -= lot.quantity * was.basis.ca_per_unit;
        }
    }
    Deferral {
        us_reversed: realized(&result.log, &US_GAINS, Some("wash_sale_reversal")),
        ca_reversed: realized(&result.log, &CA_GAINS, Some("wash_sale_reversal")),
        us_added,
        ca_added,
    }
}

/// Each jurisdiction's books balance over the run, as `run_balances` says:
/// with no cash moving in or out, basis at the end is the opening's plus
/// everything realized, the deferral included.
fn books_balance(opening: &PathResult, result: &PathResult, account: AccountId) {
    let start = opening.portfolio_state.account(&account).unwrap();
    let end = result.portfolio_state.account(&account).unwrap();
    let us = realized(&result.log, &US_GAINS, None);
    let ca = realized(&result.log, &CA_GAINS, None);
    assert!(
        close(us_basis(end), us_basis(start) + us),
        "US basis {} is the opening's {} plus {us} realized",
        us_basis(end),
        us_basis(start)
    );
    assert!(
        close(ca_basis(end), ca_basis(start) + ca),
        "Canadian cost {} is the opening's {} plus {ca} realized",
        ca_basis(end),
        ca_basis(start)
    );
}

/// The whole loss is deferred in both jurisdictions, and in each it
/// reappears exactly in the replacement lots' basis.
#[test]
fn a_washed_loss_reappears_in_the_replacement_basis_in_each_jurisdiction() {
    let buy_back = day(2027, 6, 20);
    let (opening, result, account) = washed(buy_back, 1.0);
    let found = deferral(&opening, &result, account, buy_back.date());
    assert!(found.us_reversed > 0.0 && found.ca_reversed > 0.0);
    assert!(
        close(found.us_added, found.us_reversed),
        "US: {} added, {} reversed",
        found.us_added,
        found.us_reversed
    );
    assert!(
        within_a_cent(found.ca_added, found.ca_reversed),
        "Canada: {} added, {} reversed",
        found.ca_added,
        found.ca_reversed
    );
    books_balance(&opening, &result, account);
}

/// Buying back 5 of the 50 shares defers only part of the loss. What is
/// deferred still reappears exactly in the replacement's basis.
#[test]
fn a_partly_washed_loss_reappears_in_the_replacement_basis_in_each_jurisdiction() {
    let buy_back = day(2027, 6, 20);
    let (opening, result, account) = washed(buy_back, 0.55);
    let found = deferral(&opening, &result, account, buy_back.date());
    let loss = -realized(&result.log, &US_GAINS, None) - found.us_reversed;
    assert!(found.us_reversed > 0.0 && found.us_reversed < loss);
    assert!(close(found.us_added, found.us_reversed));
    assert!(within_a_cent(found.ca_added, found.ca_reversed));
    books_balance(&opening, &result, account);
}

/// Bought back after the window closes, nothing is deferred, the replacement
/// lot's basis is what was paid for it, and the books still balance. This
/// checks the measurement as much as the rule.
#[test]
fn a_loss_outside_the_window_is_not_deferred() {
    let buy_back = day(2027, 8, 1);
    let (opening, result, account) = washed(buy_back, 1.0);
    let found = deferral(&opening, &result, account, buy_back.date());
    assert_eq!(found.us_reversed, 0.0);
    assert_eq!(found.ca_reversed, 0.0);
    assert!(close(found.us_added, 0.0) && within_a_cent(found.ca_added, 0.0));
    books_balance(&opening, &result, account);
}

//! Does production pay a household need the way `shared/spec` says?
//!
//! `Merrillfront/Simulator/Funding/Spec.lean` specifies funding. A policy lists the
//! accounts that may pay for a need, in the order they pay; an account it does
//! not list is reserved. `fund` pays from the listed accounts in turn, each
//! giving all its cash or what is still due, whichever is less, and reports
//! what is left unpaid. It proves:
//!
//! * a reserved account is never touched (`fund_reserved`);
//! * no account gives more than it holds (`fund_accepted`);
//! * what is paid and what is left unpaid add up to what was due, and what is
//!   paid leaves the household's cash (`fund_paid`, `fund_totalCash`);
//! * what is left unpaid is what was due less what the listed accounts hold,
//!   so the need is paid in full whenever they hold enough (`fund_unpaid`);
//! * if an account was drawn on, every account before it is empty
//!   (`fund_in_order`);
//! * a need the accounts cannot pay is spent less: funding is never refused,
//!   the household consumes what was paid, and what is left unpaid is
//!   reported (`fund_consumed`).
//!
//! Which accounts a policy lists, and in what order, is given to the spec.
//! Production decides it from a `FundingPolicy` (which accounts may fund at
//! all), the drain tier of each account type, and, for a tax bill, which
//! accounts were proposed. Each test below states the list production's own
//! documentation says it uses, gives it to `spec_fund`, and compares.
//!
//! The spec's `fund` is not extracted to Rust; `spec_fund` transcribes it.
//! Accounts hold only cash here, so what an account holds is its cash, as in
//! the spec. Every input is invented. Where production does not do what the
//! spec says, a test pins what it does instead, and says so.

use cashflow::{TaxJurisdiction, TaxYear};
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, AccountHoldings, Holdings, build_account_event};
use proptest::prelude::*;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::{Action, ExogenousDebitKind, TaxObligation};
use sim::action_rewriter::ActionRewriter;
use sim::portfolio_state::PortfolioState;
use sim::portfolio_state::funding::{FundingPolicy, tax_drain_tier};
use sim::view::SimView;
use sim::{MCRunner, MockSampler, StrategyView, WithdrawalDecision};
use std::collections::{BTreeMap, BTreeSet};
use strategy::disability_insurance::{DisabilityInsurancePolicy, WithDisabilityInsurance};
use tax_optimize::sequencing::TaxAwareSequencer;
use testkit::{
    MonthlyIncome, append_birthed, append_founded, append_recurring_income, ingest_actor,
    own_occ_terms, salary_facets_in,
};

/// A hundredth of a cent, in dollars.
const TOLERANCE: f64 = 1e-4;

/// An account, its type, and the cents it holds.
type Held = (AccountId, AccountType, u64);

/// The same, and whether a tax bill proposes it.
type Billed = (AccountId, AccountType, u64, bool);

/// The spec's `fund`, transcribed: pay `due` from `order` in turn, each
/// account giving all its cash or what is still due, whichever is less. Gives
/// the withdrawals in order, leaving out an account that gives nothing, and
/// what is left unpaid. Amounts are cents.
fn spec_fund<K: Copy + Ord>(
    cash: &BTreeMap<K, u64>,
    order: &[K],
    due: u64,
) -> (Vec<(K, u64)>, u64) {
    let mut draws = Vec::new();
    let mut due = due;
    for account in order {
        let paid = due.min(cash[account]);
        if paid != 0 {
            draws.push((*account, paid));
        }
        due -= paid;
    }
    (draws, due)
}

fn dollars(cents: u64) -> Decimal {
    Decimal::new(cents as i64, 2)
}

fn cents(amount: Currency<USD>) -> Decimal {
    amount.amount() * Decimal::from(100)
}

fn usd_cents(cents: u64) -> Currency<USD> {
    Currency::new(dollars(cents))
}

/// What the spec's withdrawals come to, as production reports an
/// attribution: an amount per account.
fn as_attribution<K: Ord>(draws: Vec<(K, u64)>) -> BTreeMap<K, Decimal> {
    draws
        .into_iter()
        .map(|(account, paid)| (account, Decimal::from(paid)))
        .collect()
}

/// An account in a generated household. `Unknown` stands for an account the
/// tax-aware sequencer was not told about, such as an overlay's own account.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Kind {
    Known(AccountType),
    Unknown,
}

/// The account types used here. A 529 plan needs a beneficiary.
fn kind(beneficiary: MemberId) -> impl Strategy<Value = AccountType> {
    prop_oneof![
        Just(AccountType::Cash),
        Just(AccountType::Taxable),
        Just(AccountType::CaNonRegistered),
        Just(AccountType::Tfsa),
        Just(AccountType::TraditionalIra),
        Just(AccountType::RothIra),
        Just(AccountType::Plan529 { beneficiary }),
    ]
}

/// Up to $20,000.00, often exactly nothing.
fn balance() -> impl Strategy<Value = u64> {
    prop_oneof![1 => Just(0u64), 4 => 1u64..=2_000_000]
}

/// What is due. Random amounts almost never land on exactly what the listed
/// accounts hold, which is where an off-by-one would hide, so some are placed
/// there on purpose: `extra` is 0 for exactly all of it and 1 for a cent more.
#[derive(Debug, Clone, Copy)]
enum Due {
    Exactly(u64),
    AllHeld { extra: u64 },
}

impl Due {
    fn resolve(self, available: u64) -> u64 {
        match self {
            Due::Exactly(due) => due,
            Due::AllHeld { extra } => available + extra,
        }
    }
}

fn due() -> impl Strategy<Value = Due> {
    prop_oneof![
        3 => (0u64..=6_000_000).prop_map(Due::Exactly),
        1 => (0u64..=1).prop_map(|extra| Due::AllHeld { extra }),
    ]
}

fn spending(cents: u64) -> WithdrawalDecision {
    WithdrawalDecision::new(
        usd_cents(cents),
        Currency::zero(),
        Currency::zero(),
        BTreeMap::new(),
    )
}

// ---------------------------------------------------------------------------
// The tax-aware sequencer: which accounts pay for spending.
// ---------------------------------------------------------------------------
//
// `TaxAwareSequencer` is offered the accounts the funding policy lets pay
// (`PortfolioState::can_fund`; the adapter filters them), and drains them by
// tier and then `AccountId`: cash, taxable, TFSA, tax-deferred, Roth. A 529
// plan, and an account it was not told about, are skipped. So its list is the
// offered accounts of tier 0 to 4, sorted by tier and id. What they cannot
// pay it reports unpaid.

fn sequencer_order(accounts: &[(AccountId, Kind, u64)]) -> Vec<AccountId> {
    let mut ranked: Vec<(u8, AccountId)> = accounts
        .iter()
        .map(|(id, kind, _)| {
            let tier = match kind {
                Kind::Known(t) => tax_drain_tier(Some(t)),
                Kind::Unknown => tax_drain_tier(None),
            };
            (tier, *id)
        })
        .filter(|(tier, _)| *tier < 5)
        .collect();
    ranked.sort();
    ranked.into_iter().map(|(_, id)| id).collect()
}

fn sequencer(accounts: &[(AccountId, Kind, u64)]) -> TaxAwareSequencer {
    TaxAwareSequencer::new(
        accounts
            .iter()
            .filter_map(|(id, kind, _)| match kind {
                Kind::Known(t) => Some((*id, *t)),
                Kind::Unknown => None,
            })
            .collect(),
    )
}

fn balances(accounts: &[(AccountId, Kind, u64)]) -> Vec<(AccountId, f64)> {
    accounts
        .iter()
        .map(|(id, _, cash)| (*id, *cash as f64 / 100.0))
        .collect()
}

/// What the sequencer pays from each account, and what it reports unpaid, in
/// cents.
fn sequence(
    accounts: &[(AccountId, Kind, u64)],
    decision: &WithdrawalDecision,
) -> (BTreeMap<AccountId, Decimal>, Decimal) {
    let balances = balances(accounts);
    let sequenced =
        sequencer(accounts).rewrite_attribution(decision, balances.iter().map(|(id, b)| (id, *b)));
    (
        sequenced
            .attribution
            .into_iter()
            .map(|(id, amount)| (id, cents(amount)))
            .collect(),
        cents(sequenced.unpaid),
    )
}

fn household(beneficiary: MemberId) -> impl Strategy<Value = (Vec<(AccountId, Kind, u64)>, Due)> {
    let account = (
        prop_oneof![6 => kind(beneficiary).prop_map(Kind::Known), 1 => Just(Kind::Unknown)],
        balance(),
    );
    (prop::collection::vec(account, 1..=5), due()).prop_map(|(accounts, due)| {
        (
            accounts
                .into_iter()
                .map(|(kind, cash)| (AccountId::new(), kind, cash))
                .collect(),
            due,
        )
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The sequencer pays exactly what the spec's `fund` pays, from the same
    /// accounts, and reports the same amount unpaid, whether or not the
    /// accounts it ranks hold enough.
    #[test]
    fn the_sequencer_pays_what_fund_pays(
        (accounts, due) in household(MemberId::new())
    ) {
        let order = sequencer_order(&accounts);
        let cash: BTreeMap<AccountId, u64> =
            accounts.iter().map(|(id, _, cash)| (*id, *cash)).collect();
        let available: u64 = order.iter().map(|id| cash[id]).sum();
        let due = due.resolve(available);
        let (draws, unpaid) = spec_fund(&cash, &order, due);
        let production = sequence(&accounts, &spending(due));
        prop_assert_eq!(production, (as_attribution(draws), Decimal::from(unpaid)));
    }
}

/// A taxable account holds $1,000.00, a Roth IRA $1,000.00 and a 529 plan
/// $10,000.00, under the legacy policy that lets every account pay, and
/// $3,000.00 is due. The sequencer pays the $2,000.00 the two it ranks hold,
/// taxable first, and reports $1,000.00 unpaid, as the spec does. The fold
/// must still be given the whole $3,000.00, so it is asked of the same two
/// accounts in proportion to what they hold, $1,500.00 each, for the month's
/// pay to cover what it can. The 529 plan, which the sequencer never ranks, is
/// not asked for anything. It used to be: the sequencer returned nothing and
/// the strategy's proportional split, 529 plan included, was kept.
#[test]
fn the_sequencer_pays_what_its_accounts_hold_and_reports_the_rest() {
    let taxable = AccountId::new();
    let roth = AccountId::new();
    let plan_529 = AccountId::new();
    let accounts = [
        (taxable, Kind::Known(AccountType::Taxable), 100_000),
        (roth, Kind::Known(AccountType::RothIra), 100_000),
        (
            plan_529,
            Kind::Known(AccountType::Plan529 {
                beneficiary: MemberId::new(),
            }),
            1_000_000,
        ),
    ];
    let order = sequencer_order(&accounts);
    assert_eq!(order, vec![taxable, roth]);
    let cash: BTreeMap<AccountId, u64> = accounts.iter().map(|(id, _, c)| (*id, *c)).collect();
    let (draws, unpaid) = spec_fund(&cash, &order, 300_000);
    assert_eq!(draws, vec![(taxable, 100_000), (roth, 100_000)]);
    assert_eq!(unpaid, 100_000);
    assert_eq!(
        sequence(&accounts, &spending(300_000)),
        (as_attribution(draws), Decimal::from(unpaid))
    );

    let balances = balances(&accounts);
    let fold = sequencer(&accounts)
        .attribution_for_fold(&spending(300_000), balances.iter().map(|(id, b)| (id, *b)));
    assert_eq!(
        fold,
        BTreeMap::from([
            (taxable, Currency::new(Decimal::from(1_500))),
            (roth, Currency::new(Decimal::from(1_500))),
        ])
    );
}

/// Disagreement. An amount the strategy gave an account the sequencer was not
/// told about is kept as it was given, whatever that account holds. Here $1,600
/// goes to an unranked account holding $1,000, and the remaining $3,400 comes
/// from cash. The spec never draws on an account its list leaves out, and
/// never takes more than an account holds. In production the unranked account
/// is an overlay's own cash sleeve; the one overlay that routes spending to
/// its sleeve today, `FlexSleevePolicy`, caps the amount at what the sleeve
/// holds before the sequencer sees it.
#[test]
fn the_sequencer_keeps_an_unranked_accounts_amount_whatever_it_holds() {
    let cash = AccountId::new();
    let sleeve = AccountId::new();
    let accounts = [
        (cash, Kind::Known(AccountType::Cash), 1_000_000),
        (sleeve, Kind::Unknown, 100_000),
    ];
    let decision = WithdrawalDecision::new(
        Currency::new(Decimal::from(5_000)),
        Currency::zero(),
        Currency::zero(),
        BTreeMap::from([
            (cash, Currency::new(Decimal::from(3_400))),
            (sleeve, Currency::new(Decimal::from(1_600))),
        ]),
    );
    let (split, unpaid) = sequence(&accounts, &decision);
    assert_eq!(unpaid, Decimal::ZERO, "cash covers the rest");
    assert_eq!(split[&sleeve], Decimal::from(160_000));
    assert!(split[&sleeve] > Decimal::from(accounts[1].2));
    assert_eq!(split[&cash], Decimal::from(340_000));
}

// ---------------------------------------------------------------------------
// Paying a tax bill, through the runner.
// ---------------------------------------------------------------------------
//
// The runner pays an assessed tax bill (`ExogenousDebitKind::Tax`) from the
// accounts that may pay tax (`PortfolioState::can_pay_tax`: those the funding
// policy lets fund, less overlay cash), of tier 0 to 4, holding something. It
// sorts them by whether the bill proposed them (proposed first), then tier,
// then id, and draws on each in turn. What it cannot pay is carried as unpaid
// tax (`unpaid_tax_usd`). The runner's code is private, so this drives it
// through `MCRunner` for one month, with nothing else happening.

fn day(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

/// A strategy that does nothing, under a given funding policy.
struct Idle(FundingPolicy);

impl sim::strategy::Strategy for Idle {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("idle".into())
    }
    fn funding_policy(&self) -> FundingPolicy {
        self.0.clone()
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(&self, _: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
        Vec::new()
    }
}

/// Puts one tax bill in the month's actions.
struct Bill(Action);

impl ActionRewriter for Bill {
    fn rewrite(&mut self, mut actions: Vec<Action>, _: &SimView<'_>, _: Timestamp) -> Vec<Action> {
        actions.push(self.0.clone());
        actions
    }
}

/// Opens accounts that hold only cash when the plan opens.
fn open(log: &mut EventLog, member: MemberId, accounts: &[Held]) {
    let at = day(2026, 1, 1);
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    for (id, account_type, cash) in accounts {
        for event in [
            AccountEvent::Opened {
                id: *id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: *account_type,
                brokerage: None,
                opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            AccountEvent::OpeningCash {
                id: *id,
                amount: usd_cents(*cash),
            },
        ] {
            log.append(build_account_event(
                &event,
                EventId::new(),
                at,
                actor.clone(),
            ))
            .unwrap();
        }
    }
}

/// Whether the funding policy lets an account of this type pay. Under the
/// legacy policy every account may; under `UnrestrictedOnly` only cash and
/// taxable accounts may, and retirement, TFSA and 529 accounts are reserved.
fn permitted(policy: &FundingPolicy, account_type: AccountType) -> bool {
    match policy {
        FundingPolicy::Legacy => true,
        _ => matches!(
            account_type,
            AccountType::Cash | AccountType::Taxable | AccountType::CaNonRegistered
        ),
    }
}

/// The list the runner pays a tax bill from.
fn tax_order(
    policy: &FundingPolicy,
    accounts: &[Held],
    proposed: &BTreeSet<AccountId>,
) -> Vec<AccountId> {
    let mut ranked: Vec<(bool, u8, AccountId)> = accounts
        .iter()
        .filter(|(_, t, _)| permitted(policy, *t))
        .map(|(id, t, _)| (!proposed.contains(id), tax_drain_tier(Some(t)), *id))
        .filter(|(_, tier, _)| *tier < 5)
        .collect();
    ranked.sort();
    ranked.into_iter().map(|(_, _, id)| id).collect()
}

/// Each account's cash and the unpaid tax after the runner pays `due`.
fn pay_tax(
    policy: FundingPolicy,
    accounts: &[Held],
    proposed: &BTreeSet<AccountId>,
    due: u64,
) -> (BTreeMap<AccountId, f64>, f64) {
    let mut prior = EventLog::in_memory();
    open(&mut prior, MemberId::new(), accounts);
    let bill = Action::ExogenousDebit {
        per_account_attribution: proposed.iter().map(|id| (*id, usd_cents(due))).collect(),
        kind: ExogenousDebitKind::Tax {
            payments: vec![TaxObligation {
                jurisdiction: TaxJurisdiction::Us,
                year: TaxYear(2026),
                amount: usd_cents(due),
            }],
        },
    };
    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        Idle(policy),
        vec![day(2027, 1, 1)],
        &prior,
    )
    .unwrap();
    let result = runner
        .run_path_with_rewriter(&prior, 0, &mut Bill(bill))
        .unwrap();
    let book = &result.portfolio_state;
    let cash = accounts
        .iter()
        .map(|(id, _, _)| (*id, book.account(id).unwrap().balance()))
        .collect();
    (cash, book.unpaid_tax_usd())
}

fn tax_household() -> impl Strategy<Value = (FundingPolicy, Vec<Billed>, Due)> {
    let beneficiary = MemberId::new();
    let policy = prop_oneof![
        Just(FundingPolicy::Legacy),
        Just(FundingPolicy::UnrestrictedOnly)
    ];
    let account = (kind(beneficiary), balance(), any::<bool>());
    (policy, prop::collection::vec(account, 1..=5), due()).prop_map(|(policy, accounts, due)| {
        (
            policy,
            accounts
                .into_iter()
                .map(|(t, cash, proposed)| (AccountId::new(), t, cash, proposed))
                .collect(),
            due,
        )
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// The runner pays a tax bill exactly as the spec's `fund` does, from the
    /// list above: the same amount from each account, nothing from a reserved
    /// one, and what is left unpaid carried as unpaid tax.
    #[test]
    fn the_runner_pays_a_tax_bill_as_fund_does(
        (policy, generated, due) in tax_household()
    ) {
        let accounts: Vec<_> = generated.iter().map(|(id, t, c, _)| (*id, *t, *c)).collect();
        let proposed: BTreeSet<_> =
            generated.iter().filter(|g| g.3).map(|(id, ..)| *id).collect();
        let order = tax_order(&policy, &accounts, &proposed);
        let cash: BTreeMap<AccountId, u64> = accounts.iter().map(|(id, _, c)| (*id, *c)).collect();
        let available: u64 = order.iter().map(|id| cash[id]).sum();
        let due = due.resolve(available);
        let (draws, unpaid) = spec_fund(&cash, &order, due);
        let draws: BTreeMap<_, _> = draws.into_iter().collect();

        let (after, unpaid_tax) = pay_tax(policy, &accounts, &proposed, due);
        for (id, _, held) in &accounts {
            let expected = (held - draws.get(id).copied().unwrap_or(0)) as f64 / 100.0;
            prop_assert!(
                (after[id] - expected).abs() <= TOLERANCE,
                "account {:?}: {} left, the spec leaves {}", id, after[id], expected
            );
        }
        prop_assert!(
            (unpaid_tax - unpaid as f64 / 100.0).abs() <= TOLERANCE,
            "unpaid tax {}, the spec leaves {} cents", unpaid_tax, unpaid
        );
    }
}

/// A worked example of the property above, under the policy that reserves
/// retirement accounts. Checking holds $500.00, a taxable account $2,000.00 and
/// a traditional IRA $10,000.00; a $3,000.00 bill proposed to the taxable
/// account. The taxable account pays first, all $2,000.00, then checking its
/// $500.00. The IRA is not touched, and $500.00 is carried as unpaid tax.
#[test]
fn a_tax_bill_too_large_for_the_unreserved_accounts_is_carried_unpaid() {
    let checking = AccountId::new();
    let taxable = AccountId::new();
    let ira = AccountId::new();
    let accounts = [
        (checking, AccountType::Cash, 50_000),
        (taxable, AccountType::Taxable, 200_000),
        (ira, AccountType::TraditionalIra, 1_000_000),
    ];
    let proposed = BTreeSet::from([taxable]);
    let policy = FundingPolicy::UnrestrictedOnly;
    assert_eq!(
        tax_order(&policy, &accounts, &proposed),
        vec![taxable, checking]
    );
    let (after, unpaid) = pay_tax(policy, &accounts, &proposed, 300_000);
    assert!(after[&checking].abs() <= TOLERANCE);
    assert!(after[&taxable].abs() <= TOLERANCE);
    assert!((after[&ira] - 10_000.0).abs() <= TOLERANCE);
    assert!((unpaid - 500.0).abs() <= TOLERANCE);
}

// ---------------------------------------------------------------------------
// The proportional split: how most strategies divide spending.
// ---------------------------------------------------------------------------
//
// TPAW, SPAW, Kaplan, the fixed plan and the conditional plan split their
// spending across the accounts the funding policy lets fund, in proportion to
// each one's balance (`proportional_by_balance`). The strategy asks for the gross
// spending. The fold deducts pay and reports the shortfall. Compare the
// request here, then check the resulting debits against Step below.

fn book(policy: FundingPolicy, accounts: &[Held]) -> PortfolioState {
    let member = MemberId::new();
    let mut per_account = BTreeMap::new();
    let mut opened = BTreeMap::new();
    for (id, account_type, cash) in accounts {
        per_account.insert(
            *id,
            AccountHoldings {
                cash: usd_cents(*cash),
                lots: Vec::new(),
            },
        );
        opened.insert(
            *id,
            portfolio::Account {
                id: *id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: *account_type,
                brokerage: None,
                opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
                closed_at: None,
                currency: CurrencyFacet::Usd,
            },
        );
    }
    let mut state = PortfolioState::from_holdings_with_accounts(&Holdings { per_account }, &opened);
    state.set_funding_policy(policy);
    state
}

fn split(state: &PortfolioState, due: u64) -> BTreeMap<AccountId, f64> {
    sim::account_routing::proportional_by_balance(state, usd_cents(due))
        .into_iter()
        .map(|(id, amount)| (id, amount.amount().to_f64().unwrap()))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Compute the expected second pass independently from the remaining
    /// cash, using the ordered funding reference. Include ties and requests
    /// that exhaust the largest account before the last residual cent.
    #[test]
    fn covered_usd_splits_draw_the_specified_cents(
        balances in prop::collection::vec(prop_oneof![1..5u64, 1..=2_000_000u64], 2..=8),
        draw in any::<u64>(),
    ) {
        let cash: BTreeMap<_, _> = balances.iter().map(|&b| (AccountId::new(), b)).collect();
        let accounts: Vec<Held> = cash.iter().map(|(&id, &b)| (id, AccountType::Cash, b)).collect();
        let total: u64 = balances.iter().sum();
        let due = draw % total + 1;
        let mut remaining = cash.clone();
        for b in remaining.values_mut() {
            *b -= *b * due / total;
        }
        let largest = *cash.iter().max_by_key(|(_, b)| *b).unwrap().0;
        let order: Vec<_> = std::iter::once(largest)
            .chain(cash.keys().copied().filter(|id| *id != largest)).collect();
        let (rounding, unpaid) = spec_fund(&remaining, &order,
            remaining.values().sum::<u64>() - (total - due));
        prop_assert_eq!(unpaid, 0);
        for (id, cents) in rounding { *remaining.get_mut(&id).unwrap() -= cents; }
        let state = book(FundingPolicy::Legacy, &accounts);
        let got = sim::account_routing::proportional_by_balance(&state, usd_cents(due));
        for (id, b) in cash {
            prop_assert_eq!(got[&id], usd_cents(b - remaining[&id]));
        }
    }

    /// The split never names a reserved account. When the accounts it may
    /// draw on hold enough, it takes no more than each holds and pays the
    /// whole amount. When they hold nothing it pays nothing, which leaves all
    /// of it unpaid. In between it disagrees; see
    /// `the_proportional_split_asks_for_more_than_the_accounts_hold`.
    #[test]
    fn the_proportional_split_keeps_the_order_free_claims(
        (policy, generated, due) in tax_household()
    ) {
        let accounts: Vec<_> = generated.iter().map(|(id, t, c, _)| (*id, *t, *c)).collect();
        let available: u64 = accounts
            .iter()
            .filter(|(_, t, _)| permitted(&policy, *t))
            .map(|(_, _, c)| c)
            .sum();
        let due = due.resolve(available);
        let state = book(policy.clone(), &accounts);
        let split = split(&state, due);
        let held: BTreeMap<_, _> = accounts.iter().map(|(id, t, c)| (*id, (*t, *c))).collect();
        for id in split.keys() {
            prop_assert!(permitted(&policy, held[id].0), "a reserved account is drawn on");
        }
        let paid: f64 = split.values().sum();
        if due <= available {
            for (id, amount) in &split {
                prop_assert!(*amount <= held[id].1 as f64 / 100.0 + TOLERANCE);
            }
            prop_assert!((paid - due as f64 / 100.0).abs() <= TOLERANCE);
        } else if available == 0 {
            prop_assert!(split.is_empty());
        } else {
            // The whole amount, and so more than the accounts hold.
            prop_assert!((paid - due as f64 / 100.0).abs() <= TOLERANCE);
        }
    }
}

/// Asked to split $3,000.00 across a cash account holding $1,000.00 and a
/// taxable account holding $1,000.00, the proportional split asks each for
/// $1,500.00, more than it holds, and reports nothing unpaid. The split is
/// only the request: the fold that pays it gives each account's $1,000.00
/// and reports the other $1,000.00 unpaid, as the spec does
/// (`the_split_spending_the_accounts_cannot_pay_is_spent_less`). The fold
/// used to stop the run instead.
#[test]
fn the_proportional_split_asks_for_more_than_the_accounts_hold() {
    let cash = AccountId::new();
    let taxable = AccountId::new();
    let state = book(
        FundingPolicy::Legacy,
        &[
            (cash, AccountType::Cash, 100_000),
            (taxable, AccountType::Taxable, 100_000),
        ],
    );
    let split = split(&state, 300_000);
    assert!((split[&cash] - 1_500.0).abs() <= TOLERANCE);
    assert!((split[&taxable] - 1_500.0).abs() <= TOLERANCE);
}

// ---------------------------------------------------------------------------
// Premiums: annuity, life and disability insurance, and a down payment.
// ---------------------------------------------------------------------------
//
// These are drawn on one account, chosen by `premium_funding_account`: the
// largest taxable account holding something, else the largest account of any
// type holding something, never an overlay's account and never one the
// funding policy reserves (`PortfolioState::can_pay_premium`). An annuity buys
// only what that account can pay for, and a down payment waits until it holds
// enough. A life or disability premium is paid by the runner
// (`PortfolioState::pay_premium`): the picked account first, then every other
// account that may pay a premium, of tier 0 to 4, by tier and then id, as a
// tax bill is. What they cannot pay is reported
// (`PortfolioState::unpaid_premiums_usd`), and the policy counts that month's
// premium unpaid. So the list is the picked account, then the others by tier
// and id. The picker is private to the `strategy` crate, so these tests run a
// disability policy through the runner for one month, over a strategy that
// does nothing else.

/// An invented earner, insured against disability from the day the plan
/// opens, whose accounts hold only cash.
fn insured(policy: FundingPolicy, accounts: &[Held], premium: f64) -> PortfolioState {
    let mut prior = EventLog::in_memory();
    let member = MemberId::new();
    let at = day(2026, 1, 1);
    let born = Date::from_ymd(1990, 6, 1).unwrap();
    append_founded(&mut prior, HouseholdId::new(), member, at, &ingest_actor());
    append_birthed(&mut prior, member, born, Sex::Male, at, &ingest_actor());
    append_recurring_income(
        &mut prior,
        MonthlyIncome {
            id: RecurringId::new(),
            member,
            amount: 10_000,
            category: "salary",
            start: at.date(),
            end: None,
            facets: salary_facets_in(cashflow::CurrencyFacet::Usd),
        },
        at,
        &ingest_actor(),
    );
    open(&mut prior, member, accounts);
    let cover = DisabilityInsurancePolicy::new(
        member,
        born,
        own_occ_terms(5_000.0),
        premium,
        at,
        CurrencyFacet::Usd,
    );
    MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        WithDisabilityInsurance::new(Idle(policy), vec![cover]),
        vec![at],
        &prior,
    )
    .unwrap()
    .run_path(&prior, 0)
    .portfolio_state
}

/// Under the policy that reserves retirement accounts, with the taxable
/// account empty, a $105.00 premium is not drawn on the traditional IRA the
/// policy reserves. No account the policy lets pay holds anything, so nothing
/// is drawn and the IRA keeps all it held, as the spec's `fund_reserved` says.
#[test]
fn a_premium_is_never_drawn_on_an_account_the_policy_reserves() {
    let taxable = AccountId::new();
    let ira = AccountId::new();
    let book = insured(
        FundingPolicy::UnrestrictedOnly,
        &[
            (taxable, AccountType::Taxable, 0),
            (ira, AccountType::TraditionalIra, 5_000_000),
        ],
        105.0,
    );
    assert!(!book.can_fund(&ira));
    assert!(book.account(&taxable).unwrap().balance().abs() <= TOLERANCE);
    assert!((book.account(&ira).unwrap().balance() - 50_000.0).abs() <= TOLERANCE);
}

/// A $500.00 premium, a taxable account holding $100.00 and a cash account
/// holding $5,000.00. The taxable account is picked and gives its $100.00, and
/// the cash account the other $400.00, as the spec's `fund` does given taxable
/// then cash. Nothing is left unpaid.
#[test]
fn a_premium_larger_than_the_chosen_account_is_paid_from_the_next() {
    let taxable = AccountId::new();
    let cash = AccountId::new();
    let accounts = [
        (taxable, AccountType::Taxable, 10_000),
        (cash, AccountType::Cash, 500_000),
    ];
    let held = BTreeMap::from([(taxable, 10_000), (cash, 500_000)]);
    assert_eq!(
        spec_fund(&held, &[taxable, cash], 50_000),
        (vec![(taxable, 10_000), (cash, 40_000)], 0)
    );
    let book = insured(FundingPolicy::Legacy, &accounts, 500.0);
    assert!(book.account(&taxable).unwrap().balance().abs() <= TOLERANCE);
    assert!((book.account(&cash).unwrap().balance() - 4_600.0).abs() <= TOLERANCE);
    assert!((book.total_balance() - 4_600.0).abs() <= TOLERANCE);
    assert_eq!(book.unpaid_premiums_usd(), 0.0);
}

/// Under the policy that reserves retirement accounts, a $105.00 premium
/// against a taxable account holding $100.00 and a traditional IRA holding
/// $50,000.00. The taxable account gives its $100.00, the IRA nothing, and the
/// other $5.00 is reported unpaid, as the spec's shortfall.
#[test]
fn a_premium_the_allowed_accounts_cannot_cover_is_reported_unpaid() {
    let taxable = AccountId::new();
    let ira = AccountId::new();
    let held = BTreeMap::from([(taxable, 10_000), (ira, 5_000_000)]);
    assert_eq!(
        spec_fund(&held, &[taxable], 10_500),
        (vec![(taxable, 10_000)], 500)
    );
    let book = insured(
        FundingPolicy::UnrestrictedOnly,
        &[
            (taxable, AccountType::Taxable, 10_000),
            (ira, AccountType::TraditionalIra, 5_000_000),
        ],
        105.0,
    );
    assert!(book.account(&taxable).unwrap().balance().abs() <= TOLERANCE);
    assert!((book.account(&ira).unwrap().balance() - 50_000.0).abs() <= TOLERANCE);
    assert!((book.unpaid_premiums_usd() - 5.0).abs() <= TOLERANCE);
}

/// The account `premium_funding_account` picks: the largest taxable account
/// that may pay and holds something, else the largest of any type; ties go to
/// the larger id.
fn picked(policy: &FundingPolicy, accounts: &[Held]) -> Option<AccountId> {
    let largest = |taxable_only: bool| {
        accounts
            .iter()
            .filter(|(_, t, c)| permitted(policy, *t) && *c > 0)
            .filter(|(_, t, _)| {
                !taxable_only || matches!(t, AccountType::Taxable | AccountType::CaNonRegistered)
            })
            .max_by_key(|(id, _, c)| (*c, *id))
            .map(|(id, _, _)| *id)
    };
    largest(true).or_else(|| largest(false))
}

/// The list the runner pays a premium from: the picked account, then the
/// others that may pay, of tier 0 to 4, by tier and id.
fn premium_order(policy: &FundingPolicy, accounts: &[Held]) -> Vec<AccountId> {
    let Some(first) = picked(policy, accounts) else {
        return Vec::new();
    };
    let mut rest: Vec<(u8, AccountId)> = accounts
        .iter()
        .filter(|(id, t, _)| *id != first && permitted(policy, *t))
        .map(|(id, t, _)| (tax_drain_tier(Some(t)), *id))
        .filter(|(tier, _)| *tier < 5)
        .collect();
    rest.sort();
    std::iter::once(first)
        .chain(rest.into_iter().map(|(_, id)| id))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// The runner pays a disability premium as the spec's `fund` does, from
    /// the list above: the same amount from each account, nothing from a
    /// reserved one, and what is left unpaid reported. When no account that
    /// may pay holds anything, no premium is drawn at all and the policy
    /// counts the month unpaid itself, so nothing is reported.
    #[test]
    fn the_runner_pays_a_premium_as_fund_does(
        (policy, generated, due) in tax_household()
    ) {
        let accounts: Vec<_> = generated.iter().map(|(id, t, c, _)| (*id, *t, *c)).collect();
        let order = premium_order(&policy, &accounts);
        let cash: BTreeMap<AccountId, u64> = accounts.iter().map(|(id, _, c)| (*id, *c)).collect();
        let available: u64 = order.iter().map(|id| cash[id]).sum();
        let due = due.resolve(available);
        let (draws, unpaid) = spec_fund(&cash, &order, due);
        let draws: BTreeMap<_, _> = draws.into_iter().collect();

        let book = insured(policy, &accounts, due as f64 / 100.0);
        for (id, _, held) in &accounts {
            let expected = (held - draws.get(id).copied().unwrap_or(0)) as f64 / 100.0;
            let after = book.account(id).unwrap().balance();
            prop_assert!(
                (after - expected).abs() <= TOLERANCE,
                "account {:?}: {} left, the spec leaves {}", id, after, expected
            );
        }
        let reported = if order.is_empty() { 0 } else { unpaid };
        prop_assert!(
            (book.unpaid_premiums_usd() - reported as f64 / 100.0).abs() <= TOLERANCE,
            "unpaid premium {}, the spec leaves {} cents", book.unpaid_premiums_usd(), unpaid
        );
    }
}

/// Without a premium the same household keeps everything, so the changes
/// above are the premium's.
#[test]
fn without_a_premium_nothing_moves() {
    let taxable = AccountId::new();
    let cash = AccountId::new();
    let book = insured(
        FundingPolicy::Legacy,
        &[
            (taxable, AccountType::Taxable, 10_000),
            (cash, AccountType::Cash, 500_000),
        ],
        0.0,
    );
    assert!((book.account(&taxable).unwrap().balance() - 100.0).abs() <= TOLERANCE);
    assert!((book.account(&cash).unwrap().balance() - 5_000.0).abs() <= TOLERANCE);
}

// ---------------------------------------------------------------------------
// Spending the accounts cannot pay, through the runner.
// ---------------------------------------------------------------------------
//
// The spec's `fund_consumed`: a need the accounts cannot pay is spent less.
// Funding is never refused; the household consumes what was paid, and what is
// left unpaid is reported and is never more than what was due. Production pays
// a month's spending in its account fold: the month's pay first, then the
// accounts the withdrawal names, each giving all it holds or what it is asked.
// What they cannot give the fold reports (`PortfolioState::unpaid_spending_usd`)
// and the runner logs, and scoring reads the month's withdrawal less it
// (`SimView::collect_withdrawals_by_month`): essential is paid first, so what is
// unpaid comes off discretionary, then flexible, then essential.
//
// Two folds pay spending. The fixed plan and the conditional plan use the
// shared consumption fold (`consumption_accounting::fold_consumption`), which
// used to stop the run. TPAW, SPAW, Kaplan and DasDP call
// `PortfolioState::fold_accounts` with their own total, which used to give
// each account's cash and drop the rest unreported. Each is driven here by a
// strategy that spends a set amount with a set pay and does nothing else,
// under the funding policies it runs under in production: either for the
// consumption fold, the legacy policy for the other. The spending is split by
// balance (`proportional_by_balance`) or ranked by the tax-aware sequencer.
// The month's pay is the first account in the spec's list. The worked examples
// at the end run the fixed plan and TPAW themselves.

/// Which of production's folds pays the spending.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Fold {
    /// The shared consumption fold of the fixed plan and the conditional plan.
    Consumption,
    /// `PortfolioState::fold_accounts`, called as TPAW calls it.
    Accounts,
}

/// A household that spends `essential` and `flexible` cents this month, with
/// `pay` cents of income first, split across its accounts by balance.
struct Spend {
    policy: FundingPolicy,
    fold: Fold,
    essential: u64,
    flexible: u64,
    pay: u64,
}

impl sim::strategy::Strategy for Spend {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("spend".into())
    }
    fn funding_policy(&self) -> FundingPolicy {
        self.policy.clone()
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(&self, view: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
        let total = usd_cents(self.essential + self.flexible);
        let attribution =
            sim::account_routing::proportional_by_balance(view.portfolio().state(), total);
        vec![
            Action::Withdrawal(
                WithdrawalDecision::new(
                    usd_cents(self.essential),
                    usd_cents(self.flexible),
                    Currency::zero(),
                    attribution,
                )
                .with_income_offset(usd_cents(self.pay)),
            ),
            Action::Allocation(sim::action::AllocationDecision {
                stock_fraction: 0.0,
                per_account: BTreeMap::new(),
            }),
        ]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let pay = self.pay as f64 / 100.0;
        match self.fold {
            Fold::Consumption => {
                sim::consumption_accounting::fold_consumption(prior, actions, view, t, pay)
            }
            Fold::Accounts => {
                let Some(Action::Withdrawal(withdrawal)) =
                    actions.iter().find(|a| matches!(a, Action::Withdrawal(_)))
                else {
                    unreachable!("the strategy spends every month")
                };
                let due = (self.essential + self.flexible) as f64 / 100.0;
                let mut next = prior;
                next.fold_accounts(sim::portfolio_state::AccountFold {
                    at: t.date(),
                    // A single account takes the strategy's own total, which
                    // never spends more than the household holds.
                    aggregate_ending_balance: (next.total_balance() + pay - due).max(0.0),
                    stock_fraction: 0.0,
                    per_account_stock_fraction: &BTreeMap::new(),
                    returns_a: 0.0,
                    returns_b: 0.0,
                    withdrawal_total: due,
                    attribution: &withdrawal.per_account_attribution,
                    income: pay,
                });
                next
            }
        }
    }
}

/// What a month's spending did: each account's cash after it, what the fold
/// reported unpaid, and the month's withdrawal as scoring reads it.
struct Spent {
    after: BTreeMap<AccountId, f64>,
    unpaid: f64,
    spent: WithdrawalDecision,
}

fn start() -> Timestamp {
    day(2026, 1, 1)
}

/// A month with no market returns, from the plan's opening.
fn flat_market() -> sim::BlockBootstrapSampler {
    testkit::block1_sampler(testkit::flat_series(0.0, 0.0, 0.0, 0.0), start(), "spend")
}

/// The tax-aware sequencer, told every account's type, as the runner builds it.
fn sequencer_rewriter(
    types: BTreeMap<AccountId, AccountType>,
) -> tax_optimize::SequencerRewriter<TaxAwareSequencer> {
    tax_optimize::SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types)
}

/// Run one month of `strategy` over `prior`, sequenced or not, and read what
/// it spent.
fn run_month<St: sim::strategy::Strategy>(
    strategy: St,
    prior: &EventLog,
    accounts: &[AccountId],
    types: Option<BTreeMap<AccountId, AccountType>>,
) -> (Spent, sim::runner::PathResult) {
    let runner =
        MCRunner::with_strategy_from_log(flat_market(), strategy, vec![start()], prior).unwrap();
    let result = match types {
        Some(types) => runner
            .run_path_with_rewriter(prior, 0, &mut sequencer_rewriter(types))
            .unwrap(),
        None => runner.run_path(prior, 0),
    };
    let book = &result.portfolio_state;
    let parts = testkit::ViewParts::empty(start(), 1);
    let spent = parts.view(&result.log, book).collect_withdrawals_by_month()[0]
        .clone()
        .expect("a withdrawal this month");
    let spent = Spent {
        after: accounts
            .iter()
            .map(|id| (*id, book.account(id).unwrap().balance()))
            .collect(),
        unpaid: book.unpaid_spending_usd(),
        spent,
    };
    (spent, result)
}

/// One month of spending `essential` and `flexible` with `pay`, from accounts
/// holding only cash.
fn spend(
    fold: Fold,
    policy: FundingPolicy,
    accounts: &[Held],
    (essential, flexible, pay): (u64, u64, u64),
    sequenced: bool,
) -> Spent {
    let mut prior = EventLog::in_memory();
    open(&mut prior, MemberId::new(), accounts);
    let strategy = Spend {
        policy,
        fold,
        essential,
        flexible,
        pay,
    };
    let ids: Vec<_> = accounts.iter().map(|(id, ..)| *id).collect();
    let types = sequenced.then(|| accounts.iter().map(|(id, t, _)| (*id, *t)).collect());
    run_month(strategy, &prior, &ids, types).0
}

/// The fold, and a funding policy it runs under in production.
fn fold_and_policy() -> impl Strategy<Value = (Fold, FundingPolicy)> {
    prop_oneof![
        Just((Fold::Consumption, FundingPolicy::Legacy)),
        Just((Fold::Consumption, FundingPolicy::UnrestrictedOnly)),
        Just((Fold::Accounts, FundingPolicy::Legacy)),
    ]
}

/// A household under a fold and policy, the month's pay, and what is due.
fn spending_household() -> impl Strategy<Value = (Fold, FundingPolicy, Vec<Held>, u64, Due)> {
    let beneficiary = MemberId::new();
    let pay = prop_oneof![1 => Just(0u64), 1 => 1u64..=300_000];
    (
        fold_and_policy(),
        prop::collection::vec((kind(beneficiary), balance()), 1..=5),
        pay,
        due(),
    )
        .prop_map(|((fold, policy), accounts, pay, due)| {
            let accounts = accounts
                .into_iter()
                .map(|(t, cash)| (AccountId::new(), t, cash))
                .collect();
            (fold, policy, accounts, pay, due)
        })
}

fn close(actual: f64, cents: u64, what: &str) -> Result<(), TestCaseError> {
    prop_assert!(
        (actual - cents as f64 / 100.0).abs() <= TOLERANCE,
        "{what}: {actual}, the spec gives {cents} cents"
    );
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// The month's pay and the accounts the policy lets pay give what they
    /// have, in proportion to balance, and the rest is reported unpaid: what
    /// was due less what pay and those accounts hold, as `fund_unpaid` says.
    /// A reserved account keeps all it held, no account gives more than it
    /// holds, and scoring reads the month as what was paid, so paid and
    /// unpaid add up to what was due (`fund_paid`, `fund_consumed`).
    #[test]
    fn spending_the_accounts_cannot_pay_is_spent_less(
        (fold, policy, accounts, pay, due) in spending_household()
    ) {
        let eligible: u64 = accounts
            .iter()
            .filter(|(_, t, _)| permitted(&policy, *t))
            .map(|(_, _, c)| c)
            .sum();
        let due = due.resolve(pay + eligible);
        let pay = pay.min(due);
        let unpaid = due - (pay + eligible).min(due);
        let spent = spend(fold, policy.clone(), &accounts, (due, 0, pay), false);

        let mut given = 0.0;
        for (id, t, held) in &accounts {
            let after = spent.after[id];
            let held = *held as f64 / 100.0;
            prop_assert!(after >= -TOLERANCE && after <= held + TOLERANCE,
                "account {id:?} holds {after} after holding {held}");
            if !permitted(&policy, *t) {
                prop_assert!((after - held).abs() <= TOLERANCE, "a reserved account paid");
            }
            given += held - after;
        }
        close(spent.unpaid, unpaid, "unpaid")?;
        close(given, due - pay - unpaid, "paid from the accounts")?;
        close(spent.spent.total().to_f64_lossy(), due - unpaid, "spent")?;
    }

    /// Ranked by the tax-aware sequencer, the month's pay is spent first and
    /// each account gives exactly what the spec's `fund` takes from it over
    /// the pay and then the sequencer's list, the same amount is reported
    /// unpaid, and scoring reads the month as what was paid. That includes a
    /// household whose accounts the sequencer ranks none of: its list is
    /// empty, so the pay is all that pays.
    #[test]
    fn the_sequencer_pays_what_fund_pays_and_the_rest_is_spent_less(
        (fold, policy, accounts, pay, due) in spending_household()
    ) {
        let offered: Vec<_> = accounts
            .iter()
            .filter(|(_, t, _)| permitted(&policy, *t))
            .map(|(id, t, c)| (*id, Kind::Known(*t), *c))
            .collect();
        let order = sequencer_order(&offered);
        // The pay is listed first, as an account holding it (`None`).
        let mut cash: BTreeMap<Option<AccountId>, u64> =
            accounts.iter().map(|(id, _, c)| (Some(*id), *c)).collect();
        cash.insert(None, pay);
        let list: Vec<_> = std::iter::once(None).chain(order.into_iter().map(Some)).collect();
        let available: u64 = list.iter().map(|id| cash[id]).sum();
        let due = due.resolve(available);
        let pay = pay.min(due);
        cash.insert(None, pay);
        let (draws, unpaid) = spec_fund(&cash, &list, due);
        let draws: BTreeMap<_, _> = draws.into_iter().collect();

        let spent = spend(fold, policy, &accounts, (due, 0, pay), true);
        for (id, _, held) in &accounts {
            let drawn = draws.get(&Some(*id)).copied().unwrap_or(0);
            close(spent.after[id], held - drawn, "account")?;
        }
        close(spent.unpaid, unpaid, "unpaid")?;
        close(spent.spent.total().to_f64_lossy(), due - unpaid, "spent")?;
    }
}

/// A cash account and a taxable account hold $1,000.00 each and $3,000.00 is
/// due, split by balance under the legacy policy. Each gives its $1,000.00,
/// $1,000.00 is reported unpaid, and scoring reads $2,000.00 spent, through
/// either fold. The consumption fold used to stop the run ("consumption
/// exceeds eligible funding"); the fold TPAW calls used to drop the
/// $1,000.00.
#[test]
fn the_split_spending_the_accounts_cannot_pay_is_spent_less() {
    let cash = AccountId::new();
    let taxable = AccountId::new();
    let accounts = [
        (cash, AccountType::Cash, 100_000),
        (taxable, AccountType::Taxable, 100_000),
    ];
    for fold in [Fold::Consumption, Fold::Accounts] {
        let spent = spend(
            fold,
            FundingPolicy::Legacy,
            &accounts,
            (300_000, 0, 0),
            false,
        );
        assert!(spent.after[&cash].abs() <= TOLERANCE, "{fold:?}");
        assert!(spent.after[&taxable].abs() <= TOLERANCE, "{fold:?}");
        assert!((spent.unpaid - 1_000.0).abs() <= TOLERANCE, "{fold:?}");
        assert_eq!(spent.spent.total(), Currency::new(Decimal::from(2_000)));
    }
}

/// Under the policy that reserves retirement accounts: checking holds
/// $500.00, a taxable account $1,000.00 and a traditional IRA $10,000.00, and
/// $3,000.00 is due with $400.00 of pay. The pay, checking and the taxable
/// account give all they have, $1,900.00, the IRA keeps its $10,000.00, and
/// $1,100.00 is reported unpaid, as `fund` gives over pay, checking and the
/// taxable account. This used to stop the run.
#[test]
fn spending_is_not_paid_from_a_reserved_account_when_the_others_run_out() {
    let checking = AccountId::new();
    let taxable = AccountId::new();
    let ira = AccountId::new();
    let held = BTreeMap::from([(0, 40_000), (1, 50_000), (2, 100_000)]);
    assert_eq!(spec_fund(&held, &[0, 1, 2], 300_000).1, 110_000);
    let spent = spend(
        Fold::Consumption,
        FundingPolicy::UnrestrictedOnly,
        &[
            (checking, AccountType::Cash, 50_000),
            (taxable, AccountType::Taxable, 100_000),
            (ira, AccountType::TraditionalIra, 1_000_000),
        ],
        (300_000, 0, 40_000),
        false,
    );
    assert!(spent.after[&checking].abs() <= TOLERANCE);
    assert!(spent.after[&taxable].abs() <= TOLERANCE);
    assert!((spent.after[&ira] - 10_000.0).abs() <= TOLERANCE);
    assert!((spent.unpaid - 1_100.0).abs() <= TOLERANCE);
    assert_eq!(spent.spent.total(), Currency::new(Decimal::from(1_900)));
}

/// $1,500.00 essential and $1,500.00 flexible are due and a taxable account
/// holds $2,000.00. The household pays essential first, so scoring reads all
/// $1,500.00 of essential and $500.00 of flexible: the $1,000.00 unpaid is a
/// shortfall of the flexible goals, not consumption.
#[test]
fn what_is_unpaid_comes_off_flexible_before_essential() {
    let taxable = AccountId::new();
    let spent = spend(
        Fold::Consumption,
        FundingPolicy::Legacy,
        &[(taxable, AccountType::Taxable, 200_000)],
        (150_000, 150_000, 0),
        false,
    );
    assert!((spent.unpaid - 1_000.0).abs() <= TOLERANCE);
    assert_eq!(spent.spent.essential, Currency::new(Decimal::from(1_500)));
    assert_eq!(spent.spent.flexible, Currency::new(Decimal::from(500)));
}

/// A household whose pay and accounts hold exactly what is due spends all of
/// it and leaves nothing unpaid. $18.46 is due, $0.33 of pay comes in and a
/// taxable account holds $18.13; or $10.70 is due, with no pay, and a taxable
/// account holds $3.56 and cash $7.14. Netting the pay and splitting by
/// balance in floating point leave a few quadrillionths of a dollar over,
/// which the folds used to report unpaid and log a receipt for. Unpaid
/// spending is whole cents, as every other amount is, so nothing is reported,
/// and scoring reads all of it as spent.
#[test]
fn spending_exactly_what_the_household_holds_leaves_nothing_unpaid() {
    let taxable = AccountId::new();
    let cash = AccountId::new();
    let one: &[Held] = &[(taxable, AccountType::Taxable, 1_813)];
    let two: &[Held] = &[
        (taxable, AccountType::Taxable, 356),
        (cash, AccountType::Cash, 714),
    ];
    for (accounts, spending) in [(one, (1_846, 0, 33)), (two, (1_070, 0, 0))] {
        for fold in [Fold::Consumption, Fold::Accounts] {
            let spent = spend(fold, FundingPolicy::Legacy, accounts, spending, false);
            for (id, ..) in accounts {
                assert!(spent.after[id].abs() <= TOLERANCE, "{fold:?}");
            }
            assert_eq!(spent.unpaid, 0.0, "{fold:?}");
            assert_eq!(spent.spent.total(), usd_cents(spending.0), "{fold:?}");
        }
    }
}

/// An invented retiree who must spend $3,000.00 a month on essentials, and
/// holds $1,000.00 in a taxable account, $1,000.00 in a Roth IRA and
/// $10,000.00 in a 529 plan. Accounts hold only cash.
fn retiree() -> (EventLog, [AccountId; 3]) {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    let at = start();
    append_founded(&mut log, HouseholdId::new(), member, at, &ingest_actor());
    append_birthed(
        &mut log,
        member,
        Date::from_ymd(1956, 6, 1).unwrap(),
        Sex::Female,
        at,
        &ingest_actor(),
    );
    testkit::append_recurring_expense(
        &mut log,
        testkit::MonthlyExpense {
            payer: member,
            amount: 3_000,
            category: "living",
            start: at.date(),
            end: None,
            facets: testkit::essential_usd_facets(),
        },
        at,
        &ingest_actor(),
    );
    let ids = [AccountId::new(), AccountId::new(), AccountId::new()];
    open(
        &mut log,
        member,
        &[
            (ids[0], AccountType::Taxable, 100_000),
            (ids[1], AccountType::RothIra, 100_000),
            (
                ids[2],
                AccountType::Plan529 {
                    beneficiary: member,
                },
                1_000_000,
            ),
        ],
    );
    (log, ids)
}

/// What the retiree's month leaves, through `strategy` and the tax-aware
/// sequencer: the decision as logged, the month as scoring reads it, and its
/// essential shortfall.
fn retiree_month<St: sim::strategy::Strategy>(
    strategy: St,
) -> (WithdrawalDecision, Spent, [AccountId; 3], f64) {
    let (log, ids) = retiree();
    let types = BTreeMap::from([
        (ids[0], AccountType::Taxable),
        (ids[1], AccountType::RothIra),
        (
            ids[2],
            AccountType::Plan529 {
                beneficiary: MemberId::new(),
            },
        ),
    ]);
    let (spent, result) = run_month(strategy, &log, &ids, Some(types));
    let decided = result
        .log
        .iter()
        .find(|e| e.variant == "Action::Withdrawal")
        .map(|e| match sim::action::codec::decode(e).unwrap() {
            Action::Withdrawal(w) => w,
            other => panic!("{other:?}"),
        })
        .expect("a logged withdrawal");
    let parts = testkit::ViewParts::empty(start(), 1)
        .with_cashflow_from(&result.log)
        .with_household_from(&result.log);
    let shortfall = scoring::score::score_path(&parts.view(&result.log, &result.portfolio_state))
        .essential_shortfall;
    (decided, spent, ids, shortfall)
}

/// The fixed plan, sequenced, through the shared consumption fold. It spends
/// the $3,000.00 the household needs, which its whole balance covers, but the
/// sequencer ranks only the taxable account and the Roth IRA, never the 529
/// plan: they give their $2,000.00 and $1,000.00 is reported unpaid, so
/// scoring finds a $1,000.00 essential shortfall. This used to stop the run
/// ("consumption attribution exceeds available funds").
#[test]
fn the_fixed_plan_spends_less_when_its_ranked_accounts_run_out() {
    use sim::optimizable::OptimizableStrategy;
    let (log, _) = retiree();
    let plan = strategy::fixed_plan::FixedPlanH::from_params(
        strategy::fixed_plan::FixedPlanParams {
            stock_fraction: 0.0,
            housing: Default::default(),
        },
        &log,
        &preference::PreferenceSnapshot::default(),
    )
    .unwrap();
    let (decided, spent, [taxable, roth, plan_529], shortfall) = retiree_month(plan);
    assert_eq!(decided.total(), Currency::new(Decimal::from(3_000)));
    assert!(spent.after[&taxable].abs() <= TOLERANCE);
    assert!(spent.after[&roth].abs() <= TOLERANCE);
    assert!((spent.after[&plan_529] - 10_000.0).abs() <= TOLERANCE);
    assert!((spent.unpaid - 1_000.0).abs() <= TOLERANCE);
    assert_eq!(spent.spent.essential, Currency::new(Decimal::from(2_000)));
    assert!((shortfall - 1_000.0).abs() <= TOLERANCE);
}

/// TPAW, sequenced, through the fold it calls itself. TPAW counts the 529 plan
/// in what the household holds and spends the $3,000.00 it needs; the
/// sequencer ranks only the taxable account and the Roth IRA, which give their
/// $2,000.00. The other $1,000.00 is reported unpaid and scoring finds a
/// $1,000.00 essential shortfall. The fold used to empty the two accounts and
/// drop the $1,000.00 unreported, and scoring read $3,000.00 spent.
#[test]
fn tpaw_spends_less_when_its_ranked_accounts_run_out() {
    let months = 12;
    let tpaw = testkit::tpaw_with(
        "spend-less",
        months,
        (2026, 1),
        strategy::tpaw::single_month::TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; months],
        vec![3_000.0; months],
        vec![0.0; months],
    );
    let (decided, spent, [taxable, roth, plan_529], shortfall) = retiree_month(tpaw);
    let due = decided.total().to_f64_lossy();
    assert!((decided.essential.to_f64_lossy() - 3_000.0).abs() <= TOLERANCE);
    assert!(spent.after[&taxable].abs() <= TOLERANCE);
    assert!(spent.after[&roth].abs() <= TOLERANCE);
    assert!((spent.after[&plan_529] - 10_000.0).abs() <= TOLERANCE);
    assert!((spent.unpaid - (due - 2_000.0)).abs() <= TOLERANCE);
    assert!((spent.spent.total().to_f64_lossy() - 2_000.0).abs() <= TOLERANCE);
    assert!((shortfall - 1_000.0).abs() <= TOLERANCE);
}

/// With pay, the sequencer's order is kept. Cash holds $2,000.00 and a Roth
/// IRA $5,000.00; $3,000.00 is due and $1,500.00 of pay comes in. The pay
/// covers $1,500.00 first and the accounts pay the rest in order: cash gives
/// $1,500.00 and the Roth IRA nothing, as the spec's `fund` does over the pay,
/// cash and the Roth IRA, through either fold. The folds net the pay against
/// every account's amount in proportion, and the sequencer used to rank the
/// whole $3,000.00, cash for $2,000.00 and the Roth IRA for $1,000.00, so cash
/// gave $1,000.00 and the Roth IRA $500.00.
#[test]
fn with_pay_the_sequencer_pays_the_rest_in_order() {
    let cash = AccountId::new();
    let roth = AccountId::new();
    let held = BTreeMap::from([(0, 150_000), (1, 200_000), (2, 500_000)]);
    assert_eq!(
        spec_fund(&held, &[0, 1, 2], 300_000),
        (vec![(0, 150_000), (1, 150_000)], 0)
    );
    for fold in [Fold::Consumption, Fold::Accounts] {
        let spent = spend(
            fold,
            FundingPolicy::Legacy,
            &[
                (cash, AccountType::Cash, 200_000),
                (roth, AccountType::RothIra, 500_000),
            ],
            (300_000, 0, 150_000),
            true,
        );
        assert!((spent.after[&cash] - 500.0).abs() <= TOLERANCE, "{fold:?}");
        assert!(
            (spent.after[&roth] - 5_000.0).abs() <= TOLERANCE,
            "{fold:?}"
        );
        assert_eq!(spent.unpaid, 0.0, "{fold:?}");
        assert_eq!(spent.spent.total(), Currency::new(Decimal::from(3_000)));
    }
}

/// A household whose accounts the sequencer ranks none of pays nothing from
/// them. Under the legacy policy a 529 plan holding $10,000.00 is the only
/// account, and $3,000.00 is due. The spec, given the sequencer's list, which
/// is empty, pays nothing and leaves the $3,000.00 unpaid; with $1,000.00 of
/// pay, the pay covers $1,000.00 first and $2,000.00 is unpaid. Through either
/// fold the 529 plan keeps all it holds, that much is reported unpaid, and
/// scoring reads the month as what the pay covered. The sequencer used to
/// keep the strategy's split, which drew all of it from the 529 plan.
#[test]
fn a_sequencer_that_ranks_no_account_pays_nothing_from_them() {
    let plan_529 = AccountId::new();
    let beneficiary = MemberId::new();
    let accounts = [(
        plan_529,
        Kind::Known(AccountType::Plan529 { beneficiary }),
        1_000_000,
    )];
    assert!(sequencer_order(&accounts).is_empty());
    for pay in [0, 100_000] {
        let held = BTreeMap::from([(0, pay)]);
        let (_, unpaid) = spec_fund(&held, &[0], 300_000);
        assert_eq!(unpaid, 300_000 - pay);
        for fold in [Fold::Consumption, Fold::Accounts] {
            let spent = spend(
                fold,
                FundingPolicy::Legacy,
                &[(plan_529, AccountType::Plan529 { beneficiary }, 1_000_000)],
                (300_000, 0, pay),
                true,
            );
            assert!(
                (spent.after[&plan_529] - 10_000.0).abs() <= TOLERANCE,
                "{fold:?}"
            );
            assert!(
                (spent.unpaid - unpaid as f64 / 100.0).abs() <= TOLERANCE,
                "{fold:?}"
            );
            assert_eq!(spent.spent.total(), usd_cents(pay), "{fold:?}");
        }
    }
}

// ---------------------------------------------------------------------------
// Housing: a month whose essential spending is left short.
// ---------------------------------------------------------------------------
//
// A housing receipt (`sim::housing_accounting`) counts its cash costs, a down
// payment, a mortgage payment or carrying costs, as paid out of the month's
// essential spending. When the accounts cannot pay all of it, scoring reads
// the month as what was paid: the cash costs take what was paid, and the rest
// is an essential shortfall, as other unpaid spending is
// (`a_short_housing_month_is_read_as_what_was_paid` in
// `conditional_native.rs`). It used to refuse the month ("housing costs
// exceed funded spending").
//
// No household a plan file describes is short there. Only the conditional
// plan settles housing receipts. It decides its spending within its pay and
// the accounts it may draw on: the withdrawal engine caps the month at what
// they hold, housing month or not
// (`insufficient_funds_are_not_reported_as_funded_consumption`), and splits
// it among them by balance. The tax-aware sequencer ranks every one of them,
// as the test below shows, except the runner's cash buffer, whose share it
// keeps, no more than the buffer holds. Pay and ranked accounts that hold
// enough pay in full, as `fund_unpaid` says and the comparisons above check.
// A conditional plan built by hand, given dated access to an account the
// sequencer never ranks, can be short.

/// Every account type a plan file declares is one the tax-aware sequencer
/// ranks, tiers 0 to 4. A 529 plan, the one it skips, cannot be declared.
#[test]
fn every_account_a_plan_declares_is_one_the_sequencer_ranks() {
    use plan_loader::schema::AccountTypeYaml as Declared;
    let declared = [
        Declared::Taxable,
        Declared::TraditionalIra,
        Declared::RothIra,
        Declared::Plan401k,
        Declared::Plan457b,
        Declared::Ucrp,
        Declared::Hsa,
        Declared::Rrsp,
        Declared::Tfsa,
        Declared::InsuranceCashValue,
        Declared::CaNonRegistered,
        Declared::Cash,
    ];
    for kind in declared {
        // Every type is listed here and above: a new one fails to compile
        // until it is.
        match kind {
            Declared::Taxable
            | Declared::TraditionalIra
            | Declared::RothIra
            | Declared::Plan401k
            | Declared::Plan457b
            | Declared::Ucrp
            | Declared::Hsa
            | Declared::Rrsp
            | Declared::Tfsa
            | Declared::InsuranceCashValue
            | Declared::CaNonRegistered
            | Declared::Cash => {}
        }
        assert!(
            tax_drain_tier(Some(&AccountType::from(kind))) < 5,
            "{kind:?}"
        );
    }
}

/// Cash-only overlap of Step and both scoring drivers. Amounts are cents.
/// Check each account independently, since the total cannot catch a penny
/// charged to the wrong owner. The middle account in a three-way tie must
/// survive: the last pays first, then the original order resumes.
#[test]
fn proportional_spending_agrees_on_each_account_across_the_three_drivers() {
    use sim::runner::dated::{Decision, FundingMethod, Terms};
    // Lean evaluates Step on the same inputs and checks the complete
    // file at build time. Rust consumes the results without reimplementing
    // the expected payment policy.
    let rows = include_str!("../../../spec/Merrillfront/Simulator/Step/fixtures/Spending.jsonl");
    assert!(!rows.is_empty());
    for line in rows.lines() {
        type Case = ([u64; 3], [u64; 2], [u64; 3], [u64; 2]);
        let (cash, [essential, flexible], remaining, [paid_essential, paid_flexible]): Case =
            serde_json::from_str(line).unwrap();
        let mut ids = [AccountId::new(), AccountId::new(), AccountId::new()];
        ids.sort();
        let accounts: Vec<Held> = ids
            .into_iter()
            .zip(cash)
            .map(|(id, c)| (id, AccountType::Cash, c))
            .collect();
        let mut prior = EventLog::in_memory();
        open(&mut prior, MemberId::new(), &accounts);
        let terms = Terms {
            essentials: BTreeMap::from([(start().date(), essential)]),
            ..Default::default()
        };
        let dated = MCRunner::new(flat_market(), vec![start()])
            .run_dated_path(&prior, 0, &terms, |date, _, _| Decision {
                date,
                orders: vec![],
                fee: 0,
                funding: ids.to_vec(),
                spending: FundingMethod::Proportional,
                flexible,
            })
            .unwrap();
        let report = &dated.months[0];
        assert!(report.refusal.is_none());
        assert_eq!(report.essential_paid, paid_essential);
        assert_eq!(report.flexible_paid, paid_flexible);
        assert_eq!(
            report.unpaid,
            essential + flexible - paid_essential - paid_flexible
        );
        let capture = sim::ReplayChain::capture(flat_market(), &prior, &[start()], &[0]);
        for fold in [Fold::Consumption, Fold::Accounts] {
            let strategy = || Spend {
                policy: FundingPolicy::Legacy,
                fold,
                essential,
                flexible,
                pay: 0,
            };
            let (spent, _) = run_month(strategy(), &prior, &ids, None);
            let replay = sim::MCRunner::with_strategy_and_portfolio(
                capture.clone(),
                strategy(),
                vec![start()],
                book(FundingPolicy::Legacy, &accounts),
            )
            .with_compact_trade_log()
            .run_path(&prior, 0);
            assert_eq!(spent.spent.essential, usd_cents(report.essential_paid));
            assert_eq!(spent.spent.flexible, usd_cents(report.flexible_paid));
            close(
                replay.portfolio_state.unpaid_spending_usd(),
                report.unpaid,
                "replay unpaid",
            )
            .unwrap();
            for (id, expected) in ids.into_iter().zip(remaining) {
                assert_eq!(report.closing.per_account[&id].cash, usd_cents(expected));
                close(spent.after[&id], expected, "ordinary closing balance").unwrap();
                close(
                    replay.portfolio_state.account(&id).unwrap().balance(),
                    expected,
                    "replay closing balance",
                )
                .unwrap();
            }
        }
    }
}

//! Does a death in the simulator do what `shared/spec` says?
//!
//! `shared/spec/Merrillfront/Simulator/Death/Spec.lean` says what a death does, under
//! each country's tax treatment (`Treatment/Spec.lean`). The dead person's
//! weight in every account passes as the account is held: to the surviving
//! joint owners alike, by survivorship, if held jointly, and otherwise to the
//! surviving spouse, or else the heirs in their shares; so nothing is divided
//! to them afterwards. Each country's rule is told the spouse only when an
//! account's share passes to the spouse alone (`Death.spouseTaking`, on
//! `lean-spec` since this file's examples were written). Each
//! country counts the dead person's share of an account its own way, and
//! applies its rule at the death to that part of each lot in every account it
//! does not shelter: the survivors' part keeps its basis, and the dead
//! person's part takes its value (`Ownership.passedBasis`). A lot in an
//! account the country shelters keeps its basis, though the account passes.
//!
//! The encoded treatments (`Treatment/Examples.lean`, from the statutes):
//!
//! * The US steps the counted share up to its value (IRC §1014), realizing
//!   nothing. It counts half of a joint account of spouses when the survivor
//!   is a US citizen (§2040(b)), and otherwise what the decedent furnished
//!   (§2040(a), §2056(d)), or their own share of an account held alone or in
//!   common (§1014(b)(1)).
//! * Canada rolls the decedent's own share over at its cost to a spouse when
//!   both were resident in Canada and no 70(6.2) election is made (ITA
//!   70(6)), the share passing to that spouse alone; otherwise it deems the
//!   share sold at its value (70(5)).
//! * The US shelters an RRSP and not a TFSA; Canada shelters both.
//!
//! These tests run `Death/Examples.lean`'s invented household through the
//! simulator: Ada and Ben, US citizens resident in Canada, with checking and a
//! brokerage held jointly with right of survivorship, the brokerage a quarter
//! Ada's and three quarters Ben's by what each furnished, an RRSP hers and a
//! TFSA his, and two children, Cy and Di. Each jurisdiction's ledger is read
//! as every lot's shares times that jurisdiction's basis per share, as in
//! `spec_basis_rules.rs`. The simulator works in `f64`, so amounts are
//! compared to a hundredth of a cent. Every input is invented.

use cashflow::{CashflowEvent, TaxFacet};
use domain::account_type::AccountType;
use domain::contribution_share::{ContributionShare, ContributionShares};
use domain::country::CountryCode;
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
use sim::portfolio_state::RuntimeAccount;
use sim::{Action, MCRunner, MockSampler, MockStrategy, PathResult, WithdrawalDecision};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

/// A hundredth of a cent.
const TOLERANCE: f64 = 1e-4;

fn close(a: f64, b: f64) -> bool {
    (a - b).abs() <= TOLERANCE
}

/// Within a cent for each of `lots`: the proved books hold Canada's cost of a
/// lot, and value a deemed sale, in whole cents (the value converted at the
/// day's rate and rounded), where the expectation converts exactly.
fn within_cents(a: f64, b: f64, lots: usize) -> bool {
    (a - b).abs() <= 0.01 * lots as f64 + TOLERANCE
}

fn day(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn d(value: &str) -> Decimal {
    Decimal::from_str(value).unwrap()
}

/// What each person is, as it stands immediately before a death.
#[derive(Clone, Copy)]
struct Facts {
    us_citizen: bool,
    resident_in_canada: bool,
    elects_out_of_rollover: bool,
}

/// A US citizen resident in Canada, as everyone in the household is unless a
/// test says otherwise.
const US_CITIZEN_IN_CANADA: Facts = Facts {
    us_citizen: true,
    resident_in_canada: true,
    elects_out_of_rollover: false,
};

/// The household, its four accounts and the lots in them.
struct Household {
    log: EventLog,
    id: HouseholdId,
    ada: MemberId,
    ben: MemberId,
    cy: MemberId,
    di: MemberId,
    checking: AccountId,
    brokerage: AccountId,
    rrsp: AccountId,
    tfsa: AccountId,
}

/// One lot held at the opening: its shares, its whole US basis and Canadian
/// cost in US dollars, and its quote.
struct Opening {
    symbol: &'static str,
    shares: i64,
    us_basis: i64,
    ca_cost: i64,
    quote: &'static str,
}

/// The brokerage's two lots, of 10 and 20 shares, have a US basis of $600.00
/// and $1,000.00, a Canadian cost of $800.00 and $1,300.00, and are worth
/// $900.00 and $1,500.00. The RRSP's 5 shares have a basis of $200.00, a cost
/// of $250.00, and are worth $400.00; the TFSA's 8 shares $300.00, $300.00
/// and $500.00, as in `Treatment/Examples.lean`.
const BROKERAGE: [Opening; 2] = [
    Opening {
        symbol: "FUND_A",
        shares: 10,
        us_basis: 600,
        ca_cost: 800,
        quote: "90",
    },
    Opening {
        symbol: "FUND_B",
        shares: 20,
        us_basis: 1000,
        ca_cost: 1300,
        quote: "75",
    },
];
const RRSP: [Opening; 1] = [Opening {
    symbol: "FUND_C",
    shares: 5,
    us_basis: 200,
    ca_cost: 250,
    quote: "80",
}];
const TFSA: [Opening; 1] = [Opening {
    symbol: "FUND_D",
    shares: 8,
    us_basis: 300,
    ca_cost: 300,
    quote: "62.5",
}];

/// The Canadian cost of `dollars` of US dollars at the reference rate,
/// rounded to a cent where it was made, as the opening records it.
fn cad(dollars: i64) -> Currency<domain::currency::CAD> {
    portfolio::units::reference_cad_cost(Currency::new(Decimal::from(dollars)))
}

fn shares(pairs: &[(MemberId, &str)]) -> ContributionShares {
    ContributionShares::new(
        pairs
            .iter()
            .map(|(member, share)| (*member, ContributionShare::new(d(share)).unwrap()))
            .collect(),
    )
    .unwrap()
}

/// Build the household: Ada founds it, Ben is her spouse, and Cy and Di are
/// their children. `facts` gives Ada's and Ben's facts.
fn household(ada_facts: Facts, ben_facts: Facts) -> Household {
    let mut log = EventLog::in_memory();
    let id = HouseholdId::new();
    let mut people: Vec<MemberId> = (0..4).map(|_| MemberId::new()).collect();
    people.sort();
    let (ada, ben, cy, di) = (people[0], people[1], people[2], people[3]);
    let at = day(2026, 1, 1);
    let mut append = |envelope| log.append(envelope).unwrap();
    append(build_event(
        &HouseholdEvent::Founded {
            id,
            founding_member: ada,
        },
        EventId::new(),
        at,
        ingest(),
    ));
    for (member, role, born, sex, facts) in [
        (ada, None, 1960, Sex::Female, Some(ada_facts)),
        (
            ben,
            Some(HouseholdRole::Partner),
            1961,
            Sex::Male,
            Some(ben_facts),
        ),
        (cy, Some(HouseholdRole::Child), 1995, Sex::Male, None),
        (di, Some(HouseholdRole::Child), 1997, Sex::Female, None),
    ] {
        if let Some(role) = role {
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
        }
        let us = facts.is_some_and(|facts| facts.us_citizen);
        append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(born, 1, 1).unwrap(),
                citizenship: if us { vec![CountryCode::US] } else { vec![] },
                sex,
            },
            EventId::new(),
            at,
            ingest(),
        ));
        if let Some(facts) = facts {
            append(build_person_event(
                &PersonEvent::DeathTaxFactsDeclared {
                    person: member,
                    resident_in_canada: facts.resident_in_canada,
                    elects_out_of_rollover: facts.elects_out_of_rollover,
                },
                EventId::new(),
                at,
                ingest(),
            ));
        }
    }
    append(build_event(
        &HouseholdEvent::MarriageRecorded {
            household: id,
            members: (ada, ben),
        },
        EventId::new(),
        at,
        ingest(),
    ));
    let checking = open(
        &mut log,
        AccountType::Cash,
        TaxAttribution::joint(shares(&[(ada, "0.5"), (ben, "0.5")])).unwrap(),
        &[],
        Some(1_000),
    );
    let brokerage = open(
        &mut log,
        AccountType::Taxable,
        TaxAttribution::joint(shares(&[(ada, "0.25"), (ben, "0.75")])).unwrap(),
        &BROKERAGE,
        None,
    );
    let rrsp = open(
        &mut log,
        AccountType::Rrsp,
        TaxAttribution::SoleOwner(ada),
        &RRSP,
        None,
    );
    let tfsa = open(
        &mut log,
        AccountType::Tfsa,
        TaxAttribution::SoleOwner(ben),
        &TFSA,
        None,
    );
    Household {
        log,
        id,
        ada,
        ben,
        cy,
        di,
        checking,
        brokerage,
        rrsp,
        tfsa,
    }
}

fn open(
    log: &mut EventLog,
    kind: AccountType,
    owners: TaxAttribution,
    lots: &[Opening],
    cash: Option<i64>,
) -> AccountId {
    let account = AccountId::new();
    let at = day(2026, 1, 1);
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: owners.owners().into_iter().collect(),
            tax_attribution: owners,
            account_type: kind,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        at,
        ingest(),
    ))
    .unwrap();
    for lot in lots {
        log.append(build_trade_event(
            &TradeEvent::OpeningLot {
                account,
                symbol: Symbol::new(lot.symbol),
                lot_id: LotId::new(),
                quantity: Quantity::<Share>::new(Decimal::from(lot.shares)),
                us_basis: Currency::new(Decimal::from(lot.us_basis)),
                ca_cost: cad(lot.ca_cost),
                market_unit_price: Currency::new(d(lot.quote)),
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    }
    if let Some(amount) = cash {
        log.append(build_account_event(
            &AccountEvent::OpeningCash {
                id: account,
                amount: Currency::new(Decimal::from(amount)),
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

/// Spend `amount` each turn.
fn spending(amount: i64) -> MockStrategy {
    let zero = Currency::new(Decimal::ZERO);
    MockStrategy::new(
        StrategyId("spec-death".into()),
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::new(Decimal::from(amount)),
            zero,
            zero,
        )),
    )
}

/// Run the household from February to May with the given deaths, no market
/// movement and no spending.
fn run(household: &Household, deaths: Vec<events::EventEnvelope>) -> PathResult {
    run_spending(household, deaths, 0)
}

fn run_spending(
    household: &Household,
    deaths: Vec<events::EventEnvelope>,
    spend: i64,
) -> PathResult {
    let turns = vec![
        day(2026, 2, 1),
        day(2026, 3, 1),
        day(2026, 4, 1),
        day(2026, 5, 1),
    ];
    MCRunner::with_strategy_from_log(
        MockSampler::new(deaths),
        spending(spend),
        turns,
        &household.log,
    )
    .expect("an invented household runs")
    .run_path(&household.log, 0)
}

/// Each lot's US basis and Canadian cost, in all, in the account's order.
fn books(result: &PathResult, account: AccountId) -> Vec<(f64, f64)> {
    result
        .portfolio_state
        .account(&account)
        .unwrap()
        .lots_iter()
        .map(|lot| {
            (
                lot.quantity * lot.basis.us_per_unit,
                lot.quantity * lot.basis.ca_per_unit,
            )
        })
        .collect()
}

/// Each lot's value in US dollars.
fn values(account: &RuntimeAccount) -> Vec<f64> {
    [&account.equity, &account.bond]
        .into_iter()
        .flat_map(|sleeve| {
            sleeve.lots.iter().map(move |lot| {
                lot.quantity * sleeve.value() / sleeve.pricing_units() * lot.price_weight
            })
        })
        .collect()
}

/// Canada's deemed gains, each with the member it is attributed to.
fn deemed(result: &PathResult) -> Vec<(MemberId, f64)> {
    incomes(result)
        .into_iter()
        .filter(|(_, facet, _)| *facet == TaxFacet::DeemedDispositionGain)
        .map(|(member, _, amount)| (member, amount))
        .collect()
}

fn incomes(result: &PathResult) -> Vec<(MemberId, TaxFacet, f64)> {
    result
        .log
        .iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| match cashflow::codec::decode(e).unwrap() {
            CashflowEvent::IncomeObserved {
                member,
                amount,
                facets,
                ..
            } => Some((member, facets.tax, amount.to_f64_lossy())),
            _ => None,
        })
        .collect()
}

/// [`incomes`] observed in the months after `month`.
fn incomes_after(result: &PathResult, month: Timestamp) -> Vec<(MemberId, TaxFacet, f64)> {
    result
        .log
        .iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved" && e.occurred_at > month)
        .filter_map(|e| match cashflow::codec::decode(e).unwrap() {
            CashflowEvent::IncomeObserved {
                member,
                amount,
                facets,
                ..
            } => Some((member, facets.tax, amount.to_f64_lossy())),
            _ => None,
        })
        .collect()
}

/// Who owns each account at the end of the run.
fn owners(result: &PathResult) -> BTreeMap<AccountId, TaxAttribution> {
    events::project(&result.log, &portfolio::AccountProjection, None)
        .unwrap()
        .into_iter()
        .map(|(id, account)| (id, account.tax_attribution))
        .collect()
}

/// Two runs hold the same shares and the same value in every account: a
/// death moves no cash and no shares.
fn same_holdings(a: &PathResult, b: &PathResult, accounts: &[AccountId]) {
    for account in accounts {
        let (a, b) = (
            a.portfolio_state.account(account).unwrap(),
            b.portfolio_state.account(account).unwrap(),
        );
        let held = |account: &RuntimeAccount| {
            account
                .lots_iter()
                .map(|lot| (lot.id, lot.quantity))
                .collect::<Vec<_>>()
        };
        assert_eq!(held(a), held(b), "the same shares in every lot");
        assert_eq!(a.balance(), b.balance(), "the same value");
    }
}

fn assert_books(found: &[(f64, f64)], expected: &[(f64, f64)], what: &str) {
    assert_eq!(found.len(), expected.len(), "{what}");
    for ((us, ca), (us_expected, ca_expected)) in found.iter().zip(expected) {
        assert!(
            close(*us, *us_expected),
            "{what}: US basis {us}, expected {us_expected}"
        );
        assert!(
            within_cents(*ca, *ca_expected, 1),
            "{what}: Canadian cost {ca}, expected {ca_expected}"
        );
    }
}

/// Each lot's US basis in one account, as `assert_books` checks it.
fn assert_us(found: &[(f64, f64)], expected: &[(f64, f64)], what: &str) {
    assert_eq!(found.len(), expected.len(), "{what}");
    for ((us, _), (us_expected, _)) in found.iter().zip(expected) {
        assert!(
            close(*us, *us_expected),
            "{what}: US basis {us}, expected {us_expected}"
        );
    }
}

/// Canada's cost of each security over every account that holds it, the
/// lots in the same order in each. Canada averages an owner's identical
/// shares across their accounts (ITA s. 47(1)), so a death that treats two
/// accounts apart moves cost between them through a survivor's pool; what
/// the accounts hold together is each account's own expectation added up.
fn assert_canada_pooled(found: &[Vec<(f64, f64)>], expected: &[Vec<(f64, f64)>], what: &str) {
    for lot in 0..expected[0].len() {
        let total = |accounts: &[Vec<(f64, f64)>]| -> f64 {
            accounts.iter().map(|account| account[lot].1).sum()
        };
        let (ca, ca_expected) = (total(found), total(expected));
        assert!(
            within_cents(ca, ca_expected, found.len()),
            "{what}: Canadian cost of lot {lot} {ca}, expected {ca_expected}"
        );
    }
}

/// The books with nobody dead: each lot's US basis and Canadian cost as it
/// opened.
fn opening(lots: &[Opening]) -> Vec<(f64, f64)> {
    lots.iter()
        .map(|lot| (lot.us_basis as f64, cad(lot.ca_cost).to_f64_lossy()))
        .collect()
}

/// Each lot's US basis and Canadian cost as the opening's books hold them.
/// Canada pools an owner's identical properties across the accounts it does
/// not shelter (ITA s. 47(1)), so a lot's Canadian cost is its owners' shares
/// of their pools, which can differ by a cent from the cost it was stated at
/// when the same fund is held in another account with other owners.
fn opened(log: &EventLog, account: AccountId) -> Vec<(f64, f64)> {
    portfolio::project_holdings(log).unwrap().per_account[&account]
        .lots
        .iter()
        .map(|lot| (lot.us_basis.to_f64_lossy(), lot.ca_cost.to_f64_lossy()))
        .collect()
}

/// The books after `share` of each lot passes at its value in one
/// jurisdiction: the survivors' part keeps its basis and the dead owner's
/// part takes the lot's value (`Ownership.passedBasis`). `fx` converts the
/// value to Canadian dollars.
fn passed(
    before: &[(f64, f64)],
    values: &[f64],
    us_share: f64,
    ca_share: f64,
    fx: f64,
) -> Vec<(f64, f64)> {
    before
        .iter()
        .zip(values)
        .map(|((us, ca), value)| {
            (
                us + us_share * (value - us),
                ca + ca_share * (value / fx - ca),
            )
        })
        .collect()
}

// --- Two US citizens resident in Canada --------------------------------------

/// Ada dies and Ben survives her, both US citizens resident in Canada. The US
/// counts half of the joint brokerage as hers (§2040(b)) and steps that half
/// of each lot up: $750.00 and $1,250.00, as `Death/Examples.lean` works it
/// out. Canada rolls her quarter over to Ben at its cost (70(6)): its books
/// do not move and nothing is realized. Her RRSP passes to Ben, its lot at
/// its basis in both, since both shelter it. Ben's TFSA is untouched.
/// Afterwards Ben owns every account alone.
#[test]
fn a_first_death_steps_up_half_a_spouses_joint_account_in_the_us_and_rolls_it_over_in_canada() {
    let household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let alive = run(&household, vec![]);
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let all = [
        household.checking,
        household.brokerage,
        household.rrsp,
        household.tfsa,
    ];
    same_holdings(&alive, &died, &all);
    let held = died.portfolio_state.account(&household.brokerage).unwrap();
    assert!(close(values(held)[0], 900.0) && close(values(held)[1], 1500.0));
    let fx = died.portfolio_state.tax_cad_to_usd();

    let brokerage = books(&died, household.brokerage);
    assert_books(
        &brokerage,
        &passed(&opening(&BROKERAGE), &values(held), 0.5, 0.0, fx),
        "brokerage",
    );
    assert!(close(brokerage[0].0, 750.0) && close(brokerage[1].0, 1250.0));
    assert_books(&books(&died, household.rrsp), &opening(&RRSP), "RRSP");
    assert_books(&books(&died, household.tfsa), &opening(&TFSA), "TFSA");
    assert!(deemed(&died).is_empty(), "Canada realizes nothing");

    let owners = owners(&died);
    for account in all {
        assert_eq!(owners[&account], TaxAttribution::SoleOwner(household.ben));
    }
}

/// After Ada's death, the brokerage's income is all Ben's, and none of it is
/// divided to her. A $900.00 withdrawal each month sells shares; every gain
/// realized after the death is attributed to Ben. The death month's own sale
/// comes before the death, as the step orders, so it is still theirs
/// together; only the months after are counted.
#[test]
fn after_a_death_no_income_is_divided_to_the_dead_person() {
    let household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let death = day(2026, 2, 1);
    let died = run_spending(
        &household,
        vec![deceased(household.ada, household.id, death)],
        900,
    );
    let after: Vec<_> = incomes_after(&died, death)
        .into_iter()
        .filter(|(_, facet, amount)| {
            matches!(
                facet,
                TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS | TaxFacet::RealizedGainCA
            ) && *amount != 0.0
        })
        .collect();
    assert!(
        !after.is_empty(),
        "the example sells shares after the death"
    );
    assert!(after.iter().all(|(member, _, _)| *member == household.ben));
}

/// Were Ben not a US citizen, §2040(b) would not apply (§2056(d)): the US
/// steps up only the quarter Ada furnished (§2040(a)), $675.00 and
/// $1,125.00. Canada still rolls it over: 70(6) asks where the spouse lives,
/// not their citizenship.
#[test]
fn a_spouse_who_is_not_a_us_citizen_gets_the_furnished_share_stepped_up() {
    let ben = Facts {
        us_citizen: false,
        ..US_CITIZEN_IN_CANADA
    };
    let household = household(US_CITIZEN_IN_CANADA, ben);
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let held = died.portfolio_state.account(&household.brokerage).unwrap();
    let fx = died.portfolio_state.tax_cad_to_usd();
    let brokerage = books(&died, household.brokerage);
    assert_books(
        &brokerage,
        &passed(&opening(&BROKERAGE), &values(held), 0.25, 0.0, fx),
        "brokerage",
    );
    assert!(close(brokerage[0].0, 675.0) && close(brokerage[1].0, 1125.0));
    assert!(deemed(&died).is_empty());
}

/// Were Ben resident in the US, Ada's quarter would not roll over to him
/// (70(6)(a)): Canada deems it sold (70(5)(a)), realizing a quarter of each
/// lot's value less its cost, $25.00 and $50.00 in the specification's
/// figures, and that quarter of each lot takes its value as its cost. The US
/// does what it does for two US citizens: Ben's residence is not in
/// §2040(b). The same holds were Ada resident in the US instead (70(6),
/// opening words), or had her legal representative elected out (70(6.2)).
#[test]
fn without_a_rollover_canada_deems_the_dead_persons_own_share_sold() {
    let in_us = Facts {
        resident_in_canada: false,
        ..US_CITIZEN_IN_CANADA
    };
    let elects_out = Facts {
        elects_out_of_rollover: true,
        ..US_CITIZEN_IN_CANADA
    };
    for (ada, ben) in [
        (US_CITIZEN_IN_CANADA, in_us),
        (in_us, US_CITIZEN_IN_CANADA),
        (elects_out, US_CITIZEN_IN_CANADA),
    ] {
        let household = household(ada, ben);
        let died = run(
            &household,
            vec![deceased(household.ada, household.id, day(2026, 3, 1))],
        );
        let held = died.portfolio_state.account(&household.brokerage).unwrap();
        let fx = died.portfolio_state.tax_cad_to_usd();
        let before = opening(&BROKERAGE);
        let brokerage = books(&died, household.brokerage);
        assert_books(
            &brokerage,
            &passed(&before, &values(held), 0.5, 0.25, fx),
            "brokerage",
        );
        let gains = deemed(&died);
        assert_eq!(gains.len(), 1, "one deemed gain, on the brokerage");
        assert_eq!(gains[0].0, household.ada);
        let expected: f64 = before
            .iter()
            .zip(values(held))
            .map(|((_, ca), value)| 0.25 * (value / fx - ca))
            .sum();
        assert!(
            within_cents(gains[0].1, expected, before.len()),
            "{} against {expected}",
            gains[0].1
        );
        // In the specification's figures, where both countries' values and
        // costs are the same dollars, that is $25.00 and $50.00; here only
        // the opening's rounding of each cost to a Canadian cent differs.
        assert!((expected * fx - 75.0).abs() < 0.01, "{}", expected * fx);
        // Canada's books move by the gain reported, to the cent of each
        // lot's deemed value the books hold.
        let ca_moved: f64 = brokerage
            .iter()
            .zip(&before)
            .map(|((_, after), (_, before))| after - before)
            .sum();
        assert!(
            within_cents(ca_moved, gains[0].1, before.len()),
            "{ca_moved} against {}",
            gains[0].1
        );
        // The RRSP keeps its cost: Canada shelters it.
        assert_books(&books(&died, household.rrsp), &opening(&RRSP), "RRSP");
        assert_eq!(
            owners(&died)[&household.brokerage],
            TaxAttribution::SoleOwner(household.ben)
        );
    }
}

// --- Survivorship ---------------------------------------------------------------

/// The household with Ada and Ben not married to each other.
fn unmarried(mut household: Household) -> Household {
    let mut log = EventLog::in_memory();
    for env in household
        .log
        .iter()
        .filter(|e| e.variant != "HouseholdEvent::MarriageRecorded")
    {
        log.append(env.clone()).unwrap();
    }
    household.log = log;
    household
}

/// Were Ada and Ben unmarried, Ada's share of the brokerage they hold
/// jointly would still pass to Ben by survivorship, and her heirs, the
/// children, would take none of it. With no spouse surviving her, Canada
/// deems her quarter sold (70(5)), and the US, the account being no joint
/// interest of spouses, steps up the quarter she furnished (§2040(a)).
#[test]
fn a_joint_share_passes_by_survivorship_not_to_the_heirs() {
    let household = unmarried(household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA));
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let owners = owners(&died);
    assert_eq!(
        owners[&household.brokerage],
        TaxAttribution::SoleOwner(household.ben)
    );
    assert_eq!(
        owners[&household.checking],
        TaxAttribution::SoleOwner(household.ben)
    );
    // Her RRSP, held alone, passes to the children.
    let rrsp = owners[&household.rrsp].weights();
    assert_eq!(
        rrsp,
        vec![(household.cy, d("0.5")), (household.di, d("0.5"))]
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let held = died.portfolio_state.account(&household.brokerage).unwrap();
    assert_books(
        &books(&died, household.brokerage),
        &passed(&opening(&BROKERAGE), &values(held), 0.25, 0.25, fx),
        "brokerage",
    );
}

/// Ada, Ben and Cy hold an account jointly, Cy having furnished half. At
/// Ada's death her quarter passes to Ben and Cy alike, by survivorship,
/// though Ben is her spouse: they hold it jointly afterwards, three eighths
/// and five. It does not pass to the spouse alone, so Canada does not roll it
/// over and deems her quarter sold; and with Cy a joint owner it is no
/// qualified joint interest of spouses (§2040(b)(2)), so the US steps up the
/// quarter she furnished. The brokerage she held jointly with Ben alone still
/// rolls over to him.
#[test]
fn three_joint_owners_take_a_share_alike_and_canada_deems_it_sold() {
    let mut household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let three = open(
        &mut household.log,
        AccountType::Taxable,
        TaxAttribution::joint(shares(&[
            (household.ada, "0.25"),
            (household.ben, "0.25"),
            (household.cy, "0.5"),
        ]))
        .unwrap(),
        &BROKERAGE,
        None,
    );
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let after = &owners(&died)[&three];
    assert!(after.is_joint());
    assert_eq!(
        after.weights(),
        vec![(household.ben, d("0.375")), (household.cy, d("0.625"))]
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let held = died.portfolio_state.account(&three).unwrap();
    // Ben holds FUND_A in both accounts: C$547.95 for his 5 shares of the
    // spouses' brokerage and C$273.97 for his 2.5 of this one, a pool of
    // C$821.92 for 7.5. Divided back by shares, the brokerage's lot takes
    // C$547.94 and this one's C$273.98, so this lot opens at C$1,095.90, not
    // the C$1,095.89 it was stated at, and the brokerage's at C$1,095.88.
    let before = opened(&household.log, three);
    assert_eq!(before[0].1, 1_095.90);
    let expected = passed(&before, &values(held), 0.25, 0.25, fx);
    assert_us(&books(&died, three), &expected, "held by three");
    // Ben takes his part of Ada's quarter here at its value, deemed sold,
    // and her share of the spouses' brokerage rolled over at its cost, into
    // one pool: each account's lots are at his pool's average, and together
    // at what each account's rule gives.
    assert_canada_pooled(
        &[books(&died, three), books(&died, household.brokerage)],
        &[expected, opened(&household.log, household.brokerage)],
        "held by three, with the spouses' brokerage",
    );
    let gains = deemed(&died);
    assert_eq!(
        gains.len(),
        1,
        "only the account held by three is deemed sold"
    );
    let expected: f64 = before
        .iter()
        .zip(values(held))
        .map(|((_, ca), value)| 0.25 * (value / fx - ca))
        .sum();
    assert!(
        within_cents(gains[0].1, expected, before.len()),
        "{} against {expected}",
        gains[0].1
    );
    // The spouses' joint brokerage rolls over, half stepped up in the US;
    // its Canadian cost is Ben's pool's, checked with this account's above.
    let brokerage = died.portfolio_state.account(&household.brokerage).unwrap();
    assert_us(
        &books(&died, household.brokerage),
        &passed(
            &opened(&household.log, household.brokerage),
            &values(brokerage),
            0.5,
            0.0,
            fx,
        ),
        "spouses' brokerage",
    );
}

/// Were the brokerage held jointly by Ada and Cy, half each, her half would
/// pass to Cy by survivorship, though Ben survives her and Di is her heir
/// too. It passes to Cy, not to the spouse, so Canada deems her half sold,
/// realizing $50.00 and $100.00 in the specification's figures; the US steps
/// up the half she furnished. Her pool also holds her quarter of the spouses'
/// brokerage, which rolls over to Ben: Canada reaches the pool only in part,
/// so Cy takes her shares at their value (ITA s. 70(5)(b)) and Ben his at
/// their cost to her, the pool's average before the death (s.
/// 70(6)(d)(ii)), not the average of the two (`Death/Examples.lean`, "A
/// pool reached in part").
#[test]
fn a_joint_account_with_a_child_passes_to_the_child_and_canada_deems_it_sold() {
    let mut household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let with_cy = open(
        &mut household.log,
        AccountType::Taxable,
        TaxAttribution::joint(shares(&[(household.ada, "0.5"), (household.cy, "0.5")])).unwrap(),
        &BROKERAGE,
        None,
    );
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    assert_eq!(
        owners(&died)[&with_cy],
        TaxAttribution::SoleOwner(household.cy)
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let held = died.portfolio_state.account(&with_cy).unwrap();
    let before = opening(&BROKERAGE);
    let after = books(&died, with_cy);
    assert_books(
        &after,
        &passed(&before, &values(held), 0.5, 0.5, fx),
        "held with Cy",
    );
    assert!(close(after[0].0, 750.0) && close(after[1].0, 1250.0));
    let gains = deemed(&died);
    assert_eq!(gains.len(), 1);
    assert_eq!(gains[0].0, household.ada);
    // The books value each pool's shares to the nearest Canadian cent and
    // take their cost rounded down: within a cent and a half of each.
    assert!(
        within_cents(gains[0].1, 150.0 / fx, 3),
        "{}",
        gains[0].1 * fx
    );
    let brokerage = died.portfolio_state.account(&household.brokerage).unwrap();
    assert_books(
        &books(&died, household.brokerage),
        &passed(
            &opened(&household.log, household.brokerage),
            &values(brokerage),
            0.5,
            0.0,
            fx,
        ),
        "spouses' brokerage",
    );
}

// --- A death with no spouse, and a TFSA ----------------------------------------

/// Then Ben dies, owning every account alone, with no spouse surviving him.
/// Everything passes to the children, half each. The US steps up every lot it
/// does not shelter, the TFSA's among them, to its value; Canada deems every
/// lot it does not shelter sold, which leaves the TFSA alone, realizing the
/// brokerage's value less its cost. Neither touches the RRSP.
#[test]
fn a_death_with_no_spouse_passes_everything_to_the_heirs_and_steps_up_the_tfsa_only_in_the_us() {
    let household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let died = run(
        &household,
        vec![
            deceased(household.ada, household.id, day(2026, 3, 1)),
            deceased(household.ben, household.id, day(2026, 4, 1)),
        ],
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let held = died.portfolio_state.account(&household.brokerage).unwrap();
    let before = opening(&BROKERAGE);
    assert_books(
        &books(&died, household.brokerage),
        &passed(&before, &values(held), 1.0, 1.0, fx),
        "brokerage",
    );
    let tfsa = died.portfolio_state.account(&household.tfsa).unwrap();
    assert_books(
        &books(&died, household.tfsa),
        &passed(&opening(&TFSA), &values(tfsa), 1.0, 0.0, fx),
        "TFSA",
    );
    assert!(close(books(&died, household.tfsa)[0].0, 500.0));
    assert_books(&books(&died, household.rrsp), &opening(&RRSP), "RRSP");

    let gains = deemed(&died);
    assert_eq!(gains.len(), 1, "one deemed gain, on the brokerage");
    assert_eq!(gains[0].0, household.ben);
    let expected: f64 = before
        .iter()
        .zip(values(held))
        .map(|((_, ca), value)| value / fx - ca)
        .sum();
    // The books value the shares, and hold their cost, in whole cents.
    assert!(
        within_cents(gains[0].1, expected, before.len()),
        "{} against {expected}",
        gains[0].1
    );

    let children = TaxAttribution::split_by_contribution(BTreeMap::from([
        (household.cy, ContributionShare::new(d("0.5")).unwrap()),
        (household.di, ContributionShare::new(d("0.5")).unwrap()),
    ]))
    .unwrap();
    let owners = owners(&died);
    for account in [
        household.checking,
        household.brokerage,
        household.rrsp,
        household.tfsa,
    ] {
        assert_eq!(owners[&account], children, "the children inherit half each");
        let parts = owners[&account].divide(d("100.01"));
        assert_eq!(
            parts.iter().map(|(_, part)| *part).sum::<Decimal>(),
            d("100.01")
        );
        assert!(
            parts
                .iter()
                .all(|(member, _)| *member != household.ada && *member != household.ben)
        );
    }
}

/// Were Ben resident in the US, 70(5) would still deem his lots sold at his
/// death: it applies to every taxpayer who dies. (Ada's quarter would then
/// have been deemed sold at her death too, 70(6)(a), so less is left to
/// realize at his.) Either way his deemed gain is the brokerage's value less
/// the Canadian cost it had just before his death.
#[test]
fn a_death_with_no_spouse_is_a_deemed_sale_wherever_the_dead_person_lived() {
    let in_us = Facts {
        resident_in_canada: false,
        ..US_CITIZEN_IN_CANADA
    };
    for (ben, ada_quarter_deemed) in [(US_CITIZEN_IN_CANADA, 0.0), (in_us, 0.25)] {
        let household = household(US_CITIZEN_IN_CANADA, ben);
        let died = run(
            &household,
            vec![
                deceased(household.ada, household.id, day(2026, 3, 1)),
                deceased(household.ben, household.id, day(2026, 4, 1)),
            ],
        );
        let fx = died.portfolio_state.tax_cad_to_usd();
        let held = died.portfolio_state.account(&household.brokerage).unwrap();
        let before_his = passed(
            &opening(&BROKERAGE),
            &values(held),
            0.5,
            ada_quarter_deemed,
            fx,
        );
        let expected: f64 = before_his
            .iter()
            .zip(values(held))
            .map(|((_, ca), value)| value / fx - ca)
            .sum();
        let his: Vec<f64> = deemed(&died)
            .into_iter()
            .filter(|(member, _)| *member == household.ben)
            .map(|(_, amount)| amount)
            .collect();
        assert_eq!(his.len(), 1);
        assert!(expected > 0.0);
        assert!(
            within_cents(his[0], expected, before_his.len()),
            "{} against {expected}",
            his[0]
        );
    }
}

/// Open a brokerage Ada and Ben hold in common, not jointly, a quarter hers
/// and three quarters his, with the brokerage's lots.
fn open_in_common(log: &mut EventLog, household: &Household) -> AccountId {
    open(
        log,
        AccountType::Taxable,
        TaxAttribution::split_by_contribution(BTreeMap::from([
            (household.ada, ContributionShare::new(d("0.25")).unwrap()),
            (household.ben, ContributionShare::new(d("0.75")).unwrap()),
        ]))
        .unwrap(),
        &BROKERAGE,
        None,
    )
}

/// Name `member`'s heirs, in shares (`Household.heirs`).
fn name_heirs(
    log: &mut EventLog,
    household: HouseholdId,
    member: MemberId,
    heirs: &[(MemberId, &str)],
) {
    log.append(build_event(
        &HouseholdEvent::HeirsNamed {
            household,
            member,
            heirs: shares(heirs),
        },
        EventId::new(),
        day(2026, 1, 1),
        ingest(),
    ))
    .unwrap();
}

/// Heirs named in shares other than equal take the dead owner's share in
/// those shares. Ada dies, unmarried, owning the brokerage in common with
/// Ben, a quarter hers: her quarter passes to Cy and Di, three to one, and
/// Ben keeps his three quarters. Canada deems her quarter sold, and the US,
/// with no spouse surviving her, steps up her quarter too.
#[test]
fn named_heirs_take_the_dead_owners_share_in_their_shares() {
    let mut household = unmarried(household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA));
    let mut log = std::mem::replace(&mut household.log, EventLog::in_memory());
    let in_common = open_in_common(&mut log, &household);
    name_heirs(
        &mut log,
        household.id,
        household.ada,
        &[(household.cy, "0.75"), (household.di, "0.25")],
    );
    household.log = log;
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let fx = died.portfolio_state.tax_cad_to_usd();
    let held = died.portfolio_state.account(&in_common).unwrap();
    let expected = passed(&opening(&BROKERAGE), &values(held), 0.25, 0.25, fx);
    assert_us(
        &books(&died, in_common),
        &expected,
        "brokerage held in common",
    );
    // Unmarried, Ada's own quarter of the joint brokerage is deemed sold as
    // it passes to Ben by survivorship, and her quarter here as it passes to
    // Cy and Di. Ben's shares in both accounts are one pool: each account's
    // lots are at his pool's average, and together at what each account's
    // rule gives.
    let joint = died.portfolio_state.account(&household.brokerage).unwrap();
    assert_canada_pooled(
        &[books(&died, in_common), books(&died, household.brokerage)],
        &[
            expected,
            passed(
                &opened(&household.log, household.brokerage),
                &values(joint),
                0.5,
                0.25,
                fx,
            ),
        ],
        "held in common, with the joint brokerage",
    );
    let after = &owners(&died)[&in_common];
    assert_eq!(
        after.weights(),
        vec![
            (household.ben, d("0.75")),
            (household.cy, d("0.1875")),
            (household.di, d("0.0625")),
        ]
    );
    assert!(!after.is_joint());
}

/// Each member's heirs are their own (`Household.heirs`). Unmarried, Ada
/// names Cy and Di, three to one, and Ben names Di alone. Ada dies in March:
/// her quarter of the brokerage held in common and her RRSP pass to Cy and
/// Di, three to one, and her share of each joint account to Ben, by
/// survivorship. Ben dies in April: his three quarters, his TFSA and the two
/// accounts that were joint pass to Di alone.
#[test]
fn each_members_own_heirs_take_their_share() {
    let mut household = unmarried(household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA));
    let mut log = std::mem::replace(&mut household.log, EventLog::in_memory());
    let in_common = open_in_common(&mut log, &household);
    let (cy, di) = (household.cy, household.di);
    name_heirs(
        &mut log,
        household.id,
        household.ada,
        &[(cy, "0.75"), (di, "0.25")],
    );
    name_heirs(&mut log, household.id, household.ben, &[(di, "1")]);
    household.log = log;
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    let owners_after_ada = owners(&died);
    assert_eq!(
        owners_after_ada[&in_common].weights(),
        vec![
            (household.ben, d("0.75")),
            (cy, d("0.1875")),
            (di, d("0.0625")),
        ]
    );
    assert_eq!(
        owners_after_ada[&household.rrsp].weights(),
        vec![(cy, d("0.75")), (di, d("0.25"))]
    );
    for account in [household.checking, household.brokerage] {
        assert_eq!(
            owners_after_ada[&account],
            TaxAttribution::SoleOwner(household.ben)
        );
    }
    assert_eq!(
        owners_after_ada[&household.tfsa],
        TaxAttribution::SoleOwner(household.ben)
    );

    let died = run(
        &household,
        vec![
            deceased(household.ada, household.id, day(2026, 3, 1)),
            deceased(household.ben, household.id, day(2026, 4, 1)),
        ],
    );
    let owners = owners(&died);
    assert_eq!(
        owners[&in_common].weights(),
        vec![(cy, d("0.1875")), (di, d("0.8125"))]
    );
    assert_eq!(
        owners[&household.rrsp].weights(),
        vec![(cy, d("0.75")), (di, d("0.25"))]
    );
    for account in [household.checking, household.brokerage, household.tfsa] {
        assert_eq!(owners[&account], TaxAttribution::SoleOwner(di));
    }
}

/// A member with no heirs named for them takes the default, the household's
/// living children equally, whatever another member named. Unmarried, Ada
/// names Cy alone and Ben names no one. At Ben's death his three quarters of
/// the brokerage held in common, and his TFSA, pass to Cy and Di equally.
#[test]
fn a_member_who_names_no_heirs_leaves_their_share_to_the_children_equally() {
    let mut household = unmarried(household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA));
    let mut log = std::mem::replace(&mut household.log, EventLog::in_memory());
    let in_common = open_in_common(&mut log, &household);
    let (cy, di) = (household.cy, household.di);
    name_heirs(&mut log, household.id, household.ada, &[(cy, "1")]);
    household.log = log;
    let died = run(
        &household,
        vec![deceased(household.ben, household.id, day(2026, 3, 1))],
    );
    let owners = owners(&died);
    assert_eq!(
        owners[&in_common].weights(),
        vec![
            (household.ada, d("0.25")),
            (cy, d("0.375")),
            (di, d("0.375")),
        ]
    );
    assert_eq!(
        owners[&household.tfsa].weights(),
        vec![(cy, d("0.5")), (di, d("0.5"))]
    );
}

/// A death of someone with no share of an account leaves it alone: Ada's
/// death does not touch Ben's TFSA, in either country's books or its
/// ownership, and only the accounts she had a share of are retitled.
#[test]
fn a_death_leaves_accounts_the_dead_person_had_no_share_of_alone() {
    let household = household(US_CITIZEN_IN_CANADA, US_CITIZEN_IN_CANADA);
    let died = run(
        &household,
        vec![deceased(household.ada, household.id, day(2026, 3, 1))],
    );
    assert_books(&books(&died, household.tfsa), &opening(&TFSA), "TFSA");
    let retitled: BTreeSet<AccountId> = died
        .log
        .iter()
        .filter(|e| e.variant == "AccountEvent::Retitled")
        .map(|e| match portfolio::codec::account::decode(e).unwrap() {
            AccountEvent::Retitled { account, .. } => account,
            _ => unreachable!(),
        })
        .collect();
    assert!(!retitled.contains(&household.tfsa));
    assert_eq!(
        retitled,
        BTreeSet::from([household.checking, household.brokerage, household.rrsp])
    );
}

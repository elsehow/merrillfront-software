//! Runner-level rebalance-realization test (ADR 0043 §4; merrillfront-cgr).
//!
//! Drive an `MCRunner` over a prior log that opens a Taxable account holding a
//! single LOW-basis equity lot (100% equity), emit a DE-RISKING `Allocation`
//! (target sf 1.0 → 0.5) with zero withdrawal and ~zero returns, run one turn
//! with tax settlement OFF, and assert the runner's post-fold net-flow step
//! realizes the equity sleeve's embedded gain:
//!   (a) total account balance is unchanged by the rebalance (sell == buy),
//!   (b) a `TradeEvent::Sell` + an LTCG `IncomeObserved` were appended,
//!   (c) the equity sleeve shrank and the bond sleeve grew,
//!   (d) the rebought bond lot's basis == the current synthetic price (the
//!       basis STEPS UP — a freshly bought lot carries zero embedded gain).

use cashflow::{CashflowEvent, TaxFacet};
use domain::account_type::AccountType;
use domain::asset_class::AssetClass;
use domain::currency::{Currency, CurrencyFacet};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::action::{Action, ActionKind, AllocationDecision};
use sim::{MCRunner, MockSampler, MockStrategy, Strategy, StrategyView};
use std::collections::{BTreeMap, BTreeSet};

fn ts(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Prior log: open the supplied account type (SoleOwner = `member`) holding,
/// at the opening, one lot of `shares` with `basis` per share, acquired at
/// `acquired` (long-term) and quoted so the account is worth `value`. No cash:
/// the synthetic price is `value/shares`, above `basis` for an embedded gain
/// and below it for an embedded loss.
fn prior_log_low_basis_equity(
    account: (AccountId, AccountType, &str),
    member: MemberId,
    lot_id: LotId,
    value: i64,
    shares: i64,
    basis: i64,
    acquired: (i32, u32, u32),
) -> EventLog {
    let (account, account_type, symbol) = account;
    let mut log = EventLog::in_memory();
    let opened = ts(acquired.0, acquired.1, acquired.2);
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type,
            brokerage: None,
            opened_at: Date::from_ymd(acquired.0, acquired.1, acquired.2).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::OpeningLot {
            account,
            symbol: Symbol::new(symbol),
            lot_id,
            quantity: Quantity::new(Decimal::from(shares)),
            us_basis: Currency::new(Decimal::from(shares * basis)),
            ca_cost: portfolio::units::reference_cad_cost(Currency::new(Decimal::from(
                shares * basis,
            ))),
            market_unit_price: Currency::new(Decimal::from(value) / Decimal::from(shares)),
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log
}

/// MockStrategy emitting a single de-risking Allocation (global stock fraction
/// `target_sf`, no per-account override). MockStrategy uses the DEFAULT
/// `fold_portfolio` (returns prior unchanged), so with ~zero returns the
/// seeded 100%-equity sleeve is left intact for the rebalance step to act on.
fn allocation_strategy(target_sf: f32) -> MockStrategy {
    MockStrategy::new(
        StrategyId("derisk".into()),
        Action::Allocation(AllocationDecision {
            stock_fraction: target_sf,
            per_account: BTreeMap::new(),
        }),
    )
}

fn decode_sells(log: &EventLog) -> Vec<TradeEvent> {
    log.iter()
        .filter(|e| e.variant == "TradeEvent::Sell")
        .map(|e| portfolio::codec::trade::decode(e).unwrap())
        .collect()
}

fn decode_incomes(log: &EventLog) -> Vec<CashflowEvent> {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .map(|e| cashflow::codec::decode(e).unwrap())
        .collect()
}

#[test]
fn taxable_derisk_rebalance_realizes_equity_and_steps_up_bond_basis() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    // Worth $100,000: 100 sh at $0 basis, quoted at $1,000/sh, so each share
    // carries a full $1,000 embedded LTCG. Acquired 2020 (long-term).
    let prior = prior_log_low_basis_equity(
        (account, AccountType::Taxable, "SYNTH_STOCKS"),
        member,
        lot_id,
        100_000,
        100,
        0,
        (2020, 1, 1),
    );

    // De-risk 100% equity → 50% equity, no withdrawal, run one turn. With
    // MockSampler (no returns) and the default fold, the seeded sleeve is
    // unchanged, so the rebalance sells exactly half the equity.
    let strategy = allocation_strategy(0.5);
    let turns = vec![ts(2027, 6, 1)];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    let acct = result
        .portfolio_state
        .account(&account)
        .expect("account present");

    // (a) Total account balance is unchanged by the rebalance (sell == buy).
    assert!(
        (acct.balance() - 100_000.0).abs() < 1e-6,
        "rebalance must be balance-neutral; got {}",
        acct.balance()
    );

    // (c) Equity sleeve shrank to ~50% and the bond sleeve grew from $0.
    assert!(
        (acct.equity.value() - 50_000.0).abs() < 1e-6,
        "equity sleeve should be ~$50,000; got {}",
        acct.equity.value()
    );
    assert!(
        (acct.bond.value() - 50_000.0).abs() < 1e-6,
        "bond sleeve should have grown to ~$50,000; got {}",
        acct.bond.value()
    );

    // (b) A Sell + an LTCG IncomeObserved were appended.
    let sells = decode_sells(&result.log);
    assert_eq!(sells.len(), 1, "expected one rebalance Sell; got {sells:?}");
    if let TradeEvent::Sell {
        account: a,
        unit_proceeds,
        quantity,
        ..
    } = &sells[0]
    {
        assert_eq!(*a, account);
        // Sold at the synthetic price $1,000/sh; $50,000 / $1,000 = 50 shares.
        assert_eq!(unit_proceeds.amount(), Decimal::from(1_000));
        assert_eq!(quantity.amount(), Decimal::from(50));
    } else {
        panic!("not a Sell");
    }

    let incomes = decode_incomes(&result.log);
    assert_eq!(
        incomes.len(),
        2,
        "expected US and CAD gain lines; got {incomes:?}"
    );
    if let CashflowEvent::IncomeObserved {
        member: m,
        amount,
        facets,
        ..
    } = &incomes[0]
    {
        assert_eq!(*m, member, "gain attributed to the account owner");
        assert_eq!(facets.tax, TaxFacet::RealizedLTCGUS);
        // 50 sh sold at $1,000, basis $0 → gain 50·$1,000 = $50,000.
        assert_eq!(amount.amount(), Decimal::from(50_000));
    } else {
        panic!("not IncomeObserved");
    }

    // (d) The rebought bond lot's basis STEPPED UP to the current synthetic
    // price. The bond sleeve started empty (price defaulted to 1.0), so the
    // bought lot has quantity == value and basis_per_unit == 1.0 (zero
    // embedded gain at purchase — basis == price).
    assert_eq!(acct.bond.lots.len(), 1, "one rebought bond lot");
    let bond_lot = &acct.bond.lots[0];
    assert_eq!(bond_lot.asset_class, AssetClass::Bond);
    let bond_price = acct.bond.value() / bond_lot.quantity;
    assert!(
        (bond_lot.basis.us_per_unit - bond_price).abs() < 1e-9,
        "bought bond lot basis must equal its synthetic price (stepped up); \
         basis={} price={}",
        bond_lot.basis.us_per_unit,
        bond_price
    );
}

/// Turnover in a wrapper moves shares as in any account. Where both
/// countries shelter the wrapper it is taxed by neither and logs nothing;
/// where only one does, the other taxes its gain as it arises
/// (`shared/spec/Merrillfront/Law/Taxed.lean`): a TFSA's in the US, an
/// HSA's in Canada. Each turn first sells 50 shares bought at no cost for
/// $1,000 each, a $50,000 gain (C$50,000 / 0.73 at the reference rate), then
/// $25,000 of bonds bought at their price, no gain.
#[test]
fn sheltered_turnover_preserves_quotes_and_reduces_sold_shares() {
    for kind in [
        AccountType::RothIra,
        AccountType::TraditionalIra,
        AccountType::Plan401k,
        AccountType::Plan457b,
        AccountType::Rrsp,
        AccountType::Tfsa,
        AccountType::Hsa,
    ] {
        let account = AccountId::new();
        let lot_id = LotId::new();
        let prior = prior_log_low_basis_equity(
            (account, kind, "SYNTH_STOCKS"),
            MemberId::new(),
            lot_id,
            100_000,
            100,
            0,
            (2020, 1, 1),
        );
        let first = ts(2027, 6, 1);
        let result = MCRunner::with_strategy_from_log(
            MockSampler::new(vec![]),
            DeriskThenReriskStrategy::new(first, 0.5, 0.75),
            vec![first, ts(2027, 7, 1)],
            &prior,
        )
        .unwrap()
        .with_proved_books(true)
        .run_path(&prior, 0);
        let acct = result.portfolio_state.account(&account).unwrap();
        assert_eq!(acct.balance(), 100_000., "{kind:?}");
        assert_eq!(acct.equity.value(), 75_000., "{kind:?}");
        assert_eq!(acct.bond.value(), 25_000., "{kind:?}");
        let original = acct.equity.lots.iter().find(|l| l.id == lot_id).unwrap();
        // Sell 50 original shares at $1,000; the subsequent buy cannot turn
        // the retained 50 into 100 shares priced at $500.
        assert_eq!(original.quantity, 50., "{kind:?}");
        let quote = acct.equity.value() / acct.equity.pricing_units();
        assert_eq!(quote * original.price_weight, 1000., "{kind:?}");
        let bought = acct.equity.lots.iter().find(|l| l.id != lot_id).unwrap();
        assert_eq!(bought.quantity, 25., "{kind:?}");
        assert_eq!(bought.basis.us_per_unit, 1000., "{kind:?}");
        // $25,000 of bonds bought into an empty sleeve, at the $100
        // synthetic share price.
        assert_eq!(acct.bond.lots.iter().map(|l| l.quantity).sum::<f64>(), 250.);
        let incomes: Vec<_> = decode_incomes(&result.log)
            .into_iter()
            .map(|income| match income {
                CashflowEvent::IncomeObserved { amount, facets, .. } => {
                    (facets.tax, amount.to_f64_lossy())
                }
                _ => panic!("not IncomeObserved"),
            })
            .collect();
        let sells = decode_sells(&result.log).len();
        match kind {
            AccountType::Tfsa => {
                assert_eq!(sells, 2, "{kind:?}");
                assert_eq!(incomes, vec![(TaxFacet::RealizedLTCGUS, 50_000.)]);
            }
            AccountType::Hsa => {
                assert_eq!(sells, 2, "{kind:?}");
                // The equity's Canadian gain, then a cent on the bonds: the
                // books hold Canada's cost of the 500 bonds as their price
                // converted at the day's rate and rounded to a cent,
                // C$68,493.15, and the 250 sold give up half of it rounded
                // down, C$34,246.57, for proceeds of C$34,246.575 rounded to
                // C$34,246.58.
                assert_eq!(
                    incomes,
                    vec![
                        (TaxFacet::RealizedGainCA, 68_493.15),
                        (TaxFacet::RealizedGainCA, 0.01)
                    ],
                    "{kind:?}"
                );
            }
            _ => {
                assert_eq!(sells, 0, "{kind:?}");
                assert!(incomes.is_empty(), "{kind:?}");
            }
        }
    }
}

#[test]
fn sheltered_full_exit_does_not_leave_phantom_shares() {
    let account = AccountId::new();
    let prior = prior_log_low_basis_equity(
        (account, AccountType::RothIra, "SYNTH_STOCKS"),
        MemberId::new(),
        LotId::new(),
        100_000,
        100,
        0,
        (2020, 1, 1),
    );
    let result = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        allocation_strategy(0.),
        vec![ts(2027, 6, 1)],
        &prior,
    )
    .unwrap()
    .run_path(&prior, 0);
    let acct = result.portfolio_state.account(&account).unwrap();
    assert_eq!(acct.equity.value(), 0.);
    assert_eq!(acct.equity.lots.iter().map(|l| l.quantity).sum::<f64>(), 0.);
    assert_eq!(acct.bond.value(), 100_000.);
    assert!(decode_incomes(&result.log).is_empty());
}

// --- merrillfront-gvf: superficial-loss / wash-sale deferral ---------------

/// A two-turn scripted `Strategy`: emit a DE-RISKING allocation (`first_sf`) on
/// the first turn and a RE-RISKING allocation (`second_sf`) on every later turn,
/// keyed by the first turn's timestamp. Uses the DEFAULT `fold_portfolio`
/// (returns prior unchanged), so with `MockSampler` (no returns) the seeded
/// sleeves evolve only through the rebalance turnover — letting the test drive
/// an equity LOSS-sale on turn 1 and an equity BUY-back on turn 2.
struct DeriskThenReriskStrategy {
    id: StrategyId,
    emits: Vec<ActionKind>,
    first_turn: Timestamp,
    first_sf: f32,
    second_sf: f32,
}

impl DeriskThenReriskStrategy {
    fn new(first_turn: Timestamp, first_sf: f32, second_sf: f32) -> Self {
        Self {
            id: StrategyId("derisk-then-rerisk".into()),
            emits: vec![ActionKind::Allocation],
            first_turn,
            first_sf,
            second_sf,
        }
    }
}

impl Strategy for DeriskThenReriskStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let sf = if t == self.first_turn {
            self.first_sf
        } else {
            self.second_sf
        };
        vec![Action::Allocation(AllocationDecision {
            stock_fraction: sf,
            per_account: BTreeMap::new(),
        })]
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

/// All realized-gain `IncomeObserved` lines of one tax facet, summed (the NET
/// realized gain in that bucket — what the tax engine actually sees). Includes
/// both the realization lines and any `wash_sale_reversal` reversal line.
fn net_realized_gain(log: &EventLog, facet: TaxFacet) -> f64 {
    decode_incomes(log)
        .iter()
        .filter_map(|e| match e {
            CashflowEvent::IncomeObserved { amount, facets, .. } if facets.tax == facet => {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}

/// FIRE case (merrillfront-gvf): an equity LOSS sale (turn 1 de-risk) followed
/// by an equity BUY-back WITHIN ±30 days (turn 2 re-risk) is a superficial loss
/// (ITA 54) / wash sale (IRC 1091). The denied loss must NOT survive as a net
/// negative LTCG line — it is reversed and added to the repurchased equity
/// lot's basis (ACB bump), so the loss is DEFERRED, not eliminated.
#[test]
fn wash_sale_within_30_days_defers_equity_loss_into_repurchased_basis() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    // Seed 100 sh equity at $500 basis, worth $40,000: the synthetic price is
    // $400/sh — BELOW the $500 basis, i.e. every share carries a $100 LTCG
    // LOSS. 100% equity, acquired 2020 (long-term).
    let prior = prior_log_low_basis_equity(
        (account, AccountType::Taxable, "SYNTH_STOCKS"),
        member,
        lot_id,
        40_000,
        100,
        500,
        (2020, 1, 1),
    );

    // Turn 1 (2027-06-01): de-risk 1.0 → 0.5 sells half the equity at a loss.
    // Turn 2 (2027-06-20, 19 days later, within ±30): re-risk 0.5 → 1.0 sells
    // the (stepped-up, zero-gain) bond back and BUYS equity — the wash buy.
    let turn1 = ts(2027, 6, 1);
    let turn2 = ts(2027, 6, 20);
    let strategy = DeriskThenReriskStrategy::new(turn1, 0.5, 1.0);
    let turns = vec![turn1, turn2];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    // The equity loss realized on turn 1 (−$5,000 LTCG: 50 sh · ($400−$500))
    // must be fully reversed by the wash, so the NET LTCG across the path is
    // ~0 (bond sale on turn 2 is stepped-up → zero gain).
    let net_ltcg = net_realized_gain(&result.log, TaxFacet::RealizedLTCGUS);
    assert!(
        net_ltcg.abs() < 1e-3,
        "wash must defer the loss: net LTCG should be ~0, got {net_ltcg}"
    );

    // A reversal line was emitted (the denied loss, attributed to the owner).
    let reversal = decode_incomes(&result.log)
        .into_iter()
        .find(|e| matches!(e, CashflowEvent::IncomeObserved { id, .. } if id.as_str() == "wash_sale_reversal"));
    let Some(CashflowEvent::IncomeObserved {
        amount,
        member: m,
        facets,
        ..
    }) = reversal
    else {
        panic!("expected a wash_sale_reversal income line");
    };
    assert_eq!(m, member, "reversal attributed to the account owner");
    assert_eq!(
        facets.tax,
        TaxFacet::RealizedLTCGUS,
        "reversal carries the loss facet"
    );
    assert!(
        (amount.to_f64_lossy() - 5_000.0).abs() < 1e-3,
        "reversal should deny the full $5,000 loss, got {}",
        amount.to_f64_lossy()
    );

    // The repurchased equity lot's basis ROSE by the deferred loss (ACB bump):
    // the freshly-bought equity lot (the LAST equity lot) carries basis ABOVE
    // its synthetic price by the per-share share of the $5,000 deferral.
    let acct = result
        .portfolio_state
        .account(&account)
        .expect("account present");
    let bought = acct.equity.lots.last().expect("a repurchased equity lot");
    let eq_price = acct.equity.value() / acct.equity.lots.iter().map(|l| l.quantity).sum::<f64>();
    assert!(
        bought.basis.us_per_unit > eq_price + 1e-9,
        "repurchased lot basis must be stepped UP by the deferred loss; \
         basis={} price={}",
        bought.basis.us_per_unit,
        eq_price
    );
}

/// NO-FIRE control (merrillfront-gvf): the same equity LOSS sale, but the
/// equity BUY-back happens MORE than 30 days later. Outside the ±30-day window
/// there is no superficial loss / wash sale, so the loss is realized normally —
/// it SURVIVES as a net negative LTCG line and no reversal is emitted.
#[test]
fn equity_loss_survives_when_repurchase_is_more_than_30_days_later() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let prior = prior_log_low_basis_equity(
        (account, AccountType::Taxable, "SYNTH_STOCKS"),
        member,
        lot_id,
        40_000,
        100,
        500,
        (2020, 1, 1),
    );

    // Turn 2 is 2027-08-01 — 61 days after the turn-1 loss sale, OUTSIDE the
    // ±30-day window.
    let turn1 = ts(2027, 6, 1);
    let turn2 = ts(2027, 8, 1);
    let strategy = DeriskThenReriskStrategy::new(turn1, 0.5, 1.0);
    let turns = vec![turn1, turn2];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    // The loss is realized normally → net LTCG stays negative (~ −$5,000).
    let net_ltcg = net_realized_gain(&result.log, TaxFacet::RealizedLTCGUS);
    assert!(
        net_ltcg < -1.0,
        "loss outside the window must survive: net LTCG should be negative, got {net_ltcg}"
    );

    // No reversal line was emitted.
    let has_reversal = decode_incomes(&result.log)
        .iter()
        .any(|e| matches!(e, CashflowEvent::IncomeObserved { id, .. } if id.as_str() == "wash_sale_reversal"));
    assert!(!has_reversal, "no wash reversal outside the ±30-day window");
}

/// The runner must pass gross lot facts and actual bought shares to the shared
/// matcher. Neither purchase dollars nor asset-class membership is a proxy.
#[test]
fn partial_repurchase_and_different_property_do_not_deny_the_entire_sleeve_loss() {
    for (symbol, target, expected) in [
        ("SYNTH_STOCKS", 0.55_f32, -4500.),
        ("OTHER", 1.0_f32, -5000.),
    ] {
        let account = AccountId::new();
        let prior = prior_log_low_basis_equity(
            (account, AccountType::Taxable, symbol),
            MemberId::new(),
            LotId::new(),
            40_000,
            100,
            500,
            (2020, 1, 1),
        );
        let first = ts(2027, 6, 1);
        let result = MCRunner::with_strategy_from_log(
            MockSampler::new(vec![]),
            DeriskThenReriskStrategy::new(first, 0.5, target),
            vec![first, ts(2027, 6, 20)],
            &prior,
        )
        .unwrap()
        .run_path(&prior, 0);
        let gain = net_realized_gain(&result.log, TaxFacet::RealizedLTCGUS);
        // f32 allocation input limits dollar precision. $500 of the $5000
        // loss is matched when 5 of the 50 sold shares are repurchased.
        assert!(
            (gain - expected).abs() < 0.01,
            "{symbol}: {gain} != {expected}"
        );
    }
}

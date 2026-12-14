//! Cash-mechanics + net-worth probe for the housing overlay (ADR 0074, v4 inc3
//! Step C1). Like the annuity probe, correctness is proven by economic DIRECTION
//! and the inert-overlay invariant, not golden means.
//!
//! Step C1 wires the financing + net-worth mechanics (buy-and-hold): the
//! down-payment `Trade` (L2) and the per-turn `SetHousingPosition` net-worth
//! ledger. The ongoing cashflow streams (mortgage payment, carrying costs,
//! imputed-rent dividend) are Step C2, so this probe asserts the MECHANICS, not
//! full user-cost coherence:
//!
//! - **No component ⇒ byte-identical to the bare base** (the all-rent identity
//!   arm): zero down payment, zero position updates → identical path.
//! - **A configured home appears in NET WORTH but not the investable balance**:
//!   home equity (price − mortgage balance) lands in `net_worth_f64`, never in
//!   `total_balance` (you cannot spend the house), and the down payment is funded
//!   by selling investable lots.
//!
//! A flat market (no `SYNTH_HOUSE_CAPGAIN` leg, parity FX) keeps the arithmetic
//! deterministic: the home holds its CAD price, and CAD equity counts 1:1 in USD.

use domain::currency::{CAD, Currency};
use domain::id::{HouseholdId, MemberId};
use domain::sex::Sex;
use events::EventLog;
use rust_decimal::Decimal;
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner, PortfolioState};
use strategy::housing::mortgage::RateConvention;
use strategy::housing::{HomePurchase, HousingPolicy, WithHousingPlan};
use testkit::{
    MonthlyExpense, append_birthed, append_founded, append_recurring_expense, block1_sampler,
    essential_usd_facets, flat_series, ingest_actor, ts, ymd,
};

use test_support::monthly_turns;
const HORIZON: usize = 360; // 30y
const START: (i32, u32) = (2026, 1);
const INITIAL_BALANCE: f64 = 1_000_000.0;
const PURCHASE_OFFSET: u32 = 12; // buy at year 1
const PRICE_CAD: i64 = 500_000;
const DOWN_FRACTION: f64 = 0.20;
const DOB: (i32, u32, u32) = (1971, 1, 1);

fn household_log() -> (EventLog, HouseholdId, MemberId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let founding = ts(START.0, START.1);
    let actor = ingest_actor();
    append_founded(&mut log, hh, member, founding, &actor);
    append_birthed(&mut log, member, ymd(DOB), Sex::Male, founding, &actor);
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: member,
            amount: 3_000,
            category: "essential",
            start: founding.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        founding,
        &actor,
    );
    (log, hh, member)
}

fn market() -> BlockBootstrapSampler {
    // Flat returns, zero macros, parity FX, NO housing-capgain leg ⇒ the home
    // holds its CAD price and CAD equity counts 1:1 in USD.
    block1_sampler(
        flat_series(0.004, 0.002, 0.0, 0.0),
        ts(START.0, START.1),
        "housing-probe-market",
    )
}

fn tpaw_base(tag: &str) -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    testkit::tpaw_with(
        tag,
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

fn home_purchase() -> HomePurchase {
    home_purchase_with_sale(None)
}

fn home_purchase_with_sale(sale_month_offset: Option<u32>) -> HomePurchase {
    HomePurchase {
        phase: strategy::housing::HousingPhase::new("family"),
        rung: 1,
        purchase_month_offset: PURCHASE_OFFSET,
        sale_month_offset,
        selling_cost_fraction: 0.05,
        price: Currency::<CAD>::new(Decimal::from(PRICE_CAD)),
        down_payment_fraction: DOWN_FRACTION,
        amortization_months: 300,
        term_months: 60,
        rate_convention: RateConvention::CanadianFixed,
        rate_spread_annual: 0.015,
        imputed_rent_monthly: Currency::<CAD>::new(Decimal::from(2_000)),
        carrying_cost_monthly: Currency::<CAD>::new(Decimal::from(1_200)),
        transaction_cost_fraction: 0.05,
        purchase_window: None,
    }
}

/// A FLEXIBLE-START purchase (ADR 0074 Stage B): the affordability-gated buy fires
/// at the earliest in-window month it can fund the down payment. `start_offset`
/// equals `purchase_month_offset` (the held-stream anchor).
fn home_purchase_windowed(start: u32, end: u32) -> HomePurchase {
    let mut p = home_purchase_with_sale(None);
    p.purchase_month_offset = start;
    p.purchase_window = Some(strategy::housing::PurchaseWindow {
        start_offset: start,
        end_offset: end,
    });
    p
}

struct Outcome {
    total_balance: f64,
    net_worth: f64,
    housing: Option<sim::HousingPosition>,
    trade_count: usize,
    /// Categories of the synthesized housing recurring streams that reached the
    /// cashflow ledger (an `In` imputed-rent dividend, `Out` carrying + txn cost).
    housing_stream_categories: std::collections::BTreeSet<String>,
    /// Count of `Action::RealizeHomeSaleGain` emitted (the lifetime-sale US §121
    /// tax line) — `0` when no sale, or a sale whose gain fits the exclusion.
    realize_gain_actions: usize,
    /// Count of `Action::ExogenousCredit` emitted — the sale's net proceeds
    /// returning to the portfolio as wealth (corpus), `0` when no sale.
    exogenous_credit_actions: usize,
}

fn run<St: Strategy>(strategy: St, prior: &EventLog, seed: u64) -> Outcome {
    run_bal(strategy, prior, seed, INITIAL_BALANCE)
}

fn run_bal<St: Strategy>(strategy: St, prior: &EventLog, seed: u64, balance: f64) -> Outcome {
    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        strategy,
        monthly_turns(START, HORIZON),
        PortfolioState::new(balance, 0.5),
    );
    let result = runner.run_path(prior, seed);
    let trade_count = result
        .log
        .iter()
        .filter(|e| e.variant.starts_with("Action::Trade"))
        .count();
    let mut housing_stream_categories = std::collections::BTreeSet::new();
    for env in result.log.iter() {
        if env.variant != "CashflowEvent::RecurringIncomeStarted"
            && env.variant != "CashflowEvent::RecurringExpenseStarted"
        {
            continue;
        }
        match cashflow::codec::decode(env) {
            Ok(cashflow::CashflowEvent::RecurringIncomeStarted { category, .. })
            | Ok(cashflow::CashflowEvent::RecurringExpenseStarted { category, .. })
                if category.starts_with("housing_") =>
            {
                housing_stream_categories.insert(category.to_string());
            }
            _ => {}
        }
    }
    let realize_gain_actions = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::RealizeHomeSaleGain")
        .count();
    let exogenous_credit_actions = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ExogenousCredit")
        .count();
    Outcome {
        total_balance: result.portfolio_state.total_balance(),
        net_worth: result.portfolio_state.net_worth_f64(),
        housing: result.portfolio_state.housing(),
        trade_count,
        housing_stream_categories,
        realize_gain_actions,
        exogenous_credit_actions,
    }
}

#[test]
fn no_component_is_byte_identical_to_the_bare_base() {
    let (log, _hh, _m) = household_log();
    let seed = 42;

    let bare = run(tpaw_base("bare"), &log, seed);
    // An overlay with ZERO housing components must be observationally the bare
    // base (the all-rent identity arm).
    let inert = run(
        WithHousingPlan::new(tpaw_base("bare"), Vec::<HousingPolicy>::new()),
        &log,
        seed,
    );

    assert_eq!(
        bare.total_balance.to_bits(),
        inert.total_balance.to_bits(),
        "inert housing overlay must be byte-identical (investable balance)"
    );
    assert_eq!(
        bare.net_worth.to_bits(),
        inert.net_worth.to_bits(),
        "inert housing overlay must be byte-identical (net worth)"
    );
    assert!(bare.housing.is_none());
    assert!(inert.housing.is_none());
    // No housing ⇒ net worth == investable balance.
    assert_eq!(bare.net_worth.to_bits(), bare.total_balance.to_bits());
}

#[test]
fn a_configured_home_appears_in_net_worth_not_in_the_investable_balance() {
    let (log, _hh, member) = household_log();
    let seed = 42;

    let bare = run(tpaw_base("bare"), &log, seed);
    let with_home = run(
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        &log,
        seed,
    );

    // The home is in the net-worth ledger.
    let pos = with_home
        .housing
        .expect("a configured home sets the position");
    // Flat market: the home holds its CAD price; the mortgage amortizes to ~0 by
    // the 25-year amortization end (well before the 30-year horizon).
    assert!(
        (pos.home_value_cad - PRICE_CAD as f64).abs() < 1.0,
        "home value held at price"
    );
    assert!(
        pos.mortgage_balance_cad < 1.0,
        "mortgage amortized by horizon"
    );

    // Home equity (≈ price, since the loan is paid down) shows up as the gap
    // between net worth and the investable balance — and ONLY there.
    let equity_in_net_worth = with_home.net_worth - with_home.total_balance;
    assert!(
        (equity_in_net_worth - PRICE_CAD as f64).abs() < 1.0,
        "net worth carries the home equity (~{PRICE_CAD}); got {equity_in_net_worth}"
    );

    // The down payment was funded by selling investable lots — the bare arm
    // never trades.
    assert_eq!(bare.trade_count, 0, "bare TPAW emits no Trade");
    assert!(
        with_home.trade_count >= 1,
        "the down payment must be funded by at least one Sell trade"
    );

    // The ongoing housing streams (ADR 0074 Decision 2) reached the cashflow
    // ledger: the imputed-rent dividend, carrying costs, and the purchase
    // transaction cost. The bare arm registers none.
    assert!(bare.housing_stream_categories.is_empty());
    for cat in [
        "housing_imputed_rent_family_r1",
        "housing_carrying",
        "housing_transaction_cost",
        "housing_mortgage_payment",
    ] {
        assert!(
            with_home.housing_stream_categories.contains(cat),
            "expected a {cat} stream; got {:?}",
            with_home.housing_stream_categories
        );
    }
}

#[test]
fn a_sold_home_clears_the_position_credits_proceeds_and_in_a_flat_market_owes_no_section_121() {
    // ADR 0074 inc5: buy at month 12, SELL at month 120 (10y in, well inside the
    // 30y horizon). After the sale the home is gone — the net-worth ledger reverts
    // to the portfolio — the proceeds reach the cashflow ledger, and a flat market
    // (price held, no appreciation) realizes no §121 gain (the 5% selling cost
    // makes it a small loss vs basis, which is non-deductible ⇒ no line).
    let (log, _hh, member) = household_log();
    let seed = 42;

    let sold = run(
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase_with_sale(Some(120)),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        &log,
        seed,
    );

    // The position is CLEARED at the sale: net worth carries no home equity past
    // the downsize (the {0,0} clear), so net worth == the investable balance.
    let pos = sold
        .housing
        .expect("the sale sets a cleared {0,0} position");
    assert!(pos.home_value_cad.abs() < 1.0, "home value cleared at sale");
    assert!(
        pos.mortgage_balance_cad.abs() < 1.0,
        "mortgage cleared at sale"
    );
    assert!(
        (sold.net_worth - sold.total_balance).abs() < 1.0,
        "post-sale net worth == investable balance (no home equity); got nw={} bal={}",
        sold.net_worth,
        sold.total_balance
    );

    // The proceeds returned to the portfolio as WEALTH (an ExogenousCredit, the
    // life-proceeds seam) — NOT as an income stream that would inflate spend-down.
    assert_eq!(
        sold.exogenous_credit_actions, 1,
        "the sale credits net proceeds as corpus via one ExogenousCredit"
    );
    assert!(
        !sold
            .housing_stream_categories
            .contains("housing_sale_proceeds"),
        "proceeds are corpus, not an income stream"
    );

    // Flat market ⇒ no taxable §121 gain.
    assert_eq!(
        sold.realize_gain_actions, 0,
        "a flat-market sale realizes no §121 gain"
    );
}

#[test]
fn the_sale_credits_net_proceeds_as_wealth_with_a_sane_magnitude() {
    // The proceeds credit is an ExogenousCredit (wealth/corpus), and its
    // magnitude is the net cash walked away with: in a flat market the home holds
    // its $500k price, so amount realized = 500k − 5% selling cost = 475k, less
    // the outstanding mortgage at the sale month. The credit must therefore be a
    // POSITIVE figure strictly below 475k (the loan is not fully paid at month
    // 180 of a 25-year amortization) — confirming the equity returns as corpus,
    // not as a phantom or zero credit.
    let (log, _hh, member) = household_log();
    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase_with_sale(Some(180)),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 42);
    let proceeds: f64 = result
        .log
        .iter()
        .filter_map(|e| match sim::action::codec::decode(e) {
            Ok(sim::action::Action::ExogenousCredit {
                per_account_attribution,
                ..
            }) => Some(
                per_account_attribution
                    .values()
                    .map(|c| c.to_f64_lossy())
                    .sum::<f64>(),
            ),
            _ => None,
        })
        .sum();
    assert!(
        proceeds > 0.0 && proceeds < 475_000.0,
        "net proceeds credited as corpus must be a sane positive figure below the \
         unmortgaged equity (475k); got {proceeds}"
    );
}

#[test]
fn the_owner_dividend_mirrors_a_forced_move_restrike_on_its_owned_phase() {
    // ADR 0074 inc6: the owned phase's universal-rent debit (`housing_family`)
    // re-strikes UP at a forced move; the owner's imputed dividend MIRRORS it so
    // the owner nets to zero housing-services (Floor case: dividend == debit).
    // Inject the debit + a re-strike into the prior log and assert the buy arm
    // emits a `ModifyCashflowStream` to the re-struck level.
    use cashflow::event::{CashflowEvent, Period, RecurringChange};
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
    use cashflow::{Condition, TaxFacet};
    use domain::currency::USD;
    use domain::id::{EventId, RecurringId};

    let (mut log, _hh, member) = household_log();
    // The owned phase's universal-rent debit, anchor = the imputed rent (2000 —
    // the Floor case), starting at the purchase month (offset 12 ⇒ 2027-01).
    let debit_id = RecurringId::new();
    let cad_facets = FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: domain::currency::CurrencyFacet::Cad,
    };
    let started = CashflowEvent::RecurringExpenseStarted {
        id: debit_id,
        category: "housing_family".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::from(2_000)),
        period: Period::Monthly,
        start: ymd((2027, 1, 1)),
        end: Some(ymd((2085, 12, 31))),
        facets: cad_facets,
        condition: Condition::AnyMemberAlive(vec![member]),
    };
    log.append(cashflow::codec::encode(
        &started,
        EventId::new(),
        ts(2027, 1),
        ts(2027, 1),
        ingest_actor(),
    ))
    .unwrap();
    // A forced move re-strikes the debit to 3500 at 2035-01.
    let restruck = CashflowEvent::RecurringExpenseModified {
        id: debit_id,
        change: RecurringChange::AmountSet(Currency::<USD>::new(Decimal::from(3_500))),
        at: ymd((2035, 1, 1)),
    };
    log.append(cashflow::codec::encode(
        &restruck,
        EventId::new(),
        ts(2035, 1),
        ts(2035, 1),
        ingest_actor(),
    ))
    .unwrap();

    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(), // phase "family", sale None
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 42);
    let mirror_amounts: Vec<f64> = result
        .log
        .iter()
        .filter_map(|e| match sim::action::codec::decode(e) {
            Ok(sim::action::Action::ModifyCashflowStream { amount, .. }) => {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .collect();
    assert!(
        mirror_amounts.iter().any(|a| (a - 3_500.0).abs() < 1.0),
        "the owner's dividend must re-strike to mirror the 3500 debit (net-0 hedge); got {mirror_amounts:?}"
    );
}

#[test]
fn a_flat_debit_emits_no_dividend_restrike() {
    // Byte-identity guard: with NO forced move (the debit never re-strikes), the
    // owner's dividend mirror must stay INERT — zero ModifyCashflowStream — so the
    // hazard-off path is byte-identical to pre-inc6.
    use cashflow::event::{CashflowEvent, Period};
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
    use cashflow::{Condition, TaxFacet};
    use domain::currency::USD;
    use domain::id::{EventId, RecurringId};

    let (mut log, _hh, member) = household_log();
    let started = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "housing_family".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::from(2_000)),
        period: Period::Monthly,
        start: ymd((2027, 1, 1)),
        end: Some(ymd((2085, 12, 31))),
        facets: FacetBag {
            category: CategoryFacet::Essential,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: domain::currency::CurrencyFacet::Cad,
        },
        condition: Condition::AnyMemberAlive(vec![member]),
    };
    log.append(cashflow::codec::encode(
        &started,
        EventId::new(),
        ts(2027, 1),
        ts(2027, 1),
        ingest_actor(),
    ))
    .unwrap();

    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 42);
    let restrikes = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ModifyCashflowStream")
        .count();
    assert_eq!(
        restrikes, 0,
        "a flat (un-re-struck) debit must produce NO dividend re-strike; got {restrikes}"
    );
}

#[test]
fn the_owner_suppresses_the_riley_park_rent_premium_when_it_buys() {
    // Rent/own suppression (ADR 0074 Stage B): buying the family home stops the
    // household paying the Riley Park RENT premium (the plan-loader-synthesized
    // `housing_family_flex_rent` flex line) — the policy `ModifyCashflowStream`s
    // that stream to 0 at purchase. Owning ⇒ not also renting it.
    use cashflow::event::{CashflowEvent, Period};
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
    use cashflow::{Condition, TaxFacet};
    use domain::currency::USD;
    use domain::id::{EventId, RecurringId};

    let (mut log, _hh, member) = household_log();
    let flex_id = RecurringId::new();
    let started = CashflowEvent::RecurringExpenseStarted {
        id: flex_id,
        category: "housing_family_flex_rent".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::from(490)), // ≈ $5.9k/yr
        period: Period::Monthly,
        start: ymd((2027, 1, 1)),
        end: Some(ymd((2050, 12, 31))),
        facets: FacetBag {
            category: CategoryFacet::Discretionary,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: domain::currency::CurrencyFacet::Cad,
        },
        condition: Condition::AnyMemberAlive(vec![member]),
    };
    log.append(cashflow::codec::encode(
        &started,
        EventId::new(),
        ts(2027, 1),
        ts(2027, 1),
        ingest_actor(),
    ))
    .unwrap();

    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 42);
    let suppressed_to_zero = result.log.iter().any(|e| {
        matches!(
            sim::action::codec::decode(e),
            Ok(sim::action::Action::ModifyCashflowStream { stream_id, amount, .. })
                if stream_id == flex_id && amount.to_f64_lossy().abs() < 1e-6
        )
    });
    assert!(
        suppressed_to_zero,
        "buying the family home must ModifyCashflowStream housing_family_flex_rent to 0"
    );
}

#[test]
fn the_mortgage_payment_re_registers_once_per_renewal_term() {
    // 25y amortization, 5y terms ⇒ 5 terms inside the 30y horizon, so the payment
    // stream is laid down once per term (the financing-side sequence-risk channel:
    // each term re-strikes at its realized rate). A flat market keeps the rate —
    // and hence the count — deterministic.
    let (log, _hh, member) = household_log();
    let runner = MCRunner::with_strategy_and_portfolio(
        market(),
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 42);
    let payment_streams = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::RegisterCashflowStream")
        .filter_map(|e| match sim::action::codec::decode(e) {
            Ok(sim::action::Action::RegisterCashflowStream(reg))
                if reg.category == "housing_mortgage_payment" =>
            {
                Some(reg)
            }
            _ => None,
        })
        .count();
    // 300 months amortization / 60-month terms = 5 terms ⇒ 5 payment registrations.
    assert_eq!(
        payment_streams, 5,
        "one mortgage-payment stream per 5-year term over the 25y amortization"
    );
}

// ---- ADR 0074 Stage B: flexible-start affordability gate -------------------

#[test]
fn a_flexible_start_buy_affordable_at_window_start_is_identical_to_a_fixed_buy() {
    // With the down payment coverable at the window's first month, the flexible-
    // start purchase fires AT `start_offset` — so it is byte-identical to the
    // fixed buy at the same offset (same origination, hold, streams, net worth).
    let (log, _hh, member) = household_log();
    let seed = 42;

    let fixed = run(
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase(), // fixed buy at PURCHASE_OFFSET, window None
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        &log,
        seed,
    );
    let flexible = run(
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase_windowed(PURCHASE_OFFSET, PURCHASE_OFFSET + 48),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        &log,
        seed,
    );

    assert!(fixed.housing.is_some(), "fixed buy owns the home");
    assert!(
        flexible.housing.is_some(),
        "affordable flexible buy owns the home"
    );
    assert_eq!(
        fixed.net_worth.to_bits(),
        flexible.net_worth.to_bits(),
        "affordable-at-start flexible buy is byte-identical to the fixed buy"
    );
    assert_eq!(
        fixed.total_balance.to_bits(),
        flexible.total_balance.to_bits(),
        "affordable-at-start flexible buy: investable balance byte-identical"
    );
}

#[test]
fn a_flexible_start_buy_never_affordable_in_window_never_buys() {
    // A portfolio far too small to cover the ~$100k-CAD down payment anywhere in
    // the window ⇒ the gate never passes ⇒ no purchase: the household stays
    // renting, the overlay is observationally inert (no home in net worth).
    let (log, _hh, member) = household_log();
    let seed = 42;
    let tiny = 5_000.0; // << down payment; gate never passes

    let bare = run_bal(tpaw_base("bare"), &log, seed, tiny);
    let flexible = run_bal(
        WithHousingPlan::new(
            tpaw_base("bare"),
            vec![HousingPolicy::new(
                home_purchase_windowed(PURCHASE_OFFSET, PURCHASE_OFFSET + 48),
                ts(START.0, START.1),
                HORIZON as u32,
                vec![member],
            )],
        ),
        &log,
        seed,
        tiny,
    );

    assert!(
        flexible.housing.is_none(),
        "never-affordable flexible buy must NOT own a home"
    );
    assert_eq!(
        bare.net_worth.to_bits(),
        flexible.net_worth.to_bits(),
        "an un-fired flexible buy is byte-identical to the bare (renting) base"
    );
}

/// The flat market with the house gaining 1% in each month from `from` on.
struct RisingHouses {
    base: BlockBootstrapSampler,
    from: domain::time::Timestamp,
}

impl sim::Sampler for RisingHouses {
    type PathState = <BlockBootstrapSampler as sim::Sampler>::PathState;
    fn init_path(&self, view: &sim::SimView<'_>, seed: u64) -> Self::PathState {
        sim::Sampler::init_path(&self.base, view, seed)
    }
    fn opening(
        &self,
        view: &sim::SimView<'_>,
        state: &mut Self::PathState,
        t: domain::time::Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        sim::Sampler::opening(&self.base, view, state, t, seed, counter)
    }
    fn sample(
        &self,
        view: &sim::SimView<'_>,
        state: &mut Self::PathState,
        t: domain::time::Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        let mut events = sim::Sampler::sample(&self.base, view, state, t, seed, counter);
        let event = market::MarketEvent::ReturnsObserved {
            symbol: domain::symbol::Symbol::new("SYNTH_HOUSE_CAPGAIN"),
            return_: domain::rate::ReturnRate::new(if t >= self.from {
                Decimal::new(1, 2)
            } else {
                Decimal::ZERO
            }),
        };
        events.push(market::codec::encode(
            &event,
            domain::id::EventId::from_path_local(seed, *counter),
            t,
            t,
            events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                "rising-houses".into(),
            ))),
        ));
        *counter += 1;
        events
    }
}

/// The overlay marks the home at each month's close with what the month
/// brought, as native housing does: bought at the purchase month's opening at
/// its price, it closes that month 1% up, and the month after 1% up again. A
/// sale is made at the month's opening, at the value the month before closed
/// at: the sale month's own move does not reach it.
#[test]
fn the_home_is_marked_at_each_months_close() {
    let (log, _hh, member) = household_log();
    let purchase = ts(START.0 + 1, START.1);
    let after = |months: usize, from: domain::time::Timestamp, sale: Option<u32>| {
        let runner = MCRunner::with_strategy_and_portfolio(
            RisingHouses {
                base: market(),
                from,
            },
            WithHousingPlan::new(
                tpaw_base("bare"),
                vec![HousingPolicy::new(
                    home_purchase_with_sale(sale),
                    ts(START.0, START.1),
                    HORIZON as u32,
                    vec![member],
                )],
            ),
            monthly_turns(START, months),
            PortfolioState::new(INITIAL_BALANCE, 0.5),
        );
        let result = runner.run_path(&log, 42);
        let proceeds: Vec<f64> = result
            .log
            .iter()
            .filter_map(|e| match sim::action::codec::decode(e) {
                Ok(sim::action::Action::ExogenousCredit {
                    per_account_attribution,
                    ..
                }) => Some(
                    per_account_attribution
                        .values()
                        .map(|a| a.to_f64_lossy())
                        .sum(),
                ),
                _ => None,
            })
            .collect();
        (result.portfolio_state.housing(), proceeds)
    };
    let price = PRICE_CAD as f64;
    let months = PURCHASE_OFFSET as usize + 1;
    let (bought, _) = after(months, purchase, None);
    let bought = bought.expect("bought").home_value_cad;
    assert!(
        (bought - price * 1.01).abs() < 1e-6,
        "the purchase month closes 1% up: {bought}"
    );
    let (held, _) = after(months + 1, purchase, None);
    let held = held.expect("held").home_value_cad;
    assert!(
        (held - price * 1.01 * 1.01).abs() < 1e-6,
        "and the month after 1% up again: {held}"
    );
    // Sold at the opening of the month after the purchase.
    let sale = Some(PURCHASE_OFFSET + 1);
    let next = ts(START.0 + 1, START.1 + 1);
    let (cleared, risen_before) = after(months + 1, purchase, sale);
    assert!(cleared.expect("cleared").home_value_cad.abs() < 1.0);
    let (_, risen_in_sale_month) = after(months + 1, next, sale);
    let (_, flat) = after(months + 1, ts(START.0 + 50, 1), sale);
    assert_eq!(flat.len(), 1, "the sale credits its proceeds");
    assert_eq!(
        risen_in_sale_month, flat,
        "the sale month's own move does not reach the sale"
    );
    assert_ne!(risen_before, flat, "the purchase month's move does");
}

//! Direct statutory-edge-case tests for the CA net-capital-loss carryforward
//! bank (ITA §111(8), §38(a), §3(b), §111(2)), pinning the rules that are
//! otherwise only exercised indirectly through multi-year settlement
//! integration paths (merrillfront-58g, ADR 0044).
//!
//! Authority:
//!   - ITA §111(8) — net-capital-loss pool, tracked at the *allowable*
//!     (50%-included) level.
//!   - ITA §38(a) — 50% capital-gains inclusion rate.
//!   - ITA §3(b) — net capital losses offset only *taxable capital gains*,
//!     never ordinary income.
//!   - ITA §111(1)(b) — indefinite carryforward.
//!   - ITA §111(2) — year-of-death ("option B"): the bank may offset
//!     ordinary income on the terminal return, then expires.
//!
//! Pins the public `tax::ca::CaLossCarryforward` surface consumed by
//! `tax-optimize::settle` (the bank seeded from household.yaml
//! `ca_net_capital_loss_carryforward`).

use domain::currency::{CAD, Currency};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::ca::CaLossCarryforward;

use test_support::dec;
fn cad(n: i64) -> Currency<CAD> {
    Currency::new(Decimal::new(n, 0))
}

/// ITA §111(8)/§3(b): in a net-gain year the bank shelters at most the year's
/// *included* (taxable, 50%) capital gain — the application is capped by the
/// gain, and the bank shrinks by exactly what it absorbs. A $40,000 included
/// gain against a $100,000 bank leaves $0 taxable and a $60,000 bank.
#[test]
fn bank_application_capped_by_included_gain_in_a_year() {
    let (taxable, out) = CaLossCarryforward::new(cad(100_000)).apply(cad(40_000));
    assert_eq!(taxable.amount(), dec(0), "gain fully sheltered");
    assert_eq!(
        out.balance().amount(),
        dec(60_000),
        "bank drawn down by exactly the gain it absorbed (min(bank, included))"
    );
}

/// ITA §111(8): conversely, the application is capped by the *bank* when the
/// gain exceeds it. A $50,000 included gain against a $30,000 bank leaves
/// $20,000 taxable and a $0 bank — you cannot apply more than you hold.
#[test]
fn bank_application_capped_by_balance_when_gain_exceeds_bank() {
    let (taxable, out) = CaLossCarryforward::new(cad(30_000)).apply(cad(50_000));
    assert_eq!(taxable.amount(), dec(20_000), "$50k gain − $30k bank");
    assert_eq!(out.balance().amount(), dec(0), "bank fully consumed");
}

/// ITA §3(b): a CA net capital loss offsets ONLY taxable capital gains, never
/// ordinary income. In a net-loss year the year contributes $0 taxable capital
/// gain and the loss GROWS the bank (it is not deducted against ordinary
/// income, unlike the US $3,000 rule). A $25,000 included loss against a
/// $10,000 bank yields $0 taxable and a $35,000 bank.
#[test]
fn net_loss_year_grows_bank_and_never_touches_ordinary_income() {
    let (taxable, out) = CaLossCarryforward::new(cad(10_000)).apply(cad(-25_000));
    assert_eq!(
        taxable.amount(),
        dec(0),
        "§3(b): net loss yields zero taxable capital gain"
    );
    assert_eq!(
        out.balance().amount(),
        dec(35_000),
        "the |loss| grows the §111(8) bank (no ordinary-income offset)"
    );
}

/// ITA §111(1)(b): the bank carries forward indefinitely — a zero-activity
/// year is a no-op, the balance survives untouched.
#[test]
fn zero_gain_year_is_a_noop_bank_carries_forward() {
    let (taxable, out) = CaLossCarryforward::new(cad(10_000)).apply(cad(0));
    assert_eq!(taxable.amount(), dec(0));
    assert_eq!(out.balance().amount(), dec(10_000));
}

/// ITA §111(2) ("option B"), year-of-death ONLY: the bank shelters the
/// included capital gain first (§3(b)), THEN any remainder may offset the
/// decedent's ordinary income; whatever is left expires (no carryforward, no
/// spousal transfer). A $50,000 bank against a $30,000 gain leaves $20,000,
/// which offsets $20,000 of the $40,000 ordinary income — pinning that the
/// ordinary offset is a TERMINAL-ONLY allowance.
#[test]
fn terminal_return_offsets_ordinary_only_after_gain_then_expires() {
    let bank = CaLossCarryforward::new(cad(50_000));
    let res = bank.apply_terminal(cad(30_000), cad(40_000));
    assert_eq!(
        res.taxable_capital_gain.amount(),
        dec(0),
        "§3(b): gain sheltered first"
    );
    assert_eq!(
        res.taxable_ordinary.amount(),
        dec(20_000),
        "§111(2): $50k − $30k gain = $20k left, offsets $20k of $40k ordinary"
    );
}

/// ITA §111(2): on a terminal return where the gain consumes the whole bank,
/// nothing is left to offset ordinary income (contrast the non-terminal
/// `apply`, where ordinary income is never reachable at all).
#[test]
fn terminal_return_gain_consuming_bank_leaves_ordinary_untouched() {
    let bank = CaLossCarryforward::new(cad(10_000));
    let res = bank.apply_terminal(cad(30_000), cad(40_000));
    assert_eq!(res.taxable_capital_gain.amount(), dec(20_000)); // $30k − $10k
    assert_eq!(
        res.taxable_ordinary.amount(),
        dec(40_000),
        "bank exhausted by the gain; full ordinary income remains taxable"
    );
}

/// ITA §111(8): the bank is seeded at the allowable level and clamped to >= 0;
/// a negative seed is meaningless and floors to zero.
#[test]
fn negative_seed_clamps_to_zero() {
    assert_eq!(CaLossCarryforward::new(cad(-5)).balance().amount(), dec(0));
}

proptest! {
    /// Bank conservation across arbitrary seeds and signed included amounts:
    ///   - Bounds: taxable capital gain and the resulting bank are always >= 0.
    ///   - Net-gain year: `taxable + deduction == included` AND
    ///     `bank_in == bank_out + deduction` — every gain dollar is either
    ///     sheltered (drawing the bank down) or taxed; nothing is lost.
    ///   - Net-loss year: taxable == 0 and the bank grows by exactly |loss|.
    /// In all cases the bank only ever offsets *capital gains* (the
    /// non-terminal `apply` never reads ordinary income).
    #[test]
    fn bank_conservation_and_bounds(
        seed in 0i64..2_000_000,
        included in -2_000_000i64..2_000_000,
    ) {
        let bank_in = dec(seed);
        let (taxable, out) = CaLossCarryforward::new(cad(seed)).apply(cad(included));
        let bank_out = out.balance().amount();

        prop_assert!(taxable.amount() >= Decimal::ZERO);
        prop_assert!(bank_out >= Decimal::ZERO);

        if dec(included) > Decimal::ZERO {
            let deduction = bank_in.min(dec(included));
            prop_assert_eq!(taxable.amount() + deduction, dec(included),
                "gain conservation: taxable + sheltered == included gain");
            prop_assert_eq!(bank_in, bank_out + deduction,
                "bank conservation: drawn down by exactly the deduction");
        } else {
            // Net-loss (or zero) year: §3(b) yields zero taxable; the bank
            // grows by |included| (a zero year is a no-op).
            prop_assert_eq!(taxable.amount(), Decimal::ZERO);
            prop_assert_eq!(bank_out, bank_in - dec(included));
        }
    }
}

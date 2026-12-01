//! `RothConversionSequencer` bracket-fill policy tests.
//!
//! 2026 MFJ bracket schedule (per `data/tax/us/brackets_2026.yaml`,
//! sourced from IRS Rev. Proc. 2025-32):
//!
//! - 10% from $0
//! - 12% from $24,800
//! - 22% from $100,800
//! - 24% from $211,400
//! - 32% from $403,550
//! - 35% from $512,450
//! - 37% from $768,700
//!
//! "Fill up to 22%" therefore means "fill up to the $100,800 threshold."

use domain::currency::Currency;
use domain::rate::TaxRate;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;
use tax::us::federal::FilingStatus;
use tax_optimize::roth_conversion::{RothConversionConfig, RothConversionSequencer};

use test_support::usd;
fn cfg(budget: i64, target: &str) -> RothConversionConfig {
    RothConversionConfig {
        annual_budget: usd(budget),
        target_top_rate: TaxRate::new(Decimal::from_str(target).unwrap()),
        filing: FilingStatus::MarriedJoint,
    }
}

#[test]
fn no_conversion_when_already_at_target_rate_2026() {
    // current_taxable_income = $150K is well into the 22% bracket
    // (which starts at $100,800). The "fill up to 22%" target leaves
    // no headroom: bracket-fill stops at the $100,800 threshold.
    let seq = RothConversionSequencer::new(cfg(50_000, "0.22"));
    let conv = seq.propose(usd(150_000), usd(500_000), 2026).unwrap();
    assert_eq!(conv, Currency::zero());
}

#[test]
fn conversion_capped_by_annual_budget_2026() {
    // current_taxable=$50K → headroom to $100,800 = $50,800.
    // available_deferred=$500K is non-binding.
    // annual_budget=$30K is the tightest cap → propose $30K.
    let seq = RothConversionSequencer::new(cfg(30_000, "0.22"));
    let conv = seq.propose(usd(50_000), usd(500_000), 2026).unwrap();
    assert_eq!(conv, usd(30_000));
}

#[test]
fn conversion_capped_by_available_deferred_2026() {
    // current_taxable=$50K → headroom = $50,800. budget=$100K non-binding.
    // available_deferred=$5K is the tightest cap → propose $5K.
    let seq = RothConversionSequencer::new(cfg(100_000, "0.22"));
    let conv = seq.propose(usd(50_000), usd(5_000), 2026).unwrap();
    assert_eq!(conv, usd(5_000));
}

#[test]
fn conversion_fills_full_headroom_when_no_other_cap_binds_2026() {
    // current_taxable=$50K → headroom to $100,800 = $50,800.
    // budget=$200K and available=$500K both non-binding → propose exactly
    // $50,800 (headroom-exact).
    let seq = RothConversionSequencer::new(cfg(200_000, "0.22"));
    let conv = seq.propose(usd(50_000), usd(500_000), 2026).unwrap();
    assert_eq!(conv, usd(50_800));
}

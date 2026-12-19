//! The Canadian net capital loss balance carried from year to year, in whole
//! cents, by the proved functions of `taxes::canada`: the year's taxable
//! capital gain or loss (s. 38(a)), the earlier net capital losses deducted
//! (s. 111(1)(b)) and the balance carried out (s. 111(8)). This module only
//! turns decimal amounts into the proved code's cents and the net of a year
//! into the gains or the losses the proved `Income` carries; it adds no tax
//! arithmetic.
//!
//! The balance is the net capital losses at the inclusion rate (the unit of
//! `taxes::canada::Return::net_capital_losses`), not the losses before it.

use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use taxes::canada::{self, Income, Return};

const NONE: Income = Income {
    employment: 0,
    pension: 0,
    arrangement: 0,
    cpp: 0,
    oas: 0,
    social_security: 0,
    rrsp: 0,
    rrif: 0,
    interest: 0,
    eligible: 0,
    other: 0,
    gains: 0,
    losses: 0,
    parental_ei: 0,
    top_up: 0,
};

/// Amounts above this many cents are refused (far past any plan, and well
/// inside what the proved functions add without overflow).
const LIMIT: i128 = 1_000_000_000_000_000_000_000;

fn cents(amount: Decimal, what: &str) -> Result<i128, String> {
    let scaled = amount
        .checked_mul(Decimal::ONE_HUNDRED)
        .ok_or_else(|| format!("{what} is too large"))?;
    if !scaled.fract().is_zero() {
        return Err(format!("{what} is finer than a cent"));
    }
    let c = scaled
        .to_i128()
        .ok_or_else(|| format!("{what} is too large"))?;
    if c.abs() > LIMIT {
        return Err(format!("{what} is too large"));
    }
    Ok(c)
}

/// The balance after the last of `years`, oldest first, each the net capital
/// gain (positive) or net capital loss (negative) of that year in dollars
/// (ITA § 38(a), § 111(1)(b), § 111(8)).
pub fn carried_out(opening: Decimal, years: &[Decimal]) -> Result<Decimal, String> {
    let balance = cents(opening, "the opening balance")?;
    if balance < 0 {
        return Err("the opening balance is negative".into());
    }
    let mut balance = balance as u128;
    for net in years {
        let net = cents(*net, "a year's net capital gain")?;
        let year = Return {
            income: Income {
                gains: net.max(0) as u128,
                losses: (-net).max(0) as u128,
                ..NONE
            },
            aged: false,
            rrsp_deduction: 0,
            foreign: 0,
            foreign_tax: 0,
            carried: 0,
            net_capital_losses: balance,
            gifts: 0,
            donated: 0,
            death_year: false,
        };
        balance = canada::losses_out(&year);
    }
    let out = i128::try_from(balance).map_err(|_| "the balance is too large".to_string())?;
    Decimal::try_from_i128_with_scale(out, 2).map_err(|e| e.to_string())
}

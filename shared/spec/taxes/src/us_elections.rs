//! IRC §§ 63 and 911 elections on a US return before foreign credits.

use crate::schedule::{owed_all, rate_of, share, Schedule};
use crate::us::{self, Figures, Filing, Totals};
use crate::{div, min, sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deductions {
    Standard,
    Itemized { regular: u128, minimum: u128 },
}

/// Qualified 2026 wages, capped at the prorated IRC § 911(b)(2) amount.
pub fn excluded_2026(wages: u128, days: u128) -> u128 {
    min(wages, 13_290_000 * days / 365)
}

/// Taxable income and minimum-tax excess following the elections.
pub fn bases(
    y: &Figures,
    f: Filing,
    t: &Totals,
    deductions: Deductions,
    excluded: u128,
) -> (u128, u128) {
    let income = sub(us::agi(f, t), excluded);
    let senior = us::senior(y, f, t);
    let (taxable, minimum_deduction) = match deductions {
        Deductions::Standard => {
            let gift = min(us::gift_cap(f), min(t.cash, rate_of(600_000, income)));
            (
                sub(sub(sub(income, us::standard(y, f, t)), senior), gift),
                gift,
            )
        }
        Deductions::Itemized { regular, minimum } => (sub(sub(income, regular), senior), minimum),
    };
    let base = sub(income, minimum_deduction);
    let amount = base + us::increase(y, f, base);
    let excess = sub(
        amount,
        us::allowed(us::filed(&y.exemption, f), y.phase_out, amount),
    );
    (taxable, excess)
}

/// §911(f) regular tax and tentative minimum tax. The exclusion occupies
/// the lower bands. Preferential gains are limited to the remaining bases.
pub fn stacked_taxes(
    y: &Figures,
    f: Filing,
    preferred: u128,
    taxable: u128,
    excess: u128,
    excluded: u128,
) -> (u128, u128) {
    let ordinary = us::filed(&y.ordinary, f);
    let capital = us::filed(&y.capital_gains, f);
    let minimum = us::filed(&y.minimum, f);
    let regular_tax = sub(
        us::gains_tax(
            ordinary,
            capital,
            taxable + excluded,
            min(preferred, taxable),
        ),
        us::gains_tax(ordinary, capital, excluded, 0),
    );
    let tentative_tax = sub(
        us::tentative(
            minimum,
            capital,
            excess + excluded,
            min(preferred, excess),
            sub(taxable, preferred) + excluded,
        ),
        us::tentative(minimum, capital, excluded, 0, 0),
    );
    (regular_tax, tentative_tax)
}

/// The passive group's foreign tax exceeds the top statutory ordinary rate.
pub fn high_tax_group(top: u128, ordinary: u128, preferred: u128, paid: u128) -> bool {
    paid * 1_000_000 > (ordinary + preferred) * top
}

/// Whether §904(b) requires the rate differential adjustment on the return.
pub fn apply_differential(
    ordinary: &Schedule,
    capital: &Schedule,
    below: u128,
    gain: u128,
    elect_out: bool,
) -> bool {
    !elect_out
        && below > 0
        && us::stacked(ordinary, capital, below, gain, below) < owed_all(ordinary, below + gain)
}

/// The part of the gains that counts toward the adjusted limitation.
pub fn counted_gain(top: u128, capital: &Schedule, below: u128, gain: u128, part: u128) -> u128 {
    let levy = sub(owed_all(capital, below + gain), owed_all(capital, below));
    div(share(levy, part, gain), top)
}

//! Currency rules in Core/Money/Spec and Law/Currency. Rates are positive
//! fractions, amounts are in the currency's hundredths.

use crate::canada::{Part, Payroll, Rates, Tapered};
use crate::schedule::{Band, Schedule};
use crate::sub;

/// `n` over `d` to the nearest whole number, a half to the even one; nothing
/// over nothing (`Currency.nearest`).
pub fn nearest(n: u128, d: u128) -> u128 {
    if d == 0 {
        return 0;
    }
    let q = n / d;
    let r = n % d;
    let gap = d - r;
    if r > gap || (r == gap && q % 2 == 1) {
        q + 1
    } else {
        q
    }
}

/// Cents of one currency in another at `num` over `den` of it a cent, to the
/// nearest cent, a half to the even one (`Currency.atRate`).
pub fn at_rate(cents: u128, num: u128, den: u128) -> u128 {
    nearest(cents * num, den)
}

/// The width from `from` to `from + width`, both converted (`Currency.widthAt`).
fn width_at(from: u128, width: u128, num: u128, den: u128) -> u128 {
    sub(at_rate(from + width, num, den), at_rate(from, num, den))
}

/// A schedule's bands at the rate: each threshold from zero converted, each
/// band as wide as the converted thresholds it lies between (`Schedule.at`).
fn schedule_at(s: &Schedule, num: u128, den: u128) -> Schedule {
    let mut bands = Vec::new();
    let mut from = 0;
    let mut i = 0;
    while i < s.bands.len() {
        let b = s.bands[i];
        bands.push(Band {
            width: width_at(from, b.width, num, den),
            rate: b.rate,
        });
        from += b.width;
        i += 1;
    }
    Schedule { bands, top: s.top }
}

fn tapered_at(t: &Tapered, num: u128, den: u128) -> Tapered {
    Tapered {
        amount: at_rate(t.amount, num, den),
        start: at_rate(t.start, num, den),
        rate: t.rate,
    }
}

fn part_at(p: &Part, num: u128, den: u128) -> Part {
    Part {
        schedule: schedule_at(&p.schedule, num, den),
        basic: at_rate(p.basic, num, den),
        basic_cut: width_at(sub(p.basic, p.basic_cut), p.basic_cut, num, den),
        basic_from: at_rate(p.basic_from, num, den),
        basic_width: width_at(p.basic_from, p.basic_width, num, den),
        age: tapered_at(&p.age, num, den),
        pension: at_rate(p.pension, num, den),
        employment: at_rate(p.employment, num, den),
        reduction: tapered_at(&p.reduction, num, den),
        other_credit: p.other_credit,
        eligible_credit: p.eligible_credit,
        gift_rate: p.gift_rate,
        gift_first: at_rate(p.gift_first, num, den),
    }
}

fn payroll_at(p: &Payroll, num: u128, den: u128) -> Payroll {
    Payroll {
        exemption: at_rate(p.exemption, num, den),
        contributory: width_at(p.exemption, p.contributory, num, den),
        additional: width_at(p.exemption + p.contributory, p.additional, num, den),
        insurable: at_rate(p.insurable, num, den),
        base: p.base,
        first: p.first,
        second: p.second,
        ei: p.ei,
    }
}

/// **Canada's figures in another currency** (`Canada.Rates.at`): each amount
/// in Canadian cents at `num` over `den` of the other's a cent, to the
/// nearest cent, and each width between two amounts the difference of the
/// two converted; the rates and fractions as they are.
pub fn canada_at(r: &Rates, num: u128, den: u128) -> Rates {
    Rates {
        rrsp_limit: at_rate(r.rrsp_limit, num, den),
        federal: part_at(&r.federal, num, den),
        province: part_at(&r.province, num, den),
        payroll: payroll_at(&r.payroll, num, den),
        oas_threshold: at_rate(r.oas_threshold, num, den),
        minimum_exemption: at_rate(r.minimum_exemption, num, den),
        instalment_threshold: at_rate(r.instalment_threshold, num, den),
    }
}

/// Cents of one currency in another at `num` over `den` of it a cent, to the
/// nearest cent, a half up (`Currency.halfUp`).
pub fn half_up(cents: u128, num: u128, den: u128) -> u128 {
    (2 * cents * num + den) / (2 * den)
}

/// Convert at the selected quote, rounding ties up. With 64-bit cents and
/// 32-bit quote terms even the doubled product plus denominator fits u128.
pub fn convert(cents: u64, numerator: u32, denominator: u32) -> Option<u128> {
    convert_wide(cents as u128, numerator, denominator)
}

/// The same conversion for the annual engine's wider amounts. The caller's
/// bounds must also cover the doubled product and the rounding term.
pub fn convert_wide(cents: u128, numerator: u32, denominator: u32) -> Option<u128> {
    if numerator == 0 || denominator == 0 {
        return None;
    }
    Some(convert_positive(cents, numerator, denominator))
}

/// The positive-quote calculation after a caller has validated both terms.
pub(crate) fn convert_positive(cents: u128, numerator: u32, denominator: u32) -> u128 {
    let den = denominator as u128;
    (2 * cents * numerator as u128 + den) / (2 * den)
}

/// IRC §988(e): the exclusion is per personal disposition and is lost
/// entirely when the gain exceeds US$200. Investment results are ordinary.
pub fn us_recognized(personal: bool, gain: i128) -> i128 {
    if personal && gain <= 20_000 {
        0
    } else {
        gain
    }
}

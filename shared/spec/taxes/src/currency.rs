//! Rounding between currencies, whose rates are positive fractions.

/// `n` over `d` to the nearest whole number, a half to the even one (`nearest`).
pub fn nearest(n: u128, d: u128) -> u128 {
    let q = n / d;
    let r = n % d;
    let gap = d - r;
    if r > gap || (r == gap && q % 2 == 1) {
        q + 1
    } else {
        q
    }
}

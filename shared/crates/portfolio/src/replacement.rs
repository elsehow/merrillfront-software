//! Matching a sale at a loss to the shares that replace it, as
//! `shared/spec/Merrillfront/Law/WashSale.lean` states it, for every country:
//! IRC §1091 with Treas. Reg. §1.1091-1 (a wash sale) and ITA s. 54
//! "superficial loss" with s. 40(2)(g)(i) and s. 53(1)(f). What differs
//! between countries is given as data: how long the period is and whether the
//! replacement must be held when it ends ([`Replacing`], from each country's
//! treatment in `tax::treatment`), and which accounts it shelters.
//!
//! * [`Loss`]: a sale at a loss, with how many of its shares are matched so
//!   far and the rules of the tax year it was sold in.
//! * [`Candidate`]: shares that could replace a loss, and how many are free.
//! * [`Match`]: shares of one loss matched to shares of one acquisition, with
//!   the loss on them. It names the sale and the acquisition.
//! * [`match_all`]: the losses in the order of their sales, each matched to
//!   the acquisitions in the order they were made, each share at most once
//!   (Treas. Reg. §1.1091-1(b) to (e)).
//!
//! The loss on matched shares is the sale's loss up to their end, rounded
//! down to a cent, less its loss up to their start, rounded down
//! ([`Loss::loss_on`]): the rounding is carried from one match to the next,
//! as `TaxAttribution::divide` carries it from one owner to the next. So all
//! the matches of a sale add up to its share of the loss on its matched
//! shares, never more than the loss, and a match of shares stands even when
//! its loss rounds to nothing.
//!
//! This is the one implementation of the order and the rounding. The proved
//! books (`tax::wash_sale`, through
//! [`crate::TradeEvent::LossMatched`]) run it on whole cents and
//! hundred-millionths of a share; the simulator runs it on its own share
//! counts ([`Shares`]), and Canada's finalizer with a pooled cost book
//! (`tax::ca::superficial_loss`) on exact decimal shares.

use domain::time::Date;

/// IRC §1223(3). Carry the sold shares' adjusted holding duration to the
/// actual replacement purchase, which can occur before or after the sale.
pub fn holding_start(old: Date, sold: Date, bought: Date) -> Result<Date, &'static str> {
    if sold < old {
        return Err("replacement holding period ends before it begins");
    }
    bought
        .checked_add_days(sold.days_until(&old))
        .ok_or("replacement holding period exceeds calendar range")
}

/// How a country matches a loss to the shares that replace it: the days
/// before and after a sale in which an acquisition replaces it, and whether
/// the replacement must still be held when that period ends, so that a match
/// is decided only once it has ended (the specification's `Replacing`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Replacing {
    /// The days before and after the sale.
    pub days: u32,
    /// Whether the replacement must still be held when the period ends.
    pub held_at_end: bool,
}

impl Replacing {
    /// Whether `acquired` is within the period around a sale on `sold`: no
    /// more than `days` before or after it, both ends included.
    pub fn within(self, sold: Date, acquired: Date) -> bool {
        sold.days_until(&acquired).unsigned_abs() <= u64::from(self.days)
    }

    /// Whether the period around a sale on `sold` has ended by `now`: its
    /// last day, `days` after the sale, is before `now`.
    pub fn ended(self, sold: Date, now: Date) -> bool {
        sold.days_until(&now) > i64::from(self.days)
    }

    /// Whether shares acquired on `acquired` replace shares sold on `sold`, as
    /// decided on `now`, before anything else is done that day: the
    /// acquisition is within the period, and, where the country needs the
    /// replacement held at its end, the period has ended.
    pub fn replaces(self, sold: Date, acquired: Date, now: Date) -> bool {
        self.within(sold, acquired) && (!self.held_at_end || self.ended(sold, now))
    }
}

/// A count of shares the matcher can divide a loss over: whole
/// hundred-millionths of a share for the proved books, or the simulator's
/// own share counts.
pub trait Shares: Copy + PartialOrd {
    /// No shares.
    fn zero() -> Self;
    /// `self` and `other` together.
    fn plus(self, other: Self) -> Self;
    /// `self` less `other`, never below none.
    fn less(self, other: Self) -> Self;
    /// The fewer of `self` and `other`.
    fn fewest(self, other: Self) -> Self {
        if other < self { other } else { self }
    }
    /// A loss of `amount` cents over `whole` shares, up to the end of `upto`
    /// of them, rounded down to a cent: `amount × upto / whole`. All of it
    /// once `upto` reaches `whole`, and nothing of no shares.
    fn part_of(amount: u64, upto: Self, whole: Self) -> u64;
}

impl Shares for u64 {
    fn zero() -> Self {
        0
    }
    fn plus(self, other: Self) -> Self {
        self + other
    }
    fn less(self, other: Self) -> Self {
        self.saturating_sub(other)
    }
    fn part_of(amount: u64, upto: Self, whole: Self) -> u64 {
        if whole == 0 || upto >= whole {
            return if whole == 0 { 0 } else { amount };
        }
        // The product of two `u64`s always fits in a `u128`, and the quotient
        // is less than `amount`.
        (u128::from(amount) * u128::from(upto) / u128::from(whole)) as u64
    }
}

impl Shares for f64 {
    fn zero() -> Self {
        0.
    }
    fn plus(self, other: Self) -> Self {
        self + other
    }
    fn less(self, other: Self) -> Self {
        (self - other).max(0.)
    }
    fn part_of(amount: u64, upto: Self, whole: Self) -> u64 {
        if whole.is_nan() || upto.is_nan() || whole <= 0. || upto <= 0. {
            return 0;
        }
        if upto >= whole {
            return amount;
        }
        // Multiplying by `upto` and dividing by `whole`, each rounded to the
        // nearest double, never falls as `upto` grows, so neither does the
        // rounded-down part: the carried parts are never negative.
        ((amount as f64 * upto / whole).floor() as u64).min(amount)
    }
}

/// Exact decimal shares, as Canada's pooled cost book counts them
/// (`tax::ca::superficial_loss`). The part of a loss is rounded down from the
/// decimal quotient.
impl Shares for rust_decimal::Decimal {
    fn zero() -> Self {
        Self::ZERO
    }
    fn plus(self, other: Self) -> Self {
        self + other
    }
    fn less(self, other: Self) -> Self {
        (self - other).max(Self::ZERO)
    }
    fn part_of(amount: u64, upto: Self, whole: Self) -> u64 {
        use rust_decimal::prelude::ToPrimitive;
        if whole <= Self::ZERO || upto <= Self::ZERO {
            return 0;
        }
        if upto >= whole {
            return amount;
        }
        Self::from(amount)
            .checked_mul(upto)
            .and_then(|product| product.checked_div(whole))
            .or_else(|| (upto / whole).checked_mul(Self::from(amount)))
            .and_then(|part| part.floor().to_u64())
            .map_or(0, |part| part.min(amount))
    }
}

/// A sale at a loss, as the rules read it. It carries the rules of the tax
/// year it was sold in (`replacing`, `shelters`), so it is decided under that
/// year's law however late its period ends.
#[derive(Debug, Clone)]
pub struct Loss<A, S, W, Q> {
    /// The sale's trade date.
    pub date: Date,
    pub account: A,
    pub security: S,
    /// The shares sold.
    pub shares: Q,
    /// The loss on them, in cents: the basis the sale reported less its
    /// proceeds.
    pub amount: u64,
    /// How many of the shares sold are matched so far; never more than were
    /// sold.
    pub matched: Q,
    /// How the country of the sale's tax year matches it.
    pub replacing: Replacing,
    /// Which wrappers the country of the sale's tax year shelters.
    pub shelters: fn(W) -> bool,
}

impl<A, S, W, Q: Shares> Loss<A, S, W, Q> {
    /// The loss on the next `n` shares matched: the loss up to the end of
    /// them, rounded down to a cent, less the loss up to their start, rounded
    /// down. So the fraction of a cent one match loses is carried into the
    /// next, and all the matches of a loss add up to its share of the loss,
    /// rounded down once.
    pub fn loss_on(&self, n: Q) -> u64 {
        Q::part_of(self.amount, self.matched.plus(n), self.shares)
            - Q::part_of(self.amount, self.matched, self.shares)
    }

    /// The shares sold not matched yet.
    pub fn unmatched(&self) -> Q {
        self.shares.less(self.matched)
    }

    /// `n` more of its shares matched, never past the shares sold.
    fn take(&mut self, n: Q) {
        self.matched = self.matched.plus(n).fewest(self.shares);
    }
}

/// Shares that could replace a loss: a lot (`lot`, in `account`), when it was
/// acquired, what it is a lot of, the wrapper of its account, and how many of
/// its shares are free: still held, and not yet matched to another loss.
#[derive(Debug, Clone)]
pub struct Candidate<A, L, S, W, Q> {
    pub acquired: Date,
    pub account: A,
    pub lot: L,
    pub security: S,
    pub wrapper: W,
    pub free: Q,
}

/// Shares of one loss matched to shares of one acquisition. It names the sale
/// (`sale`, its place among the losses) and the acquisition (`bought`, its
/// place among the candidates, and its account and lot), the shares matched,
/// the loss on them in cents (`amount`), and whether that loss is denied
/// outright rather than added to the replacement's basis.
#[derive(Debug, Clone, PartialEq)]
pub struct Match<A, L, Q> {
    pub sale: usize,
    pub bought: usize,
    pub account: A,
    pub lot: L,
    pub shares: Q,
    pub amount: u64,
    pub denied: bool,
}

/// What the rules are told, not worked out, each country its own: which
/// securities it takes as identical to which (§1091(a), "substantially
/// identical"; s. 54(a), "identical"), and whose acquisitions are, for a loss
/// in one account, the taxpayer's or an affiliated person's. A security is
/// always taken as identical to itself, so `identical` need only say which
/// others are.
pub trait Matching<A, S> {
    fn identical(&self, sold: &S, bought: &S) -> bool;
    /// Shares acquired in account `bought` count against a loss in account
    /// `sold`.
    fn acquires_for(&self, sold: &A, bought: &A) -> bool;
}

impl<A, S: PartialEq, W, Q: Shares> Loss<A, S, W, Q> {
    /// Whether candidate `c` may replace this loss on `now`: it is acquired
    /// within the loss's period, as its country decides (§1091(a); s. 54(a),
    /// (b)), of the same or an identical security, by the taxpayer or an
    /// affiliated person. Its free shares are counted separately. The shares
    /// sold do not replace themselves: they are no longer held. The rest of
    /// their own purchase may.
    pub fn replaced_by<L>(
        &self,
        told: &impl Matching<A, S>,
        now: Date,
        c: &Candidate<A, L, S, W, Q>,
    ) -> bool {
        self.replacing.replaces(self.date, c.acquired, now)
            && (c.security == self.security || told.identical(&self.security, &c.security))
            && told.acquires_for(&self.account, &c.account)
    }
}

/// **Treas. Reg. §1.1091-1(c), (d), (e).** Match loss number `sale` to the
/// candidates in the order they were acquired, earliest first: each candidate
/// that may replace it gives as many of its free shares as the loss still has
/// unmatched. The loss's count of matched shares and each candidate's free
/// shares are updated, so a share that replaced this loss replaces no other.
pub fn match_loss<A: Clone, L: Clone, S: PartialEq, W: Copy, Q: Shares>(
    told: &impl Matching<A, S>,
    now: Date,
    sale: usize,
    loss: &mut Loss<A, S, W, Q>,
    candidates: &mut [Candidate<A, L, S, W, Q>],
) -> Vec<Match<A, L, Q>> {
    let mut found = Vec::new();
    for (bought, c) in candidates.iter_mut().enumerate() {
        if !loss.replaced_by(told, now, c) {
            continue;
        }
        let n = loss.unmatched().fewest(c.free);
        if n.partial_cmp(&Q::zero()) != Some(std::cmp::Ordering::Greater) {
            continue;
        }
        found.push(Match {
            sale,
            bought,
            account: c.account.clone(),
            lot: c.lot.clone(),
            shares: n,
            amount: loss.loss_on(n),
            denied: (loss.shelters)(c.wrapper),
        });
        loss.take(n);
        c.free = c.free.less(n);
    }
    found
}

/// **Treas. Reg. §1.1091-1(b).** Match the losses in the order of their
/// sales, earliest first, each to the candidates in the order they were
/// acquired, out of what earlier losses left free. Gives the matches; each
/// loss's matched shares and each candidate's free shares are updated.
pub fn match_all<A: Clone, L: Clone, S: PartialEq, W: Copy, Q: Shares>(
    told: &impl Matching<A, S>,
    now: Date,
    losses: &mut [Loss<A, S, W, Q>],
    candidates: &mut [Candidate<A, L, S, W, Q>],
) -> Vec<Match<A, L, Q>> {
    let mut found = Vec::new();
    for (sale, loss) in losses.iter_mut().enumerate() {
        found.extend(match_loss(told, now, sale, loss, candidates));
    }
    found
}

#[cfg(test)]
// Amounts in cents, written as the spec writes them: the cents after the
// last `_`.
#[allow(clippy::inconsistent_digit_grouping)]
mod tests {
    //! The examples of `Law/WashSale.lean` and `Law/US/WashSale.lean`, and the
    //! order of matching, on invented trades.
    use super::*;

    fn date(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }

    const US: Replacing = Replacing {
        days: 30,
        held_at_end: false,
    };
    const CANADA: Replacing = Replacing {
        days: 30,
        held_at_end: true,
    };

    /// No security is identical to another; every account acquires for every
    /// other.
    struct Anyone;
    impl Matching<u8, &'static str> for Anyone {
        fn identical(&self, _: &&'static str, _: &&'static str) -> bool {
            false
        }
        fn acquires_for(&self, _: &u8, _: &u8) -> bool {
            true
        }
    }

    fn shelters_ira(wrapper: bool) -> bool {
        wrapper
    }

    fn loss(date: Date, shares: u64, amount: u64) -> Loss<u8, &'static str, bool, u64> {
        Loss {
            date,
            account: 0,
            security: "M",
            shares,
            amount,
            matched: 0,
            replacing: US,
            shelters: shelters_ira,
        }
    }

    fn candidate(acquired: Date, free: u64) -> Candidate<u8, usize, &'static str, bool, u64> {
        Candidate {
            acquired,
            account: 0,
            lot: 0,
            security: "M",
            wrapper: false,
            free,
        }
    }

    /// §1091(a): 30 days either side is in the period, 31 is not; Canada's
    /// is decided only once it has ended (s. 54(b)).
    #[test]
    fn the_period_runs_both_ways() {
        let sold = date(2026, 3, 31);
        assert!(US.replaces(sold, date(2026, 3, 1), sold));
        assert!(US.replaces(sold, date(2026, 4, 30), date(2026, 4, 30)));
        assert!(!US.replaces(sold, date(2026, 2, 28), sold));
        assert!(!US.replaces(sold, date(2026, 5, 1), date(2026, 5, 1)));
        assert!(US.replaces(sold, date(2026, 4, 2), date(2026, 4, 2)));
        assert!(!CANADA.replaces(sold, date(2026, 4, 2), date(2026, 4, 30)));
        assert!(CANADA.replaces(sold, date(2026, 4, 2), date(2026, 5, 1)));
        assert!(!CANADA.replaces(sold, date(2026, 2, 28), date(2026, 5, 1)));
    }

    /// Treas. Reg. §1.1091-1(h) Example 2: 75 shares bought in two lots
    /// replace 75 of 100 sold, $500 and $250 of the $1,000 loss, in the order
    /// acquired.
    #[test]
    fn fewer_shares_bought_than_sold_are_matched_in_order() {
        let mut losses = [loss(date(1955, 1, 3), 100, 1_000_00)];
        let mut candidates = [
            candidate(date(1954, 12, 21), 50),
            candidate(date(1954, 12, 27), 25),
        ];
        let found = match_all(&Anyone, date(1955, 1, 4), &mut losses, &mut candidates);
        assert_eq!(
            found
                .iter()
                .map(|m| (m.bought, m.shares, m.amount))
                .collect::<Vec<_>>(),
            [(0, 50, 500_00), (1, 25, 250_00)]
        );
        assert_eq!(losses[0].matched, 75);
        assert_eq!(candidates.map(|c| c.free), [0, 0]);
    }

    /// Two losses and one purchase (§1.1091-1(b), (e)): the earlier loss takes
    /// all of it, and the later is matched to nothing.
    #[test]
    fn the_earlier_loss_takes_the_shares() {
        let mut losses = [
            loss(date(2026, 3, 2), 10, 200_00),
            loss(date(2026, 3, 9), 10, 300_00),
        ];
        let mut candidates = [candidate(date(2026, 3, 16), 10)];
        let found = match_all(&Anyone, date(2026, 3, 17), &mut losses, &mut candidates);
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].sale, found[0].amount), (0, 200_00));
        assert_eq!(losses[1].matched, 0);
    }

    /// The rounding is carried: a loss of 10 cents over 3 shares, matched one
    /// share at a time, gives 3, 3 and 4 cents, and a match of a share whose
    /// loss rounds to nothing still stands.
    #[test]
    fn the_rounding_is_carried_and_a_match_of_nothing_stands() {
        let mut losses = [loss(date(2026, 3, 2), 3, 10)];
        let mut candidates = [
            candidate(date(2026, 3, 3), 1),
            candidate(date(2026, 3, 4), 1),
            candidate(date(2026, 3, 5), 1),
        ];
        let found = match_all(&Anyone, date(2026, 3, 6), &mut losses, &mut candidates);
        assert_eq!(
            found.iter().map(|m| m.amount).collect::<Vec<_>>(),
            [3, 3, 4]
        );
        let mut tiny = [loss(date(2026, 3, 2), 3, 2)];
        let mut one = [candidate(date(2026, 3, 3), 1)];
        let found = match_all(&Anyone, date(2026, 3, 6), &mut tiny, &mut one);
        assert_eq!((found[0].shares, found[0].amount), (1, 0));
        assert_eq!(tiny[0].matched, 1);
    }

    /// Rev. Rul. 2008-5: matched to an account the country shelters, the loss
    /// is denied.
    #[test]
    fn a_sheltered_replacement_is_denied() {
        let mut losses = [loss(date(2007, 12, 20), 100, 400_00)];
        let mut candidates = [Candidate {
            wrapper: true,
            ..candidate(date(2007, 12, 21), 100)
        }];
        let found = match_all(&Anyone, date(2007, 12, 22), &mut losses, &mut candidates);
        assert!(found[0].denied);
        assert_eq!(found[0].amount, 400_00);
    }

    /// The same carried parts in the simulator's share counts.
    #[test]
    fn fractional_shares_carry_the_rounding_too() {
        let whole = 3.0_f64;
        let mut before = 0.0;
        let mut parts = Vec::new();
        for upto in [1.0, 2.0, 3.0] {
            parts.push(f64::part_of(10, upto, whole) - f64::part_of(10, before, whole));
            before = upto;
        }
        assert_eq!(parts, [3, 3, 4]);
        assert_eq!(f64::part_of(10, 0.0, whole), 0);
        assert_eq!(f64::part_of(10, 3.5, whole), 10);
    }

    /// And in exact decimal shares.
    #[test]
    fn decimal_shares_carry_the_rounding_too() {
        use rust_decimal::Decimal;
        let whole = Decimal::from(3);
        let mut before = Decimal::ZERO;
        let mut parts = Vec::new();
        for upto in [1, 2, 3].map(Decimal::from) {
            parts.push(Decimal::part_of(10, upto, whole) - Decimal::part_of(10, before, whole));
            before = upto;
        }
        assert_eq!(parts, [3, 3, 4]);
        assert_eq!(Decimal::ZERO.less(Decimal::ONE), Decimal::ZERO);
        assert_eq!(Decimal::part_of(10, Decimal::new(35, 1), whole), 10);
    }
}

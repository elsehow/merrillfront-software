//! The tax engine, written to meet the specification in
//! `../Merrillfront/Law/Engine/Spec.lean`: a year's returns in both countries
//! for a household of US citizens resident in Canada, from what was reported
//! in the year and what the household gives and carries (`Returns.of`), with
//! what they refund, the next year's instalment bases and what each person
//! carries out.
//!
//! Each function follows the specification's definition of the same name,
//! definition for definition, so that the proof can say the translated Rust
//! computes what the specification does: `enacted` holds each year's figures
//! (`Rates.lean`), `schedule` `Schedule.lean`, `ForeignTax.lean` and
//! `Carryover.lean`; `us` the US's return, a file for each
//! page of `Law/US`; `canada` Canada's, one for each of `Law/Canada`;
//! `treaty` and `treaty_year` what passes between them (`Law/Treaty/*`); and
//! `returns` what each reads of what was reported (`Law/Returns.lean`,
//! `Law/Engine/Spec.lean`). Neither country's files name the other's.
//!
//! Amounts are whole cents in `u128`, rates millionths, and a gain an `i128`.
//! An operation that would overflow panics. Where the specification
//! subtracts natural numbers, never going below nothing, the Rust uses `sub`;
//! where it divides, by nothing giving nothing, `div`.

// Written for Charon and Aeneas to translate: plain `match`es and `&Vec`
// arguments, `while` loops and recursion, no closures or iterators.
#![allow(
    clippy::ptr_arg,
    clippy::manual_map,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::type_complexity,
    clippy::needless_return,
    clippy::collapsible_else_if,
    clippy::new_without_default,
    clippy::len_zero,
    clippy::vec_init_then_push,
    clippy::match_like_matches_macro,
    clippy::identity_op,
    clippy::collapsible_match,
    clippy::collapsible_if,
    clippy::manual_range_contains,
    clippy::nonminimal_bool,
    clippy::needless_range_loop,
    clippy::bool_comparison,
    clippy::redundant_pattern_matching,
    clippy::manual_filter,
    clippy::implicit_saturating_sub,
    clippy::manual_checked_ops,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil
)]

pub mod canada;
pub mod currency;
pub mod dates;
pub mod enacted;
pub mod paying;
pub mod returns;
pub mod schedule;
pub mod treaty;
pub mod treaty_year;
pub mod us;

/// `a - b`, or nothing if `b` is more: the specification's subtraction.
pub fn sub(a: u128, b: u128) -> u128 {
    if a < b {
        0
    } else {
        a - b
    }
}

/// `a / b` rounded down, and nothing over nothing: the specification's
/// division.
pub fn div(a: u128, b: u128) -> u128 {
    if b == 0 {
        0
    } else {
        a / b
    }
}

pub fn min(a: u128, b: u128) -> u128 {
    if a <= b {
        a
    } else {
        b
    }
}

pub fn max(a: u128, b: u128) -> u128 {
    if a <= b {
        b
    } else {
        a
    }
}

/// A gain as a natural number, nothing if it is a loss (`Int.toNat`).
pub fn to_nat(gain: i128) -> u128 {
    if gain > 0 {
        gain as u128
    } else {
        0
    }
}

/// A natural number as a gain. One too large for a gain is refused.
pub fn signed(x: u128) -> i128 {
    let gain = x as i128;
    assert!(0 <= gain);
    gain
}

/// A loss as a natural number, nothing if it is a gain (`(-gain).toNat`).
pub fn loss(gain: i128) -> u128 {
    if gain < 0 {
        (0 - gain) as u128
    } else {
        0
    }
}

/// The kinds of income the credits and the treaty tell apart (`Law.Kind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Wages,
    Interest,
    Dividends,
    Gains,
    Pensions,
    Benefits,
}

/// Where income arises, as the two countries read it (`Law.Source`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Us,
    Canada,
    Resourced,
}

/// A kind's place in `Kind.all`.
pub fn kind_index(k: Kind) -> u8 {
    match k {
        Kind::Wages => 0,
        Kind::Interest => 1,
        Kind::Dividends => 2,
        Kind::Gains => 3,
        Kind::Pensions => 4,
        Kind::Benefits => 5,
    }
}

/// Whether two kinds are the same.
pub fn same_kind(a: Kind, b: Kind) -> bool {
    kind_index(a) == kind_index(b)
}

/// A source's place in `Source.all`.
pub fn source_index(s: Source) -> u8 {
    match s {
        Source::Us => 0,
        Source::Canada => 1,
        Source::Resourced => 2,
    }
}

/// Whether two sources are the same.
pub fn same_source(a: Source, b: Source) -> bool {
    source_index(a) == source_index(b)
}

/// Something for each source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerSource<T> {
    pub us: T,
    pub canada: T,
    pub resourced: T,
}

/// What `x` holds for `s`.
pub fn at<T>(x: &PerSource<T>, s: Source) -> &T {
    match s {
        Source::Us => &x.us,
        Source::Canada => &x.canada,
        Source::Resourced => &x.resourced,
    }
}

/// Nothing from any source.
pub fn nothing() -> PerSource<u128> {
    PerSource {
        us: 0,
        canada: 0,
        resourced: 0,
    }
}

/// `x`, arising at `s` alone.
pub fn all_at(x: u128, s: Source) -> PerSource<u128> {
    let (us, canada, resourced) = match s {
        Source::Us => (x, 0, 0),
        Source::Canada => (0, x, 0),
        Source::Resourced => (0, 0, x),
    };
    PerSource {
        us,
        canada,
        resourced,
    }
}

/// All of `x`, from every source (`US.sumOf Source.all`).
pub fn all_sources(x: &PerSource<u128>) -> u128 {
    x.us + x.canada + x.resourced
}

/// Two amounts from each source, added up.
pub fn add_sources(a: &PerSource<u128>, b: &PerSource<u128>) -> PerSource<u128> {
    PerSource {
        us: a.us + b.us,
        canada: a.canada + b.canada,
        resourced: a.resourced + b.resourced,
    }
}

/// Something for each kind of income.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerKind<T> {
    pub wages: T,
    pub interest: T,
    pub dividends: T,
    pub gains: T,
    pub pensions: T,
    pub benefits: T,
}

/// All of `x`, of every kind.
pub fn kinds_total(x: &PerKind<u128>) -> u128 {
    x.wages + x.interest + x.dividends + x.gains + x.pensions + x.benefits
}

/// Nothing of any kind.
pub fn no_kind() -> PerKind<u128> {
    PerKind {
        wages: 0,
        interest: 0,
        dividends: 0,
        gains: 0,
        pensions: 0,
        benefits: 0,
    }
}

/// A year's income on one return: cents of each kind arising in each
/// country (`Law.Income`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Income {
    pub wages: PerSource<u128>,
    pub interest: PerSource<u128>,
    pub dividends: PerSource<u128>,
    pub gains: PerSource<u128>,
    pub pensions: PerSource<u128>,
    pub benefits: PerSource<u128>,
}

/// No income.
pub fn no_income() -> Income {
    Income {
        wages: nothing(),
        interest: nothing(),
        dividends: nothing(),
        gains: nothing(),
        pensions: nothing(),
        benefits: nothing(),
    }
}

/// All of the return's income (`Income.total`).
pub fn income_total(i: &Income) -> u128 {
    all_sources(&i.wages)
        + all_sources(&i.interest)
        + all_sources(&i.dividends)
        + all_sources(&i.gains)
        + all_sources(&i.pensions)
        + all_sources(&i.benefits)
}

/// A date: its year, month and day.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Date {
    pub year: u128,
    pub month: u128,
    pub day: u128,
}

/// How an account is registered for tax (`Law.Wrapper`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrapper {
    Ordinary,
    Rrsp,
    Tfsa,
    Ira,
    Plan529,
    Hsa,
    Elective,
    Governmental,
    /// A Roth IRA of which three things are given: its owner's election under
    /// Art. XVIII(7) of the treaty is in force, nothing was contributed to it
    /// while they lived in Canada, and everything it pays is a qualified
    /// distribution (`Law.Wrapper.rothIra true false true`). So both countries
    /// shelter it, and neither taxes a withdrawal. It stands for no other
    /// Roth IRA.
    Roth,
}

/// A wrapper's place in `Wrapper`'s order.
pub fn wrapper_index(w: Wrapper) -> u8 {
    match w {
        Wrapper::Ordinary => 0,
        Wrapper::Rrsp => 1,
        Wrapper::Tfsa => 2,
        Wrapper::Ira => 3,
        Wrapper::Plan529 => 4,
        Wrapper::Hsa => 5,
        Wrapper::Elective => 6,
        Wrapper::Governmental => 7,
        Wrapper::Roth => 8,
    }
}

/// Whether two wrappers are the same.
pub fn same_wrapper(a: Wrapper, b: Wrapper) -> bool {
    wrapper_index(a) == wrapper_index(b)
}

/// For each wrapper, whether a country shelters it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shelters {
    pub ordinary: bool,
    pub rrsp: bool,
    pub tfsa: bool,
    pub ira: bool,
    pub plan529: bool,
    pub hsa: bool,
    pub elective: bool,
    pub governmental: bool,
    pub roth: bool,
}

/// What the US shelters: its own plans, a [`Wrapper::Roth`] among them, an RRSP
/// under Rev. Proc. 2014-55, a 529 plan and an HSA; not a TFSA.
pub const US_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: false,
    ira: true,
    plan529: true,
    hsa: true,
    elective: true,
    governmental: true,
    roth: true,
};

/// What Canada shelters: its own plans, and a US plan under the treaty's
/// Art. XVIII(7), a [`Wrapper::Roth`] among them; not a 529 plan or an HSA.
pub const CANADA_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: true,
    ira: true,
    plan529: false,
    hsa: false,
    elective: true,
    governmental: true,
    roth: true,
};

/// Whether `s` shelters `w`.
pub fn shelters(s: &Shelters, w: Wrapper) -> bool {
    match w {
        Wrapper::Ordinary => s.ordinary,
        Wrapper::Rrsp => s.rrsp,
        Wrapper::Tfsa => s.tfsa,
        Wrapper::Ira => s.ira,
        Wrapper::Plan529 => s.plan529,
        Wrapper::Hsa => s.hsa,
        Wrapper::Elective => s.elective,
        Wrapper::Governmental => s.governmental,
        Wrapper::Roth => s.roth,
    }
}

/// Which program pays a social security benefit (`Law.Program`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Program {
    SocialSecurity,
    Cpp,
    Oas,
}

/// What a payment into the household is (`Law.Item`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    Wages(bool, bool),
    Interest(bool),
    Dividends(bool, bool, bool),
    Benefits(Program),
    /// Paid for life by a US employer's plan.
    UsPension,
    /// Canadian maternity or parental EI, not a social security payment.
    ParentalEi,
    /// Employer supplement satisfying both qualifying conditions.
    QualifyingTopUp,
}

/// What a payment to or from a person is (`Flow`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    Income(Item),
    Earned(Item),
    Withdrawn(u128),
    Contributed,
    /// Whether in cash.
    Given(bool),
}

/// A payment to or from a person (`Payment`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payment {
    pub person: usize,
    pub date: Date,
    pub account: usize,
    pub amount: u128,
    pub flow: Flow,
}

/// A gain realized on a date, in an account; negative for a loss
/// (`Realized`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Realized {
    pub date: Date,
    pub account: usize,
    pub gain: i128,
}

/// What the encodings know about a person (`Law.Status`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Status {
    pub us_citizen: bool,
    pub resident_in_canada: bool,
}

/// A person's facts (`Facts`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub member: bool,
    pub spouse: Option<usize>,
    pub status: Status,
}

/// What a country reads of a person: whether it taxes them, and their spouse
/// for its purposes (`Legal`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Legal {
    pub taxes: bool,
    pub spouse: Option<usize>,
}

/// A copy of a list of amounts.
pub fn copy_list(v: &Vec<u128>) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// `n` zeros.
pub fn zeros(n: usize) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(0);
        i += 1;
    }
    out
}

/// The sum of a list of amounts.
pub fn list_sum(v: &Vec<u128>, i: usize) -> u128 {
    if i < v.len() {
        v[i] + list_sum(v, i + 1)
    } else {
        0
    }
}

/// The place of `x` in `v`, or its length if it is not there (`List.idxOf`).
pub fn idx_of(v: &Vec<usize>, x: usize) -> usize {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return i;
        }
        i += 1;
    }
    v.len()
}

/// Whether `x` is in `v`.
pub fn contains(v: &Vec<usize>, x: usize) -> bool {
    idx_of(v, x) < v.len()
}

/// What `all` holds of each of the members.
pub fn pick<T: Copy>(all: &Vec<T>, members: &Vec<usize>) -> Vec<T> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        out.push(all[members[i]]);
        i += 1;
    }
    out
}

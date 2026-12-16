//! Production's one tax engine: the proved `taxes` crate
//! (`spec/taxes`, `Engine.Input.assess`), fed from what a run records.
//!
//! A run records each payment, gain and gift as a `CashflowEvent` with its
//! member, date and tax facet. The return projection
//! ([`crate::TaxReturnProjection`]) folds them into each country's annual
//! return, and beside the form lines it keeps a tally per member and facet
//! ([`facet_key`]) on every return: the US return's tally is each member's
//! income as the US reads it, a member's Canadian return's is as Canada
//! reads it. [`input`] reads those tallies into the engine's input: a payment
//! per member and facet, each country's record of the member's gains, the
//! household's facts, and what each person carries in.
//!
//! The compatible annual-tally input has these limits. The nominal ledger
//! can instead use [`native`] with occurrence-dated facts and explicit
//! tax-payment evidence.
//!
//! * **Dates.** The fold keeps each year's sums, not each payment's day.
//!   Every payment and gain is dated the last day of its year. Only §72(t)'s
//!   59½ reads a payment's day, so a member who turns 59½ during a year is
//!   read as past it for the whole year.
//! * **Accounts.** A facet says which kind of plan a withdrawal came from, so
//!   each member is given one account of each kind ([`Kind`]). Income one
//!   country reads and the other does not (a TFSA's income, which only the
//!   US taxes; a US fund's capital gain distribution, which Canada reads as
//!   income) is paid into an account only the reading country does not
//!   shelter. Every plan's investment in the contract is nothing.
//! * **One unit of account.** The engine has one currency; amounts are US
//!   cents, Canada's figures converted at the year's rate
//!   ([`figures::canada_rates`]), and what Canada carries kept in Canadian
//!   cents between years ([`Carried`]).

pub use taxes::returns::sales::{LossRule, Sale, Sources};
pub mod account;
pub mod figures;
pub mod native;
pub mod trial;

pub use taxes;

use crate::annual::{AnnualReturn, TaxLineKey};
use crate::numeraire::TableIndices;
use cashflow::TaxFacet;
use domain::currency::{CAD, USD};
use domain::id::MemberId;
use domain::time::Date;
use figures::{cents, dollars, signed_cents};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use taxes::returns::{Carry, GiftClaim, Input, Person as EnginePerson, carry_none};
use taxes::{Facts, Flow, Gift, Item, Legal, Payment, Realized, Shelters, Status, Wrapper};

/// Why the engine's input could not be built.
#[derive(Debug, thiserror::Error)]
pub enum EngineError {
    #[error("invalid sale projection, supply payment evidence through the native return")]
    SaleProjection,
    #[error("short-term net exceeds the engine amount bound")]
    ShortTerm,
    #[error("currency conversion needs a positive quote and a representable amount")]
    Currency,
    #[error("account income and capital losses must be supplied for each filer")]
    AccountFilers,
    #[error("native tax return: {0}")]
    Native(String),
    #[error("native tax return requires common-unit compatibility: {0}")]
    NativeCompatibility(String),
    #[error("a rate that is not a whole number of millionths from 0 to 100%: {0}")]
    Rate(Decimal),
    #[error("vendored tax data: {0}")]
    Data(String),
    #[error(transparent)]
    Us(#[from] crate::us::federal::UsTaxError),
    #[error(transparent)]
    Ca(#[from] crate::ca::CaTaxError),
    /// The engine reads each person's age at the end of the year (the US
    /// 65-and-over and senior deductions, §72(t)'s 59½, Canada's age amount
    /// and minimum-tax exemption), so it assesses no one whose date of birth
    /// it is not given.
    #[error(
        "no date of birth for member {0}: the tax engine reads each person's age, \
         so give every member's date of birth (a plan's `birth_year`)"
    )]
    NoDateOfBirth(MemberId),
    /// [`one_name`]'s joint return without the spouse's date of birth.
    #[error(
        "no date of birth for the spouse on a joint return: the tax engine reads \
         both spouses' ages, so give `spouse_born`"
    )]
    NoSpouseDateOfBirth,
}

const PREFIX: &str = "engine/";

/// The line on which a return tallies what `member` received of `facet`.
pub fn facet_key(member: MemberId, facet: TaxFacet) -> TaxLineKey {
    TaxLineKey::from(format!("{PREFIX}{}/{facet:?}", member.as_uuid()))
}

/// The members a return tallies anything for.
pub fn tallied_members<C: domain::currency::CurrencyTag>(
    r: &AnnualReturn<C>,
) -> std::collections::BTreeSet<MemberId> {
    r.line_items
        .keys()
        .filter_map(|k| k.as_str().strip_prefix(PREFIX))
        .filter_map(|rest| rest.split('/').next())
        .filter_map(|id| uuid::Uuid::parse_str(id).ok())
        .map(MemberId::from_uuid)
        .collect()
}

/// Whether a line is a facet tally rather than a form line.
pub fn is_tally(key: &str) -> bool {
    key.starts_with(PREFIX)
}

/// One person of the household as the engine reads them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Person {
    pub member: MemberId,
    /// Their date of birth: the engine reads their age at the end of each
    /// year.
    pub born: Date,
    /// The day they died, if they have.
    pub died: Option<Date>,
    pub us_citizen: bool,
    pub resident_in_canada: bool,
}

/// The household's people, and which two are married to each other.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Household {
    pub people: Vec<Person>,
    pub spouses: Option<(usize, usize)>,
}

impl Person {
    /// A living US citizen resident in Canada, born on `born`.
    pub fn citizen_in_canada(member: MemberId, born: Date) -> Self {
        Self {
            member,
            born,
            died: None,
            us_citizen: true,
            resident_in_canada: true,
        }
    }
}

impl Household {
    /// Record that `members` died in `year`, on its last day unless a day is
    /// already known.
    pub fn died_in(&mut self, members: &std::collections::BTreeSet<MemberId>, year: i32) {
        for p in &mut self.people {
            if members.contains(&p.member) && p.died.is_none_or(|d| d.year() != year) {
                p.died = Date::from_ymd(year, 12, 31).ok();
            }
        }
    }

    /// US citizens resident in Canada, the first two married to each other:
    /// the household every production plan describes.
    pub fn citizens_in_canada(members: &[(MemberId, Date, Option<Date>)]) -> Self {
        Self {
            people: members
                .iter()
                .map(|&(member, born, died)| Person {
                    member,
                    born,
                    died,
                    us_citizen: true,
                    resident_in_canada: true,
                })
                .collect(),
            spouses: (members.len() >= 2).then_some((0, 1)),
        }
    }

    /// US citizens resident in Canada, every one born on `born`, the first
    /// two married to each other. For invented test households.
    pub fn born_on(members: &[MemberId], born: Date) -> Self {
        Self::citizens_in_canada(&members.iter().map(|&m| (m, born, None)).collect::<Vec<_>>())
    }

    /// The people of this household who are `members`, in this household's
    /// order, married to each other if both spouses are among them; refused
    /// if any of them is not one of its people, whose dates of birth it
    /// gives.
    pub fn of_members(
        &self,
        members: impl IntoIterator<Item = MemberId>,
    ) -> Result<Self, EngineError> {
        let wanted: std::collections::BTreeSet<MemberId> = members.into_iter().collect();
        if let Some(m) = wanted.iter().find(|m| self.index_of(**m).is_none()) {
            return Err(EngineError::NoDateOfBirth(*m));
        }
        let people: Vec<Person> = self
            .people
            .iter()
            .filter(|p| wanted.contains(&p.member))
            .copied()
            .collect();
        let at = |i: usize| {
            people
                .iter()
                .position(|p| p.member == self.people[i].member)
        };
        let spouses = self.spouses.and_then(|(a, b)| Some((at(a)?, at(b)?)));
        Ok(Self { people, spouses })
    }

    pub fn index_of(&self, member: MemberId) -> Option<usize> {
        self.people.iter().position(|p| p.member == member)
    }

    fn spouse_of(&self, p: usize) -> Option<usize> {
        match self.spouses {
            Some((a, b)) if a == p => Some(b),
            Some((a, b)) if b == p => Some(a),
            _ => None,
        }
    }

    fn alive_at_end(&self, p: usize, year: i32) -> bool {
        self.people[p].died.is_none_or(|d| d.year() > year)
    }

    fn dead_before(&self, p: usize, year: i32) -> bool {
        self.people[p].died.is_some_and(|d| d.year() < year)
    }
}

/// What each person carries between years, Canada's parts in Canadian cents
/// so that a change in the exchange rate does not revalue them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Carried(pub Vec<Carry>);

impl Carried {
    /// Nothing carried, for `people` people.
    pub fn none(people: usize) -> Self {
        Self(
            (0..people)
                .map(|_| carry_none(people * Kind::ALL.len()))
                .collect(),
        )
    }

    /// Production's opening carryovers: each member's Canadian net capital
    /// loss, in Canadian dollars at the inclusion rate, and the household's
    /// US capital losses, carried by the first person.
    pub fn opening(
        household: &Household,
        canada_losses: &BTreeMap<MemberId, Decimal>,
        us_short: Decimal,
        us_long: Decimal,
    ) -> Self {
        let mut c = Self::none(household.people.len());
        for (p, person) in household.people.iter().enumerate() {
            if let Some(loss) = canada_losses.get(&person.member) {
                c.0[p].canada_losses = cents(*loss);
            }
        }
        if let Some(first) = c.0.first_mut() {
            first.us_losses.short = cents(us_short);
            first.us_losses.long = cents(us_long);
        }
        c
    }

    /// What each person of `from` carries, in the order of `to`'s people;
    /// nothing for a person `from` does not have.
    pub fn reordered(&self, from: &Household, to: &Household) -> Self {
        let accounts = to.people.len() * Kind::ALL.len();
        Self(
            to.people
                .iter()
                .map(|p| match from.index_of(p.member) {
                    Some(i) if i < self.0.len() => self.0[i].clone(),
                    _ => carry_none(accounts),
                })
                .collect(),
        )
    }

    fn translate_canada(&mut self, rate: Decimal, inverse: bool) -> Result<(), EngineError> {
        if rate <= Decimal::ZERO {
            return Err(EngineError::Currency);
        }
        for c in &mut self.0 {
            for x in c.minimum.iter_mut().chain(&mut c.gifts).chain([
                &mut c.rrsp_room,
                &mut c.owing,
                &mut c.canada_losses,
            ]) {
                *x = figures::translate_cents(*x, rate, inverse).ok_or(EngineError::Currency)?;
            }
        }
        Ok(())
    }

    /// The carries in the engine's unit, US cents at `usd_per_cad`.
    pub fn in_us_cents(&self, usd_per_cad: Decimal) -> Result<Vec<Carry>, EngineError> {
        let mut converted = self.clone();
        converted.translate_canada(usd_per_cad, false)?;
        Ok(converted.0)
    }

    /// Carries the engine returned in US cents, Canada's parts back in
    /// Canadian cents.
    pub fn from_us_cents(carries: Vec<Carry>, usd_per_cad: Decimal) -> Result<Self, EngineError> {
        let mut converted = Self(carries);
        converted.translate_canada(usd_per_cad, true)?;
        Ok(converted)
    }

    /// Each person's Canadian net capital loss carried, in Canadian dollars.
    pub fn canada_losses(&self, household: &Household) -> BTreeMap<MemberId, Decimal> {
        household
            .people
            .iter()
            .zip(&self.0)
            .map(|(p, c)| (p.member, dollars(c.canada_losses)))
            .collect()
    }

    /// The household's US capital losses carried, short and long, in dollars.
    pub fn us_losses(&self) -> (Decimal, Decimal) {
        self.0
            .iter()
            .fold((Decimal::ZERO, Decimal::ZERO), |(s, l), c| {
                (
                    s + dollars(c.us_losses.short),
                    l + dollars(c.us_losses.long),
                )
            })
    }
}

/// The kinds of account each person is given, in the order of their places.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Ordinary,
    Rrsp,
    /// Income only the US reads: Canada shelters a TFSA, the US does not.
    Tfsa,
    Ira,
    Elective,
    Governmental,
    /// Income only Canada reads: the US shelters an HSA, Canada does not.
    Hsa,
}

impl Kind {
    pub const ALL: [Kind; 7] = [
        Kind::Ordinary,
        Kind::Rrsp,
        Kind::Tfsa,
        Kind::Ira,
        Kind::Elective,
        Kind::Governmental,
        Kind::Hsa,
    ];

    fn wrapper(self) -> Wrapper {
        match self {
            Kind::Ordinary => Wrapper::Ordinary,
            Kind::Rrsp => Wrapper::Rrsp,
            Kind::Tfsa => Wrapper::Tfsa,
            Kind::Ira => Wrapper::Ira,
            Kind::Elective => Wrapper::Elective,
            Kind::Governmental => Wrapper::Governmental,
            Kind::Hsa => Wrapper::Hsa,
        }
    }

    fn account(self, person: usize) -> usize {
        person * Kind::ALL.len() + Kind::ALL.iter().position(|k| *k == self).unwrap_or(0)
    }
}

/// What the US shelters: its own plans, an RRSP under Rev. Proc. 2014-55,
/// a 529 plan and an HSA; not a TFSA.
pub const US_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: false,
    ira: true,
    plan529: true,
    hsa: true,
    elective: true,
    governmental: true,
};

/// What Canada shelters: its own plans, and a US plan under the treaty's
/// Art. XVIII(7); not a 529 plan or an HSA.
pub const CANADA_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: true,
    ira: true,
    plan529: false,
    hsa: false,
    elective: true,
    governmental: true,
};

/// How a facet enters the engine.
enum Reads {
    /// A payment from outside or from a holding, read by each country that
    /// reads it.
    Income(Item),
    /// A withdrawal from a plan of this kind.
    Withdrawn(Kind),
    /// Net §988 investment income, separate from capital gains and losses.
    CurrencyInvestment,
    /// US short-term gain or loss. Canada has no holding-period distinction.
    ShortTerm,
    /// A gain or loss in the country's own record.
    Gain,
    /// A gift of securities.
    Given,
    /// Neither country taxes it, or the engine has no reading of it.
    Nothing,
}

/// Split the signed net into the two nonnegative fields the engine reads.
fn short_term(net: Decimal) -> Result<(u64, u64), EngineError> {
    if net.abs() > dollars(1 << 50) {
        return Err(EngineError::ShortTerm);
    }
    let net = signed_cents(net);
    Ok((net.max(0) as u64, (-net).max(0) as u64))
}

/// The engine's reading of each facet a run records.
fn reads(f: TaxFacet) -> Reads {
    use Reads::*;
    match f {
        TaxFacet::EmploymentSalary => Income(Item::Wages(false, false)),
        // No self-employment in the engine: read as wages (spec gap).
        TaxFacet::SelfEmploymentNet => Income(Item::Wages(false, false)),
        TaxFacet::OrdinaryInterest | TaxFacet::OIDAccrual => Income(Item::Interest(false)),
        TaxFacet::QualifiedDividendUS => Income(Item::Dividends(true, false, true)),
        TaxFacet::OrdinaryDividendUS => Income(Item::Dividends(true, false, false)),
        // A third country's dividends reach the household through a US
        // fund: a US payer's (no third-country credit; spec gap).
        TaxFacet::ForeignDividendQualified => Income(Item::Dividends(true, false, true)),
        TaxFacet::ForeignDividendWithheld => Income(Item::Dividends(true, false, false)),
        // A Canadian corporation's dividend is qualified for the US under
        // §1(h)(11)(C)(i)(II), the treaty being comprehensive.
        TaxFacet::EligibleDividendCanadian => Income(Item::Dividends(false, true, true)),
        TaxFacet::NonEligibleDividendCA => Income(Item::Dividends(false, false, true)),
        // Canada reads a US fund's capital gain distribution as foreign
        // income; the US as a long-term gain.
        TaxFacet::CapitalGainDistributionUS => Income(Item::Dividends(true, false, false)),
        TaxFacet::TfsaGrowth => Income(Item::Interest(false)),
        TaxFacet::UcrpPension | TaxFacet::Plan457bDistribution => Withdrawn(Kind::Governmental),
        TaxFacet::Plan401kDistribution | TaxFacet::NonQualifiedAnnuityPayout => {
            Withdrawn(Kind::Elective)
        }
        TaxFacet::TraditionalIraDistribution => Withdrawn(Kind::Ira),
        TaxFacet::RrspDistribution => Withdrawn(Kind::Rrsp),
        TaxFacet::LTCG
        | TaxFacet::RealizedLTCGUS
        | TaxFacet::RealizedGainCA
        | TaxFacet::DeemedDispositionGain
        | TaxFacet::PrincipalResidenceGainUS
        | TaxFacet::CurrencyCapitalGainCA => Gain,
        TaxFacet::CurrencyInvestmentGainUS => CurrencyInvestment,
        TaxFacet::STCG | TaxFacet::RealizedSTCGUS => ShortTerm,
        TaxFacet::CharitableContribution => Given,
        TaxFacet::RothIraDistribution
        | TaxFacet::HsaDistribution
        | TaxFacet::TaxFree
        | TaxFacet::ROCDistribution
        | TaxFacet::ForeignWithholdingPaid
        | TaxFacet::InvestmentIncomeUS(_)
        | TaxFacet::InvestmentIncomeCA(_) => Nothing,
    }
}

/// Every facet a tally can name, for reading the tallies back.
fn facets() -> Vec<TaxFacet> {
    use TaxFacet::*;
    vec![
        OrdinaryInterest,
        QualifiedDividendUS,
        EligibleDividendCanadian,
        NonEligibleDividendCA,
        ForeignDividendWithheld,
        ForeignDividendQualified,
        ForeignWithholdingPaid,
        SelfEmploymentNet,
        EmploymentSalary,
        UcrpPension,
        Plan457bDistribution,
        RothIraDistribution,
        RrspDistribution,
        TraditionalIraDistribution,
        Plan401kDistribution,
        NonQualifiedAnnuityPayout,
        HsaDistribution,
        TfsaGrowth,
        LTCG,
        STCG,
        DeemedDispositionGain,
        PrincipalResidenceGainUS,
        ROCDistribution,
        OIDAccrual,
        TaxFree,
        CharitableContribution,
        RealizedLTCGUS,
        RealizedSTCGUS,
        RealizedGainCA,
        OrdinaryDividendUS,
        CapitalGainDistributionUS,
        CurrencyCapitalGainCA,
        CurrencyInvestmentGainUS,
    ]
}

/// A member's tally of one facet on a return, in the return's currency.
fn tally<C: domain::currency::CurrencyTag>(
    r: Option<&AnnualReturn<C>>,
    member: MemberId,
    facet: TaxFacet,
) -> Decimal {
    r.map(|r| r.line(facet_key(member, facet).as_str()).amount())
        .unwrap_or(Decimal::ZERO)
}

fn date(d: Date) -> taxes::Date {
    taxes::Date {
        year: d.year().max(0) as u128,
        month: d.month() as u128,
        day: d.day() as u128,
    }
}

fn push_payment(
    paid: &mut Vec<Payment>,
    person: usize,
    date: taxes::Date,
    kind: Kind,
    amount: u128,
    flow: Flow,
) {
    if amount > 0 {
        paid.push(Payment {
            person,
            date,
            account: kind.account(person),
            amount,
            flow,
        });
    }
}

fn push_income(
    paid: &mut Vec<Payment>,
    p: usize,
    date: taxes::Date,
    item: Item,
    us: Decimal,
    ca_usd: Decimal,
) {
    let (u, c) = (cents(us), cents(ca_usd));
    let both = u.min(c);
    push_payment(
        paid,
        p,
        date,
        Kind::Ordinary,
        both,
        Flow::Income(item, None),
    );
    push_payment(paid, p, date, Kind::Tfsa, u - both, Flow::Earned(item));
    push_payment(paid, p, date, Kind::Hsa, c - both, Flow::Earned(item));
}

/// What the engine is given for one year.
pub struct Year<'a> {
    pub year: i32,
    /// The US return, with every member's tally.
    pub us: &'a AnnualReturn<USD>,
    /// Each member's Canadian return, with their tally.
    pub ca: &'a BTreeMap<MemberId, AnnualReturn<CAD>>,
    /// Whether the household elects to file jointly in the US this year, and
    /// did the year before.
    pub joint: bool,
    pub joint_before: bool,
    pub usd_per_cad: Decimal,
    pub indices: TableIndices,
}

/// The engine's input for a year: each member's payments and gains from the
/// returns' tallies, the household's facts, and what each carries in (in the
/// engine's unit, [`Carried::in_us_cents`]).
pub fn input(
    household: &Household,
    y: &Year<'_>,
    carried: Vec<Carry>,
) -> Result<Input, EngineError> {
    // Everyone the returns tally must be one of the household's people, whose
    // dates of birth it gives; anyone else would go unassessed.
    for member in tallied_members(y.us)
        .into_iter()
        .chain(y.ca.keys().copied())
    {
        if household.index_of(member).is_none() {
            return Err(EngineError::NoDateOfBirth(member));
        }
    }
    let (us_figures, canada_rates) = figures::figures(y.year, y.indices, y.usd_per_cad)?;
    let year_end = taxes::Date {
        year: y.year.max(0) as u128,
        month: 12,
        day: 31,
    };
    let mut paid = Vec::new();
    let mut people = Vec::new();
    for (p, person) in household.people.iter().enumerate() {
        let ca = y.ca.get(&person.member);
        let mut us_gains = Vec::new();
        let mut short = Decimal::ZERO;
        let mut us_currency_gain = 0;
        let mut us_currency_loss = 0;
        let mut canada_gains = Vec::new();
        let pay = |paid: &mut Vec<Payment>, kind, amount, flow| {
            push_payment(paid, p, year_end, kind, amount, flow);
        };
        for facet in facets() {
            let us = tally(Some(y.us), person.member, facet);
            let ca_usd = tally(ca, person.member, facet) * y.usd_per_cad;
            if facet == TaxFacet::CapitalGainDistributionUS {
                // The US reads a US fund's capital gain distribution as a
                // long-term gain, Canada as foreign income (an account only
                // Canada reads).
                let gain = signed_cents(us);
                if gain != 0 {
                    us_gains.push(Realized {
                        date: year_end,
                        account: Kind::Ordinary.account(p),
                        gain,
                    });
                }
                pay(
                    &mut paid,
                    Kind::Hsa,
                    cents(ca_usd),
                    Flow::Earned(Item::Dividends(true, false, false)),
                );
                continue;
            }
            match reads(facet) {
                Reads::Income(item) => push_income(&mut paid, p, year_end, item, us, ca_usd),
                Reads::Withdrawn(kind) => {
                    let amount = cents(us).max(cents(ca_usd));
                    pay(&mut paid, kind, amount, Flow::Withdrawn(amount));
                }
                Reads::ShortTerm => {
                    short = short.checked_add(us).ok_or(EngineError::ShortTerm)?;
                    let gain = signed_cents(ca_usd);
                    if gain != 0 {
                        canada_gains.push(Realized {
                            date: year_end,
                            account: Kind::Ordinary.account(p),
                            gain,
                        });
                    }
                }
                Reads::CurrencyInvestment => {
                    // Only investment-purpose CAD custody enters this facet.
                    // §988(e)'s personal exclusion never applies to this net.
                    if us.abs() > dollars(1 << 50) {
                        return Err(EngineError::Currency);
                    }
                    let net = taxes::currency::us_recognized(false, signed_cents(us));
                    us_currency_gain = net.max(0) as u64;
                    us_currency_loss = (-net).max(0) as u64;
                }
                Reads::Gain => {
                    let account = Kind::Ordinary.account(p);
                    for (gains, amount) in [(&mut us_gains, us), (&mut canada_gains, ca_usd)] {
                        let gain = signed_cents(amount);
                        if gain != 0 {
                            gains.push(Realized {
                                date: year_end,
                                account,
                                gain,
                            });
                        }
                    }
                }
                Reads::Given => {
                    let amount = cents(us).max(cents(ca_usd));
                    pay(
                        &mut paid,
                        Kind::Ordinary,
                        amount,
                        Flow::Given(Gift::Securities(0)),
                    );
                }
                Reads::Nothing => {}
            }
        }
        let (us_short_gain, us_short_loss) = short_term(short)?;
        let carry = carried
            .get(p)
            .cloned()
            .unwrap_or_else(|| carry_none(household.people.len() * Kind::ALL.len()));
        let mut engine_person = engine_person(household, p, y.year, carry);
        engine_person.us_gains = us_gains;
        engine_person.us_short_gain = us_short_gain;
        engine_person.us_short_loss = us_short_loss;
        engine_person.us_currency_gain = us_currency_gain;
        engine_person.us_currency_loss = us_currency_loss;
        engine_person.canada_gains = canada_gains;
        people.push(engine_person);
    }
    Ok(Input {
        year: y.year.max(0) as u128,
        people,
        wrappers: wrappers(household),
        joint: y.joint,
        joint_before: y.joint_before,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates,
        paid,
    })
}

fn wrappers(household: &Household) -> Vec<Wrapper> {
    household
        .people
        .iter()
        .flat_map(|_| Kind::ALL.map(Kind::wrapper))
        .collect()
}

fn engine_person(household: &Household, p: usize, year: i32, carried: Carry) -> EnginePerson {
    let person = &household.people[p];
    let spouse = household
        .spouse_of(p)
        .filter(|&s| !household.dead_before(s, year) && !household.dead_before(p, year));
    let view = |taxes: bool| Legal { taxes, spouse };
    EnginePerson {
        facts: Facts {
            member: household.alive_at_end(p, year),
            spouse,
            status: Status {
                us_citizen: person.us_citizen,
                resident_in_canada: person.resident_in_canada,
                elects_out_of_rollover: false,
                elects_us_residence: false,
                common_law: false,
            },
        },
        born: date(person.born),
        us_view: view(person.us_citizen),
        canada_view: view(person.resident_in_canada),
        us_gains: Vec::new(),
        us_short_gain: 0,
        us_short_loss: 0,
        us_currency_gain: 0,
        us_currency_loss: 0,
        canada_gains: Vec::new(),
        carried,
        withheld: 0,
        claim: GiftClaim {
            claimed_by: None,
            up_to: None,
        },
    }
}

/// A year's tax as the engine assesses it, in US dollars.
#[derive(Debug, Clone, PartialEq)]
pub struct Settled {
    /// Every US return's tax before its foreign tax credits.
    pub us_before_credits: Decimal,
    /// Every US return's tax, less what the year refunds of the year
    /// before's (a carryback of unused foreign tax).
    pub us: Decimal,
    /// Every Canadian return's tax before its foreign tax credit.
    pub canada_before_credits: Decimal,
    /// Every Canadian return's federal and BC tax, OAS recovery tax and CPP,
    /// CPP2 and EI.
    pub canada: Decimal,
    /// Each Canadian return's person and its federal and BC tax and OAS
    /// recovery tax before its foreign tax credit, in US cents.
    pub canada_uncredited: Vec<(usize, u128)>,
    /// What each person carries out, Canada's parts in Canadian cents.
    pub carried: Carried,
    /// The engine's whole assessment, in US cents.
    pub assessed: taxes::returns::Assessed,
}

/// Assess a year: build the input, run the proved engine, read its result.
pub fn assess(
    household: &Household,
    y: &Year<'_>,
    carried: &Carried,
) -> Result<Settled, EngineError> {
    assess_sales(household, y, carried, &[]).map(|r| r.0)
}

fn validate_sales(sales: &[Vec<Sale>], people: usize) -> Result<(), EngineError> {
    if sales.len() > people
        || sales
            .iter()
            .flatten()
            .try_fold(0u128, |n, s| {
                if s.loss_rule.highest_rate_ppm > 1_000_000 || s.paid_us.is_some() {
                    return None;
                }
                n.checked_add(s.us.unsigned_abs())?
                    .checked_add(s.canada.unsigned_abs())
                    .filter(|v| *v <= 1 << 50)
            })
            .is_none()
    {
        return Err(EngineError::SaleProjection);
    }
    Ok(())
}

fn assess_sales(
    household: &Household,
    y: &Year<'_>,
    carried: &Carried,
    sales: &[Vec<Sale>],
) -> Result<(Settled, Vec<Sources>), EngineError> {
    validate_sales(sales, household.people.len())?;
    let input = input(household, y, carried.in_us_cents(y.usd_per_cad)?)?;
    let (year, sources) = taxes::returns::sales::project(&input, sales);
    let assessed = settlement(&input, year);
    let carried = Carried::from_us_cents(assessed.carried.clone(), y.usd_per_cad)?;
    Ok((read_settlement(&input, assessed, carried), sources))
}

fn settlement(input: &Input, year: taxes::returns::Returns) -> taxes::returns::Assessed {
    use taxes::returns::{Assessed, canada_base, canada_owing, refund, us_base};
    let mut carried = year.carried.clone();
    for carry in &mut carried {
        carry.owing = 0;
    }
    for c in &year.canada {
        carried[c.person].owing = canada_owing(input, c);
    }
    Assessed {
        refund: refund(&year),
        us_base: us_base(&year),
        canada_base: canada_base(input, &year),
        carried,
        year,
    }
}

fn read_settlement(input: &Input, assessed: taxes::returns::Assessed, carried: Carried) -> Settled {
    let mut us = 0u128;
    let mut us_before = 0u128;
    for r in &assessed.year.us {
        us += taxes::us::owed_total(&r.owed);
        us_before += taxes::us::owed_total(&taxes::us::Owed {
            credit: 0,
            ..r.owed
        });
    }
    let mut canada = 0u128;
    let mut canada_before = 0u128;
    let mut canada_uncredited = Vec::new();
    for c in &assessed.year.canada {
        canada += c.federal + c.provincial + c.recovery + c.contributions;
        let uncredited = taxes::canada::Return {
            foreign_tax: 0,
            ..c.filed
        };
        let r = &input.canada_rates;
        let before = taxes::canada::federal(r, &uncredited)
            + taxes::canada::provincial(r, &uncredited)
            + c.recovery;
        canada_uncredited.push((c.person, before));
        canada_before += before + c.contributions;
    }
    Settled {
        us_before_credits: dollars(us_before),
        us: dollars(us) - dollars(assessed.refund),
        canada_before_credits: dollars(canada_before),
        canada: dollars(canada),
        canada_uncredited,
        carried,
        assessed,
    }
}

/// A year of a household that holds everything in one person's name: the
/// shape of `sim::account_ledger`, which has no ownership between spouses.
/// Amounts are US dollars, Canada's in US dollars at `usd_per_cad`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OneName {
    pub year: i32,
    /// Whether the US return is a joint one (the other spouse has nothing).
    pub joint: bool,
    /// The holder's date of birth, and on a joint return the spouse's: the
    /// engine reads their ages at the end of `year`.
    pub born: Date,
    pub spouse_born: Option<Date>,
    pub wages: Decimal,
    /// A US fund's qualified dividends, and interest.
    pub dividends: Decimal,
    pub interest: Decimal,
    /// Signed US gains by holding period, and Canada's signed gain.
    pub us_short: Decimal,
    pub us_long: Decimal,
    pub canada_gain: Decimal,
    /// US capital losses carried in, short and long; Canada's net capital
    /// loss carried in, at the inclusion rate.
    pub us_losses: (Decimal, Decimal),
    pub canada_losses: Decimal,
    pub usd_per_cad: Decimal,
}

/// What [`one_name`] assesses: the household's tax in both countries, and
/// what it carries out, in the same units.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OneNameYear {
    pub tax: Decimal,
    pub us_losses: (Decimal, Decimal),
    pub canada_losses: Decimal,
}

/// The proved engine's year for [`OneName`].
pub fn one_name(x: &OneName) -> Result<OneNameYear, EngineError> {
    Ok(assess_one_name(&one_name_input(x)?))
}

/// The year's assessment and the tax without gains or capital loss carryovers.
/// Both returns use the same income, filing facts and tax figures.
pub fn one_name_with_baseline(x: &OneName) -> Result<(OneNameYear, Decimal), EngineError> {
    one_name_with_sales(x, &[])
}

/// Same return with sale-level gain source information for the credit.
pub fn one_name_with_sales(
    x: &OneName,
    sales: &[Vec<Sale>],
) -> Result<(OneNameYear, Decimal), EngineError> {
    one_name_sales(one_name_input(x)?, sales)
}

/// Hypothetical disposition on the final death. Both assessments here are
/// final returns, so neither includes Canadian alternative minimum tax.
pub fn one_name_at_death(
    x: &OneName,
    sales: &[Vec<Sale>],
) -> Result<(OneNameYear, Decimal), EngineError> {
    let mut input = one_name_input(x)?;
    for person in &mut input.people {
        person.facts.member = false;
    }
    one_name_sales(input, sales)
}

fn one_name_sales(
    mut input: Input,
    sales: &[Vec<Sale>],
) -> Result<(OneNameYear, Decimal), EngineError> {
    validate_sales(sales, input.people.len())?;
    let (r, _) = taxes::returns::sales::project(&input, sales);
    let with_gains = read_one_name(&r, taxes::returns::refund(&r), &r.carried);
    if clear_capital(&mut input.people[0]) || sales.iter().any(|rows| !rows.is_empty()) {
        Ok((with_gains, assess_one_name(&input).tax))
    } else {
        Ok((with_gains, with_gains.tax))
    }
}

fn clear_capital(person: &mut EnginePerson) -> bool {
    let no_us_losses = taxes::us::Losses { short: 0, long: 0 };
    let had_capital = !person.us_gains.is_empty()
        || !person.canada_gains.is_empty()
        || person.us_short_gain != 0
        || person.us_short_loss != 0
        || person.carried.us_losses != no_us_losses
        || person.carried.canada_losses != 0;
    person.us_gains.clear();
    person.canada_gains.clear();
    person.us_short_gain = 0;
    person.us_short_loss = 0;
    person.carried.us_losses = no_us_losses;
    person.carried.canada_losses = 0;
    had_capital
}

fn one_name_input(x: &OneName) -> Result<Input, EngineError> {
    let spouse_born = match (x.joint, x.spouse_born) {
        (true, None) => return Err(EngineError::NoSpouseDateOfBirth),
        (_, b) => b.unwrap_or(x.born),
    };
    let (us_figures, canada_rates) = figures::figures(x.year, TableIndices::BASE, x.usd_per_cad)?;
    let end = taxes::Date {
        year: x.year.max(0) as u128,
        month: 12,
        day: 31,
    };
    let mut paid = Vec::new();
    for (amount, item) in [
        (x.wages, Item::Wages(false, false)),
        (x.dividends, Item::Dividends(true, false, true)),
        (x.interest, Item::Interest(false)),
    ] {
        let amount = cents(amount);
        if amount > 0 {
            paid.push(Payment {
                person: 0,
                date: end,
                account: Kind::Ordinary.account(0),
                amount,
                flow: Flow::Income(item, None),
            });
        }
    }
    let gains = |g: Decimal| {
        let gain = signed_cents(g);
        if gain == 0 {
            vec![]
        } else {
            vec![Realized {
                date: end,
                account: Kind::Ordinary.account(0),
                gain,
            }]
        }
    };
    let mut carried = capital_loss_carry();
    carried.us_losses.short = cents(x.us_losses.0);
    carried.us_losses.long = cents(x.us_losses.1);
    carried.canada_losses = cents(x.canada_losses);
    let short = short_term(x.us_short)?;
    let person = |p: usize, us_gains, canada_gains, carried| {
        let spouse = x.joint.then_some(1 - p);
        EnginePerson {
            facts: Facts {
                member: true,
                spouse,
                status: Status {
                    us_citizen: true,
                    resident_in_canada: true,
                    elects_out_of_rollover: false,
                    elects_us_residence: false,
                    common_law: false,
                },
            },
            born: date(if p == 0 { x.born } else { spouse_born }),
            us_view: Legal {
                taxes: true,
                spouse,
            },
            canada_view: Legal {
                taxes: true,
                spouse,
            },
            us_gains,
            us_short_gain: if p == 0 { short.0 } else { 0 },
            us_short_loss: if p == 0 { short.1 } else { 0 },
            us_currency_gain: 0,
            us_currency_loss: 0,
            canada_gains,
            carried,
            withheld: 0,
            claim: GiftClaim {
                claimed_by: None,
                up_to: None,
            },
        }
    };
    let mut everyone = Vec::with_capacity(if x.joint { 2 } else { 1 });
    everyone.push(person(0, gains(x.us_long), gains(x.canada_gain), carried));
    if x.joint {
        everyone.push(person(1, vec![], vec![], capital_loss_carry()));
    }
    Ok(Input {
        year: end.year,
        people: everyone,
        // The engine reads an account past the wrapper list as ordinary.
        wrappers: Vec::new(),
        joint: x.joint,
        joint_before: x.joint,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates,
        paid,
    })
}

fn assess_one_name(input: &Input) -> OneNameYear {
    // The full assessment also copies the carry and updates instalments.
    let (returns, _) = taxes::returns::sales::project(input, &[]);
    read_one_name(&returns, taxes::returns::refund(&returns), &returns.carried)
}

fn read_one_name(
    returns: &taxes::returns::Returns,
    refund: u128,
    carried: &[Carry],
) -> OneNameYear {
    let (us, canada) = taxes_due(returns);
    let mut out = OneNameYear {
        tax: dollars(us + canada) - dollars(refund),
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada_losses: dollars(carried[0].canada_losses),
    };
    for c in carried {
        out.us_losses.0 += dollars(c.us_losses.short);
        out.us_losses.1 += dollars(c.us_losses.long);
    }
    out
}

fn taxes_due(returns: &taxes::returns::Returns) -> (u128, u128) {
    let mut us = 0u128;
    for r in &returns.us {
        us += taxes::us::owed_total(&r.owed);
    }
    let mut canada = 0u128;
    for c in &returns.canada {
        canada += c.federal + c.provincial + c.recovery + c.contributions;
    }
    (us, canada)
}

fn capital_loss_carry() -> Carry {
    // The ledger carries only capital losses. An empty history and a history
    // of zeros contribute the same amount to this year's tax and refund.
    let unused_tax = || taxes::us::Carried {
        left: Vec::new(),
        room: 0,
    };
    let per_source = || taxes::PerSource {
        us: unused_tax(),
        canada: unused_tax(),
        resourced: unused_tax(),
    };
    Carry {
        foreign: taxes::us::PerCategory {
            passive: per_source(),
            general: per_source(),
        },
        investment: Vec::new(),
        minimum: Vec::new(),
        rrsp_room: 0,
        sponsor_wages: 0,
        owing: 0,
        us_losses: taxes::us::Losses { short: 0, long: 0 },
        canada_losses: 0,
        gifts: Vec::new(),
    }
}

/// A year's returns as a run would record them: each `(member, facet,
/// dollars)` an `IncomeObserved` in US dollars on June 30 of `year`, wages
/// carrying CPP and EI, folded by the return projection at the pinned rate
/// into the US return and each member's Canadian return. For invented test
/// households.
pub fn returns_of(
    year: i32,
    entries: &[(MemberId, TaxFacet, Decimal)],
) -> (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>) {
    use cashflow::{
        CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet,
    };
    let mut us = crate::TaxReturnProjection::<USD>::new(crate::Jurisdiction::Us);
    let mut ca: BTreeMap<MemberId, crate::TaxReturnProjection<CAD>> = BTreeMap::new();
    for &(member, tax, amount) in entries {
        let event = CashflowEvent::IncomeObserved {
            id: "invented".into(),
            category: "invented".into(),
            member,
            amount: domain::currency::Currency::<USD>::new(amount),
            at: Date::from_ymd(year, 6, 30).expect("a day"),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax,
                social_insurance: if tax == TaxFacet::EmploymentSalary {
                    SocialInsuranceFacet::CaCppEiEmployee
                } else {
                    SocialInsuranceFacet::None
                },
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        us.observe(&event);
        ca.entry(member)
            .or_insert_with(|| {
                crate::TaxReturnProjection::<CAD>::new_for_member(crate::Jurisdiction::Ca, member)
            })
            .observe(&event);
    }
    let y = crate::TaxYear(year);
    (
        us.return_for_year(y),
        ca.into_iter()
            .map(|(m, p)| (m, p.return_for_year(y)))
            .collect(),
    )
}

/// For an invented return written line by line: tally each form line as
/// `member`'s, under the facet that line carries (wages, interest, US
/// dividends, plan withdrawals, gains). A test that builds a return by its
/// lines rather than from events gives it to the engine this way.
pub fn tally_form_lines<C: domain::currency::CurrencyTag>(
    r: &mut AnnualReturn<C>,
    member: MemberId,
) {
    use crate::lines::*;
    let facet = |line: &str| -> Option<TaxFacet> {
        Some(match line {
            US_1040_LINE_1A | CA_T1_LINE_10100 => TaxFacet::EmploymentSalary,
            US_1040_SCH_C_NET_PROFIT | CA_T1_LINE_13500 => TaxFacet::SelfEmploymentNet,
            US_1040_LINE_2B | CA_T1_LINE_12100 => TaxFacet::OrdinaryInterest,
            US_1040_LINE_3A => TaxFacet::QualifiedDividendUS,
            US_1040_LINE_3B_DOMESTIC | US_1040_LINE_3B_FOREIGN | CA_T1_LINE_12100_FOREIGN => {
                TaxFacet::OrdinaryDividendUS
            }
            CA_T1_LINE_12000 => TaxFacet::EligibleDividendCanadian,
            CA_T1_LINE_12010 => TaxFacet::NonEligibleDividendCA,
            US_1040_LINE_4B => TaxFacet::TraditionalIraDistribution,
            US_1040_LINE_5B | CA_T1_LINE_11500 => TaxFacet::Plan401kDistribution,
            CA_T1_LINE_12900 => TaxFacet::RrspDistribution,
            US_1040_LINE_8Z_TFSA_GROWTH => TaxFacet::TfsaGrowth,
            US_1040_LINE_8Z_CURRENCY => TaxFacet::CurrencyInvestmentGainUS,
            US_1040_SCH_D_LONG_TERM => TaxFacet::RealizedLTCGUS,
            US_1040_SCH_D_SHORT_TERM => TaxFacet::RealizedSTCGUS,
            CA_T1_LINE_12700 => TaxFacet::RealizedGainCA,
            US_1040_SCH_A_CHARITABLE | CA_T1_LINE_34900 => TaxFacet::CharitableContribution,
            _ => return None,
        })
    };
    let lines: Vec<_> = r
        .form_lines()
        .filter_map(|(k, v)| facet(k.as_str()).map(|f| (f, v.amount())))
        .collect();
    for (f, amount) in lines {
        let slot = r
            .line_items
            .entry(facet_key(member, f))
            .or_insert_with(domain::currency::Currency::<C>::zero);
        *slot = domain::currency::Currency::<C>::new(slot.amount() + amount);
    }
}

#[cfg(test)]
mod one_name_tests {
    use super::*;

    #[test]
    fn published_tables_preserve_calendar_and_index_changes() {
        let base = figures::us_figures(2028, Decimal::ONE).unwrap();
        let expired = figures::us_figures(2029, Decimal::ONE).unwrap();
        let doubled = figures::us_figures(2028, Decimal::TWO).unwrap();
        let prior = figures::us_figures(2027, Decimal::ONE).unwrap();
        assert_eq!(base.senior, 600_000);
        assert_eq!(expired.senior, 0);
        assert_eq!(doubled.senior, base.senior);
        assert_eq!(
            doubled.basic_deduction.joint,
            2 * base.basic_deduction.joint
        );
        assert_eq!(prior.senior, base.senior);
        assert_eq!(prior.basic_deduction.joint, base.basic_deduction.joint);
    }

    fn full_assessment(x: &OneName) -> OneNameYear {
        let mut input = one_name_input(x).unwrap();
        input.wrappers = (0..input.people.len())
            .flat_map(|_| Kind::ALL.map(Kind::wrapper))
            .collect();
        for person in &mut input.people {
            let mut carry = carry_none(input.wrappers.len());
            carry.us_losses = person.carried.us_losses;
            carry.canada_losses = person.carried.canada_losses;
            person.carried = carry;
        }
        let assessed = settlement(&input, taxes::returns::sales::project(&input, &[]).0);
        read_one_name(&assessed.year, assessed.refund, &assessed.carried)
    }

    #[test]
    fn paired_returns_match_the_full_assessment() {
        let date = |year| Date::from_ymd(year, 7, 1).unwrap();
        let amount = Decimal::from;
        let x = OneName {
            year: 2028,
            joint: true,
            born: date(1962),
            spouse_born: Some(date(1963)),
            wages: amount(148_000),
            dividends: amount(11_500),
            interest: amount(4_201),
            us_short: amount(-8_950),
            us_long: amount(366_400),
            canada_gain: amount(358_910),
            us_losses: (amount(17_400), amount(9_955)),
            canada_losses: amount(15_210),
            usd_per_cad: Decimal::new(72_550_917, 8),
        };
        let without_gains = |x| OneName {
            us_short: Decimal::ZERO,
            us_long: Decimal::ZERO,
            canada_gain: Decimal::ZERO,
            us_losses: (Decimal::ZERO, Decimal::ZERO),
            canada_losses: Decimal::ZERO,
            ..x
        };
        let baseline = without_gains(x);
        let out_of_bounds = dollars((1 << 50) + 1);
        let bytes = |y: OneNameYear| {
            [y.tax, y.us_losses.0, y.us_losses.1, y.canada_losses].map(|d| d.serialize())
        };
        for x in [
            x,
            baseline,
            OneName {
                us_short: Decimal::new(-4, 3),
                us_long: Decimal::new(4, 3),
                canada_gain: Decimal::new(-4, 3),
                us_losses: (Decimal::new(4, 3), Decimal::new(-4, 3)),
                canada_losses: Decimal::new(4, 3),
                ..baseline
            },
            OneName {
                us_short: Decimal::new(-6, 3),
                ..baseline
            },
            OneName {
                born: date(1984),
                spouse_born: Some(date(1985)),
                ..x
            },
            OneName {
                us_short: out_of_bounds,
                ..baseline
            },
            OneName {
                wages: Decimal::ZERO,
                dividends: Decimal::ZERO,
                interest: Decimal::ZERO,
                us_long: amount(-32_700),
                canada_gain: amount(-32_900),
                ..baseline
            },
            OneName { year: 2026, ..x },
            OneName { year: 2027, ..x },
            OneName { year: 2029, ..x },
            OneName {
                usd_per_cad: Decimal::new(89, 2),
                ..x
            },
            OneName {
                joint: false,
                spouse_born: None,
                ..x
            },
            x,
        ] {
            if x.us_short == out_of_bounds {
                assert!(matches!(
                    one_name_with_baseline(&x),
                    Err(EngineError::ShortTerm)
                ));
                continue;
            }
            let (with_gains, baseline_tax) = one_name_with_baseline(&x).unwrap();
            assert_eq!(bytes(with_gains), bytes(full_assessment(&x)), "{x:?}");
            assert_eq!(
                baseline_tax.serialize(),
                full_assessment(&without_gains(x)).tax.serialize(),
                "{x:?}"
            );
        }
    }
}

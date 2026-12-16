//! Dated inputs for the paired USD/CAD annual assembler. A cashflow receipt
//! knows its own currency and conversion quote. The year's tax-credit quotes
//! and the actual cash payment quote are supplied separately.

use super::*;
use cashflow::{CashflowEvent, CurrencyFacet, PathDependenceFacet, SocialInsuranceFacet};
use domain::currency::Currency;
use rust_decimal::{RoundingStrategy, prelude::ToPrimitive};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use taxes::currency::Quote;
use taxes::returns::{Assessed, CanadaAmounts, CreditQuotes};

// Below the annual proof's aggregate income and signed-gain bounds. Check
// absolute values before summing so cancellation cannot hide large inputs.
const LIMIT: u128 = 1 << 50;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rate {
    pub numerator: u32,
    pub denominator: u32,
}

impl Rate {
    fn checked(self) -> Result<Quote, EngineError> {
        if self.numerator == 0 || self.denominator == 0 {
            return Err(EngineError::Currency);
        }
        Ok(Quote {
            numerator: self.numerator,
            denominator: self.denominator,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaxDates {
    pub us: Date,
    pub canada: Date,
    pub elects_payment_rate: bool,
}

/// One payment per jurisdiction and person. The spot map gives USD per CAD;
/// for Canada's credit its exact inverse is used at the US payment date.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaxEvidence {
    pub dates: BTreeMap<MemberId, TaxDates>,
    pub spot_usd_per_cad: BTreeMap<Date, Rate>,
    pub average_usd_per_cad: Option<Rate>,
}

impl TaxEvidence {
    fn spot(&self, at: Date) -> Result<Quote, EngineError> {
        self.spot_usd_per_cad
            .get(&at)
            .ok_or_else(|| unsupported(format!("missing tax-payment quote on {at:?}")))?
            .checked()
    }

    fn credits(&self, year: i32, member: MemberId) -> Result<CreditQuotes, EngineError> {
        let d = self
            .dates
            .get(&member)
            .ok_or_else(|| unsupported(format!("missing tax-payment dates for {member}")))?;
        let us_spot = self.spot(d.us)?;
        let cad_to_usd = if !d.elects_payment_rate && (year..=year + 2).contains(&d.canada.year()) {
            self.average_usd_per_cad
                .ok_or_else(|| unsupported("missing annual USD-per-CAD average"))?
                .checked()?
        } else {
            self.spot(d.canada)?
        };
        if cad_to_usd.numerator > cad_to_usd.denominator
            || u64::from(us_spot.denominator) > 2 * u64::from(us_spot.numerator)
        {
            return Err(unsupported(
                "credit quote outside the supported conversion bounds",
            ));
        }
        Ok(CreditQuotes {
            usd_to_cad: Quote {
                numerator: us_spot.denominator,
                denominator: us_spot.numerator,
            },
            cad_to_usd,
        })
    }

    /// The simulator can fund both bills on one turn. Refuse mismatched dates
    /// or a quote inconsistent with the recorded settlement valuation.
    pub fn settlement_quote(&self, date: Date, actual_rate: Decimal) -> Result<Rate, EngineError> {
        if self
            .dates
            .values()
            .any(|d| d.us != date || d.canada != date)
        {
            return Err(unsupported(
                "both modeled taxes require the actual settlement date",
            ));
        }
        let q = self.spot(date)?;
        if Decimal::from(q.numerator) / Decimal::from(q.denominator) != actual_rate {
            return Err(unsupported(
                "tax-payment quote differs from the settlement valuation",
            ));
        }
        Ok(Rate {
            numerator: q.numerator,
            denominator: q.denominator,
        })
    }
}

/// The cashflow ledger's occurrence-dated fact after its original purchasing
/// power adjustment. Opening aggregates do not have transaction dates.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    pub event: CashflowEvent,
    pub usd_per_cad: Option<Decimal>,
}

pub struct Year<'a, Credits = &'a TaxEvidence> {
    pub year: i32,
    pub joint: bool,
    pub joint_before: bool,
    pub indices: TableIndices,
    pub observations: &'a [Observation],
    pub tax: Credits,
}

#[derive(Debug, Clone, PartialEq)]
pub struct NativeSettlement {
    /// Per-person source classification before loss limitations. The aggregate
    /// gain tag in the annual income records cannot represent a mixed year.
    pub sources: Vec<Sources>,
    pub us_before_credits: Currency<USD>,
    /// US liabilities after credits. A prior-year refund is in `assessed`.
    pub us_due: Currency<USD>,
    pub canada_before_credits: Currency<CAD>,
    pub canada_due: Currency<CAD>,
    pub carried: Carried,
    pub assessed: Assessed,
}

impl NativeSettlement {
    /// Value a modeled CAD bill using the full payment spot. Only tax-credit
    /// arithmetic uses the engine's bounded rational quote.
    pub fn canada_funding_at_spot(
        &self,
        spot: Decimal,
    ) -> Result<(Currency<USD>, Currency<USD>), EngineError> {
        if self.assessed.refund > 0 {
            return Err(compatibility(
                "foreign tax carryback requires a separate refund cash receipt",
            ));
        }
        let convert = |amount: Currency<CAD>| -> Result<Currency<USD>, EngineError> {
            let cents = u128::try_from(amount_cents(amount.amount())?)
                .map_err(|_| EngineError::Currency)?;
            let converted = figures::translate_cents(cents, spot, false)
                .filter(|value| *value <= LIMIT)
                .ok_or(EngineError::Currency)?;
            Ok(Currency::new(dollars(converted)))
        };
        Ok((
            convert(self.canada_before_credits)?,
            convert(self.canada_due)?,
        ))
    }

    /// Canadian amounts before and after credits, valued at the single
    /// modeled settlement quote. Carryback refunds need their own cash date.
    pub fn canada_funding(
        &self,
        quote: Rate,
    ) -> Result<(Currency<USD>, Currency<USD>), EngineError> {
        if self.assessed.refund > 0 {
            return Err(unsupported(
                "foreign tax carryback requires a separate refund cash receipt",
            ));
        }
        Ok((
            Self::at_payment_quote(self.canada_before_credits, quote)?,
            Self::at_payment_quote(self.canada_due, quote)?,
        ))
    }

    /// Value a Canadian bill in the USD payment ledger at the cash quote.
    pub fn at_payment_quote(
        amount: Currency<CAD>,
        rate: Rate,
    ) -> Result<Currency<USD>, EngineError> {
        let cents =
            u128::try_from(amount_cents(amount.amount())?).map_err(|_| EngineError::Currency)?;
        let q = rate.checked()?;
        let converted = taxes::currency::convert_wide(cents, q.numerator, q.denominator)
            .filter(|value| *value <= LIMIT)
            .ok_or(EngineError::Currency)?;
        Ok(Currency::new(dollars(converted)))
    }
}

fn unsupported(reason: impl Into<String>) -> EngineError {
    EngineError::Native(reason.into())
}

fn compatibility(reason: impl Into<String>) -> EngineError {
    EngineError::NativeCompatibility(reason.into())
}

fn amount_cents(amount: Decimal) -> Result<i128, EngineError> {
    amount
        .checked_mul(Decimal::ONE_HUNDRED)
        .and_then(|amount| {
            amount
                .round_dp_with_strategy(0, RoundingStrategy::MidpointAwayFromZero)
                .to_i128()
        })
        .filter(|amount| amount.unsigned_abs() <= LIMIT)
        .ok_or_else(|| unsupported("amount exceeds the supported annual engine bound"))
}

#[derive(Default)]
struct GainTotals {
    us_short: i128,
    us_cash: i128,
    ca_cash: i128,
}

struct Rows<'a> {
    paid: Vec<Payment>,
    ca_amounts: Vec<CanadaAmounts>,
    input: &'a mut Input,
    gains: Vec<GainTotals>,
    volume: u128,
}

impl Rows<'_> {
    fn track(&mut self, us: u128, ca: u128) -> Result<(), EngineError> {
        self.volume += us + ca;
        if self.volume > LIMIT {
            return Err(unsupported(
                "income, gains and carryovers exceed the annual engine bound",
            ));
        }
        Ok(())
    }

    fn pay(&mut self, p: usize, at: Date, kind: Kind, us: u128, ca: u128, flow: Flow) {
        self.paid.push(Payment {
            person: p,
            date: date(at),
            account: kind.account(p),
            amount: us,
            flow,
        });
        self.ca_amounts.push(CanadaAmounts {
            amount: ca,
            deferral_or_account_value: 0,
        });
    }

    fn realized(&mut self, p: usize, at: Date, gain: i128, us: bool) {
        let person = &mut self.input.people[p];
        let gains = if us {
            &mut person.us_gains
        } else {
            &mut person.canada_gains
        };
        gains.push(Realized {
            date: date(at),
            account: Kind::Ordinary.account(p),
            gain,
        });
    }

    fn read(
        &mut self,
        household: &Household,
        observation: &Observation,
    ) -> Result<(), EngineError> {
        if let CashflowEvent::TaxYearOpening {
            income,
            tax_paid_usd,
            tax_paid_cad,
            ..
        } = &observation.event
            && income.is_empty()
            && tax_paid_usd.amount().is_zero()
            && tax_paid_cad
                .values()
                .all(|amount| amount.amount().is_zero())
        {
            return Ok(());
        }
        let CashflowEvent::IncomeObserved {
            member,
            amount,
            at,
            facets,
            ..
        } = &observation.event
        else {
            return Err(compatibility(
                "opening aggregates require transaction dates and tax-payment evidence",
            ));
        };
        if at.year() != self.input.year as i32 {
            return Err(unsupported("observation belongs to another tax year"));
        }
        if facets.path_dependence != PathDependenceFacet::Nominal {
            return Err(unsupported("native returns require nominal observations"));
        }
        let p = household
            .index_of(*member)
            .ok_or(EngineError::NoDateOfBirth(*member))?;
        if *at < household.people[p].born || household.people[p].died.is_some_and(|d| *at > d) {
            return Err(unsupported(
                "income or gain outside the taxpayer's lifetime",
            ));
        }
        let (facet, kind) = match facets.tax {
            TaxFacet::InvestmentIncomeUS(f) => (f.facet(), Kind::Tfsa),
            TaxFacet::InvestmentIncomeCA(f) => (f.facet(), Kind::Hsa),
            f => (f, Kind::Ordinary),
        };
        if matches!(
            facet,
            TaxFacet::TaxFree | TaxFacet::ROCDistribution | TaxFacet::HsaDistribution
        ) {
            return Ok(());
        }
        let nominal = amount_cents(amount.amount())?;
        if nominal == 0 {
            return Ok(());
        }
        match facet {
            TaxFacet::RealizedLTCGUS
            | TaxFacet::RealizedSTCGUS
            | TaxFacet::PrincipalResidenceGainUS
            | TaxFacet::CurrencyInvestmentGainUS => {
                if facets.currency != CurrencyFacet::Usd {
                    return Err(unsupported(
                        "US gain requires its own USD basis and proceeds",
                    ));
                }
                self.track(nominal.unsigned_abs(), 0)?;
                match facet {
                    TaxFacet::CurrencyInvestmentGainUS => self.gains[p].us_cash += nominal,
                    TaxFacet::RealizedSTCGUS => self.gains[p].us_short += nominal,
                    _ => self.realized(p, *at, nominal, true),
                }
                return Ok(());
            }
            TaxFacet::RealizedGainCA
            | TaxFacet::DeemedDispositionGain
            | TaxFacet::CurrencyCapitalGainCA => {
                if facets.currency != CurrencyFacet::Cad {
                    return Err(unsupported(
                        "Canadian gain requires its own CAD basis and proceeds",
                    ));
                }
                self.track(0, nominal.unsigned_abs())?;
                if facet == TaxFacet::CurrencyCapitalGainCA {
                    self.gains[p].ca_cash += nominal;
                } else {
                    self.realized(p, *at, nominal, false);
                }
                return Ok(());
            }
            TaxFacet::LTCG | TaxFacet::STCG => {
                return Err(compatibility(
                    "a common-currency share gain cannot establish both native bases",
                ));
            }
            TaxFacet::OrdinaryInterest | TaxFacet::OIDAccrual | TaxFacet::TfsaGrowth => {
                return Err(compatibility(
                    "interest or unspecified TFSA growth requires payer and source evidence",
                ));
            }
            TaxFacet::RothIraDistribution => {
                return Err(compatibility(
                    "Roth withdrawals require evidence of Canadian treaty treatment",
                ));
            }
            TaxFacet::SelfEmploymentNet
            | TaxFacet::ForeignDividendWithheld
            | TaxFacet::ForeignDividendQualified
            | TaxFacet::ForeignWithholdingPaid
            | TaxFacet::CharitableContribution => {
                return Err(compatibility(format!(
                    "cashflow facet {facet:?} needs additional tax evidence"
                )));
            }
            _ => {}
        }
        let nominal =
            u128::try_from(nominal).map_err(|_| unsupported("negative income payment"))?;
        let quote = observation.usd_per_cad.ok_or(EngineError::Currency)?;
        let convert = |inverse| {
            figures::translate_cents(nominal, quote, inverse)
                .filter(|converted| *converted <= LIMIT)
                .ok_or(EngineError::Currency)
        };
        let (us, ca) = match facets.currency {
            CurrencyFacet::Usd => (nominal, convert(true)?),
            CurrencyFacet::Cad => (convert(false)?, nominal),
        };
        self.track(us, ca)?;
        if facet == TaxFacet::CapitalGainDistributionUS {
            if kind != Kind::Hsa {
                self.realized(p, *at, us as i128, true);
            }
            if kind != Kind::Tfsa {
                self.pay(
                    p,
                    *at,
                    Kind::Hsa,
                    0,
                    ca,
                    Flow::Earned(Item::Dividends(true, false, false)),
                );
            }
            return Ok(());
        }
        let item = if facet == TaxFacet::EmploymentSalary {
            let in_us = match facets.social_insurance {
                SocialInsuranceFacet::CaCppEiEmployee => false,
                SocialInsuranceFacet::UsFica if household.people[p].resident_in_canada => {
                    return Err(compatibility(
                        "Canadian resident wages under US FICA require separate CPP and EI evidence",
                    ));
                }
                SocialInsuranceFacet::UsFica => true,
                _ => {
                    return Err(compatibility(
                        "wage source requires the modeled Canadian or US payroll regime",
                    ));
                }
            };
            Item::Wages(in_us, false)
        } else {
            match reads(facet) {
                Reads::Income(item) => item,
                _ => {
                    return Err(compatibility(format!(
                        "cashflow facet {facet:?} lacks dated plan or gift evidence"
                    )));
                }
            }
        };
        let flow = if kind == Kind::Ordinary {
            Flow::Income(item, None)
        } else {
            Flow::Earned(item)
        };
        self.pay(p, *at, kind, us, ca, flow);
        Ok(())
    }
}

fn checked_carry_size(carried: &Carried, accounts: usize) -> Result<u128, EngineError> {
    let mut total = 0u128;
    for c in &carried.0 {
        let foreign = [&c.foreign.passive, &c.foreign.general]
            .into_iter()
            .flat_map(|f| [&f.us, &f.canada, &f.resourced]);
        if c.minimum.len() != 7
            || c.gifts.len() != 5
            || c.investment.len() != accounts
            || c.investment.iter().any(|amount| *amount > LIMIT)
        {
            return Err(unsupported("invalid carryover shape or investment basis"));
        }
        for f in foreign.clone() {
            if f.left.len() != 10 {
                return Err(unsupported("invalid foreign credit carryover shape"));
            }
        }
        let amounts = [
            c.canada_losses,
            c.us_losses.short,
            c.us_losses.long,
            c.rrsp_room,
            c.sponsor_wages,
            c.owing,
        ];
        let amounts = amounts
            .into_iter()
            .chain(c.minimum.iter().copied())
            .chain(c.gifts.iter().copied())
            .chain(foreign.flat_map(|f| f.left.iter().copied().chain([f.room])));
        for amount in amounts {
            if amount > LIMIT || total + amount > LIMIT {
                return Err(unsupported("carryovers exceed the annual engine bound"));
            }
            total += amount;
        }
    }
    Ok(total)
}

/// Assess the evidence-supported paired returns. Gains retain their original
/// book currency, and Canadian carryovers never pass through an FX quote.
/// Gain sourcing is an annual estimate. To check a source against payments
/// attributed to individual sales, use [`assess_with_sale_taxes`].
pub fn assess(
    household: &Household,
    year: &Year<'_>,
    carried: &Carried,
) -> Result<NativeSettlement, EngineError> {
    dated(household, year, carried, Evidence::Forecast)
}

/// Canadian tax in CAD cents by profitable US stock observation, after credits.
/// Without matching Canadian IDs, the annual Canadian stock gain is divided
/// by positive US gains for credit allocation only. Losses assume ordinary
/// taxable BC stock. Use [assess_with_sale_evidence] for explicit facts.
pub fn assess_with_sale_taxes(
    household: &Household,
    year: &Year<'_>,
    carried: &Carried,
    paid_cad: &BTreeMap<String, u64>,
) -> Result<NativeSettlement, EngineError> {
    dated(household, year, carried, Evidence::Payments(paid_cad))
}

/// Evidence by US observation ID. Link the same owner's Canadian disposition
/// on the same day. Payment belongs only to a profitable US sale.
pub struct SaleEvidence {
    pub canadian_id: String,
    pub fact: SaleFact,
}

pub enum SaleFact {
    Gain { paid_cad: u64 },
    Loss(LossRule),
    Flat,
}

pub fn assess_with_sale_evidence(
    household: &Household,
    year: &Year<'_>,
    carried: &Carried,
    facts: &BTreeMap<String, SaleEvidence>,
) -> Result<NativeSettlement, EngineError> {
    dated(household, year, carried, Evidence::Linked(facts))
}

#[derive(Clone, Copy)]
enum Evidence<'a> {
    Forecast,
    Payments(&'a BTreeMap<String, u64>),
    Linked(&'a BTreeMap<String, SaleEvidence>),
}

fn dated(
    household: &Household,
    year: &Year<'_>,
    carried: &Carried,
    evidence: Evidence<'_>,
) -> Result<NativeSettlement, EngineError> {
    let members: BTreeSet<_> = household.people.iter().map(|p| p.member).collect();
    if year.tax.dates.keys().copied().collect::<BTreeSet<_>>() != members {
        return Err(unsupported(
            "tax-payment dates must identify the household's members",
        ));
    }
    assess_with_credits(household, year, carried, evidence, |member| {
        year.tax.credits(year.year, member)
    })
}

// Rows::read has already checked amounts, currency, membership and dates.
// Never pair observations implicitly by their input order.
fn dispositions<T>(
    household: &Household,
    year: &Year<'_, T>,
    quotes: &[CreditQuotes],
    evidence: Evidence<'_>,
) -> Result<(Vec<Vec<Sale>>, Vec<u128>), EngineError> {
    let n = quotes.len();
    let mut sales = vec![Vec::new(); n];
    let mut assigned = vec![0u128; n];
    let mut canadian = BTreeMap::new();
    let mut net = vec![0i128; n];
    let mut seen = BTreeSet::new();
    let mut supplied = 0;
    for obs in year.observations {
        let CashflowEvent::IncomeObserved {
            id,
            member,
            at,
            amount,
            facets,
            ..
        } = &obs.event
        else {
            continue;
        };
        if facets.tax == TaxFacet::RealizedGainCA {
            let gain = amount_cents(amount.amount())?;
            let p = household
                .index_of(*member)
                .ok_or(EngineError::NoDateOfBirth(*member))?;
            net[p] += gain;
            if matches!(evidence, Evidence::Linked(_))
                && (id.is_empty() || canadian.insert(id.as_str(), (p, *at, gain)).is_some())
            {
                return Err(unsupported("each Canadian sale needs a distinct ID"));
            }
        }
    }
    for obs in year.observations {
        let CashflowEvent::IncomeObserved {
            id,
            member,
            at,
            amount,
            facets,
            ..
        } = &obs.event
        else {
            continue;
        };
        match facets.tax {
            TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS => {}
            TaxFacet::PrincipalResidenceGainUS if !matches!(evidence, Evidence::Forecast) => {
                return Err(unsupported("expected only stock sales"));
            }
            _ => continue,
        }
        let p = household
            .index_of(*member)
            .ok_or(EngineError::NoDateOfBirth(*member))?;
        let person = &household.people[p];
        if !matches!(evidence, Evidence::Forecast) {
            if !(person.us_citizen && person.resident_in_canada) {
                return Err(unsupported(
                    "sale evidence requires a US citizen resident in Canada",
                ));
            }
            if id.is_empty() || !seen.insert(id.as_str()) {
                return Err(unsupported("each sale needs a distinct observation ID"));
            }
        }
        let us = amount_cents(amount.amount())?;
        let mut row = Sale::projection(us, 0);
        let payment = match evidence {
            Evidence::Forecast => None,
            Evidence::Payments(map) if us > 0 => {
                supplied += 1;
                Some(
                    *map.get(id.as_str()).ok_or_else(|| {
                        unsupported(format!("missing Canadian tax for sale {id}"))
                    })?,
                )
            }
            Evidence::Payments(_) => None,
            Evidence::Linked(map) => {
                supplied += 1;
                let item = map
                    .get(id.as_str())
                    .ok_or_else(|| unsupported("missing sale evidence"))?;
                let (_, _, ca) = canadian
                    .remove(item.canadian_id.as_str())
                    .filter(|(owner, day, _)| *owner == p && day == at)
                    .ok_or_else(|| unsupported("missing, reused or mismatched Canadian sale"))?;
                row.canada = ca;
                match item.fact {
                    SaleFact::Gain { paid_cad } if us > 0 => Some(paid_cad),
                    SaleFact::Loss(rule) if us < 0 && rule.highest_rate_ppm <= 1_000_000 => {
                        row.loss_rule = rule;
                        None
                    }
                    SaleFact::Flat if us == 0 => None,
                    _ => return Err(unsupported("evidence does not match the disposition")),
                }
            }
        };
        if let Some(paid) = payment {
            assigned[p] += u128::from(paid);
            let q = quotes[p].cad_to_usd;
            row.paid_us = Some(
                taxes::currency::convert(paid, q.numerator, q.denominator)
                    .ok_or(EngineError::Currency)?,
            );
        }
        sales[p].push(row);
    }
    let expected = match evidence {
        Evidence::Forecast => 0,
        Evidence::Payments(m) => m.len(),
        Evidence::Linked(m) => m.len(),
    };
    if supplied != expected || !canadian.is_empty() {
        return Err(unsupported("unmatched sale evidence"));
    }
    if !matches!(evidence, Evidence::Linked(_)) {
        for (rows, ca) in sales.iter_mut().zip(net) {
            let mut positive = rows.iter().map(|s| s.us.max(0)).sum::<i128>();
            let mut left = ca.max(0);
            for row in rows.iter_mut().filter(|s| s.us > 0) {
                row.canada = left * row.us / positive;
                positive -= row.us;
                left -= row.canada;
            }
        }
    }
    Ok((sales, assigned))
}

/// Scoring assumes foreign income tax is taken into account when the model
/// pays it. No annual-average quote or election is inferred. Credit quotes
/// use a nine-decimal approximation of the observed or forecast payment
/// spot and its exact reciprocal. USD funding retains the full spot.
pub fn assess_modeled(
    household: &Household,
    year: &Year<'_, Decimal>,
    carried: &Carried,
) -> Result<NativeSettlement, EngineError> {
    if year.year < figures::YEAR || household.people.len() > 2 {
        return Err(compatibility(
            "year or filing unit outside the native annual model",
        ));
    }
    let spot = year.tax;
    if spot <= Decimal::ZERO {
        return Err(EngineError::Currency);
    }
    if !(Decimal::new(5, 1)..=Decimal::ONE).contains(&spot) {
        return Err(compatibility(
            "payment spot outside the native credit conversion bounds",
        ));
    }
    let denominator = 1_000_000_000;
    let numerator = (spot * Decimal::from(denominator))
        .round()
        .to_u32()
        .ok_or(EngineError::Currency)?;
    let quotes = CreditQuotes {
        usd_to_cad: Quote {
            numerator: denominator,
            denominator: numerator,
        },
        cad_to_usd: Quote {
            numerator,
            denominator,
        },
    };
    assess_with_credits(household, year, carried, Evidence::Forecast, |_| Ok(quotes))
}

fn assess_with_credits<T>(
    household: &Household,
    year: &Year<'_, T>,
    carried: &Carried,
    evidence: Evidence<'_>,
    credits: impl Fn(MemberId) -> Result<CreditQuotes, EngineError>,
) -> Result<NativeSettlement, EngineError> {
    let last = Date::from_ymd(year.year, 12, 31).map_err(|_| unsupported("invalid tax year"))?;
    let n = household.people.len();
    let members: BTreeSet<_> = household.people.iter().map(|p| p.member).collect();
    if !(1..=2).contains(&n)
        || carried.0.len() != n
        || members.len() != n
        || household
            .spouses
            .is_some_and(|(a, b)| a >= n || b >= n || a == b)
        || (year.joint && household.spouses.is_none())
        || year.year < 2026
    {
        return Err(unsupported(
            "household, carries, year and tax evidence must identify the same supported filing unit",
        ));
    }
    if [year.indices.us, year.indices.ca, year.indices.bc_index()]
        .iter()
        .any(|index| !(Decimal::new(1, 1)..=Decimal::from(1_000_000)).contains(&index.value()))
    {
        return Err(unsupported(
            "table index outside the supported arithmetic bounds",
        ));
    }
    if household.people.iter().any(|person| {
        !(1..=year.year).contains(&person.born.year())
            || person.died.is_some_and(|died| died < person.born)
    }) {
        return Err(unsupported("invalid taxpayer lifetime dates"));
    }
    let volume = checked_carry_size(carried, n * Kind::ALL.len())?;
    let (us_figures, canada_rates) = figures::figures(year.year, year.indices, Decimal::ONE)?;
    let mut input = Input {
        year: year.year as u128,
        people: carried
            .0
            .iter()
            .enumerate()
            .map(|(p, carry)| engine_person(household, p, year.year, carry.clone()))
            .collect(),
        wrappers: wrappers(household),
        joint: year.joint,
        joint_before: year.joint_before,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates,
        paid: Vec::new(),
    };
    let mut rows = Rows {
        paid: Vec::new(),
        ca_amounts: Vec::new(),
        input: &mut input,
        gains: (0..n).map(|_| GainTotals::default()).collect(),
        volume,
    };
    for observation in year.observations {
        rows.read(household, observation)?;
    }
    for p in 0..n {
        let gain = &rows.gains[p];
        let person = &mut rows.input.people[p];
        person.us_short_gain = gain.us_short.max(0) as u64;
        person.us_short_loss = (-gain.us_short).max(0) as u64;
        person.us_currency_gain = gain.us_cash.max(0) as u64;
        person.us_currency_loss = (-gain.us_cash).max(0) as u64;
        let ca_cash = taxes::currency::canada_net(gain.ca_cash);
        if ca_cash != 0 {
            rows.realized(p, last, ca_cash, false);
        }
    }
    let amounts = rows.ca_amounts;
    input.paid = rows.paid;
    let quotes = household
        .people
        .iter()
        .map(|person| credits(person.member))
        .collect::<Result<Vec<_>, _>>()?;
    let (sales, assigned) = dispositions(household, year, &quotes, evidence)?;
    let (returns, sources) = taxes::returns::sales::native(&input, &amounts, &quotes, &sales)
        .ok_or_else(|| unsupported("misaligned native return inputs"))?;
    for (p, paid) in assigned.into_iter().enumerate() {
        let tax = returns
            .canada
            .iter()
            .find(|r| r.person == p)
            .map_or(0, |r| r.federal + r.provincial);
        if paid > tax {
            return Err(unsupported(
                "assigned sale taxes exceed Canadian income tax",
            ));
        }
    }
    let assessed = taxes::returns::settle(&input, returns);
    let carried = Carried(assessed.carried.clone());
    let read = read_settlement(&input, assessed, carried);
    Ok(NativeSettlement {
        sources,
        us_before_credits: Currency::new(read.us_before_credits),
        us_due: Currency::new(read.us + dollars(read.assessed.refund)),
        canada_before_credits: Currency::new(read.canada_before_credits),
        canada_due: Currency::new(read.canada),
        carried: read.carried,
        assessed: read.assessed,
    })
}

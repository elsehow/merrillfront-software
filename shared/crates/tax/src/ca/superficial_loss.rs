//! Canadian partial superficial-loss assessment for an admitted ordinary
//! capital disposition. The caller establishes identical property, the relevant
//! taxpayer/affiliated-person scope and absence of a statutory exception. A
//! ticker match, US replacement capacity or missing history cannot establish
//! those facts. This operation gives the loss on each acquisition's matched
//! shares; whose pool holds them is the caller's.
//!
//! Authority: ITA 54 (superficial loss) and 40(2)(g)(i). The loss is matched
//! share by share, as `shared/spec/Merrillfront/Law/WashSale.lean` (`matchAll`)
//! and `Law/Canada/SuperficialLoss.lean` read the extent of a superficial
//! loss: to the acquisitions in the period in the order made, each acquired
//! share at most once across losses, and each acquisition only as far as its
//! own lots still hold its shares when the period ends
//! (`portfolio::replacement::match_all`). The CRA letters 2004-0073011E5 and
//! 2023-0972451E5, which an earlier formula here cited, take the least of the
//! shares sold, acquired and owned at the end, counting identical shares
//! acquired before the period; how pooling (s. 47) bears on "its own shares"
//! is an open point of `shared/spec/Merrillfront/Law/README.md`.
//! <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-54.html>

use crate::quantity::{ExactQuantity, ExactUnits};
use chrono::{Datelike, NaiveDate};
use domain::{
    currency::{CAD, Currency},
    id::AccountId,
    quantity::{Quantity, Share},
};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

/// Total acquisitions in the complete inclusive window. This is not remaining
/// replacement capacity: dispositions do not remove acquisitions from the sum.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Purchases {
    pub from: NaiveDate,
    pub through: NaiveDate,
    pub units: ExactQuantity<Share>,
}

/// All identical property owned (or rights to acquire it) at the END of this
/// date, including older holdings. A later current balance is not this fact.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClosingOwnership {
    pub at: NaiveDate,
    pub units: ExactQuantity<Share>,
}

/// Which acquisition replacing shares came from: one the book recorded, by
/// its transaction, or a purchase a broker reported before the book opened,
/// by its account and trade. `Unobserved` stands for purchases the evidence
/// could not see, assumed only to bound a denial.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AcquisitionId {
    Reported { account: AccountId, trade: String },
    Transaction { id: u64 },
    Unobserved,
}

/// One acquisition of identical property in the complete window: when it was
/// made, the property shares acquired, and the property shares its own lots
/// (the lot it made, and lots cut from it) still hold at the END of the
/// window's last day. Shares merged into a lot with other shares are no
/// longer its own.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Acquired {
    pub acquisition: AcquisitionId,
    pub at: NaiveDate,
    pub units: Quantity<Share>,
    pub held: Quantity<Share>,
}

/// Property shares of each acquisition already matched to earlier losses.
pub type Used = BTreeMap<AcquisitionId, Decimal>;

/// Shares of one acquisition this loss is matched to, and the loss on them,
/// which ITA s. 53(1)(f) adds to the cost of that acquisition's shares
/// (the proved books defer it there).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Replaced {
    pub acquisition: AcquisitionId,
    pub units: Quantity<Share>,
    /// The loss on these shares ([`divide_denial`]).
    pub denied_nominal_cad: Currency<CAD>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub disposed_at: NaiveDate,
    pub disposed_units: Quantity<Share>,
    /// Positive original loss, before this rule, in nominal CAD of the sale.
    pub loss_nominal_cad: Currency<CAD>,
    /// Last fully observed date. A window ending today requires today's
    /// end-of-day facts, not just an opening balance at today's timestamp.
    pub observed_through: NaiveDate,
    pub purchases: Option<Purchases>,
    pub closing_ownership: Option<ClosingOwnership>,
    /// Each acquisition in the window; together they are `purchases`.
    pub acquisitions: Option<Vec<Acquired>>,
    /// What earlier losses have matched of these acquisitions.
    pub used: Used,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Outcome {
    Pending {
        closes_at: NaiveDate,
    },
    MissingEvidence {
        closes_at: NaiveDate,
        purchases: bool,
        closing_ownership: bool,
        acquisitions: bool,
    },
    Assessed(Assessment),
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assessment {
    pub disposed_at: NaiveDate,
    pub closes_at: NaiveDate,
    /// Attribution follows the original disposition, not the assessment date.
    pub tax_year: i32,
    pub basis: AssessmentBasis,
    pub affected_units: ExactQuantity<Share>,
    pub denied_nominal_cad: Currency<CAD>,
    /// Other tax rules may still restrict this amount. It is not a certificate
    /// of deductibility or permission to spend an estimated tax saving.
    pub remaining_loss_nominal_cad: Currency<CAD>,
    /// The shares of each acquisition matched, in the order matched; together
    /// they are `affected_units`, and their losses `denied_nominal_cad`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub replaced_by: Vec<Replaced>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AssessmentBasis {
    NoAcquisitions,
    NoClosingOwnership,
    WindowQuantities,
}

impl Assessment {
    /// Tax-only correction, attributed to the original sale and already in
    /// nominal CAD. Its eventual envelope may be recorded after window close;
    /// the accounting adapter must retain the sale's source valuation and must
    /// settle/reassess the affected year. This creates no cash or basis credit.
    /// Records ITA §40(2)(g)(i) denial; annual inclusion remains in tax projection.
    pub fn income_adjustment(
        &self,
        member: domain::id::MemberId,
    ) -> Option<cashflow::CashflowEvent> {
        nominal_adjustment(
            member,
            domain::time::Date::from_ymd(
                self.disposed_at.year(),
                self.disposed_at.month(),
                self.disposed_at.day(),
            )
            .expect("validated calendar date"),
            self.denied_nominal_cad,
            "ca_superficial_loss_adjustment".into(),
        )
    }
}

// One tax-only observation convention for denial and replayed raw-gain deltas.
fn nominal_adjustment(
    member: domain::id::MemberId,
    at: domain::time::Date,
    amount: Currency<CAD>,
    id: String,
) -> Option<cashflow::CashflowEvent> {
    use cashflow::{
        CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
    };
    if amount.amount().is_zero() {
        return None;
    }
    Some(cashflow::CashflowEvent::IncomeObserved {
        id: id.into(),
        category: "capital_gains".into(),
        member,
        amount: Currency::new(amount.amount()),
        at,
        facets: FacetBag {
            category: CategoryFacet::TaxObservation,
            path_dependence: PathDependenceFacet::Nominal,
            tax: TaxFacet::RealizedGainCA,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Cad,
        },
    })
}

/// Assess one otherwise-established ordinary capital loss. Unknown facts are
/// explicit; never substitute zero purchases or zero ownership. No income,
/// custody or pool is mutated here. Accounting must apply the assessed amount
/// to its original sale year and establish any separate ITA 53(1)(f) addition.
/// ITA §54 and §40(2)(g)(i); the loss on the shares matched share by share
/// ([`match_shares`]).
pub fn assess(request: Request) -> Result<Outcome, &'static str> {
    let (from, closes_at) =
        crate::replacement_window::Window::STATUTORY.bounds(request.disposed_at)?;
    let sold = request.disposed_units.amount();
    let loss = request.loss_nominal_cad.amount();
    if sold <= Decimal::ZERO || loss <= Decimal::ZERO {
        return Err("superficial-loss assessment requires positive disposed units and loss");
    }
    if request.observed_through < request.disposed_at {
        return Err("superficial-loss observation precedes its disposition");
    }
    if let Some(p) = &request.purchases {
        if p.from != from || p.through != closes_at {
            return Err("acquisition evidence must cover exactly the complete replacement window");
        }
        if p.through > request.observed_through {
            return Err("acquisition evidence contains unobserved future facts");
        }
    }
    if let Some(o) = &request.closing_ownership {
        if o.at != closes_at {
            return Err("ownership evidence must describe the exact window close");
        }
        if o.at > request.observed_through {
            return Err("ownership evidence contains unobserved future facts");
        }
    }
    if request.observed_through < closes_at {
        return Ok(Outcome::Pending { closes_at });
    }
    // Either complete zero observation rules out a required condition. This
    // is a structural result from an observed fact, not an assumption that a
    // missing quantity is zero. Positive assessments require both observations.
    let (affected, basis, mut replaced_by) = match (
        &request.purchases,
        &request.closing_ownership,
        &request.acquisitions,
    ) {
        (Some(p), _, _) if p.units.amount() == Decimal::ZERO => (
            ExactUnits::default(),
            AssessmentBasis::NoAcquisitions,
            vec![],
        ),
        (_, Some(o), _) if o.units.amount() == Decimal::ZERO => (
            ExactUnits::default(),
            AssessmentBasis::NoClosingOwnership,
            vec![],
        ),
        (Some(p), Some(o), Some(acquisitions)) => {
            let (affected, replaced_by) =
                match_shares(&request, (from, closes_at), p, o, acquisitions)?;
            (affected, AssessmentBasis::WindowQuantities, replaced_by)
        }
        _ => {
            return Ok(Outcome::MissingEvidence {
                closes_at,
                purchases: request.purchases.is_none(),
                closing_ownership: request.closing_ownership.is_none(),
                acquisitions: request.acquisitions.is_none(),
            });
        }
    };
    // The loss on the matched shares, worked out exactly and rounded down to a
    // cent once, as `Loss.lossOn` takes it; what is left of the loss stays
    // exact, so the two add up to the loss.
    let denied =
        divide_denial(&mut replaced_by, loss, &ExactUnits::from_decimal(sold))?.normalize();
    let remaining = loss
        .checked_sub(denied)
        .filter(|remaining| *remaining >= Decimal::ZERO)
        .ok_or("superficial-loss allocation loses monetary precision")?
        .normalize();
    if loss - remaining != denied || denied + remaining != loss {
        return Err("superficial-loss allocation loses monetary precision");
    }
    Ok(Outcome::Assessed(Assessment {
        disposed_at: request.disposed_at,
        closes_at,
        tax_year: request.disposed_at.year(),
        basis,
        affected_units: ExactQuantity::new(affected),
        denied_nominal_cad: Currency::new(denied),
        remaining_loss_nominal_cad: Currency::new(remaining),
        replaced_by,
    }))
}

/// Every listed acquisition is of the declared identical property, by the
/// taxpayer or an affiliated person: its producer established that scope.
struct Declared;

impl portfolio::replacement::Matching<(), ()> for Declared {
    fn identical(&self, _: &(), _: &()) -> bool {
        true
    }
    fn acquires_for(&self, _: &(), _: &()) -> bool {
        true
    }
}

/// **The shares replacing the loss**, share by share, with the one matcher
/// (`portfolio::replacement::match_all`, the spec's `matchAll`): the sale's
/// shares to the acquisitions in the order made, each giving as many shares
/// as its own lots still hold at the window's end, no more than it acquired,
/// less those earlier losses have matched. Gives the shares matched and each
/// acquisition's part. The caller divides the loss on them ([`divide_denial`]).
fn match_shares(
    request: &Request,
    (from, through): (NaiveDate, NaiveDate),
    purchases: &Purchases,
    closing: &ClosingOwnership,
    acquisitions: &[Acquired],
) -> Result<(ExactUnits, Vec<Replaced>), &'static str> {
    use portfolio::replacement::{Candidate, Loss, Shares, match_all};
    let acquired = ExactUnits::total(acquisitions.iter().map(|a| a.units.amount()))
        .ok_or("listed acquisition has negative shares")?;
    let held = ExactUnits::total(acquisitions.iter().map(|a| a.held.amount()))
        .ok_or("listed acquisition holds negative shares")?;
    if acquired != purchases.units.amount() {
        return Err("listed acquisitions differ from the window's purchases");
    }
    if held > closing.units.amount() {
        return Err("listed acquisitions hold more than is owned at window close");
    }
    let mut ordered: Vec<&Acquired> = acquisitions.iter().collect();
    ordered.sort_by(|a, b| (a.at, &a.acquisition).cmp(&(b.at, &b.acquisition)));
    if ordered
        .windows(2)
        .any(|pair| pair[0].acquisition == pair[1].acquisition)
        || ordered
            .iter()
            .any(|a| a.at < from || a.at > through || a.held.amount() > a.units.amount())
    {
        return Err(
            "listed acquisition is repeated, outside the window or holds more than it acquired",
        );
    }
    let date = |at: NaiveDate| {
        domain::time::Date::from_ymd(at.year(), at.month(), at.day())
            .map_err(|_| "invalid superficial-loss date")
    };
    let decided = date(through.succ_opt().ok_or("window close overflow")?)?;
    let sold = request.disposed_units.amount();
    let mut losses = [Loss {
        date: date(request.disposed_at)?,
        account: (),
        security: (),
        shares: sold,
        amount: 0,
        matched: Decimal::ZERO,
        replacing: crate::treatment::CANADA.replacing(),
        shelters: |_: ()| false,
    }];
    let mut candidates = ordered
        .iter()
        .enumerate()
        .map(|(index, a)| {
            let used = request
                .used
                .get(&a.acquisition)
                .copied()
                .unwrap_or(Decimal::ZERO);
            Ok(Candidate {
                acquired: date(a.at)?,
                account: (),
                lot: index,
                security: (),
                wrapper: (),
                free: a.held.amount().less(used),
            })
        })
        .collect::<Result<Vec<_>, &'static str>>()?;
    let mut affected = ExactUnits::default();
    let mut replaced_by = Vec::new();
    for found in match_all(&Declared, decided, &mut losses, &mut candidates) {
        affected = affected.add(&ExactUnits::from_decimal(found.shares));
        replaced_by.push(Replaced {
            acquisition: ordered[found.lot].acquisition.clone(),
            units: Quantity::new(found.shares),
            denied_nominal_cad: Currency::zero(),
        });
    }
    if affected != ExactUnits::from_decimal(losses[0].matched)
        || affected > ExactUnits::from_decimal(sold)
    {
        return Err("superficial-loss matching loses share precision");
    }
    Ok((affected, replaced_by))
}

/// **The loss on each match's shares**, as the spec's `Loss.lossOn` divides
/// a loss: the loss of `loss` over the `sold` shares up to the end of the
/// match's shares, rounded down to a cent, less the loss up to their start.
/// So the fraction of a cent one match rounds away is carried into the next,
/// and the matches add up to the loss on all the matched shares, rounded down
/// to a cent once. Gives that denial.
fn divide_denial(
    replaced_by: &mut [Replaced],
    loss: Decimal,
    sold: &ExactUnits,
) -> Result<Decimal, &'static str> {
    let mut upto = ExactUnits::default();
    let mut before = Decimal::ZERO;
    for replaced in replaced_by.iter_mut() {
        upto = upto.add(&ExactUnits::from_decimal(replaced.units.amount()));
        let end = upto
            .part_of_money_in_cents(sold, loss)
            .ok_or("superficial-loss match exceeds supported Decimal precision")?;
        let amount = end
            .checked_sub(before)
            .filter(|amount| *amount >= Decimal::ZERO && before + *amount == end)
            .ok_or("superficial-loss match loses monetary precision")?;
        replaced.denied_nominal_cad = Currency::new(amount);
        before = end;
    }
    Ok(before)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aggregate_evidence_remains_exact_beyond_one_decimal() {
        let mut r = request(100, 79, 100, 100);
        let tiny = Decimal::new(1, 28);
        bought(
            &mut r,
            &[
                (Decimal::from(79), Decimal::from(79)),
                (tiny, Decimal::ZERO),
            ],
        );
        let acquired: ExactUnits = "79.0000000000000000000000000001".parse().unwrap();
        assert!(acquired.to_decimal().is_none());
        assert_eq!(r.purchases.as_ref().unwrap().units.amount(), acquired);
        let saved = serde_json::to_string(&(&r.purchases, &r.acquisitions)).unwrap();
        assert_eq!(
            serde_json::from_str::<(Option<Purchases>, Option<Vec<Acquired>>)>(&saved).unwrap(),
            (r.purchases.clone(), r.acquisitions.clone())
        );
        let a = result(r);
        assert_eq!(a.affected_units.amount(), Decimal::from(79));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(79));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(21));

        let mut r = request(1, 1, 1, 100);
        bought(
            &mut r,
            &[(Decimal::MAX, Decimal::ONE), (Decimal::ONE, Decimal::ONE)],
        );
        let large: ExactUnits = "79228162514264337593543950336".parse().unwrap();
        assert_eq!(r.purchases.as_ref().unwrap().units.amount(), large);
        r.closing_ownership.as_mut().unwrap().units = ExactQuantity::new(large);
        let a = result(r);
        assert_eq!(a.affected_units.amount(), Decimal::ONE);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(100));
    }
    fn date(y: i32, m: u32, d: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(y, m, d).unwrap()
    }
    /// One purchase in the window, of `purchased` shares, its own lot holding
    /// as many of them as are owned at the end, and `owned` in all.
    fn request(sold: i64, purchased: i64, owned: i64, loss: i64) -> Request {
        let disposed_at = date(2026, 12, 15);
        let (from, through) = crate::replacement_window::Window::STATUTORY
            .bounds(disposed_at)
            .unwrap();
        let mut r = Request {
            disposed_at,
            disposed_units: Quantity::new(Decimal::from(sold)),
            loss_nominal_cad: Currency::new(Decimal::from(loss)),
            observed_through: through,
            purchases: Some(Purchases {
                from,
                through,
                units: Quantity::new(Decimal::from(purchased)).into(),
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: Quantity::new(Decimal::from(owned)).into(),
            }),
            acquisitions: None,
            used: Used::new(),
        };
        bought(
            &mut r,
            &[(
                Decimal::from(purchased),
                Decimal::from(purchased.min(owned)),
            )],
        );
        r
    }
    /// The window's purchases, one a day from its sale, each `(acquired,
    /// held by its own lot at the end)`.
    fn bought(r: &mut Request, each: &[(Decimal, Decimal)]) {
        let acquisitions: Vec<_> = each
            .iter()
            .enumerate()
            .map(|(i, (units, held))| Acquired {
                acquisition: AcquisitionId::Transaction { id: i as u64 + 1 },
                at: r.disposed_at + chrono::Days::new(i as u64 + 1),
                units: Quantity::new(*units),
                held: Quantity::new(*held),
            })
            .collect();
        r.purchases.as_mut().unwrap().units =
            ExactQuantity::new(ExactUnits::total(each.iter().map(|(units, _)| *units)).unwrap());
        r.acquisitions = Some(acquisitions);
    }
    fn result(r: Request) -> Assessment {
        let Outcome::Assessed(a) = assess(r.clone()).unwrap() else {
            panic!("missing assessment")
        };
        a
    }

    #[test]
    fn partial_losses_keep_original_year_and_count_only_window_shares_still_held() {
        // CRA 2004-0073011E5's quantities: 50 sold, 20 acquired and still
        // held; 40% denied.
        let a = result(request(50, 20, 20, 1_000));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(400));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(600));
        assert_eq!(a.tax_year, 2026);
        assert_eq!(a.closes_at, date(2027, 1, 14));
        assert_eq!(
            a.replaced_by,
            [Replaced {
                acquisition: AcquisitionId::Transaction { id: 1 },
                units: Quantity::new(Decimal::from(20)),
                denied_nominal_cad: Currency::new(Decimal::from(400)),
            }]
        );
        // CRA 2023-0972451E5's quantities: 3 sold, 4 bought, 2 left, one of
        // them acquired before the window. Only one bought share is still
        // held, so $10 of the $30 loss is denied; the letter counts the
        // older share too and denies $20 (`Law/README.md`, open points).
        let mut r = request(3, 4, 2, 30);
        bought(&mut r, &[(Decimal::from(4), Decimal::ONE)]);
        let a = result(r);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(10));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(20));
    }

    /// The acquisitions in the order made, each share once: shares an earlier
    /// loss matched are not free, and a later purchase gives what is left.
    #[test]
    fn earlier_losses_use_shares_in_the_order_acquired() {
        let mut r = request(10, 0, 30, 100);
        bought(
            &mut r,
            &[
                (Decimal::from(6), Decimal::from(6)),
                (Decimal::from(8), Decimal::from(5)),
            ],
        );
        r.used = Used::from([(AcquisitionId::Transaction { id: 1 }, Decimal::from(4))]);
        let a = result(r);
        assert_eq!(
            a.replaced_by
                .iter()
                .map(|m| (m.acquisition.clone(), m.units.amount()))
                .collect::<Vec<_>>(),
            [
                (AcquisitionId::Transaction { id: 1 }, Decimal::from(2)),
                (AcquisitionId::Transaction { id: 2 }, Decimal::from(5)),
            ]
        );
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(70));
    }

    /// The loss on each match is the loss up to its last share, rounded down
    /// to a cent, less the loss up to its first (`Loss.lossOn`): $100.00 over
    /// three shares, each replaced by a purchase of its own, is $33.33,
    /// $33.33 and $33.34. The matches add up to the denial, the loss on all
    /// the matched shares rounded down to a cent once; a fraction of a cent
    /// of the loss is not denied.
    #[test]
    fn each_match_takes_its_loss_in_cents_with_the_rounding_carried() {
        let losses = |r: Request| {
            let a = result(r);
            let each: Vec<_> = a
                .replaced_by
                .iter()
                .map(|m| m.denied_nominal_cad.amount())
                .collect();
            assert_eq!(each.iter().sum::<Decimal>(), a.denied_nominal_cad.amount());
            each
        };
        let mut r = request(3, 0, 3, 100);
        bought(&mut r, &[(Decimal::ONE, Decimal::ONE); 3]);
        assert_eq!(
            losses(r),
            [
                Decimal::new(33_33, 2),
                Decimal::new(33_33, 2),
                Decimal::new(33_34, 2)
            ]
        );
        let mut r = request(2, 0, 2, 0);
        r.loss_nominal_cad = Currency::new(Decimal::new(10_005, 3));
        bought(&mut r, &[(Decimal::ONE, Decimal::ONE); 2]);
        assert_eq!(
            losses(r.clone()),
            [Decimal::new(5_00, 2), Decimal::new(5_00, 2)]
        );
        let a = result(r);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(10));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::new(5, 3));
        // Less than a cent: every match rounds to nothing, and all of the loss
        // is left; the shares are still matched.
        let mut r = request(3, 0, 3, 0);
        r.loss_nominal_cad = Currency::new(Decimal::new(3, 4));
        bought(&mut r, &[(Decimal::ONE, Decimal::ONE); 2]);
        assert_eq!(losses(r.clone()), [Decimal::ZERO, Decimal::ZERO]);
        let a = result(r);
        assert_eq!(a.affected_units.amount(), Decimal::from(2));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::new(3, 4));
    }

    #[test]
    fn listed_acquisitions_must_be_the_windows_purchases() {
        let mut r = request(10, 10, 10, 100);
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::from(9)).into();
        assert!(assess(r).is_err());
        let mut r = request(10, 10, 5, 100);
        bought(&mut r, &[(Decimal::from(10), Decimal::from(6))]);
        assert!(assess(r).is_err());
        let mut r = request(10, 10, 10, 100);
        r.acquisitions.as_mut().unwrap()[0].at = date(2026, 11, 14);
        assert!(assess(r).is_err());
    }

    #[test]
    fn zero_ownership_and_zero_purchases_are_facts_not_missing_defaults() {
        for r in [request(10, 10, 0, 100), request(10, 0, 10, 100)] {
            let a = result(r.clone());
            assert_eq!(a.denied_nominal_cad.amount(), Decimal::ZERO);
            assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(100));
        }
        let a = result(request(10, 15, 30, 100));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(100));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::ZERO);
    }

    #[test]
    fn open_window_and_incomplete_closed_window_do_not_clear_the_loss() {
        let mut r = request(10, 10, 10, 100);
        r.purchases = None;
        r.closing_ownership = None;
        r.observed_through = date(2027, 1, 13);
        assert_eq!(
            assess(r.clone()).unwrap(),
            Outcome::Pending {
                closes_at: date(2027, 1, 14)
            }
        );
        r.observed_through = date(2027, 1, 14);
        assert_eq!(
            assess(r.clone()).unwrap(),
            Outcome::MissingEvidence {
                closes_at: date(2027, 1, 14),
                purchases: true,
                closing_ownership: true,
                acquisitions: false,
            }
        );
        let mut unlisted = request(10, 10, 10, 100);
        unlisted.acquisitions = None;
        assert!(matches!(
            assess(unlisted).unwrap(),
            Outcome::MissingEvidence {
                purchases: false,
                closing_ownership: false,
                acquisitions: true,
                ..
            }
        ));
        r.purchases = request(10, 10, 10, 100).purchases;
        assert!(matches!(
            assess(r.clone()).unwrap(),
            Outcome::MissingEvidence {
                purchases: false,
                closing_ownership: true,
                ..
            }
        ));
        r.purchases = request(10, 0, 10, 100).purchases;
        let a = result(r.clone());
        assert_eq!(a.basis, AssessmentBasis::NoAcquisitions);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::ZERO);
        r.purchases = None;
        r.closing_ownership = request(10, 10, 0, 100).closing_ownership;
        let a = result(r.clone());
        assert_eq!(a.basis, AssessmentBasis::NoClosingOwnership);
        assert!(a.income_adjustment(domain::id::MemberId::new()).is_none());
    }

    #[test]
    fn reject_wrong_dates_future_observations_and_negative_quantities() {
        // Aggregate quantities reject negative evidence at decoding, before
        // assessment. Negative disposed quantities and losses still use its gate.
        assert!(serde_json::from_str::<ExactQuantity<Share>>("\"-1\"").is_err());
        let base = request(10, 10, 10, 100);
        let mut r = base.clone();
        r.observed_through = date(2027, 1, 13);
        assert!(assess(r.clone()).is_err());
        let mut r = base.clone();
        r.closing_ownership.as_mut().unwrap().at = date(2027, 1, 15);
        assert!(assess(r.clone()).is_err());
        let mut r = base.clone();
        r.purchases.as_mut().unwrap().from = date(2026, 11, 16);
        assert!(assess(r.clone()).is_err());
        for r in [request(0, 10, 10, 100), request(10, 10, 10, -1)] {
            assert!(assess(r.clone()).is_err());
        }
    }

    #[test]
    fn fractional_units_conserve_nominal_loss_without_float_conversion() {
        let mut r = request(3, 4, 2, 30);
        r.disposed_units = Quantity::new(Decimal::new(3, 1));
        bought(&mut r, &[(Decimal::new(4, 1), Decimal::new(2, 1))]);
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(2, 1)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(20));
        assert_eq!(
            a.denied_nominal_cad.amount() + a.remaining_loss_nominal_cad.amount(),
            r.loss_nominal_cad.amount()
        );
    }

    #[test]
    fn intermediate_decimal_underflow_does_not_erase_a_representable_loss() {
        // Half of a $0.03 loss over tiny shares is $0.01, rounded down, and
        // the rest of the loss is left exactly.
        let mut r = request(2, 1, 1, 1);
        r.loss_nominal_cad = Currency::new(Decimal::new(3, 2));
        r.disposed_units = Quantity::new(Decimal::new(2, 20));
        bought(&mut r, &[(Decimal::new(1, 20), Decimal::new(1, 20))]);
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 20)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::new(1, 2));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::new(2, 2));
        // A positive rounded intermediate is also unsafe: 0.06 * 1e-14 is
        // 6e-16, which a Decimal product would round; the denial is $0.03.
        r.loss_nominal_cad = Currency::new(Decimal::new(6, 2));
        r.disposed_units = Quantity::new(Decimal::new(2, 14));
        bought(&mut r, &[(Decimal::new(1, 14), Decimal::new(1, 14))]);
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 14)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::new(3, 2));
        // A loss so large that its denial cannot be held to the cent is
        // refused, never rounded to a coarser grid.
        r.loss_nominal_cad = Currency::new(Decimal::MAX);
        r.disposed_units = Quantity::new(Decimal::from(3));
        bought(&mut r, &[(Decimal::from(2), Decimal::from(2))]);
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::from(2)).into();
        assert!(assess(r.clone()).is_err());
        r.loss_nominal_cad = Currency::new(Decimal::from(10_i64.pow(18)));
        let a = result(r.clone());
        assert_eq!(
            a.denied_nominal_cad.amount(),
            "666666666666666666.66".parse::<Decimal>().unwrap()
        );
        assert_eq!(
            a.denied_nominal_cad.amount() + a.remaining_loss_nominal_cad.amount(),
            r.loss_nominal_cad.amount()
        );
    }

    #[test]
    fn native_partial_loss_with_long_coefficients_rounds_only_the_final_allocation() {
        // Captured from the synthetic paired native rebalancing fixture. The
        // product cannot fit in Decimal, although the allocation can. Its
        // exact value, worked out with Python's Fraction at 100-digit
        // precision, is $59.3887185815451753431671341...; rounded down to a
        // cent once, $59.38.
        let mut r = request(2, 1, 1, 1);
        r.loss_nominal_cad = Currency::new("3187.4290678330626016626325696".parse().unwrap());
        r.disposed_units = Quantity::new("40.18680826620348".parse().unwrap());
        let purchased: Decimal = "0.7487674222769776".parse().unwrap();
        bought(&mut r, &[(purchased, purchased)]);
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        let assessed = result(r.clone());
        assert_eq!(
            assessed.denied_nominal_cad.amount(),
            "59.38".parse::<Decimal>().unwrap()
        );
        assert_eq!(
            assessed.denied_nominal_cad.amount() + assessed.remaining_loss_nominal_cad.amount(),
            r.loss_nominal_cad.amount()
        );
        // Share denomination cannot change the monetary assessment.
        r.disposed_units = Quantity::new(r.disposed_units.amount() * Decimal::from(1000));
        bought(
            &mut r,
            &[(
                purchased * Decimal::from(1000),
                purchased * Decimal::from(1000),
            )],
        );
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        assert_eq!(
            result(r.clone()).denied_nominal_cad,
            assessed.denied_nominal_cad
        );
    }

    /// A loss on the matched shares of less than a cent denies nothing: it
    /// rounds down to no cent, as `Loss.lossOn` takes it, and the whole loss
    /// is left, exactly.
    #[test]
    fn a_partial_loss_of_less_than_a_cent_denies_nothing() {
        let mut r = request(3, 1, 1, 1);
        r.loss_nominal_cad = Currency::new(Decimal::new(1, 28));
        bought(&mut r, &[(Decimal::from(2), Decimal::from(2))]);
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        let a = result(r.clone());
        assert_eq!(a.affected_units.amount(), Decimal::from(2));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::ZERO);
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::new(1, 28));
    }
}

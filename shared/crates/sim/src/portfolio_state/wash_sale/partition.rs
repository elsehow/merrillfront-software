//! One replacement-basis partitioner. Floating legacy coordinates and exact
//! native custody supply the geometry; dollars and holding periods are applied
//! by the same sweep. Display endpoints never determine native interval width.
use super::{AcquisitionPart, MatchedShares, RuntimeLot, lineage::ExactSpan};
use domain::id::LotId;
use rust_decimal::prelude::ToPrimitive;
use std::cmp::Ordering;
use tax::quantity::ExactUnits;

#[derive(Clone, Copy, Debug)]
struct FloatPoint(f64);
impl PartialEq for FloatPoint {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for FloatPoint {}
impl PartialOrd for FloatPoint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for FloatPoint {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

trait Coordinate: Clone + Ord {
    fn zero() -> Self;
    fn display(&self) -> Result<f64, &'static str>;
    fn width(start: &Self, end: &Self) -> Result<f64, &'static str>;
    fn exact_span(start: &Self, end: &Self) -> Option<ExactSpan>;
}
impl Coordinate for FloatPoint {
    fn zero() -> Self {
        Self(0.)
    }
    fn display(&self) -> Result<f64, &'static str> {
        Ok(self.0)
    }
    fn width(start: &Self, end: &Self) -> Result<f64, &'static str> {
        Ok(end.0 - start.0)
    }
    fn exact_span(_: &Self, _: &Self) -> Option<ExactSpan> {
        None
    }
}
impl Coordinate for ExactUnits {
    fn zero() -> Self {
        Self::default()
    }
    fn display(&self) -> Result<f64, &'static str> {
        // Runtime custody uses Decimal's display conversion. Retain that
        // convention when representable; only wider lineage coordinates need
        // ExactUnits' text conversion. Neither conversion determines custody.
        self.to_decimal()
            .and_then(|value| value.to_f64())
            .or_else(|| self.to_f64())
            .ok_or("replacement coordinate cannot be displayed")
    }
    fn width(start: &Self, end: &Self) -> Result<f64, &'static str> {
        end.checked_sub(start)
            .and_then(|width| width.display().ok())
            .filter(|width| *width > 0.)
            .ok_or("replacement quantity cannot be displayed")
    }
    fn exact_span(start: &Self, end: &Self) -> Option<ExactSpan> {
        Some((start.clone(), end.clone()))
    }
}

struct Segment<'a, C> {
    start: C,
    end: C,
    adjustment: &'a MatchedShares,
}

fn floating_segments(
    segments: &[MatchedShares],
) -> Result<Vec<Segment<'_, FloatPoint>>, &'static str> {
    segments
        .iter()
        .map(|s| {
            if s.exact_span.is_some() || !s.start.is_finite() || !s.end.is_finite() {
                return Err("invalid replacement adjustment interval");
            }
            Ok(Segment {
                start: FloatPoint(if s.start == 0. { 0. } else { s.start }),
                end: FloatPoint(if s.end == 0. { 0. } else { s.end }),
                adjustment: s,
            })
        })
        .collect()
}

pub(super) fn replacement_parts_with_custody(
    original: RuntimeLot,
    segments: &[MatchedShares],
    seed: u64,
    counter: &mut u64,
    can_merge: impl Fn(f64, f64) -> bool,
) -> Result<Vec<(RuntimeLot, AcquisitionPart)>, &'static str> {
    let mut next = *counter;
    let quantity = FloatPoint(original.quantity);
    let parts = split(
        original,
        quantity,
        &floating_segments(segments)?,
        &[],
        seed,
        &mut next,
    )?;
    let parts = compact_replacement_parts(parts, can_merge);
    *counter = next;
    Ok(parts)
}

/// Native intervals are already bound to one acquisition's exact units. The
/// caller admits Decimal/property representability before committing custody.
pub(crate) struct ExactGeometry<'a> {
    pub spans: &'a [ExactSpan],
    pub cuts: &'a [ExactUnits],
}

pub(crate) fn exact_parts(
    original: RuntimeLot,
    quantity: ExactUnits,
    segments: &[MatchedShares],
    geometry: ExactGeometry<'_>,
    seed: u64,
    counter: &mut u64,
    can_merge: impl Fn(&ExactUnits, &ExactUnits) -> bool,
) -> Result<Vec<(RuntimeLot, AcquisitionPart)>, &'static str> {
    let ExactGeometry { spans, cuts } = geometry;
    // The native caller has already bound this exact quantity to the ledger.
    // Display equality cannot prove custody: Decimal's conversion can depend
    // on a numerically insignificant stored scale.
    if segments.len() != spans.len() {
        return Err("native replacement coordinates differ from custody");
    }
    let prepared: Vec<_> = segments
        .iter()
        .zip(spans)
        .map(|(adjustment, (start, end))| Segment {
            start: start.clone(),
            end: end.clone(),
            adjustment,
        })
        .collect();
    let mut next = *counter;
    let parts = compact(
        split(original, quantity, &prepared, cuts, seed, &mut next)?,
        |left, right| {
            let (Some((start, _)), Some((_, end))) = (&left.exact_span, &right.exact_span) else {
                return false;
            };
            can_merge(start, end)
        },
    );
    *counter = next;
    Ok(parts)
}

#[cfg(test)]
pub(super) fn split_replacement_lot(
    original: RuntimeLot,
    segments: &[MatchedShares],
    seed: u64,
    counter: &mut u64,
) -> Vec<(RuntimeLot, AcquisitionPart)> {
    let quantity = FloatPoint(original.quantity);
    split(
        original,
        quantity,
        &floating_segments(segments).unwrap(),
        &[],
        seed,
        counter,
    )
    .unwrap()
}

fn split<C: Coordinate>(
    original: RuntimeLot,
    quantity: C,
    segments: &[Segment<'_, C>],
    extra_cuts: &[C],
    seed: u64,
    counter: &mut u64,
) -> Result<Vec<(RuntimeLot, AcquisitionPart)>, &'static str> {
    if !original.quantity.is_finite()
        || original.quantity <= 0.
        || quantity <= C::zero()
        || extra_cuts
            .iter()
            .any(|cut| cut < &C::zero() || cut > &quantity)
        || segments.iter().any(|s| {
            s.start < C::zero()
                || s.end > quantity
                || s.start >= s.end
                || !s.adjustment.us.is_finite()
                || !s.adjustment.ca.is_finite()
                || s.adjustment.us < 0.
                || s.adjustment.ca < 0.
                || (s.adjustment.us_treatment == super::UsReplacementTreatment::IraPermanentDenial
                    && (s.adjustment.holding_start.is_some() || s.adjustment.ca != 0.))
        })
    {
        return Err("invalid replacement adjustment interval");
    }
    let mut cuts = vec![C::zero(), quantity];
    cuts.extend_from_slice(extra_cuts);
    for s in segments {
        cuts.extend([s.start.clone(), s.end.clone()]);
    }
    cuts.sort();
    cuts.dedup();
    let max_parts =
        u64::try_from(cuts.len() - 2).map_err(|_| "replacement partition count overflow")?;
    counter
        .checked_add(max_parts)
        .ok_or("replacement identity counter overflow")?;
    let mut us: Vec<_> = segments
        .iter()
        .filter(|s| s.adjustment.us != 0. || s.adjustment.holding_start.is_some())
        .collect();
    let mut ca: Vec<_> = segments.iter().filter(|s| s.adjustment.ca != 0.).collect();
    for channel in [&mut us, &mut ca] {
        channel.sort_by(|a, b| a.start.cmp(&b.start));
        if channel.windows(2).any(|p| p[0].end > p[1].start) {
            return Err("replacement adjustment overlaps within a jurisdiction");
        }
    }
    let (mut us_index, mut ca_index) = (0, 0);
    let mut lots = Vec::with_capacity(cuts.len() - 1);
    for range in cuts.windows(2) {
        let mut lot = original.clone();
        lot.quantity = C::width(&range[0], &range[1])?;
        if !lots.is_empty() {
            lot.id = LotId::from_path_local(seed, *counter);
            *counter += 1;
        }
        while us.get(us_index).is_some_and(|s| s.end <= range[0]) {
            us_index += 1;
        }
        while ca.get(ca_index).is_some_and(|s| s.end <= range[0]) {
            ca_index += 1;
        }
        let us_segment = us
            .get(us_index)
            .filter(|s| s.start <= range[0] && s.end >= range[1]);
        let ca_segment = ca
            .get(ca_index)
            .filter(|s| s.start <= range[0] && s.end >= range[1]);
        if let Some(s) = us_segment {
            lot.basis.us_per_unit += s.adjustment.us_basis_increase() / C::width(&s.start, &s.end)?;
            if let Some(start) = s.adjustment.holding_start {
                lot.acquired_at = start;
            }
        }
        if let Some(s) = ca_segment {
            lot.basis.ca_per_unit += s.adjustment.ca / C::width(&s.start, &s.end)?;
        }
        if !lot.basis.us_per_unit.is_finite() || !lot.basis.ca_per_unit.is_finite() {
            return Err("replacement unit basis is unrepresentable");
        }
        let part = AcquisitionPart {
            partition_quantity: lot.quantity,
            exact_span: C::exact_span(&range[0], &range[1]),
            acquisition: original.id,
            start: range[0].display()?,
            end: range[1].display()?,
            us_matched: us_segment.is_some(),
            ca_matched: ca_segment.is_some(),
        };
        lots.push((lot, part));
    }
    Ok(lots)
}

pub(super) fn compact_replacement_parts(
    parts: Vec<(RuntimeLot, AcquisitionPart)>,
    can_merge: impl Fn(f64, f64) -> bool,
) -> Vec<(RuntimeLot, AcquisitionPart)> {
    compact(parts, |left, right| can_merge(left.start, right.end))
}

fn compact(
    parts: Vec<(RuntimeLot, AcquisitionPart)>,
    can_merge: impl Fn(&AcquisitionPart, &AcquisitionPart) -> bool,
) -> Vec<(RuntimeLot, AcquisitionPart)> {
    let mut compact: Vec<(RuntimeLot, AcquisitionPart)> = Vec::with_capacity(parts.len());
    for (lot, part) in parts {
        if let Some((previous, span)) = compact.last_mut() {
            let union = match (&span.exact_span, &part.exact_span) {
                (Some((start, end)), Some((next, last))) if end == next => {
                    <ExactUnits as Coordinate>::width(start, last)
                        .ok()
                        .map(|q| (q, Some((start.clone(), last.clone()))))
                }
                (None, None) if span.end == part.start => Some((part.end - span.start, None)),
                _ => None,
            };
            if let Some((quantity, exact_span)) = union
                && span.acquisition == part.acquisition
                && span.us_matched == part.us_matched
                && span.ca_matched == part.ca_matched
                && previous.symbol == lot.symbol
                && previous.asset_class == lot.asset_class
                && previous.acquired_at == lot.acquired_at
                && previous.purchased_at == lot.purchased_at
                && previous.price_weight.to_bits() == lot.price_weight.to_bits()
                && previous.basis.us_per_unit.to_bits() == lot.basis.us_per_unit.to_bits()
                && previous.basis.ca_per_unit.to_bits() == lot.basis.ca_per_unit.to_bits()
                && can_merge(span, &part)
            {
                span.end = part.end;
                span.exact_span = exact_span;
                previous.quantity = quantity;
                span.partition_quantity = quantity;
                continue;
            }
        }
        compact.push((lot, part));
    }
    compact
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PortfolioState;

    fn units(text: &str) -> ExactUnits {
        text.parse().unwrap()
    }
    fn geometry(spans: &[ExactSpan]) -> ExactGeometry<'_> {
        ExactGeometry { spans, cuts: &[] }
    }
    fn original() -> RuntimeLot {
        let state = PortfolioState::new(10., 1.);
        let mut lot = state.accounts.values().next().unwrap().equity.lots[0].clone();
        lot.quantity = 10.;
        lot.basis = portfolio::LotBasis::uniform(7.);
        lot
    }
    fn adjustment(amount: f64) -> MatchedShares {
        // The two display endpoints coincide. They cannot serve as custody.
        MatchedShares {
            us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
            exact_span: None,
            start: 10.,
            end: 10.,
            us: amount,
            ca: 0.,
            holding_start: None,
        }
    }

    #[test]
    fn replacement_partition_preserves_earned_fund_distributions_per_share() {
        use domain::time::Date;
        let mut lot = original();
        let bought = Date::from_ymd(2026, 1, 1).unwrap();
        lot.acquired_at = bought;
        lot.purchased_at = Some(bought);
        let mut history = tax::us::fund_loss::CashCapitalHistory::new(bought);
        history
            .record(Date::from_ymd(2026, 2, 1).unwrap(), 2.)
            .unwrap();
        lot.fund_history = Some(history.clone());
        let mut segment = adjustment(10.);
        segment.start = 2.;
        segment.end = 7.;
        segment.holding_start = Some(Date::from_ymd(2025, 12, 1).unwrap());
        let parts = exact_parts(
            lot,
            units("10"),
            &[segment],
            geometry(&[(units("2"), units("7"))]),
            3,
            &mut 0,
            |_, _| true,
        )
        .unwrap();
        assert_eq!(parts.len(), 3);
        for (part, _) in &parts {
            assert_eq!(part.fund_history, Some(history.clone()));
            assert_eq!(part.purchased_at, Some(bought));
        }
        assert_eq!(parts[1].0.basis.us_per_unit, 9.);
        assert_eq!(parts[1].0.acquired_at, Date::from_ymd(2025, 12, 1).unwrap());
        let total: f64 = parts
            .iter()
            .map(|(p, _)| p.quantity * p.fund_history.as_ref().unwrap().capital_per_unit)
            .sum();
        assert_eq!(total, 20.);
    }

    #[test]
    fn ira_denial_uses_capacity_without_basis_or_holding_period_transfer() {
        let lot = original();
        let mut segment = adjustment(120.);
        segment.us_treatment = super::super::UsReplacementTreatment::IraPermanentDenial;
        segment.start = 2.;
        segment.end = 7.;
        let parts = exact_parts(
            lot.clone(),
            units("10"),
            &[segment.clone()],
            geometry(&[(units("2"), units("7"))]),
            3,
            &mut 0,
            |_, _| true,
        )
        .unwrap();
        assert_eq!(parts.len(), 3);
        assert_eq!(
            parts.iter().map(|(_, p)| p.us_matched).collect::<Vec<_>>(),
            vec![false, true, false]
        );
        for (part, _) in parts {
            assert_eq!(part.basis, lot.basis);
            assert_eq!(part.acquired_at, lot.acquired_at);
            assert_eq!(part.purchased_at, lot.purchased_at);
        }
        segment.holding_start = Some(domain::time::Date::from_ymd(2000, 1, 1).unwrap());
        assert!(
            exact_parts(
                lot.clone(),
                units("10"),
                &[segment.clone()],
                geometry(&[(units("2"), units("7"))]),
                3,
                &mut 0,
                |_, _| true
            )
            .is_err()
        );
        segment.holding_start = None;
        segment.ca = 1.;
        assert!(
            exact_parts(
                lot,
                units("10"),
                &[segment],
                geometry(&[(units("2"), units("7"))]),
                3,
                &mut 0,
                |_, _| true
            )
            .is_err()
        );
    }

    #[test]
    fn native_partition_keeps_the_custody_ledgers_display_convention() {
        use rust_decimal::{Decimal, prelude::ToPrimitive};
        let decimal = Decimal::new(1, 28);
        let quantity = ExactUnits::from_decimal(decimal);
        let displayed = decimal.to_f64().unwrap();
        // Decimal's conversion and a correctly rounded text parse differ here.
        // They denote the same custody; the existing runtime uses Decimal.
        assert_ne!(quantity.to_f64(), Some(displayed));
        let mut lot = original();
        lot.quantity = displayed;
        let parts = exact_parts(
            lot,
            quantity.clone(),
            &[],
            geometry(&[]),
            17,
            &mut 0,
            |_, _| true,
        )
        .unwrap();
        assert_eq!(parts.len(), 1);
        assert_eq!(parts[0].0.quantity, displayed);
        assert_eq!(parts[0].1.partition_quantity, displayed);
        assert_eq!(parts[0].1.end, displayed);
        assert_eq!(
            parts[0].1.exact_span,
            Some((ExactUnits::default(), quantity))
        );
    }

    #[test]
    fn distinct_native_intervals_survive_identical_display_endpoints_and_compact_exactly() {
        let first = units("9.999999999999999999999998");
        let middle = units("9.999999999999999999999999");
        let end = units("10");
        assert_eq!(first.to_f64(), middle.to_f64());
        assert_eq!(middle.to_f64(), end.to_f64());
        let spans = [(first.clone(), middle.clone()), (middle, end.clone())];
        let mut counter = 5;
        let parts = exact_parts(
            original(),
            end.clone(),
            &[adjustment(1e-24), adjustment(1e-24)],
            geometry(&spans),
            17,
            &mut counter,
            |a, b| b.checked_sub(a).unwrap().to_decimal().is_some(),
        )
        .unwrap();
        assert_eq!(parts.len(), 2);
        assert_eq!(counter, 7); // A compacted part's identity is still reserved.
        assert_eq!(parts[0].1.exact_span, Some((units("0"), first.clone())));
        assert_eq!(parts[1].1.exact_span, Some((first, end)));
        assert_eq!(
            parts[1].0.quantity,
            rust_decimal::Decimal::new(2, 24).to_f64().unwrap()
        );
        assert_eq!(parts[1].0.basis.us_per_unit, 8.);
        assert_eq!(parts[1].0.basis.ca_per_unit, 7.);
        assert!(parts[1].1.us_matched);
        assert_eq!(
            parts[1].1.start,
            units("9.999999999999999999999998")
                .to_decimal()
                .unwrap()
                .to_f64()
                .unwrap()
        );
        assert_eq!(parts[1].1.end, 10.);
        let held = parts.iter().fold(ExactUnits::default(), |total, (_, p)| {
            let (a, b) = p.exact_span.as_ref().unwrap();
            total.add(&b.checked_sub(a).unwrap())
        });
        assert_eq!(held, units("10"));
    }

    #[test]
    fn exact_overlap_and_unrepresentable_unit_cost_leave_identity_counter_unchanged() {
        let end = units("10");
        let spans = [
            (units("9.999999999999999999999998"), end.clone()),
            (units("9.999999999999999999999999"), end.clone()),
        ];
        let mut counter = 5;
        assert!(
            exact_parts(
                original(),
                end.clone(),
                &[adjustment(1e-24), adjustment(1e-24)],
                geometry(&spans),
                17,
                &mut counter,
                |_, _| true
            )
            .is_err()
        );
        assert_eq!(counter, 5);
        assert!(
            exact_parts(
                original(),
                end,
                &[adjustment(f64::MAX)],
                geometry(&spans[..1]),
                17,
                &mut counter,
                |_, _| true
            )
            .is_err()
        );
        assert_eq!(counter, 5);
    }
}

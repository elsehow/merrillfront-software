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
                || (s.adjustment.us_treatment == super::UsReplacementTreatment::ShelteredDenial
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
    // Each segment is of the shares that replaced one country's loss, even
    // when the loss on them rounds to nothing: they are marked used there.
    let mut us: Vec<_> = segments
        .iter()
        .filter(|s| s.adjustment.country == portfolio::TaxCountry::Us)
        .collect();
    let mut ca: Vec<_> = segments
        .iter()
        .filter(|s| s.adjustment.country == portfolio::TaxCountry::Canada)
        .collect();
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

//! Exact coordinates within one purchase. Local lot custody can fit Decimal
//! while translating its endpoints into the original acquisition does not.
//! These are share coordinates, not money: never round or replenish capacity.
use rust_decimal::Decimal;
use tax::quantity::ExactUnits;

pub(crate) type ExactSpan = (ExactUnits, ExactUnits);

pub(super) fn retained_origin(span: &ExactSpan, held: Decimal) -> Result<ExactUnits, &'static str> {
    if held <= Decimal::ZERO {
        return Err("native prior replacement requires positive custody");
    }
    span.1
        .checked_sub(&ExactUnits::from_decimal(held))
        .filter(|origin| *origin >= span.0 && *origin < span.1)
        .ok_or("native prior replacement exceeds its original interval")
}

pub(super) fn translated(
    span: ExactSpan,
    origin: &ExactUnits,
    parent: &ExactSpan,
) -> Result<ExactSpan, &'static str> {
    if span.0 >= span.1 {
        return Err("native replacement has an empty lineage interval");
    }
    let translated = (origin.add(&span.0), origin.add(&span.1));
    if translated.0 < parent.0 || translated.1 > parent.1 {
        return Err("replacement exceeds original lineage");
    }
    Ok(translated)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn units(value: &str) -> ExactUnits {
        value.parse().unwrap()
    }
    fn decimal(value: &str) -> Decimal {
        value.parse().unwrap()
    }

    #[test]
    fn translated_native_interval_keeps_the_captured_share_residue() {
        // Captured development failure: Decimal translation rounded this start
        // upward to ...0916, making genuine custody larger than its lineage.
        let end = units("1384.8062686977240000000000000");
        let held = decimal("131.36224288451598234745390846");
        let true_start = end.checked_sub(&ExactUnits::from_decimal(held)).unwrap();
        assert_eq!(true_start, units("1253.44402581320801765254609154"));
        assert!(true_start.to_decimal().is_none());
        let parent = (ExactUnits::default(), end.clone());
        let span = translated(
            (ExactUnits::default(), ExactUnits::from_decimal(held)),
            &true_start,
            &parent,
        )
        .unwrap();
        assert_eq!(span, (true_start.clone(), end));
        assert_eq!(retained_origin(&span, held).unwrap(), true_start);
        let reduced = decimal("130.36224288451598234745390846");
        assert_eq!(
            retained_origin(&span, reduced).unwrap(),
            true_start.add(&units("1"))
        );
        assert!(retained_origin(&span, decimal("131.36224288451598234745390847")).is_err());
        assert!(retained_origin(&span, Decimal::ZERO).is_err());
        assert!(translated((units("0"), units("200")), &true_start, &parent).is_err());
        let encoded = serde_json::to_string(&span).unwrap();
        assert_eq!(serde_json::from_str::<ExactSpan>(&encoded).unwrap(), span);
    }

    #[test]
    fn tiny_children_remain_disjoint_at_a_large_original_coordinate() {
        let start = units("10.000000000000000000000000001");
        let parent = (start.clone(), units("10.000000000000000000000000002"));
        let cut = units("0.0000000000000000000000000006");
        let width = units("0.000000000000000000000000001");
        let first = translated((units("0"), cut.clone()), &start, &parent).unwrap();
        let last = translated((cut, width), &start, &parent).unwrap();
        assert_eq!(first.1, last.0);
        assert!(first.0 < first.1 && last.0 < last.1);
        assert_eq!(last.1, parent.1);
        assert_eq!(
            retained_origin(&last, decimal("0.0000000000000000000000000004")).unwrap(),
            last.0
        );
        assert!(translated((units("1"), units("0")), &start, &parent).is_err());
    }
}

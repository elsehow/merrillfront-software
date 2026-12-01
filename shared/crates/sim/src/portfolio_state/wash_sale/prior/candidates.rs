//! Order-preserving candidate pruning. Quantities only decrease during a pass,
//! so cached subtree maxima are upper bounds even after another date's cursor
//! consumed shares. Refresh visited leaves lazily; never discard journal facts.
use super::*;

pub(super) struct SaleCursor {
    indices: Vec<usize>,
    quantities: QuantityIndex,
}

/// Array segment tree over journal order, not quantity order. `next` still
/// chooses the earliest eligible sale. Only a monotone representability test
/// of the maximum can reject a subtree; all financial matching stays outside.
struct QuantityIndex {
    maxima: Vec<f64>,
    base: usize,
    #[cfg(test)]
    visits: usize,
}
impl QuantityIndex {
    fn new(values: impl ExactSizeIterator<Item = f64>) -> Self {
        let base = values.len().max(1).next_power_of_two();
        let mut maxima = vec![0.; base * 2];
        for (i, value) in values.enumerate() {
            maxima[base + i] = value;
        }
        for i in (1..base).rev() {
            maxima[i] = maxima[i * 2].max(maxima[i * 2 + 1]);
        }
        Self {
            maxima,
            base,
            #[cfg(test)]
            visits: 0,
        }
    }

    fn next(
        &mut self,
        from: usize,
        current: impl Fn(usize) -> f64,
        possible: impl Fn(f64) -> bool,
    ) -> Option<usize> {
        self.find(1, 0, self.base, from, &current, &possible)
    }

    fn find(
        &mut self,
        node: usize,
        low: usize,
        high: usize,
        from: usize,
        current: &impl Fn(usize) -> f64,
        possible: &impl Fn(f64) -> bool,
    ) -> Option<usize> {
        #[cfg(test)]
        {
            self.visits += 1;
        }
        if high <= from || self.maxima[node] <= 0. || !possible(self.maxima[node]) {
            return None;
        }
        if high - low == 1 {
            let quantity = current(low);
            debug_assert!(
                quantity <= self.maxima[node],
                "matching capacity increased within pass"
            );
            self.maxima[node] = quantity;
            return (quantity > 0. && possible(quantity)).then_some(low);
        }
        let mid = low + (high - low) / 2;
        let found = self
            .find(node * 2, low, mid, from, current, possible)
            .or_else(|| self.find(node * 2 + 1, mid, high, from, current, possible));
        self.maxima[node] = self.maxima[node * 2].max(self.maxima[node * 2 + 1]);
        found
    }
}

pub(super) enum SaleCandidates {
    Indexed {
        by_symbol: BTreeMap<Symbol, Vec<usize>>,
        by_purchase: BTreeMap<(Symbol, Date), SaleCursor>,
    },
    #[cfg(test)]
    Scanning(Vec<usize>),
}
impl SaleCandidates {
    pub(super) fn stage_legacy_parts(&self) -> bool {
        match self {
            Self::Indexed { .. } => true,
            #[cfg(test)]
            Self::Scanning(_) => false,
        }
    }

    pub(super) fn indexed(sales: &[LossSale], candidates: &[usize]) -> Self {
        let mut by_symbol = BTreeMap::<Symbol, Vec<usize>>::new();
        for &index in candidates {
            let sale = &sales[index];
            if sale.us.shares > 0. {
                by_symbol
                    .entry(sale.source.tax.symbol.clone())
                    .or_default()
                    .push(index);
            }
        }
        Self::Indexed {
            by_symbol,
            by_purchase: BTreeMap::new(),
        }
    }

    pub(super) fn next(
        &mut self,
        sales: &[LossSale],
        symbol: &Symbol,
        purchased: Date,
        from: usize,
        possible: impl Fn(f64) -> bool,
    ) -> Option<(usize, usize)> {
        match self {
            Self::Indexed {
                by_symbol,
                by_purchase,
            } => {
                let cursor = by_purchase
                    .entry((symbol.clone(), purchased))
                    .or_insert_with(|| {
                        let indices: Vec<_> = by_symbol
                            .get(symbol)
                            .into_iter()
                            .flatten()
                            .copied()
                            .filter(|&index| {
                                let sale = &sales[index];
                                purchased <= sale.at
                                    && WINDOW.contains_delta(purchased.days_until(&sale.at))
                            })
                            .collect();
                        let quantities =
                            QuantityIndex::new(indices.iter().map(|&i| sales[i].us.shares));
                        SaleCursor {
                            indices,
                            quantities,
                        }
                    });
                cursor
                    .quantities
                    .next(from, |i| sales[cursor.indices[i]].us.shares, possible)
                    .map(|position| (position, cursor.indices[position]))
            }
            #[cfg(test)]
            Self::Scanning(indices) => indices.get(from).map(|&index| (from, index)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn matching_endpoint_is_monotone_across_positive_finite_float_range(
            raw in any::<[u64; 4]>()
        ) {
            let [a, b, c, d] = raw.map(|bits| f64::from_bits(bits & 0x7fef_ffff_ffff_ffff));
            let cursor = a.min(b);
            let purchased = a.max(b);
            for endpoint in [LossBalance::matching_end, LossBalance::floating_matching_end] {
                let low = endpoint(c.min(d), cursor, purchased);
                let high = endpoint(c.max(d), cursor, purchased);
                if let Some(low) = low {
                    prop_assert!(high.is_some_and(|high| high >= low));
                }
            }
            if let Some(end) = LossBalance::floating_matching_end(c, 0., purchased) {
                let remainder = purchased - end;
                prop_assert!(end <= c && end <= purchased);
                prop_assert_eq!(end + remainder, purchased);
                // Error-free two-sum detects shares hidden by rounded addition.
                let error = if end >= remainder {
                    (end - purchased) + remainder
                } else {
                    (remainder - purchased) + end
                };
                prop_assert_eq!(error, 0.);
                if let Some(next) = LossBalance::floating_matching_end(d, end, purchased) {
                    let matched = next - end;
                    prop_assert!(matched <= d);
                    prop_assert_eq!(end + matched, next);
                    let error = if end >= matched {
                        (end - next) + matched
                    } else {
                        (matched - next) + end
                    };
                    prop_assert_eq!(error, 0.);
                }
            }
        }
    }

    #[test]
    fn impossible_residuals_are_retained_and_skipped_as_a_group() {
        let mut values = vec![1e-20; 16384];
        let mut tree = QuantityIndex::new(values.iter().copied());
        let fits = |shares| LossBalance::matching_end(shares, 1., 2.).is_some();
        for _ in 0..100 {
            assert_eq!(tree.next(0, |i| values[i], fits), None);
        }
        assert_eq!(tree.visits, 100); // One subtree check, not 1,638,400 sales.
        // At a smaller cursor the same retained shares can now match.
        assert_eq!(
            tree.next(
                0,
                |i| values[i],
                |s| LossBalance::matching_end(s, 0., 1.).is_some()
            ),
            Some(0)
        );
        values[0] = 0.;
        assert_eq!(tree.next(0, |i| values[i], |s| s > 0.), Some(1));
        assert_eq!(values[1], 1e-20);
    }

    #[test]
    fn stale_upper_bounds_and_interleaved_ranges_preserve_first_fit_order() {
        let mut values: Vec<_> = (0..128)
            .map(|i| if i % 3 == 0 { 1. } else { 1e-20 })
            .collect();
        let mut tree = QuantityIndex::new(values.iter().copied());
        for pass in 0..5 {
            for from in (0..128).rev() {
                let cutoff = if pass % 2 == 0 { 0.5 } else { 0. };
                let expected = (from..values.len()).find(|&i| values[i] > cutoff);
                assert_eq!(tree.next(from, |i| values[i], |s| s > cutoff), expected);
                if let Some(i) = expected {
                    values[i] *= 0.25;
                }
            }
        }
    }
}

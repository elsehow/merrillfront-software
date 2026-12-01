//! Explicit pre-inception proxies on an observed monthly calendar.
//! Weights reset at each month's opening. This is a declared approximation,
//! with no fitted alpha, inferred distributions, or independently drawn returns.
use super::ReinvestedMonth;
use domain::YearMonth;
use std::collections::BTreeMap;

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WeightedHistory {
    pub weight: f64,
    pub months: Vec<ReinvestedMonth>,
}

pub struct PrefixedHistory {
    pub months: Vec<ReinvestedMonth>,
    pub observed_from: YearMonth,
    pub proxy_months: usize,
}

fn calendar(rows: &[YearMonth]) -> Result<(), &'static str> {
    if rows.is_empty() || rows.windows(2).any(|p| p[0].next() != p[1]) {
        return Err("proxy calendar must be nonempty and consecutive");
    }
    Ok(())
}

fn index(rows: &[ReinvestedMonth]) -> Result<BTreeMap<YearMonth, f64>, &'static str> {
    calendar(&rows.iter().map(|r| r.month).collect::<Vec<_>>())?;
    if rows
        .iter()
        .any(|r| !r.nominal_total_return.is_finite() || r.nominal_total_return <= -1.)
    {
        return Err("invalid proxy or observed monthly total return");
    }
    Ok(rows
        .iter()
        .map(|r| (r.month, r.nominal_total_return))
        .collect())
}

/// A self-financing monthly constant-weight proxy in nominal USD. Sources must
/// already include reinvested distributions; this function adds no cash, fees,
/// trading cost or tax characterization. The caller declares those limitations.
fn component_series(
    components: &[WeightedHistory],
) -> Result<Vec<BTreeMap<YearMonth, f64>>, &'static str> {
    if components.is_empty()
        || components
            .iter()
            .any(|c| !c.weight.is_finite() || c.weight <= 0. || c.weight > 1.)
        || (components.iter().map(|c| c.weight).sum::<f64>() - 1.).abs() > 1e-12
    {
        return Err("proxy weights must be positive and sum to one");
    }
    components.iter().map(|c| index(&c.months)).collect()
}

/// A self-financing monthly constant-weight proxy; all distributions are
/// already reinvested in the input returns. No additional cash/cost is applied.
pub fn constant_weight_months(
    components: &[WeightedHistory],
    months: &[YearMonth],
) -> Result<Vec<ReinvestedMonth>, &'static str> {
    calendar(months)?;
    let series = component_series(components)?;
    months
        .iter()
        .map(|month| {
            let mut value = 0.;
            for (c, rows) in components.iter().zip(&series) {
                value += c.weight
                    * rows
                        .get(month)
                        .ok_or("proxy component lacks requested month")?;
            }
            if !value.is_finite() || value <= -1. {
                return Err("invalid blended proxy return");
            }
            Ok(ReinvestedMonth {
                month: *month,
                nominal_total_return: value,
            })
        })
        .collect()
}

/// Fill ONLY the prefix preceding the first observed return. A gap or missing
/// suffix in observed data is an error, never an invitation to substitute the
/// proxy. Observed returns pass through exactly, including unfavorable months.
pub fn prepend_proxy(
    observed: &[ReinvestedMonth],
    components: &[WeightedHistory],
    months: &[YearMonth],
) -> Result<PrefixedHistory, &'static str> {
    calendar(months)?;
    let observed_index = index(observed)?;
    let observed_from = observed[0].month;
    let proxy_months = months.partition_point(|m| *m < observed_from);
    let mut result = if proxy_months == 0 {
        // A shorter shared window can be entirely observed. Keep validating
        // the declared components, but do not require unused dates or emit returns.
        component_series(components)?;
        Vec::new()
    } else {
        constant_weight_months(components, &months[..proxy_months])?
    };
    for month in &months[proxy_months..] {
        result.push(ReinvestedMonth {
            month: *month,
            nominal_total_return: *observed_index
                .get(month)
                .ok_or("observed fund lacks requested month")?,
        });
    }
    Ok(PrefixedHistory {
        months: result,
        observed_from,
        proxy_months,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rows(start: u32, returns: &[f64]) -> Vec<ReinvestedMonth> {
        returns
            .iter()
            .enumerate()
            .map(|(i, r)| ReinvestedMonth {
                month: YearMonth::new(2000, start + i as u32).unwrap(),
                nominal_total_return: *r,
            })
            .collect()
    }
    fn components() -> Vec<WeightedHistory> {
        vec![
            WeightedHistory {
                weight: 0.8,
                months: rows(1, &[0.1, -0.5, 0.2, 0.1]),
            },
            WeightedHistory {
                weight: 0.2,
                months: rows(1, &[-0.1, 0.1, -0.1, 0.1]),
            },
        ]
    }
    fn months() -> Vec<YearMonth> {
        rows(1, &[0.; 4]).iter().map(|r| r.month).collect()
    }

    #[test]
    fn dated_weights_preserve_losses_and_observed_suffix_without_fitting() {
        let observed = rows(3, &[-0.25, 0.]);
        let out = prepend_proxy(&observed, &components(), &months()).unwrap();
        assert_eq!(out.proxy_months, 2);
        assert_eq!(out.observed_from, observed[0].month);
        assert!((out.months[0].nominal_total_return - 0.06).abs() < 1e-12);
        assert!((out.months[1].nominal_total_return + 0.38).abs() < 1e-12);
        for (a, b) in out.months[2..].iter().zip(observed) {
            assert_eq!(
                a.nominal_total_return.to_bits(),
                b.nominal_total_return.to_bits()
            );
        }
        let reverse = components().into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            prepend_proxy(&rows(3, &[-0.25, 0.]), &reverse, &months())
                .unwrap()
                .proxy_months,
            2
        );
    }

    #[test]
    fn no_silent_reordering_gap_filling_suffix_extrapolation_or_weight_normalization() {
        for observed in [
            rows(3, &[0.]),
            vec![],
            vec![rows(3, &[0.])[0], rows(5, &[0.])[0]],
        ] {
            assert!(prepend_proxy(&observed, &components(), &months()).is_err());
        }
        for weight in [0., -0.2, 0.9, f64::NAN, f64::INFINITY] {
            let mut c = components();
            c[0].weight = weight;
            assert!(prepend_proxy(&rows(3, &[0.; 2]), &c, &months()).is_err());
        }
        let mut c = components();
        c[0].months.remove(0);
        assert!(prepend_proxy(&rows(3, &[0.; 2]), &c, &months()).is_err());
        for bad in [-1., f64::NAN, f64::INFINITY] {
            let mut c = components();
            c[0].months[0].nominal_total_return = bad;
            assert!(prepend_proxy(&rows(3, &[0.; 2]), &c, &months()).is_err());
        }
    }

    #[test]
    fn clipping_the_calendar_preserves_the_same_observed_boundary_and_returns() {
        let observed = rows(3, &[-0.25, 0.]);
        let full = prepend_proxy(&observed, &components(), &months()).unwrap();
        for (range, count) in [(0..2, 2), (2..4, 0)] {
            let clipped =
                prepend_proxy(&observed, &components(), &months()[range.clone()]).unwrap();
            assert_eq!(clipped.proxy_months, count);
            assert_eq!(clipped.observed_from, full.observed_from);
            for (a, b) in clipped.months.iter().zip(&full.months[range]) {
                assert_eq!(
                    a.nominal_total_return.to_bits(),
                    b.nominal_total_return.to_bits()
                );
            }
        }
    }
}

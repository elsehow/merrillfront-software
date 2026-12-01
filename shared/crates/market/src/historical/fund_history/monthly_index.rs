//! Completed issuer month-end total-return levels. Monthly observations must
//! not be fabricated into daily quotes or passed through a daily-gap waiver.
use super::ReinvestedMonth;
use domain::YearMonth;
use serde::Deserialize;

/// The source attests that this is the completed month's closing index level.
/// Its arbitrary scale is not a share price, cash payment, or tax basis.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MonthlyTotalReturnIndex {
    pub month: YearMonth,
    pub value: f64,
}

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum MonthlyIndexError {
    #[error("monthly index needs an opening level and at least one closing level")]
    TooShort,
    #[error("monthly index levels must have consecutive, increasing months")]
    Calendar,
    #[error("monthly index level or derived return is invalid at {0}")]
    Value(String),
}

/// Native return calculation, with no interpolation, cash inference or fitting.
/// Every adjacent completed month supplies one return, including the last row.
/// Daily feeds still use their separate observed-boundary and coverage checks.
pub fn monthly_reinvested_index_returns(
    rows: &[MonthlyTotalReturnIndex],
) -> Result<Vec<ReinvestedMonth>, MonthlyIndexError> {
    if rows.len() < 2 {
        return Err(MonthlyIndexError::TooShort);
    }
    for row in rows {
        if !row.value.is_finite() || row.value <= 0. {
            return Err(MonthlyIndexError::Value(row.month.as_string()));
        }
    }
    rows.windows(2)
        .map(|pair| {
            let [opening, closing] = pair else {
                unreachable!()
            };
            if opening.month.next() != closing.month {
                return Err(MonthlyIndexError::Calendar);
            }
            let nominal_total_return = closing.value / opening.value - 1.;
            if !nominal_total_return.is_finite() || nominal_total_return <= -1. {
                return Err(MonthlyIndexError::Value(closing.month.as_string()));
            }
            Ok(ReinvestedMonth {
                month: closing.month,
                nominal_total_return,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn levels() -> Vec<MonthlyTotalReturnIndex> {
        [(2023, 12, 100.), (2024, 1, 110.), (2024, 2, 99.)]
            .into_iter()
            .map(|(y, m, value)| MonthlyTotalReturnIndex {
                month: YearMonth::new(y, m).unwrap(),
                value,
            })
            .collect()
    }

    #[test]
    fn completed_months_preserve_losses_scale_and_final_boundary_without_cash() {
        for scale in [0.01, 1., 100.] {
            let rows = levels()
                .into_iter()
                .map(|r| MonthlyTotalReturnIndex {
                    value: r.value * scale,
                    ..r
                })
                .collect::<Vec<_>>();
            let returns = monthly_reinvested_index_returns(&rows).unwrap();
            assert_eq!(returns.len(), 2);
            assert_eq!(returns[0].month, YearMonth::new(2024, 1).unwrap());
            assert_eq!(returns[1].month, YearMonth::new(2024, 2).unwrap());
            assert!((returns[0].nominal_total_return - 0.1).abs() < 1e-12);
            assert!((returns[1].nominal_total_return + 0.1).abs() < 1e-12);
            assert_eq!(
                serde_json::to_value(returns[0])
                    .unwrap()
                    .as_object()
                    .unwrap()
                    .len(),
                2
            );
        }
    }

    #[test]
    fn incomplete_or_invalid_months_cannot_be_filled_or_reordered() {
        let rows = levels();
        assert_eq!(
            monthly_reinvested_index_returns(&rows[..1]).unwrap_err(),
            MonthlyIndexError::TooShort
        );
        for invalid in [
            vec![rows[0], rows[2]],
            vec![rows[0], rows[0]],
            vec![rows[1], rows[0]],
        ] {
            assert_eq!(
                monthly_reinvested_index_returns(&invalid).unwrap_err(),
                MonthlyIndexError::Calendar
            );
        }
        for value in [0., -1., f64::NAN, f64::INFINITY] {
            let mut invalid = rows.clone();
            invalid[0].value = value;
            assert!(matches!(
                monthly_reinvested_index_returns(&invalid),
                Err(MonthlyIndexError::Value(_))
            ));
        }
        assert!(
            serde_json::from_value::<MonthlyTotalReturnIndex>(serde_json::json!({
                "month":"2024-01","value":100.,"distribution":2.
            }))
            .is_err()
        );
    }
}

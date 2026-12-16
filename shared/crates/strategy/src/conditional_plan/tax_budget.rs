//! One liquidity convention for Plan and the native conditional controller.
//! Reserve current/prior unpaid tax in assets; net later years against income.
//! The input income is already net of the withholding in the tax projection.
//! These adjustments are decision forecasts only, never consumption or debits.
use super::PolicyError;
use domain::YearMonth;
use sim::tax_state::TaxYearProjection;

pub fn apply(
    start: YearMonth,
    month: usize,
    years: &[TaxYearProjection],
    income: &mut [f64],
    essential: &mut [f64],
) -> Result<f64, PolicyError> {
    if income.len() != essential.len()
        || month >= income.len()
        || years.windows(2).any(|ys| ys[0].year >= ys[1].year)
        || income
            .iter()
            .chain(essential.iter())
            .any(|x| !x.is_finite() || *x < 0.0)
    {
        return Err(PolicyError("invalid tax budget projection"));
    }
    let opening_offset = i64::from(start.month() - 1);
    let opening_year = i64::from(start.year());
    let current = opening_year + (opening_offset + month as i64) / 12;
    let mut reserve = 0.0;
    for row in years {
        // A forecast refund is not cash until the native settlement credits it.
        let due = row.net_due().to_f64_lossy().max(0.0);
        let year = i64::from(row.year);
        if year <= current {
            reserve += due;
        } else {
            let first = (year - opening_year) * 12 - opening_offset;
            let first = usize::try_from(first).unwrap_or(usize::MAX);
            if first >= income.len() {
                continue;
            }
            let months = first..first.saturating_add(12).min(income.len());
            let gross = income[months.clone()].iter().copied().sum::<f64>();
            let fraction = if gross > 0.0 {
                (1.0 - due / gross).clamp(0.0, 1.0)
            } else {
                0.0
            };
            let excess = (due - gross).max(0.0) / months.len() as f64;
            for m in months {
                income[m] *= fraction;
                essential[m] += excess;
            }
        }
    }
    Ok(reserve)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::Currency;
    fn row(year: i32, assessed: f64, prepaid: f64, withheld: f64) -> TaxYearProjection {
        TaxYearProjection {
            year,
            assessed: Currency::from_f64(assessed),
            prepaid: Currency::from_f64(prepaid),
            withheld: Currency::from_f64(withheld),
        }
    }
    #[test]
    fn january_keeps_prior_bill_and_does_not_subtract_current_bill_from_income_twice() {
        let mut income = vec![100.; 14];
        let mut essential = vec![10.; 14];
        let reserve = apply(
            YearMonth::new(2026, 12).unwrap(),
            1,
            &[
                row(2026, 90., 10., 20.),
                row(2027, 500., 0., 100.),
                row(2028, 250., 0., 0.),
            ],
            &mut income,
            &mut essential,
        )
        .unwrap();
        assert_eq!(reserve, 460.);
        assert_eq!(&income[1..13], &[100.; 12]);
        assert_eq!(income[13], 0.);
        assert_eq!(essential[13], 160.);
    }
    #[test]
    fn projected_refund_never_becomes_spendable_cash() {
        let mut income = vec![0.; 2];
        let mut essential = vec![0.; 2];
        assert_eq!(
            apply(
                YearMonth::new(2026, 12).unwrap(),
                0,
                &[row(2026, 10., 20., 0.), row(2027, 10., 0., 20.)],
                &mut income,
                &mut essential
            )
            .unwrap(),
            0.
        );
        assert_eq!(income, vec![0.; 2]);
        assert_eq!(essential, vec![0.; 2]);
    }

    #[test]
    fn future_years_follow_the_calendar_and_stop_at_the_horizon() {
        let mut income = [100.; 18];
        let mut essential = [10.; 18];
        let reserve = apply(
            YearMonth::new(2026, 10).unwrap(),
            1,
            &[
                row(2026, 50., 0., 0.),
                row(2028, 450., 0., 0.),
                row(i32::MAX, 300., 0., 0.),
            ],
            &mut income,
            &mut essential,
        )
        .unwrap();
        assert_eq!(reserve, 50.);
        assert_eq!(&income[..15], &[100.; 15]);
        assert_eq!(&income[15..], &[0.; 3]);
        assert_eq!(&essential[..15], &[10.; 15]);
        assert_eq!(&essential[15..], &[60.; 3]);
    }
}

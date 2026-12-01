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
    let year_at = |m| start.year() + ((start.month() as usize - 1 + m) / 12) as i32;
    let current = year_at(month);
    let mut reserve = 0.0;
    for row in years {
        // A forecast refund is not cash until the native settlement credits it.
        let due = row.net_due().to_f64_lossy().max(0.0);
        if row.year <= current {
            reserve += due;
        } else {
            let months: Vec<_> = (month..income.len())
                .filter(|&m| year_at(m) == row.year)
                .collect();
            if months.is_empty() {
                continue;
            }
            let gross = months.iter().map(|&m| income[m]).sum::<f64>();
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
}

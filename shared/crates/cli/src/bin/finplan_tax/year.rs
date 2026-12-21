//! `year`: what the proved engine assesses of a year's returns in both
//! countries. Parse, call, print: the tax is the engine's.
use tax::engine::figures::YEAR;
use tax::engine::trial::{Trial, TrialYear, trial_with_sales};

/// The engine's tables are one year's. A return for another year would be
/// assessed under the wrong law, so it is refused here; a forecast may assume
/// today's law for later years, a return may not.
pub fn evaluate(request: Trial) -> anyhow::Result<TrialYear> {
    anyhow::ensure!(
        request.year == YEAR,
        "only {YEAR} can be assessed: the rate tables are that year's and {} has none",
        request.year
    );
    Ok(trial_with_sales(&request, &[])?.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn trial(value: Value) -> anyhow::Result<Trial> {
        Ok(serde_json::from_value(value)?)
    }

    fn single(wages: &str) -> Value {
        json!({
            "year": 2026, "usd_per_cad": "0.73", "joint": false,
            "people": [{"born": "1980-06-15", "us": [["EmploymentSalary", wages]]}],
        })
    }

    fn couple() -> Value {
        json!({
            "year": 2026, "usd_per_cad": "0.73", "joint": true,
            "people": [
                {"born": "1975-03-01",
                 "us": [["EmploymentSalary", "90000"], ["OrdinaryInterest", "1200"]],
                 "canada": [["EmploymentSalary", "123000"], ["OrdinaryInterest", "1600"]],
                 "canada_losses": "4000"},
                {"born": "1977-09-30",
                 "us": [["QualifiedDividendUS", "3000"]],
                 "canada": [["QualifiedDividendUS", "4100"]]},
            ],
            "us_losses": ["500", "2500"],
        })
    }

    /// The same request given straight to the library.
    fn direct(value: Value) -> TrialYear {
        trial_with_sales(&trial(value).unwrap(), &[]).unwrap().0
    }

    fn same(a: &TrialYear, b: &TrialYear) -> bool {
        format!("{a:?}") == format!("{b:?}")
    }

    #[test]
    fn single_filer_is_the_engines() {
        let got = evaluate(trial(single("100000")).unwrap()).unwrap();
        assert!(same(&got, &direct(single("100000"))));
        assert_eq!(got.canada.len(), 1);
        assert!(got.us_before_credits > rust_decimal::Decimal::ZERO);
    }

    #[test]
    fn joint_couple_is_the_engines() {
        let got = evaluate(trial(couple()).unwrap()).unwrap();
        assert!(same(&got, &direct(couple())));
        assert_eq!(got.canada.len(), 2);
        // The first person's Canadian return is positive; the second has no
        // Canadian loss to carry out.
        assert!(got.canada[0].before_credits > rust_decimal::Decimal::ZERO);
    }

    #[test]
    fn more_ordinary_income_never_lowers_us_tax() {
        let low = evaluate(trial(single("60000")).unwrap()).unwrap();
        let high = evaluate(trial(single("120000")).unwrap()).unwrap();
        assert!(high.us_before_credits >= low.us_before_credits);
        assert!(high.us_before_credits > low.us_before_credits);
    }

    #[test]
    fn no_income_owes_nothing() {
        let got = evaluate(trial(single("0")).unwrap()).unwrap();
        assert_eq!(got.us_before_credits, rust_decimal::Decimal::ZERO);
    }

    #[test]
    fn unknown_field_is_refused() {
        let mut value = single("1000");
        value["surprise"] = json!(1);
        assert!(trial(value).is_err());
        let mut value = single("1000");
        value["people"][0]["surprise"] = json!(1);
        assert!(trial(value).is_err());
    }

    #[test]
    fn non_positive_rate_is_refused() {
        for rate in ["0", "-0.73"] {
            let mut value = single("1000");
            value["usd_per_cad"] = json!(rate);
            let error = evaluate(trial(value).unwrap()).unwrap_err();
            assert_eq!(
                error.to_string(),
                "a trial's exchange rate must be positive"
            );
        }
    }

    #[test]
    fn joint_needs_two_people() {
        let mut value = single("1000");
        value["joint"] = json!(true);
        assert!(evaluate(trial(value).unwrap()).is_err());
    }

    #[test]
    fn a_year_without_tables_is_refused() {
        for year in [YEAR - 1, YEAR + 1] {
            let mut request = single("50000");
            request["year"] = json!(year);
            let error = evaluate(trial(request).unwrap()).unwrap_err().to_string();
            assert!(error.contains("rate tables"), "{error}");
        }
    }
}

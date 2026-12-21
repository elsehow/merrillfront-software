//! `year`: what the proved engine assesses of a year's returns in both
//! countries. Parse, call, print: the tax is the engine's.
use tax::engine::figures::YEARS;
use tax::engine::trial::{Trial, TrialYear, trial_with_sales};

/// Each vendored year is assessed on its own tables. A return for any other
/// year would be assessed under the wrong law, so it is refused here; a
/// forecast may assume today's law for later years, a return may not. A year's
/// tables may leave a figure unstated, and a return that needs it is refused
/// by the engine.
pub fn evaluate(request: Trial) -> anyhow::Result<TrialYear> {
    anyhow::ensure!(
        YEARS.contains(&request.year),
        "{} cannot be assessed: it has no rate tables (the years with tables are {})",
        request.year,
        YEARS.map(|y| y.to_string()).join(" and ")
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

    fn refusal(value: Value) -> String {
        evaluate(trial(value).unwrap()).unwrap_err().to_string()
    }

    #[test]
    fn joint_needs_two_people() {
        let mut value = single("1000");
        value["joint"] = json!(true);
        assert_eq!(
            refusal(value),
            "a joint return needs the spouse's date of birth"
        );
    }

    #[test]
    fn a_trial_names_one_or_two_people() {
        let mut value = single("1000");
        value["people"] = json!([]);
        assert_eq!(
            refusal(value.clone()),
            "a trial names no person and date of birth; the engine reads each person's age"
        );
        value["people"] = json!([
            {"born": "1980-06-15"}, {"born": "1980-06-15"}, {"born": "1980-06-15"}
        ]);
        assert_eq!(
            refusal(value),
            "a trial has one or two people, the first two married if the return is joint"
        );
    }

    #[test]
    fn negative_losses_and_dividends_are_refused() {
        let message = "a trial's carried losses and dividends cannot be negative";
        for (path, value) in [
            ("us_losses", json!(["-1", "0"])),
            ("us_losses", json!(["0", "-1"])),
        ] {
            let mut request = single("1000");
            request[path] = value;
            assert_eq!(refusal(request), message);
        }
        let mut request = single("1000");
        request["people"][0]["canada_losses"] = json!("-1");
        assert_eq!(refusal(request), message);
        // A qualified amount above the dividends leaves the ordinary part
        // negative: the Python splits it, the program refuses it.
        for facet in ["OrdinaryDividendUS", "QualifiedDividendUS"] {
            for side in ["us", "canada"] {
                let mut request = single("1000");
                request["people"][0][side] = json!([[facet, "-1"]]);
                assert_eq!(refusal(request), message);
            }
        }
    }

    #[test]
    fn a_2025_return_is_assessed_on_its_own_tables() {
        // Invented: $150,000 of wages, less the 2025 standard deduction of
        // $15,750, is $134,250; the 2025 Tax Computation Worksheet, Section
        // A: × 24% less $7,153.00 is $25,067.
        let mut request = single("150000");
        request["year"] = json!(2025);
        let got = evaluate(trial(request.clone()).unwrap()).unwrap();
        assert!(same(&got, &direct(request)));
        assert_eq!(got.us_regular, rust_decimal::Decimal::from(25_067));
        let now = evaluate(trial(single("150000")).unwrap()).unwrap();
        assert_ne!(now.us_regular, got.us_regular);
    }

    #[test]
    fn a_year_without_tables_is_refused() {
        let first = YEARS[0];
        let last = YEARS[YEARS.len() - 1];
        for year in [first - 1, last + 1] {
            let mut request = single("50000");
            request["year"] = json!(year);
            let error = evaluate(trial(request).unwrap()).unwrap_err().to_string();
            assert!(error.contains("rate tables"), "{error}");
        }
    }
}

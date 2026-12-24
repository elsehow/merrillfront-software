//! What reaches the engine from a trial. The engine's law is proved; which
//! account, record and carry each sum enters, and at what exchange rate, is
//! not. Each line of these invented years enters by another path, and a line
//! entered elsewhere changes an answer.

use serde_json::{Value, json};
use tax::engine::trial::trial_with_sales;

fn assessed(year: Value) -> Value {
    let trial = serde_json::from_value(year).unwrap();
    serde_json::to_value(trial_with_sales(&trial, &[]).unwrap().0).unwrap()
}

#[test]
fn a_joint_year_at_a_reciprocal_quote() {
    let year = json!({
        "year": 2026, "usd_per_cad": "0.7299270072992700729927007299", "joint": true,
        "people": [
            {"born": "1971-03-15",
             "us": [["EmploymentSalary", "150000"], ["TfsaGrowth", "3000"],
                    ["RealizedLTCGUS", "90000"], ["RealizedSTCGUS", "-4000"],
                    ["CurrencyInvestmentGainUS", "700"]],
             "canada": [["EmploymentSalary", "205500"], ["RealizedGainCA", "30000"],
                        ["CapitalGainDistributionUS", "13700"]],
             "canada_losses": "4000"},
            // 59½ next January: the IRA's $30,000 bears §72(t)'s 10%.
            {"born": "1967-07-10",
             "us": [["RrspDistribution", "20000"], ["TraditionalIraDistribution", "30000"],
                    ["CapitalGainDistributionUS", "10000"], ["STCG", "-1500"],
                    ["CharitableContribution", "2000"]],
             "canada": [["RrspDistribution", "27400"], ["TraditionalIraDistribution", "41100"],
                        ["STCG", "-60000"], ["EligibleDividendCanadian", "1370"]],
             "canada_losses": "1234.56"}],
        "us_losses": ["500", "2500"]
    });
    let expected = json!({
        "us_regular": "40879.00", "us_credit": "32660.68", "us_minimum": "0.00",
        "us_niit": "1717.60", "us_losses": ["0.00", "0.00"],
        "canada": [{"before_credits": "71888.61", "losses": "0.00"},
                   {"before_credits": "10231.79", "losses": "31234.56"}],
        "tax": "72934.77"
    });
    assert_eq!(assessed(year), expected);
}

#[test]
fn separate_years_whose_losses_are_carried_out() {
    let year = json!({
        "year": 2027, "usd_per_cad": "0.75", "joint": false,
        "people": [
            {"born": "1968-01-20",
             "us": [["Plan401kDistribution", "60000"], ["CurrencyInvestmentGainUS", "-900"],
                    ["EmploymentSalary", "40000"]],
             "canada": [["Plan401kDistribution", "82000"], ["EmploymentSalary", "53333.33"],
                        ["OrdinaryInterest", "8000"]]},
            {"born": "1980-07-04",
             "us": [["RealizedLTCGUS", "-7000"], ["RealizedSTCGUS", "-3000"],
                    ["QualifiedDividendUS", "250000"]],
             "canada": [["QualifiedDividendUS", "333333.33"], ["RealizedGainCA", "-5000"],
                        ["CharitableContribution", "4000"]],
             "canada_losses": "777.77"}],
        "us_losses": ["1000", "0"]
    });
    let expected = json!({
        "us_regular": "39929.00", "us_credit": "4967.74", "us_minimum": "0.00",
        "us_niit": "4693.00", "us_losses": ["1500.00", "7000.00"],
        "canada": [{"before_credits": "34339.53", "losses": "0.00"},
                   {"before_credits": "123534.40", "losses": "3277.77"}],
        "tax": "125980.70"
    });
    assert_eq!(assessed(year), expected);
}

/// Nobody files, and everyone is still listed.
#[test]
fn a_year_with_nothing_to_report() {
    let year = json!({
        "year": 2026, "usd_per_cad": "0.73", "joint": true,
        "people": [{"born": "1980-02-29"}, {"born": "1981-05-06", "canada_losses": "12.34"}]
    });
    let answer = assessed(year);
    assert_eq!(answer["tax"], json!("0.00"));
    assert_eq!(answer["canada"][1]["losses"], json!("12.34"));
}

//! Canadian cost of imported positions at the opening date.
//!
//! Each row gives a position's shares, its USD value at the opening date and
//! an estimate of its CAD cost per USD of that value, with a low and a high
//! bound. Rows that name one identical property share a cost pool. A row's
//! cost is the amount the pool would release if those shares were sold.

use anyhow::{Context, Result, ensure};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::quantity::Share;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tax::ca::acb::AcbProjection;
use tax::ca::identical_property::pool_key;
use tax::quantity::{ExactQuantity, ExactUnits};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    lots: Vec<Lot>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lot {
    symbol: String,
    shares: ExactQuantity<Share>,
    opening_value: Currency<USD>,
    cad_per_usd: Estimate<Decimal>,
}

/// A reference amount between its stated bounds.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Estimate<T> {
    low: T,
    value: T,
    high: T,
}

#[derive(Serialize)]
pub(super) struct OpeningBasis {
    lots: Vec<LotCost>,
}

#[derive(Serialize)]
struct LotCost {
    pool: String,
    cost: Estimate<Currency<CAD>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PoolRequest {
    symbols: Vec<String>,
}

#[derive(Serialize)]
pub(super) struct Pools {
    pools: BTreeMap<String, String>,
}

/// The pool each symbol belongs to, by the rule the costs above use.
pub(super) fn pools(request: PoolRequest) -> Result<Pools> {
    let pools = request
        .symbols
        .into_iter()
        .map(|symbol| {
            ensure!(!symbol.trim().is_empty(), "symbol is missing");
            let pool = pool_key(&symbol);
            Ok((symbol, pool))
        })
        .collect::<Result<_>>()?;
    Ok(Pools { pools })
}

/// One taxpayer's pools under the low, reference and high estimates.
pub(super) fn evaluate(request: Request) -> Result<OpeningBasis> {
    let owner = MemberId::from_path_local(0, 0);
    let mut books = [(); 3].map(|()| AcbProjection::<Share>::new());
    let mut keys = Vec::with_capacity(request.lots.len());
    for lot in &request.lots {
        let Estimate { low, value, high } = lot.cad_per_usd;
        ensure!(
            !lot.symbol.trim().is_empty()
                && lot.shares.amount() > Decimal::ZERO
                && lot.opening_value.amount() > Decimal::ZERO
                && Decimal::ZERO <= low
                && low <= value
                && value <= high,
            "invalid opening basis row"
        );
        let key = pool_key(&lot.symbol);
        let opening = ExactUnits::from_decimal(lot.opening_value.amount());
        for (book, rate) in books.iter_mut().zip([low, value, high]) {
            let cost = opening
                .multiply_money(rate)
                .context("opening cost overflow")?;
            acquire(book, owner, &key, lot.shares.clone(), Currency::new(cost))?;
        }
        keys.push(key);
    }
    let lots = request
        .lots
        .iter()
        .zip(keys)
        .map(|(lot, pool)| {
            let [low, value, high] = [0, 1, 2].map(|scenario| {
                lot.shares
                    .amount()
                    .multiply_money(books[scenario].acb_per_unit(owner, &pool).amount())
                    .map(Currency::new)
            });
            let cost = Estimate {
                low: low.context("opening cost overflow")?,
                value: value.context("opening cost overflow")?,
                high: high.context("opening cost overflow")?,
            };
            Ok(LotCost { pool, cost })
        })
        .collect::<Result<_>>()?;
    Ok(OpeningBasis { lots })
}

/// Check that the pooled cost stays representable before the pool, which
/// asserts on its inputs, receives the acquisition.
fn acquire(
    book: &mut AcbProjection<Share>,
    owner: MemberId,
    pool: &str,
    shares: ExactQuantity<Share>,
    cost: Currency<CAD>,
) -> Result<()> {
    let total = book
        .total_acb(owner, pool)
        .amount()
        .checked_add(cost.amount())
        .context("ACB total overflow")?;
    let units = book.units(owner, pool).amount().add(&shares.amount());
    let rate = units
        .divide_money(total)
        .context("ACB unit cost overflow")?;
    units.multiply_money(rate).context("ACB total overflow")?;
    book.observe_exact_cost(owner, pool, shares, cost);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, from_value, json, to_value};

    fn costs(lots: Value) -> Value {
        to_value(evaluate(from_value(json!({ "lots": lots })).unwrap()).unwrap()).unwrap()
    }

    fn lot(symbol: &str, shares: &str, value: &str, rate: [&str; 3]) -> Value {
        json!({"symbol": symbol, "shares": shares, "opening_value": value,
               "cad_per_usd": {"low": rate[0], "value": rate[1], "high": rate[2]}})
    }

    fn decimal(value: &Value) -> Decimal {
        value.as_str().unwrap().parse().unwrap()
    }

    #[test]
    fn a_single_lot_costs_its_value_at_each_rate() {
        let result = costs(json!([lot("CEDAR", "10", "1000", ["1.2", "1.3", "1.4"])]));
        let cost = &result["lots"][0]["cost"];
        assert_eq!(result["lots"][0]["pool"], "CEDAR");
        assert_eq!(decimal(&cost["low"]), Decimal::from(1200));
        assert_eq!(decimal(&cost["value"]), Decimal::from(1300));
        assert_eq!(decimal(&cost["high"]), Decimal::from(1400));
    }

    #[test]
    fn lots_of_one_property_share_the_average_cost_per_share() {
        // 10 shares cost 1,300 and 30 shares cost 2,600: 97.50 a share.
        let result = costs(json!([
            lot("BRK B", "10", "1000", ["1.3", "1.3", "1.3"]),
            lot("MAPLE", "5", "500", ["1", "1", "1"]),
            lot("BRK.B", "30", "2000", ["1.3", "1.3", "1.3"]),
        ]));
        let lots = result["lots"].as_array().unwrap();
        assert_eq!(lots[0]["pool"], "BRK-B");
        assert_eq!(lots[2]["pool"], "BRK-B");
        assert_eq!(decimal(&lots[0]["cost"]["value"]), Decimal::from(975));
        assert_eq!(decimal(&lots[2]["cost"]["value"]), Decimal::from(2925));
        assert_eq!(decimal(&lots[1]["cost"]["value"]), Decimal::from(500));
    }

    #[test]
    fn a_renamed_company_pools_with_its_earlier_symbol() {
        let result = costs(json!([
            lot("FB", "1", "100", ["1", "1", "1"]),
            lot("META", "3", "500", ["1", "1", "1"]),
        ]));
        let lots = result["lots"].as_array().unwrap();
        assert_eq!(lots[0]["pool"], "META");
        assert_eq!(decimal(&lots[0]["cost"]["value"]), Decimal::from(150));
        assert_eq!(decimal(&lots[1]["cost"]["value"]), Decimal::from(450));
    }

    #[test]
    fn each_estimate_pools_separately() {
        let result = costs(json!([
            lot("OAK", "1", "100", ["1", "2", "4"]),
            lot("OAK", "1", "100", ["1", "1", "1"]),
        ]));
        let cost = &result["lots"][0]["cost"];
        assert_eq!(decimal(&cost["low"]), Decimal::from(100));
        assert_eq!(decimal(&cost["value"]), Decimal::from(150));
        assert_eq!(decimal(&cost["high"]), Decimal::from(250));
    }

    #[test]
    fn a_repeating_unit_cost_keeps_the_pool_total_to_twenty_places() {
        let result = costs(json!([
            lot("ELM", "1", "100", ["1", "1", "1"]),
            lot("ELM", "2", "100", ["1", "1", "1"]),
        ]));
        let lots = result["lots"].as_array().unwrap();
        let total = decimal(&lots[0]["cost"]["value"]) + decimal(&lots[1]["cost"]["value"]);
        assert!((total - Decimal::from(200)).abs() < Decimal::new(1, 20));
    }

    #[test]
    fn invalid_rows_are_refused() {
        for bad in [
            lot("", "1", "100", ["1", "1", "1"]),
            lot("OAK", "0", "100", ["1", "1", "1"]),
            lot("OAK", "1", "0", ["1", "1", "1"]),
            lot("OAK", "1", "100", ["-1", "1", "1"]),
            lot("OAK", "1", "100", ["2", "1", "3"]),
            lot("OAK", "1", "100", ["1", "3", "2"]),
        ] {
            assert!(evaluate(from_value(json!({ "lots": [bad] })).unwrap()).is_err());
        }
        assert!(from_value::<Request>(json!({"lots": [], "extra": 1})).is_err());
    }

    #[test]
    fn pools_are_reported_for_each_symbol() {
        let result = pools(from_value(json!({"symbols": ["BRK B", "FB", "VTI"]})).unwrap());
        let named = to_value(result.unwrap()).unwrap();
        assert_eq!(
            named["pools"],
            json!({"BRK B": "BRK-B", "FB": "META", "VTI": "VTI"})
        );
        assert!(pools(from_value(json!({"symbols": [" "]})).unwrap()).is_err());
    }
}

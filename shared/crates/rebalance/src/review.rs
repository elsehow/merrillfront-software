//! Household reviews beside the rebalancing rule: the monthly check-in, sale and income
//! summaries, the cash floor and the managed account's share of the target.
mod check_in;
use super::verify::AMOUNT_LIMIT;
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Review {
    CheckIn(Box<check_in::Observation>),
    Sales(super::review_orders::Sales),
    Income(super::review_orders::Income),
    Funding {
        floor: Decimal,
        index: Decimal,
        projected: Decimal,
        available: Decimal,
    },
    Residual {
        total: Decimal,
        target: Decimal,
        outside_equity: Decimal,
        managed: Decimal,
    },
}

// The report uses 28 significant digits, half-even. Do not pad exact amounts.
pub(super) fn report_precision(value: Decimal) -> Result<Decimal, String> {
    if value.mantissa().abs() >= 10_i128.pow(28) {
        value
            .round_sf(28)
            .ok_or_else(|| "Report exceeds decimal limits".into())
    } else {
        Ok(value)
    }
}

fn amount(v: Decimal) -> bool {
    (Decimal::ZERO..=AMOUNT_LIMIT).contains(&v)
}
fn fraction(v: Decimal) -> bool {
    (Decimal::ZERO..=Decimal::ONE).contains(&v)
}

impl Review {
    pub(crate) fn run(self) -> Result<Value, String> {
        match self {
            Self::CheckIn(day) => day.report(),
            Self::Sales(sales) => sales.aggregate(),
            Self::Income(income) => income.project(),
            Self::Funding {
                floor,
                index,
                projected,
                available,
            } => {
                if !amount(floor)
                    || !amount(index)
                    || index.is_zero()
                    || !amount(projected.abs())
                    || !amount(available)
                {
                    return Err("Invalid cash forecast or reserve".into());
                }
                let threshold = floor * index;
                let need = (threshold - projected).max(Decimal::ZERO);
                let sale = need.min(available);
                Ok(json!({"floor":threshold,"sale":sale,"remaining":need-sale}))
            }
            Self::Residual {
                total,
                target,
                outside_equity,
                managed,
            } => {
                if !fraction(target)
                    || !amount(total)
                    || !amount(outside_equity)
                    || !amount(managed)
                    || managed.is_zero()
                    || managed > total
                    || outside_equity > total - managed
                {
                    return Err("Invalid outside equity".into());
                }
                let needed = total * target - outside_equity;
                if needed < Decimal::ZERO || needed > managed {
                    return Err("Target is unreachable inside the managed account".into());
                }
                Ok(json!({"equity": needed / managed}))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn review(v: Value) -> Result<Value, String> {
        serde_json::from_value::<Review>(v).unwrap().run()
    }
    #[test]
    fn residual_weight_and_cash_shortfall_are_separate() {
        let result = review(
            json!({"kind":"residual","total":200,"managed":100,"target":"0.6","outside_equity":50}),
        )
        .unwrap();
        assert_eq!(
            result["equity"]
                .as_str()
                .unwrap()
                .parse::<Decimal>()
                .unwrap(),
            Decimal::new(7, 1)
        );
        let result = review(
            json!({"kind":"funding","index":"1.1","floor":30,"projected":-3,"available":15}),
        )
        .unwrap();
        assert_eq!(result["remaining"], "21.0");
    }
}

//! Mark broker lots and measure their asset and household exposures.

use std::collections::BTreeMap;
use std::io::Read;

use anyhow::{Context, Result, bail, ensure};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::decimal;
use crate::flex::{add, mul, sub, sum};

#[derive(Deserialize)]
struct LotMark {
    symbol: String,
    quantity: Decimal,
    market_price: Decimal,
}

impl LotMark {
    fn value(&self) -> Result<Decimal> {
        mul(self.quantity, self.market_price)
    }
}

type Weights = Vec<(String, Decimal)>;

#[derive(Deserialize)]
struct Exposure {
    lots: Vec<LotMark>,
    weights: BTreeMap<String, Weights>,
}

fn exposure(request: Exposure) -> Result<Weights> {
    let mut totals: Weights = Vec::new();
    for lot in request.lots {
        let value = lot.value()?;
        let weights = request
            .weights
            .get(&lot.symbol)
            .with_context(|| format!("Missing asset weights for {}", lot.symbol))?;
        for (asset, weight) in weights {
            let weighted = mul(value, *weight)?;
            if let Some((_, total)) = totals.iter_mut().find(|(name, _)| name == asset) {
                *total = add(*total, weighted)?;
            } else {
                totals.push((asset.to_owned(), weighted));
            }
        }
    }
    Ok(totals)
}

fn percentages(mut exposure: Weights) -> Result<Weights> {
    let total = sum(exposure.iter().map(|(_, amount)| *amount))?;
    if total.is_zero() {
        return Ok(Vec::new());
    }
    for (_, value) in &mut exposure {
        *value = value
            .checked_div(total)
            .context("asset exposure percentage overflow")?;
    }
    Ok(exposure)
}

#[derive(Deserialize)]
struct MarkedHoldings {
    portfolios: Vec<MarkedPortfolio>,
    classes: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct MarkedPortfolio {
    lots: Vec<LotMark>,
    cash: Decimal,
    currency: String,
}

fn marked_holdings(request: MarkedHoldings) -> Result<Value> {
    let mut holdings = Vec::new();
    for portfolio in request.portfolios {
        ensure!(
            portfolio.currency == "USD",
            "Composition projection requires USD-valued portfolios"
        );
        for lot in portfolio.lots {
            let class = request
                .classes
                .get(&lot.symbol)
                .filter(|class| matches!(class.as_str(), "Equity" | "Reit" | "Bond"))
                .with_context(|| {
                    format!("Missing native asset classification for {}", lot.symbol)
                })?;
            holdings.push(
                json!({"symbol": lot.symbol, "asset_class": class, "value_usd": lot.value()?}),
            );
        }
        holdings.push(json!({"symbol": "USD", "asset_class": "Cash", "value_usd": portfolio.cash}));
    }
    Ok(json!(holdings))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OutsideHolding {
    #[serde(rename = "symbol")]
    _symbol: Value,
    asset_class: String,
    value_usd: Value,
}

fn outside_holdings(raw: Value) -> Result<[Decimal; 3]> {
    let holdings: Vec<OutsideHolding> = serde_json::from_value(raw)
        .context("additional_holdings entries need exactly symbol, asset_class and value_usd")?;
    let mut totals = [Decimal::ZERO; 3];
    for holding in holdings {
        let slot = match holding.asset_class.as_str() {
            "Bond" => &mut totals[0],
            "Cash" => &mut totals[1],
            "Equity" | "Reit" => &mut totals[2],
            _ => bail!("additional_holdings asset_class must be Equity, Reit, Bond or Cash"),
        };
        let text = holding
            .value_usd
            .as_str()
            .map_or_else(|| holding.value_usd.to_string(), str::to_owned);
        let value = decimal(&text)
            .context("additional_holdings value_usd must be a decimal amount in USD")?;
        *slot = add(*slot, value)?;
    }
    Ok(totals)
}

#[derive(Deserialize)]
struct MandateComparison {
    weights: BTreeMap<String, Decimal>,
    allocation: BTreeMap<String, Decimal>,
    account: Decimal,
    outside: Value,
    tolerance: Decimal,
}

fn compare_mandate(request: MandateComparison) -> Result<Value> {
    const SLEEVES: [&str; 3] = ["bond", "cash", "equity_and_reit"];
    let invested = sum(request
        .weights
        .iter()
        .filter(|(k, _)| k.as_str() != "Cash")
        .map(|(_, v)| *v))?;
    let bond = request.weights.get("Bonds").copied().unwrap_or_default();
    let account_target = [bond, sub(Decimal::ONE, invested)?, sub(invested, bond)?];
    let allocation = |sleeve: &str| {
        request
            .allocation
            .get(sleeve)
            .copied()
            .with_context(|| format!("Mandate requires a {sleeve} allocation"))
    };
    let stated = [
        allocation("bond")?,
        allocation("cash")?,
        add(allocation("equity")?, allocation("reit")?)?,
    ];
    let outside = outside_holdings(request.outside)?;
    let has_outside = outside.iter().any(|amount| !amount.is_zero());
    let mut implied = account_target;
    if has_outside {
        let household = add(request.account, sum(outside)?)?;
        ensure!(
            household > Decimal::ZERO,
            "Household value must be positive"
        );
        for (target, held) in implied.iter_mut().zip(outside) {
            *target = add(mul(request.account, *target)?, held)?
                .checked_div(household)
                .context("household allocation overflow")?;
        }
    }
    let mut apart = Vec::new();
    for (index, sleeve) in SLEEVES.iter().enumerate() {
        if sub(stated[index], implied[index])?.abs() > request.tolerance {
            apart.push(sleeve);
        }
    }
    let named =
        |amounts: [Decimal; 3]| SLEEVES.into_iter().zip(amounts).collect::<BTreeMap<_, _>>();
    let mut response = json!({
        "mandate_sleeves": named(stated),
        "optimizer_target": named(implied),
        "apart": apart,
    });
    if has_outside {
        response["account_target"] = json!(named(account_target));
        response["account_usd"] = json!(request.account);
        response["held_elsewhere_usd"] = json!(named(outside));
    }
    Ok(response)
}

pub fn read(operation: &str, input: impl Read) -> Result<Value> {
    match operation {
        "exposure" => Ok(json!(exposure(serde_json::from_reader(input)?)?)),
        "percentages" => Ok(json!(percentages(serde_json::from_reader(input)?)?)),
        "marked-holdings" => marked_holdings(serde_json::from_reader(input)?),
        "outside-holdings" => {
            outside_holdings(serde_json::from_reader(input)?)?;
            Ok(Value::Null)
        }
        "compare-mandate" => compare_mandate(serde_json::from_reader(input)?),
        _ => bail!("Unknown broker valuation operation {operation}"),
    }
}

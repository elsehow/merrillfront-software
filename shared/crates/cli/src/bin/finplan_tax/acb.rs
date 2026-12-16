//! A single already-classified book's nominal CAD amounts. The caller
//! supplies the grouping, event order, and any historical assumptions.

use anyhow::{Context, Result, ensure};
use domain::currency::{CAD, Currency};
use domain::id::MemberId;
use domain::quantity::Share;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb::AcbProjection;
use tax::quantity::ExactQuantity;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    events: Vec<Event>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Event {
    Acquire {
        symbol: String,
        shares: ExactQuantity<Share>,
        cost: Currency<CAD>,
    },
    Dispose {
        symbol: String,
        shares: ExactQuantity<Share>,
        proceeds: Currency<CAD>,
    },
}

#[derive(Serialize)]
pub(super) struct Replay {
    pools: BTreeMap<String, Pool>,
    dispositions: Vec<Disposition>,
}

#[derive(Serialize)]
struct Pool {
    shares: ExactQuantity<Share>,
    cost: Currency<CAD>,
}

#[derive(Serialize)]
struct Disposition {
    basis: Currency<CAD>,
    gain: Currency<CAD>,
    uncovered_shares: ExactQuantity<Share>,
}

/// Unit cost and monetary amounts use the shared Decimal arithmetic.
/// A sale can deduct only observed shares from the pool. Report any
/// uncovered quantity to preserve the broker projection's basis convention.
pub(super) fn evaluate(request: Request) -> Result<Replay> {
    let owner = MemberId::from_path_local(0, 0);
    let mut projection = AcbProjection::<Share>::new();
    let mut symbols = BTreeSet::new();
    let mut dispositions = Vec::new();
    for event in request.events {
        match event {
            Event::Acquire {
                symbol,
                shares,
                cost,
            } => {
                ensure!(
                    !symbol.trim().is_empty()
                        && shares.amount() > Decimal::ZERO
                        && cost.amount() >= Decimal::ZERO,
                    "invalid ACB acquisition"
                );
                let expected = projection
                    .total_acb(owner, &symbol)
                    .amount()
                    .checked_add(cost.amount())
                    .context("ACB total overflow")?;
                let units = projection
                    .units(owner, &symbol)
                    .amount()
                    .add(&shares.amount());
                let rate = units
                    .divide_money(expected)
                    .context("ACB unit cost overflow")?;
                units.multiply_money(rate).context("ACB total overflow")?;
                projection.observe_exact_cost(owner, &symbol, shares, cost);
                symbols.insert(symbol);
            }
            Event::Dispose {
                symbol,
                shares,
                proceeds,
            } => {
                ensure!(
                    !symbol.trim().is_empty() && proceeds.amount() >= Decimal::ZERO,
                    "invalid ACB disposition"
                );
                let proposed = shares.amount();
                let covered = projection
                    .units(owner, &symbol)
                    .amount()
                    .min(proposed.clone());
                let uncovered_shares = ExactQuantity::new(
                    proposed
                        .checked_sub(&covered)
                        .context("invalid ACB share balance")?,
                );
                let (basis, gain) = if covered.is_zero() {
                    (Currency::zero(), proceeds)
                } else {
                    let basis = covered
                        .multiply_money(projection.acb_per_unit(owner, &symbol).amount())
                        .map(Currency::new)
                        .context("ACB sale cost overflow")?;
                    let realized = projection.observe_exact_proceeds(
                        owner,
                        &symbol,
                        ExactQuantity::new(covered),
                        proceeds,
                    );
                    (basis, realized.gain)
                };
                dispositions.push(Disposition {
                    basis,
                    gain,
                    uncovered_shares,
                });
                symbols.insert(symbol);
            }
        }
    }
    let pools = symbols
        .into_iter()
        .map(|symbol| {
            let pool = Pool {
                shares: projection.units(owner, &symbol),
                cost: projection.total_acb(owner, &symbol),
            };
            (symbol, pool)
        })
        .collect();
    Ok(Replay {
        pools,
        dispositions,
    })
}

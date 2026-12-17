//! Fee estimates used by the search and by staged broker order previews.
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

// The search expresses estimated purchase commissions as a per-dollar rate.
const ASSUMED_ORDER_SIZE: Decimal = Decimal::from_parts(5000, 0, 0, false, 0);

pub(crate) fn commission(minimum: Decimal, per_share: Decimal, shares: Decimal) -> Decimal {
    minimum.max(per_share * shares)
}

pub(crate) fn spread(rate: Decimal, value: Decimal) -> Decimal {
    rate * value
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    minimum: Decimal,
    per_share: Decimal,
    spread_rate: Decimal,
    // Marked value, source shares and the fraction selected by the search.
    lots: Vec<(Decimal, Decimal, Decimal)>,
    // Rates-only consolidation summaries carry no executable lot details.
    unitemized: Vec<(Decimal, u32)>,
    buys: Vec<Decimal>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Schedule {
    minimum: Decimal,
    per_share: Decimal,
    spread_rate: Decimal,
}

#[derive(Serialize)]
pub(crate) struct Estimate {
    lot_costs: Vec<Decimal>,
    unitemized_costs: Vec<Decimal>,
    buy_rate: Decimal,
    pub(crate) total: Decimal,
}

pub(crate) fn estimate(r: Request) -> Result<Estimate, String> {
    estimate_orders(
        Schedule {
            minimum: r.minimum,
            per_share: r.per_share,
            spread_rate: r.spread_rate,
        },
        &r.lots,
        &r.unitemized,
        &r.buys,
    )
}

pub(crate) fn estimate_orders(
    schedule: Schedule,
    lots: &[(Decimal, Decimal, Decimal)],
    unitemized: &[(Decimal, u32)],
    buys: &[Decimal],
) -> Result<Estimate, String> {
    let Schedule {
        minimum,
        per_share,
        spread_rate,
    } = schedule;
    let valid_amount = |v| (Decimal::ZERO..=crate::verify::AMOUNT_LIMIT).contains(&v);
    if !valid_amount(minimum)
        || !valid_amount(per_share)
        || !(Decimal::ZERO..=Decimal::ONE).contains(&spread_rate)
        || lots.len() > 40_000
        || unitemized.len() > 10_000
        || buys.len() > 10_000
        || lots.iter().any(|&(value, shares, fraction)| {
            !valid_amount(value)
                || !(Decimal::ZERO..=crate::verify::SHARE_LIMIT).contains(&shares)
                || !(Decimal::ZERO..=Decimal::ONE).contains(&fraction)
        })
        || unitemized.iter().any(|&(value, _)| !valid_amount(value))
        || buys.iter().any(|&value| !valid_amount(value.abs()))
    {
        return Err("Invalid fee schedule, order amount, or source quantity".into());
    }

    let lot_costs: Vec<_> = lots
        .iter()
        .map(|&(value, shares, fraction)| {
            fraction * (commission(minimum, per_share, shares) + spread(spread_rate, value))
        })
        .collect();
    let unitemized_costs: Vec<_> = unitemized
        .iter()
        .map(|&(value, lots)| Decimal::from(lots) * minimum + spread(spread_rate, value))
        .collect();
    let buy_rate = spread_rate + minimum / ASSUMED_ORDER_SIZE;
    let total = lot_costs.iter().chain(&unitemized_costs).sum::<Decimal>()
        + buys.iter().sum::<Decimal>() * buy_rate;
    Ok(Estimate {
        lot_costs,
        unitemized_costs,
        buy_rate,
        total,
    })
}

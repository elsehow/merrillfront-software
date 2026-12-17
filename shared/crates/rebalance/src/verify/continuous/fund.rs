//! Fund the emitted proposal using the shares actually selected for sale.
use super::{BTreeSet, Decimal, Deserialize, GrossRealized, Weights, amount, spendable_cash};
use portfolio::units::round_cents;
use rust_decimal::RoundingStrategy;
use serde::Serialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    // Marked proceeds and gain from each emitted sale.
    pub(super) sells: Vec<(Decimal, Decimal)>,
    pub(super) consolidation_gains: Vec<(Decimal, Decimal)>,
    // Class totals in solver menu order, for deterministic ties.
    pub(super) buys: Vec<(String, Decimal)>,
    pub(super) symbol_buys: Vec<SymbolBuy>,
    pub(super) cash: Decimal,
    pub(super) min_reserve: Decimal,
    pub(super) fees: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SymbolBuy {
    pub(super) symbol: String,
    pub(super) class: String,
    pub(super) amount: Decimal,
}

#[derive(Serialize)]
pub(crate) struct Proposal {
    pub(super) gains: Decimal,
    pub(super) losses: Decimal,
    pub(super) fees: Decimal,
    pub(super) buys: Weights,
    pub(super) symbol_buys: Weights,
}

pub(crate) fn fund(r: Request) -> Result<Proposal, String> {
    if r.sells.len() > 10_000
        || r.consolidation_gains.len() > 10_000
        || r.buys.len() > 10_000
        || r.symbol_buys.len() > 10_000
        || !amount(r.cash)
        || !amount(r.min_reserve)
        || !amount(r.fees)
        || r.fees < Decimal::ZERO
        || r.sells
            .iter()
            .chain(&r.consolidation_gains)
            .any(|&(value, pnl)| !amount(value) || value < Decimal::ZERO || !amount(pnl))
        || r.buys.iter().any(|&(_, v)| !amount(v) || v < Decimal::ZERO)
        || r.symbol_buys
            .iter()
            .any(|b| !amount(b.amount) || b.amount <= Decimal::ZERO)
    {
        return Err("Invalid amount in the proposed funding calculation".into());
    }

    let mut realized = GrossRealized::default();
    let mut proceeds = Decimal::ZERO;
    for (value, pnl) in r.sells {
        proceeds += value;
        realized.record(pnl);
    }
    for (value, pnl) in r.consolidation_gains {
        proceeds += value;
        realized.record(pnl.max(Decimal::ZERO));
    }

    let fees = round_cents(r.fees);
    let budget = spendable_cash(r.cash, r.min_reserve) + proceeds - r.fees.max(fees);
    let budget = budget
        .max(Decimal::ZERO)
        .round_dp_with_strategy(2, RoundingStrategy::ToZero);
    let mut buys = r.buys;
    let mut excess = buys.iter().map(|(_, v)| v).sum::<Decimal>() - budget;
    // Trim equities before bonds. Within each group, protect small orders.
    if excess > Decimal::ZERO {
        buys.sort_by_key(|(class, value)| (class == "Bonds", -value));
        for (_, value) in &mut buys {
            let take = excess.min(*value);
            *value -= take;
            excess -= take;
            if excess.is_zero() {
                break;
            }
        }
    }
    let buys: Weights = buys
        .into_iter()
        .filter(|(_, v)| *v > Decimal::ZERO)
        .collect();
    let mut class_totals = Weights::new();
    let mut symbols = BTreeSet::new();
    for b in &r.symbol_buys {
        if !symbols.insert(&b.symbol) {
            return Err("Duplicate proposed purchase symbol".into());
        }
        *class_totals.entry(b.class.clone()).or_default() += b.amount;
    }
    let symbol_buys = r
        .symbol_buys
        .into_iter()
        .filter_map(|b| {
            let funded = buys.get(&b.class)?;
            Some((b.symbol, b.amount * funded / class_totals[&b.class]))
        })
        .collect();
    Ok(Proposal {
        gains: round_cents(realized.gains),
        losses: round_cents(realized.losses),
        fees,
        buys,
        symbol_buys,
    })
}

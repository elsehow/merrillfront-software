//! The policy's rebalancing section in the whole numbers of the proved request
//! (`books::request`), turned once, at the opening. A setting that is not a
//! whole number of its unit is refused, never rounded.
use super::Opening;
use books::basket::Related;
use books::broker_cash::Charges;
use books::choice::Settings;
use books::request::{Rule, SHARE};
use books::rounding::units;
use rebalance::policy::{RebalancingRule, TAXABLE};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

/// The decimal places of a dollar setting: a price level's twelve follow them
/// within the eighteen the proved arithmetic reads of a fee.
const DOLLAR_PLACES: u32 = 6;
/// Those of the settings the review of companies reads.
const PART_PLACES: u32 = 12;

fn exactly<T: TryFrom<u128>>(v: Decimal, places: u32, what: &str) -> Result<T, String> {
    u128::try_from(v.mantissa())
        .ok()
        .and_then(|magnitude| units(magnitude, v.scale(), places, true))
        .and_then(|units| T::try_from(units).ok())
        .ok_or_else(|| {
            format!("the rebalancing rule's {what}, {v}, has more than {places} decimals")
        })
}

/// Refused unless each of the `accounts` has a name of its own and the account `taxable`, and no other, is named [`TAXABLE`].
fn named(names: &[String], accounts: usize, taxable: usize) -> Result<(), String> {
    let mut seen: Vec<&String> = names.iter().collect();
    seen.sort();
    seen.dedup();
    if names.len() != accounts || seen.len() != accounts || names.iter().any(String::is_empty) {
        return Err("name every account once, each with a name of its own".into());
    }
    if names[taxable] != TAXABLE {
        return Err(format!(
            "name the taxable account {TAXABLE:?}, and no other"
        ));
    }
    Ok(())
}

/// Refused unless every account but the `taxable` one, and it not, names two
/// different funds.
fn funded(funds: &[Option<[String; 2]>], accounts: usize, taxable: usize) -> Result<(), String> {
    let fine = |(a, funds): (usize, &Option<[String; 2]>)| match funds {
        Some([stock, bond]) => {
            a != taxable && !stock.is_empty() && !bond.is_empty() && stock != bond
        }
        None => a == taxable,
    };
    if funds.len() != accounts || !funds.iter().enumerate().all(fine) {
        return Err("name the two different funds of each sheltered account, and no other".into());
    }
    Ok(())
}

/// `section` for the household of `opening`, whose account `taxable` is the
/// taxable one, and the accounts of its cash order. Refused when an order names
/// an account that is not one of the household's.
pub(super) fn whole(
    section: &RebalancingRule,
    opening: &Opening,
    taxable: usize,
) -> Result<(Rule, Vec<usize>), String> {
    let names = &opening.account_names;
    named(names, opening.accounts.len(), taxable)?;
    funded(&opening.account_funds, opening.accounts.len(), taxable)?;
    // A pool is the security of its own number; other names follow the pools.
    let mut securities: BTreeMap<String, usize> =
        (opening.pools.keys().cloned()).zip(0..).collect();
    let mut number = |name: &String| {
        let next = securities.len();
        *securities.entry(name.clone()).or_insert(next)
    };
    let funds = (opening.account_funds.iter())
        .map(|funds| match funds {
            Some([stock, bond]) => [number(stock), number(bond)],
            None => [usize::MAX; 2],
        })
        .collect();
    let related = (section.replacements.iter())
        .flat_map(|(a, listed)| listed.iter().map(move |b| (a, b)))
        .map(|(a, b)| Related {
            a: number(a),
            b: number(b),
        })
        .collect();
    let share = |v: Decimal, what: &str| exactly::<u32>(v, 6, what);
    let dollars = |v: Decimal, what: &str| exactly::<u64>(v, DOLLAR_PLACES, what);
    let part = |v: Decimal, what: &str| exactly::<u64>(v, PART_PLACES, what);
    let places = |order: &[String]| -> Result<Vec<usize>, String> {
        let place = |name: &String| {
            (names.iter().position(|n| n == name))
                .ok_or_else(|| format!("the rebalancing rule names an unknown account {name:?}"))
        };
        order.iter().map(place).collect()
    };
    let (band, fees) = (&section.band, &section.fees);
    let mut turns = section.cash_order.split(|name| name == TAXABLE);
    let mut next = || places(turns.next().unwrap_or_default());
    let (spread, limit) = (
        fees.spread_rate.normalize(),
        (Decimal::ONE + fees.limit_buffer).normalize(),
    );
    let rule = Rule {
        settings: Settings {
            band: [
                share(band.lower_trigger, "band")?,
                share(band.lower_destination, "band")?,
                share(band.upper_destination, "band")?,
                share(band.upper_trigger, "band")?,
            ],
            target: share(section.target, "target")?,
            invest_cash: section.invest_cash,
            keep: 0,
            charges: Charges {
                minimum: dollars(fees.min_commission, "least commission")?.into(),
                per_share: dollars(fees.commission_per_share, "commission")?.into(),
                fee_scale: DOLLAR_PLACES,
                spread: exactly(spread, spread.scale(), "spread")?,
                spread_scale: spread.scale(),
                unit: SHARE,
            },
            buy_stock_order: places(&section.sheltered.buy_stock_order)?,
            sell_stock_order: places(&section.sheltered.sell_stock_order)?,
            cash_first: next()?,
            cash_last: next()?,
        },
        reserve: dollars(section.min_cash_reserve, "reserve")?,
        order: dollars(section.min_order_usd, "least order")?,
        price: part(
            section.max_gain_per_excess,
            "gain for each dollar of excess",
        )?,
        floor: part(section.min_excess_share, "least excess")?,
        trading: part(section.trading_cost, "cost of trading")?,
        limit: exactly(limit, limit.scale(), "limit")?,
        limit_scale: limit.scale(),
        review: std::array::from_fn(|m| section.review_months.contains(&(m as u32 + 1))),
        ticks: opening.pools.values().map(|pool| pool.ticks).collect(),
        funds,
        related,
    };
    Ok((rule, places(&section.cash_order)?))
}

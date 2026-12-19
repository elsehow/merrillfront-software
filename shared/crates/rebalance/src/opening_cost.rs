//! The Canadian cost of each imported row of an identical-property pool (ITA
//! s. 47(1)). A pool's cost is the sum of its rows' costs, in the share units
//! and cents the order review books. Each row's cost is its shares' part of
//! that, by the proved apportionment (`books::rounding::split`): the rows of a
//! pool sum to its cost, and each is within a cent of the pool's average cost
//! times its shares. The three estimates are apportioned separately.

use std::collections::BTreeMap;

use books::rounding::split;
use portfolio::units::from_cents;
use rust_decimal::Decimal;

use crate::cash_rows::{cents, shares};

const POOL_OVERFLOW: &str = "Pooled shares or basis exceed the proved book's capacity";

/// One imported row: the pool it belongs to, its shares and its whole cost in
/// Canadian dollars under each estimate.
pub struct Row<'a> {
    pub pool: &'a str,
    pub shares: Decimal,
    pub costs: [Decimal; 3],
}

/// Each row's part of its pool's cost, in whole cents, under each estimate, in
/// the order of the rows.
pub fn pooled(rows: &[Row]) -> Result<Vec<[Decimal; 3]>, String> {
    let mut pools: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut held = Vec::with_capacity(rows.len());
    let mut paid = Vec::with_capacity(rows.len());
    for (at, row) in rows.iter().enumerate() {
        pools.entry(row.pool).or_default().push(at);
        held.push(u128::from(shares(row.shares)?));
        let mut costs = [0u64; 3];
        for (cost, whole) in row.costs.iter().zip(&mut costs) {
            *whole = cents(*cost)?;
        }
        paid.push(costs);
    }
    let mut parts = vec![[Decimal::ZERO; 3]; rows.len()];
    for members in pools.values() {
        let weights: Vec<u128> = members.iter().map(|&at| held[at]).collect();
        for estimate in 0..3 {
            let total = members
                .iter()
                .try_fold(0u64, |sum, &at| sum.checked_add(paid[at][estimate]))
                .ok_or(POOL_OVERFLOW)?;
            let split = split(total, &weights).ok_or(POOL_OVERFLOW)?;
            for (&at, part) in members.iter().zip(split) {
                parts[at][estimate] = from_cents(part);
            }
        }
    }
    Ok(parts)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dec(text: &str) -> Decimal {
        text.parse().unwrap()
    }

    fn row<'a>(pool: &'a str, shares: &str, cost: &str) -> Row<'a> {
        Row {
            pool,
            shares: dec(shares),
            costs: [dec(cost); 3],
        }
    }

    #[test]
    fn a_row_alone_in_its_pool_costs_its_whole_cost() {
        let costs = pooled(&[row("OAK", "10", "1300.00")]).unwrap();
        assert_eq!(costs, vec![[dec("1300"); 3]]);
    }

    #[test]
    fn rows_of_one_pool_share_the_average_cost_per_share() {
        // 10 shares cost 1,300 and 30 shares cost 2,600: 97.50 a share.
        let costs = pooled(&[
            row("BRK-B", "10", "1300"),
            row("MAPLE", "5", "500"),
            row("BRK-B", "30", "2600"),
        ])
        .unwrap();
        assert_eq!(costs[0][0], dec("975"));
        assert_eq!(costs[1][0], dec("500"));
        assert_eq!(costs[2][0], dec("2925"));
    }

    #[test]
    fn each_estimate_is_apportioned_separately() {
        let rows = [
            Row {
                pool: "OAK",
                shares: dec("1"),
                costs: [dec("100"), dec("200"), dec("400")],
            },
            Row {
                pool: "OAK",
                shares: dec("1"),
                costs: [dec("100"); 3],
            },
        ];
        let costs = pooled(&rows).unwrap();
        assert_eq!(costs[0], [dec("100"), dec("150"), dec("250")]);
    }

    #[test]
    fn the_rows_of_a_pool_sum_to_its_cost() {
        let costs = pooled(&[row("ELM", "1", "100"), row("ELM", "2", "100")]).unwrap();
        assert_eq!(costs[0][0] + costs[1][0], dec("200"));
        assert!((costs[0][0] - dec("66.67")).abs() <= dec("0.01"));
    }

    #[test]
    fn shares_past_the_books_precision_are_refused() {
        assert!(pooled(&[row("OAK", "0.0000000001", "1")]).is_err());
    }
}

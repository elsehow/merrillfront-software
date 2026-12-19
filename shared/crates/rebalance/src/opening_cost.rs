//! The Canadian cost of each imported row of an identical-property pool, from
//! the proved books (`books::Books`, ITA s. 47(1)). Each row is acquired into a
//! pooled account in the share units and cents the order review books, and
//! the rows are then sold in order: a row's cost is what the books release for
//! its shares, so the rows of a pool together release exactly its cost. The
//! three estimates are three countries of one book.
use std::collections::BTreeMap;

use books::broker_cash as cash;
use books::{Books, Part, amount_of};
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

/// The cost each row's shares release from its pool when the rows are sold in
/// order, in whole cents, under each estimate, in the order of the rows.
pub fn released(rows: &[Row]) -> Result<Vec<[Decimal; 3]>, String> {
    let owner = 0;
    let mut book = Books::new(3);
    let account = book.open_account(
        vec![true; 3],
        vec![Part {
            person: owner,
            shares: 1,
        }],
    );
    let mut pools = BTreeMap::new();
    let mut held = Vec::with_capacity(rows.len());
    for row in rows {
        let next = pools.len();
        let security = *pools.entry(row.pool).or_insert(next);
        let quantity = shares(row.shares)?;
        let costs = row
            .costs
            .iter()
            .map(|cost| cents(*cost))
            .collect::<Result<Vec<_>, _>>()?;
        if !cash::pool_room(&book, account, owner, security, quantity, &costs) {
            return Err(POOL_OVERFLOW.into());
        }
        if !book.acquire(account, security, 0, quantity, 0, &costs) {
            return Err("Books refused an opening row".into());
        }
        held.push(quantity);
    }
    held.iter()
        .enumerate()
        .map(|(slot, quantity)| {
            let sale = book
                .sell(account, slot, *quantity, 0)
                .ok_or("Books refused the sale of an opening row")?;
            Ok(std::array::from_fn(|estimate| {
                from_cents(amount_of(owner, &sale.costs[estimate]))
            }))
        })
        .collect()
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
        let costs = released(&[row("OAK", "10", "1300.00")]).unwrap();
        assert_eq!(costs, vec![[dec("1300"); 3]]);
    }

    #[test]
    fn rows_of_one_pool_share_the_average_cost_per_share() {
        // 10 shares cost 1,300 and 30 shares cost 2,600: 97.50 a share.
        let costs = released(&[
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
    fn each_estimate_is_its_own_country() {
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
        let costs = released(&rows).unwrap();
        assert_eq!(costs[0], [dec("100"), dec("150"), dec("250")]);
    }

    #[test]
    fn the_rows_of_a_pool_release_exactly_its_cost() {
        let costs = released(&[row("ELM", "1", "100"), row("ELM", "2", "100")]).unwrap();
        assert_eq!(costs[0][0] + costs[1][0], dec("200"));
        assert!((costs[0][0] - dec("66.67")).abs() <= dec("0.01"));
    }

    #[test]
    fn shares_past_the_books_precision_are_refused() {
        assert!(released(&[row("OAK", "0.0000000001", "1")]).is_err());
    }
}

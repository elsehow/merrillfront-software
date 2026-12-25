//! A US return, one file for each page of `Law/US` that it computes, by the
//! page's name (`tax_return` is `Return.lean`).

pub mod capital_gains;
pub mod capital_loss;
pub mod carryover;
pub mod foreign_tax_credit;
pub mod minimum_tax;
pub mod net_investment_income;
pub mod nonresident;
pub mod paying;
pub mod rates;
pub mod retirement;
pub mod social_security;
pub mod stock_sales;
pub mod tax_return;
pub mod year;

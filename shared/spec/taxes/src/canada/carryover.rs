//! What a year leaves of the net capital losses carried
//! (`Law/Canada/Carryover.lean`): ITA s. 111.

use crate::canada::income_tax::{loss_deduction, net_capital_loss, Return};
use crate::sub;

/// The net capital losses carried out (`Return.lossesOut`).
pub fn losses_out(x: &Return) -> u128 {
    sub(x.net_capital_losses, loss_deduction(x)) + net_capital_loss(x)
}

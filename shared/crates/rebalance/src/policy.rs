//! The policy's rebalancing rule: every setting the rule and its verifier read,
//! stated once, with no defaults.
//!
//! One parser (`validated`) and one digest (`sha256`) serve every caller, so a
//! program that records the digest can show another ran the same section.
use portfolio::units::exact_units;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Stock as a share of the household: trade when outside the triggers, to the
/// nearer destination.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Band {
    pub lower_trigger: Decimal,
    pub lower_destination: Decimal,
    pub upper_destination: Decimal,
    pub upper_trigger: Decimal,
}

impl Band {
    /// The four bounds as millionths of the household, in the order lower
    /// trigger, lower destination, upper destination, upper trigger; none when a
    /// bound is not a whole number of millionths, or is out of range.
    pub(crate) fn millionths(&self) -> Option<[u32; 4]> {
        let bound = |v: Decimal| exact_units(v, 6).and_then(|units| u32::try_from(units).ok());
        Some([
            bound(self.lower_trigger)?,
            bound(self.lower_destination)?,
            bound(self.upper_destination)?,
            bound(self.upper_trigger)?,
        ])
    }
}

/// What the broker charges, as the books post it: a commission on
/// each symbol's order and a spread on every traded dollar.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Fees {
    pub commission_per_share: Decimal,
    pub min_commission: Decimal,
    pub spread_rate: Decimal,
    /// How far above its mark a purchase's limit price is set.
    pub limit_buffer: Decimal,
}

/// The accounts, in order, that take part in the sheltered step. Both orders
/// empty means the step is off.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Sheltered {
    pub buy_stock_order: Vec<String>,
    pub sell_stock_order: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RebalancingRule {
    pub schema_version: u32,
    /// The stock share of the household the policy aims at. The mandate must
    /// state the same one.
    pub target: Decimal,
    pub band: Band,
    /// Calendar months (1 to 12) in which the household reviews.
    pub review_months: Vec<u32>,
    /// Least USD cash the household keeps.
    pub min_cash_reserve: Decimal,
    /// The benchmark fund the rule buys, and the bond fund.
    pub stock_fund: String,
    pub bond_fund: String,
    pub fees: Fees,
    /// Most gain or loss, per dollar of excess removed, an excess sale may carry.
    pub max_gain_per_excess: Decimal,
    /// Least share of a sold dollar that must be excess for a holding to be
    /// sold for its excess.
    pub min_excess_share: Decimal,
    /// Allowance for spread and commission per dollar sold. It keeps lots at
    /// cost in holdings that are barely above target from being churned.
    pub trading_cost: Decimal,
    /// Least dollars of one symbol an excess sale may total.
    pub min_order_usd: Decimal,
    /// Not yet supported: must be false.
    pub invest_cash: bool,
    /// Not yet supported: both orders must be empty.
    pub sheltered: Sheltered,
    /// Securities the wash-sale checks treat as one: a loss on the key is held
    /// back when a listed security was acquired near the order.
    pub replacements: BTreeMap<String, BTreeSet<String>>,
}

impl RebalancingRule {
    /// The section when every setting is in range, else the reason it is not.
    pub fn validated(self) -> Result<Self, String> {
        let refuse = |ok: bool, reason: &str| if ok { Ok(()) } else { Err(reason.to_string()) };
        refuse(
            self.schema_version == 1,
            "unsupported rebalancing rule schema",
        )?;
        let band = &self.band;
        refuse(
            Decimal::ZERO <= band.lower_trigger
                && band.lower_trigger <= band.lower_destination
                && band.lower_destination <= band.upper_destination
                && band.upper_destination <= band.upper_trigger
                && band.upper_trigger <= Decimal::ONE,
            "the band's triggers and destinations are out of order",
        )?;
        refuse(
            band.millionths().is_some(),
            "a band bound is not a whole number of millionths",
        )?;
        refuse(
            band.lower_destination <= self.target && self.target <= band.upper_destination,
            "the target lies outside the band's destinations",
        )?;
        refuse(
            !self.review_months.is_empty()
                && self.review_months.iter().all(|m| (1..=12).contains(m))
                && self.review_months.windows(2).all(|pair| pair[0] < pair[1]),
            "review_months must be months 1 to 12, in increasing order, with no repeats",
        )?;
        refuse(
            self.max_gain_per_excess >= Decimal::ZERO
                && self.trading_cost >= Decimal::ZERO
                && self.min_order_usd >= Decimal::ZERO
                && self.min_cash_reserve >= Decimal::ZERO
                && self.fees.commission_per_share >= Decimal::ZERO
                && self.fees.min_commission >= Decimal::ZERO
                && (Decimal::ZERO..=Decimal::ONE).contains(&self.fees.spread_rate)
                && (Decimal::ZERO..=Decimal::ONE).contains(&self.fees.limit_buffer)
                && self.min_excess_share > Decimal::ZERO
                && self.min_excess_share <= Decimal::ONE,
            "a rule setting is out of range",
        )?;
        refuse(
            !self.stock_fund.is_empty() && !self.bond_fund.is_empty(),
            "a purchase needs a symbol",
        )?;
        refuse(
            self.stock_fund != self.bond_fund,
            "the stock and bond purchases are the same symbol",
        )?;
        refuse(
            !self.invest_cash,
            "invest_cash is not yet supported: it must be false",
        )?;
        refuse(
            self.sheltered.buy_stock_order.is_empty() && self.sheltered.sell_stock_order.is_empty(),
            "the sheltered step is not yet supported: both account orders must be empty",
        )?;
        refuse(
            self.replacements
                .iter()
                .all(|(symbol, group)| !symbol.is_empty() && group.iter().all(|s| !s.is_empty())),
            "a replacement lists an unnamed security",
        )?;
        Ok(self)
    }

    /// The SHA-256 of the section's canonical form, in lowercase hex: its
    /// fields in declaration order, every number without trailing zeros.
    pub fn sha256(&self) -> String {
        let mut canonical = self.clone();
        canonical.normalize();
        let text = serde_json::to_string(&canonical).expect("a rule section serializes");
        Sha256::digest(text.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn normalize(&mut self) {
        for value in [
            &mut self.target,
            &mut self.band.lower_trigger,
            &mut self.band.lower_destination,
            &mut self.band.upper_destination,
            &mut self.band.upper_trigger,
            &mut self.min_cash_reserve,
            &mut self.fees.commission_per_share,
            &mut self.fees.min_commission,
            &mut self.fees.spread_rate,
            &mut self.fees.limit_buffer,
            &mut self.max_gain_per_excess,
            &mut self.min_excess_share,
            &mut self.trading_cost,
            &mut self.min_order_usd,
        ] {
            *value = value.normalize();
        }
    }
}

/// The wire reply of the `rebalancing_rule` operation.
#[derive(Serialize)]
pub struct Checked {
    pub rebalancing_rule: RebalancingRule,
    pub rebalancing_rule_sha256: String,
}

pub fn check(rule: RebalancingRule) -> Result<Checked, String> {
    let rule = rule.validated()?;
    let rebalancing_rule_sha256 = rule.sha256();
    Ok(Checked {
        rebalancing_rule: rule,
        rebalancing_rule_sha256,
    })
}

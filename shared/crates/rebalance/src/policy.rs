//! The policy's rebalancing rule: every setting the rule and its verifier read,
//! stated once, with no defaults.
//!
//! One parser (`validated`) and one digest (`sha256`) serve every caller, so a
//! program that records the digest can show another ran the same section.
use books::choice;
use portfolio::units::exact_units;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// The name the cash order gives the taxable account. No sheltered account
/// may have it.
pub const TAXABLE: &str = "taxable";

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

    /// The cents of stock the band asks to sell and to buy, in that order, for
    /// a household and its stock in whole cents; none when a bound is not a
    /// whole number of millionths. This is the only band test, the proved
    /// `choice::shift`.
    ///
    /// Stock above the upper trigger sells the least whole cents that bring it
    /// to the upper destination or below; stock below the lower trigger buys
    /// the least that bring it to the lower destination or above. Stock at a
    /// trigger trades nothing. For bounds in order at most one of the two is
    /// positive, and the shift into stock is `buy - sell`.
    pub fn trade(&self, household_cents: u64, stock_cents: u64) -> Option<(u64, u64)> {
        Some(choice::shift(
            self.millionths()?,
            household_cents,
            stock_cents,
        ))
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

/// The sheltered accounts, by name and in order, that the sheltered step may
/// exchange: those that sell stock first when stock is above the band, and
/// those that buy stock first when it is below. An account may be in both. The
/// taxable account is always last and is not listed. Both orders empty means
/// the step is off.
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
    /// Whether every run invests cash beyond the cash to keep, and every
    /// sheltered account's cash: in the benchmark fund up to the target, then
    /// in the bond fund (see `rule`).
    pub invest_cash: bool,
    /// The sheltered accounts the rule may exchange, and in what order.
    pub sheltered: Sheltered,
    /// The accounts, by name and in order, that give the cash to keep when
    /// the taxable account opens short of it, the taxable account among them
    /// as `TAXABLE`, once. Its turn sells its lots; a sheltered account's turn
    /// uses its cash, then sells its bonds, then its stock, and withdraws to
    /// the taxable account. A sheltered account not named gives nothing.
    pub cash_order: Vec<String>,
    /// Securities the wash-sale checks treat as one, read one way: a loss on
    /// the key is held back when a listed security was acquired near the order
    /// or is bought, and a loss realized on the key refuses a purchase of a
    /// listed security.
    pub replacements: BTreeMap<String, BTreeSet<String>>,
}

impl RebalancingRule {
    /// The section when every setting is in range, else the reason it is not.
    pub fn validated(self) -> Result<Self, String> {
        self.check()?;
        Ok(self)
    }

    /// Every setting is in range, else the reason it is not.
    pub(crate) fn check(&self) -> Result<(), String> {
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
            !self.invest_cash || exact_units(self.target, 6).is_some(),
            "invest_cash needs a target that is a whole number of millionths",
        )?;
        for order in [
            &self.sheltered.buy_stock_order,
            &self.sheltered.sell_stock_order,
        ] {
            let mut seen = BTreeSet::new();
            refuse(
                order
                    .iter()
                    .all(|name| !name.is_empty() && seen.insert(name)),
                "a sheltered order names an account twice or an unnamed one",
            )?;
        }
        let mut seen = BTreeSet::new();
        refuse(
            self.cash_order
                .iter()
                .all(|name| !name.is_empty() && seen.insert(name))
                && seen.iter().any(|name| *name == TAXABLE),
            "the cash order must name \"taxable\" and each account once, none unnamed",
        )?;
        refuse(
            self.replacements
                .iter()
                .all(|(symbol, group)| !symbol.is_empty() && group.iter().all(|s| !s.is_empty())),
            "a replacement lists an unnamed security",
        )
    }

    /// The SHA-256 of the section's canonical form, in lowercase hex: its
    /// fields in declaration order, every number without trailing zeros.
    pub fn sha256(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut canonical = self.clone();
        canonical.normalize();
        let mut hasher = Sha256::new();
        serde_json::to_writer(&mut hasher, &canonical).expect("a rule section serializes");
        let mut hex = String::with_capacity(64);
        for byte in hasher.finalize() {
            hex.push(char::from(HEX[usize::from(byte >> 4)]));
            hex.push(char::from(HEX[usize::from(byte & 15)]));
        }
        hex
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

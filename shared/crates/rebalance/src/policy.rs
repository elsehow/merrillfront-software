//! The policy's rebalancing rule: every setting the rule and its verifier read,
//! stated once, with no defaults.
//!
//! One parser (`validated`) and one digest (`sha256`) serve every caller, so a
//! program that records the digest can show another ran the same section.
use books::basket::{MILLION, outside};
use portfolio::units::exact_units;
use rust_decimal::{Decimal, RoundingStrategy};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// The name the cash order gives the taxable account. No sheltered account
/// may have it.
pub const TAXABLE: &str = "taxable";

/// The quote of one share that the proved postings read when a share unit is
/// a cent: `postings::worth(n, PAR)` is `n`. The sheltered step hands the proved
/// `postings::review_plan` cents at this quote, so its plan is in cents.
pub const PAR: u64 = 10_000_000_000_000_000;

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
    /// whole number of millionths. This is the only band test.
    ///
    /// Stock above the upper trigger sells the least whole cents that bring it
    /// to the upper destination or below; stock below the lower trigger buys
    /// the least that bring it to the lower destination or above. Stock at a
    /// trigger trades nothing. For bounds in order at most one of the two is
    /// positive, and the shift into stock is `buy - sell`.
    pub fn trade(&self, household_cents: u64, stock_cents: u64) -> Option<(u64, u64)> {
        let [
            lower_trigger,
            lower_destination,
            upper_destination,
            upper_trigger,
        ] = self.millionths()?;
        let sell = if outside(household_cents, stock_cents, 0, upper_trigger) > 0 {
            outside(household_cents, stock_cents, 0, upper_destination)
        } else {
            0
        };
        let buy = if outside(household_cents, stock_cents, lower_trigger, MILLION) > 0 {
            outside(household_cents, stock_cents, lower_destination, MILLION)
        } else {
            0
        };
        Some((sell, buy))
    }

    /// The band for a month whose target is not the policy's: every bound
    /// keeps its distance from the target, and is held within 0 to 1.
    ///
    /// A recentred bound is a whole number of millionths: the two lower bounds
    /// are rounded down and the two upper ones up, so the band is never
    /// narrower than the policy's, and `trade` answers for it whenever it
    /// answers for the policy's band.
    pub fn around(&self, policy_target: Decimal, month_target: Decimal) -> Band {
        let moved = |bound: Decimal, toward: RoundingStrategy| {
            bound
                .saturating_sub(policy_target)
                .saturating_add(month_target)
                .round_dp_with_strategy(6, toward)
                .clamp(Decimal::ZERO, Decimal::ONE)
        };
        let (down, up) = (
            RoundingStrategy::ToNegativeInfinity,
            RoundingStrategy::ToPositiveInfinity,
        );
        Band {
            lower_trigger: moved(self.lower_trigger, down),
            lower_destination: moved(self.lower_destination, down),
            upper_destination: moved(self.upper_destination, up),
            upper_trigger: moved(self.upper_trigger, up),
        }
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

    /// The section in the dollars of a price level, where 1 is the dollars it
    /// states: each setting stated in dollars (the reserve, the least excess
    /// order, the least commission and the commission per share) multiplied
    /// by `level` and written without trailing zeros, and every other setting,
    /// the shares and rates among them, as stated. At level 1 the section is
    /// returned as it is. Refused when the level is not positive or a product
    /// is beyond the decimal range.
    pub fn at_price_level(mut self, level: Decimal) -> Result<Self, String> {
        if level <= Decimal::ZERO {
            return Err(format!("the price level {level} is not positive"));
        }
        if level != Decimal::ONE {
            for dollars in [
                &mut self.min_cash_reserve,
                &mut self.min_order_usd,
                &mut self.fees.min_commission,
                &mut self.fees.commission_per_share,
            ] {
                *dollars = dollars
                    .checked_mul(level)
                    .ok_or("a dollar setting at the price level is beyond the decimal range")?
                    .normalize();
            }
        }
        Ok(self)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn d(text: &str) -> Decimal {
        text.parse().unwrap()
    }

    fn band(bounds: [&str; 4]) -> Band {
        Band {
            lower_trigger: d(bounds[0]),
            lower_destination: d(bounds[1]),
            upper_destination: d(bounds[2]),
            upper_trigger: d(bounds[3]),
        }
    }

    fn bounds(band: &Band) -> [Decimal; 4] {
        [
            band.lower_trigger,
            band.lower_destination,
            band.upper_destination,
            band.upper_trigger,
        ]
    }

    #[test]
    fn at_par_a_share_unit_is_worth_a_cent() {
        use books::postings::{units_for, units_to_raise, worth};
        for n in [0, 1, 2, 99, 12_345, 987_654_321_012, u64::MAX / 3, u64::MAX] {
            assert_eq!(worth(n, PAR), Some(n), "{n}");
            assert_eq!(units_for(n, PAR), Some(n), "{n}");
            assert_eq!(units_to_raise(n, PAR), Some(n), "{n}");
        }
    }

    #[test]
    fn a_sheltered_order_may_not_name_an_account_twice() {
        let section = |buy: &[&str], sell: &[&str]| {
            let mut rule: RebalancingRule = serde_json::from_value(serde_json::json!({
                "schema_version": 1, "target": "0.6",
                "band": {"lower_trigger": "0.55", "lower_destination": "0.57",
                         "upper_destination": "0.63", "upper_trigger": "0.66"},
                "review_months": [3, 9], "min_cash_reserve": "350",
                "stock_fund": "GLOBE", "bond_fund": "NOTES",
                "fees": {"commission_per_share": "0", "min_commission": "0",
                         "spread_rate": "0", "limit_buffer": "0.03"},
                "max_gain_per_excess": "0.3", "min_excess_share": "0.15",
                "trading_cost": "0.002", "min_order_usd": "40",
                "invest_cash": false,
                "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
                "cash_order": ["taxable"],
                "replacements": {}
            }))
            .unwrap();
            rule.sheltered.buy_stock_order = buy.iter().map(|s| s.to_string()).collect();
            rule.sheltered.sell_stock_order = sell.iter().map(|s| s.to_string()).collect();
            rule.validated()
        };
        assert!(section(&[], &[]).is_ok());
        assert!(section(&["RRSP", "TFSA"], &["TFSA"]).is_ok());
        let twice = "a sheltered order names an account twice or an unnamed one";
        assert_eq!(section(&["RRSP", "RRSP"], &[]).unwrap_err(), twice);
        assert_eq!(section(&[], &["TFSA", "RRSP", "TFSA"]).unwrap_err(), twice);
        assert_eq!(section(&[""], &[]).unwrap_err(), twice);
    }

    #[test]
    fn a_price_level_multiplies_the_dollar_settings_and_nothing_else() {
        let rule: RebalancingRule = serde_json::from_value(serde_json::json!({
            "schema_version": 1, "target": "0.55",
            "band": {"lower_trigger": "0.47", "lower_destination": "0.5",
                     "upper_destination": "0.6", "upper_trigger": "0.63"},
            "review_months": [5, 11], "min_cash_reserve": "640.5",
            "stock_fund": "GLOBE", "bond_fund": "NOTES",
            "fees": {"commission_per_share": "0.0035", "min_commission": "0.85",
                     "spread_rate": "0.0004", "limit_buffer": "0.006"},
            "max_gain_per_excess": "0.35", "min_excess_share": "0.2",
            "trading_cost": "0.0025", "min_order_usd": "120",
            "invest_cash": true,
            "sheltered": {"buy_stock_order": ["TFSA"], "sell_stock_order": []},
            "cash_order": ["taxable"],
            "replacements": {"GLOBE": ["NOTES"]}
        }))
        .unwrap();
        let stated = serde_json::to_value(&rule).unwrap();
        // At a level of one the section is as stated, however one is written.
        for one in ["1", "1.000"] {
            let same = rule.clone().at_price_level(d(one)).unwrap();
            assert_eq!(serde_json::to_value(&same).unwrap(), stated);
        }
        let scaled = serde_json::to_value(rule.clone().at_price_level(d("1.2")).unwrap()).unwrap();
        let mut expected = stated.clone();
        expected["min_cash_reserve"] = serde_json::json!("768.6");
        expected["min_order_usd"] = serde_json::json!("144");
        expected["fees"]["min_commission"] = serde_json::json!("1.02");
        expected["fees"]["commission_per_share"] = serde_json::json!("0.0042");
        assert_eq!(scaled, expected);
        for level in ["0", "-0.5"] {
            assert_eq!(
                rule.clone().at_price_level(d(level)).unwrap_err(),
                format!("the price level {level} is not positive")
            );
        }
        let huge = rule.at_price_level(Decimal::MAX);
        assert_eq!(
            huge.unwrap_err(),
            "a dollar setting at the price level is beyond the decimal range"
        );
    }

    #[test]
    fn the_band_trades_past_a_trigger_and_to_the_destination_to_the_cent() {
        let band = band(["0.78", "0.79", "0.81", "0.82"]);
        // A household of 10,000.00: the triggers are 7,800.00 and 8,200.00, the
        // destinations 7,900.00 and 8,100.00. Stock at a trigger stays.
        assert_eq!(band.trade(1_000_000, 820_000), Some((0, 0)));
        assert_eq!(band.trade(1_000_000, 820_001), Some((10_001, 0)));
        assert_eq!(band.trade(1_000_000, 780_000), Some((0, 0)));
        assert_eq!(band.trade(1_000_000, 779_999), Some((0, 10_001)));
        assert_eq!(band.trade(1_000_000, 800_000), Some((0, 0)));
        // A household of 10,000.01: the triggers are 7,800.0078 and 8,200.0082,
        // the destinations 7,900.0079 and 8,100.0081. From 8,200.01 the distance
        // down is 100.0019, and from 7,800.00 the distance up is 100.0079: each
        // trade is the next whole cent.
        assert_eq!(band.trade(1_000_001, 820_000), Some((0, 0)));
        assert_eq!(band.trade(1_000_001, 820_001), Some((10_001, 0)));
        assert_eq!(band.trade(1_000_001, 780_001), Some((0, 0)));
        assert_eq!(band.trade(1_000_001, 780_000), Some((0, 10_001)));
        // Nothing held, all stock and no stock.
        assert_eq!(band.trade(0, 0), Some((0, 0)));
        assert_eq!(band.trade(1_000_000, 1_000_000), Some((190_000, 0)));
        assert_eq!(band.trade(1_000_000, 0), Some((0, 790_000)));
    }

    #[test]
    fn the_trade_is_the_least_whole_cents_that_reach_the_destination() {
        let band = band(["0.780001", "0.79", "0.8125", "0.823457"]);
        let [
            lower_trigger,
            lower_destination,
            upper_destination,
            upper_trigger,
        ] = bounds(&band);
        for household in [
            1_u64,
            99,
            100,
            12_345,
            1_000_000,
            1_000_001,
            987_654_321,
            10_000_000_000_007,
        ] {
            let all = Decimal::from(household);
            for bound in bounds(&band) {
                let near = u64::try_from((bound * all).floor()).unwrap();
                for stock in near.saturating_sub(3)..=(near + 3).min(household) {
                    let held = Decimal::from(stock);
                    let (sell, buy) = band.trade(household, stock).unwrap();
                    assert_eq!(sell > 0, held > upper_trigger * all);
                    assert_eq!(buy > 0, held < lower_trigger * all);
                    if sell > 0 {
                        assert_eq!(Decimal::from(sell), (held - upper_destination * all).ceil());
                    }
                    if buy > 0 {
                        assert_eq!(Decimal::from(buy), (lower_destination * all - held).ceil());
                    }
                }
            }
        }
    }

    #[test]
    fn a_bound_that_is_not_a_whole_number_of_millionths_has_no_trade() {
        let band = band(["0.7800001", "0.79", "0.81", "0.82"]);
        assert_eq!(band.trade(1_000_000, 900_000), None);
    }

    #[test]
    fn a_band_around_another_target_keeps_its_distances_within_zero_to_one() {
        let band = band(["0.78", "0.79", "0.81", "0.82"]);
        let policy = d("0.8");
        assert_eq!(bounds(&band.around(policy, policy)), bounds(&band));
        let lower = band.around(policy, d("0.6"));
        assert_eq!(bounds(&lower), [d("0.58"), d("0.59"), d("0.61"), d("0.62")]);
        // The moved band is tested like any other: 6,200.01 of 10,000.00 is a
        // cent above its upper trigger, 100.01 above its upper destination.
        assert_eq!(lower.trade(1_000_000, 620_000), Some((0, 0)));
        assert_eq!(lower.trade(1_000_000, 620_001), Some((10_001, 0)));
        // A bound that would pass one or zero stops there, so a household that
        // is all stock, or holds none, is inside.
        let high = band.around(policy, d("0.995"));
        assert_eq!(
            bounds(&high),
            [d("0.975"), d("0.985"), Decimal::ONE, Decimal::ONE]
        );
        assert_eq!(high.trade(1_000_000, 1_000_000), Some((0, 0)));
        let low = band.around(policy, d("0.015"));
        assert_eq!(
            bounds(&low),
            [Decimal::ZERO, d("0.005"), d("0.025"), d("0.035")]
        );
        assert_eq!(low.trade(1_000_000, 0), Some((0, 0)));
    }

    #[test]
    fn a_band_around_any_target_is_in_whole_millionths_and_no_narrower() {
        let band = band(["0.78", "0.79", "0.81", "0.82"]);
        let policy = d("0.8");
        // A fraction of a millionth moves the lower bounds down to the
        // millionth and the upper bounds up to it.
        let odd = band.around(policy, d("0.6000001"));
        assert_eq!(
            bounds(&odd),
            [d("0.58"), d("0.59"), d("0.610001"), d("0.620001")]
        );
        assert_eq!(odd.trade(1_000_000, 620_001), Some((0, 0)));
        assert_eq!(odd.trade(1_000_000, 620_002), Some((10_001, 0)));
        // Whatever the two targets, the band can be tested, is in order and is
        // at least as wide as the recentred policy band held within 0 to 1.
        let targets = [
            "0",
            "1",
            "0.5",
            "0.3333333333",
            "0.6666666666667",
            "0.0000004",
            "0.9999996",
            "-0.25",
            "1.75",
            "0.8",
            "0.123456789",
        ];
        for policy in targets {
            for month in targets {
                let (policy, month) = (d(policy), d(month));
                let moved = band.around(policy, month);
                assert!(
                    moved.trade(1_000_000, 500_000).is_some(),
                    "{policy} {month}"
                );
                let [low_trigger, low, high, high_trigger] = bounds(&moved);
                assert!(
                    Decimal::ZERO <= low_trigger
                        && low_trigger <= low
                        && low <= high
                        && high <= high_trigger
                        && high_trigger <= Decimal::ONE,
                    "{policy} {month}"
                );
                let exact =
                    |bound: Decimal| (bound - policy + month).clamp(Decimal::ZERO, Decimal::ONE);
                assert!(
                    low_trigger <= exact(band.lower_trigger)
                        && low <= exact(band.lower_destination)
                        && exact(band.upper_destination) <= high
                        && exact(band.upper_trigger) <= high_trigger,
                    "{policy} {month}"
                );
            }
        }
    }
}

//! `HomePurchase` — the configured buy-side product (ADR 0074, v4 inc3).
//!
//! What the household buys: a home at a CAD price, financed by a down payment +
//! a [`Mortgage`](super::mortgage::Mortgage). DI-shaped (ADR 0070): a configured
//! arm of the tenure enumeration, never a BO-searched dial. Buy-and-hold for inc3
//! — the sale-time stack (PRE / §121 / §988 / BC PTT-on-sale) is inc5; this
//! product carries only the purchase + the held position.

use domain::currency::{CAD, Currency};

use super::mortgage::{Mortgage, RateConvention};

/// A `housing_needs` phase label (e.g. `family`) — the selection key tying a
/// buyable home to the life phase it serves, and the stem of the
/// `housing_<phase>` universal-rent stream category. An OPEN, user-authored
/// plan-config name (whatever labels the plan's `housing_needs` schedule
/// declares), so a newtype over the label per the no-naked-`String`
/// discipline, NOT a closed enum. `#[serde(transparent)]`: the trial-JSON /
/// event wire format stays the bare string.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct HousingPhase(String);

impl HousingPhase {
    pub fn new(label: impl Into<String>) -> Self {
        Self(label.into())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for HousingPhase {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// A configured home purchase: when, what price, how it is financed.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct HomePurchase {
    /// The `housing_needs` phase this home serves (e.g. `family`). The owned
    /// phase's universal-rent debit is the `housing_<phase>` stream the imputed
    /// dividend mirrors to stay net-hedged against forced moves (ADR 0074 inc6).
    pub phase: HousingPhase,
    /// The ladder rung this purchase delivers (1-based YAML order, ADR 0117).
    /// Rides the imputed-rent dividend category (`housing_imputed_rent_{phase}_r{n}`)
    /// so the scorer can credit every per-rung ownership goal `<= n` (ADR 0118
    /// monotone credit).
    pub rung: u8,
    /// Purchase month as an offset from the strategy's `start_at`.
    pub purchase_month_offset: u32,
    /// Sale month as an offset from `start_at` (ADR 0074 inc5): `Some(next phase
    /// start)` ⇒ the home is held for its phase and SOLD at the downsize; `None`
    /// ⇒ held to horizon (death: PRE + §1014 step-up, no sale tax). `None`
    /// reproduces inc4 buy-and-hold byte-identically.
    pub sale_month_offset: Option<u32>,
    /// Sale-side transaction-cost fraction of the sale price (realtor + legal,
    /// ~0.05) — charged at the sale, the disposition analogue of
    /// `transaction_cost_fraction`.
    pub selling_cost_fraction: f64,
    /// Home price at purchase, CAD — the home-cost t=0 anchor (Decision 1).
    pub price: Currency<CAD>,
    /// Down-payment fraction of price, `(0, 1]`. `1.0` = all-cash (no mortgage);
    /// a typical levered purchase is `0.20` (20% down, 80% financed).
    pub down_payment_fraction: f64,
    /// Mortgage amortization period in months (e.g. 300 = 25 years).
    pub amortization_months: u32,
    /// Mortgage renewal term in months (e.g. 60 = a 5-year Canadian fixed term).
    pub term_months: u32,
    /// Rate convention for the mortgage coupon (Canadian fixed = semi-annual
    /// compounding; ADR 0074 Decision 3).
    pub rate_convention: RateConvention,
    /// Annual spread of the mortgage coupon over the path's govt nominal rate —
    /// an empirical market constant (posted fixed-mortgage rates sit ~1–2 pp over
    /// the comparable govt yield), NOT a tuned dial. Added to the realized path
    /// nominal rate at origination and at each renewal.
    pub rate_spread_annual: f64,
    /// Comparable-unit market rent for the owned, occupied home, CAD/month — the
    /// `home-cost` rent anchor for this spec (ADR 0074 Decision 2). Emitted as the
    /// imputed-rent dividend (`In`/`TaxFree`), which offsets the universal-rent
    /// debit so own-vs-rent nets to the user-cost identity.
    pub imputed_rent_monthly: Currency<CAD>,
    /// Carrying costs (property tax + maintenance + insurance + strata), CAD/month
    /// — the home's holding-cost stream (`Out`/essential). A pre-summed monthly
    /// magnitude (the loader derives it from per-component rates × price).
    pub carrying_cost_monthly: Currency<CAD>,
    /// Round-trip purchase transaction cost as a fraction of price (BC property
    /// transfer tax + legal + closing, ~0.05). Charged once at purchase.
    pub transaction_cost_fraction: f64,
    /// Flexible-start window (ADR 0074 Stage B): when `Some`, the purchase is
    /// AFFORDABILITY-GATED — it fires at the earliest month in the window where the
    /// down payment is coverable from liquid funds, and NEVER if the window closes
    /// unaffordable (the household stays renting on that path). When `None`, the
    /// purchase fires unconditionally at `purchase_month_offset` — byte-identical to
    /// the pre-Stage-B fixed buy arm. `start_offset` equals `purchase_month_offset`
    /// (the mortgage origination + held-stream anchor); a slipped affordable month
    /// is dated at that anchor (the rare-tail approximation — over-funded households
    /// buy at `start_offset`).
    pub purchase_window: Option<PurchaseWindow>,
}

/// A flexible-start purchase window (ADR 0074 Stage B), as month offsets from the
/// strategy `start_at`. The affordability-gated purchase fires at the earliest
/// month in `[start_offset, end_offset]` it can fund the down payment; past
/// `end_offset` unbought, the household never buys on that path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PurchaseWindow {
    /// First month the purchase may fire (= `purchase_month_offset`).
    pub start_offset: u32,
    /// Last month the purchase may fire; after this, the path stays renting.
    pub end_offset: u32,
}

impl HomePurchase {
    /// Translate a configured contract to the shared cash ledger. Shelter's
    /// comparable rent is supplied separately: the legacy `imputed_rent_monthly`
    /// field is the rent debit avoided, not necessarily this home's service value.
    pub fn accounting_choice(
        &self,
        at: domain::time::Date,
        comparable_rent_cad: f64,
    ) -> sim::housing_accounting::HomeChoice {
        sim::housing_accounting::HomeChoice {
            key: format!("{}:r{}", self.phase, self.rung),
            price_cad: self.price.to_f64_lossy(),
            carrying_cad: self.carrying_cost_monthly.to_f64_lossy(),
            closing_cad: self.transaction_cost().to_f64_lossy(),
            selling_fraction: self.selling_cost_fraction,
            service_cad: comparable_rent_cad,
            mortgage: self.mortgage(at),
            rate_spread: self.rate_spread_annual,
        }
    }

    /// The down-payment magnitude in CAD: `price × down_payment_fraction`,
    /// clamped to `[0, price]`.
    pub fn down_payment(&self) -> Currency<CAD> {
        let frac = self.down_payment_fraction.clamp(0.0, 1.0);
        Currency::<CAD>::from_f64(self.price.to_f64_lossy() * frac)
    }

    /// The financed (mortgage) principal in CAD: `price − down_payment`.
    pub fn mortgage_principal(&self) -> Currency<CAD> {
        Currency::<CAD>::from_f64(
            (self.price.to_f64_lossy() - self.down_payment().to_f64_lossy()).max(0.0),
        )
    }

    /// The one-time purchase transaction cost in CAD: `price ×
    /// transaction_cost_fraction` (clamped non-negative).
    pub fn transaction_cost(&self) -> Currency<CAD> {
        Currency::<CAD>::from_f64(
            self.price.to_f64_lossy() * self.transaction_cost_fraction.max(0.0),
        )
    }

    /// The sale-side transaction cost in CAD on a realized `sale_value`: `sale
    /// value × selling_cost_fraction` (clamped non-negative). Charged once at
    /// the sale (ADR 0074 inc5).
    pub fn selling_cost(&self, sale_value: Currency<CAD>) -> Currency<CAD> {
        Currency::<CAD>::from_f64(sale_value.to_f64_lossy() * self.selling_cost_fraction.max(0.0))
    }

    /// Build the [`Mortgage`] this purchase finances, originating at `origination`
    /// for the financed principal. An all-cash purchase yields a zero-principal
    /// mortgage (an all-zero schedule).
    pub fn mortgage(&self, origination: domain::time::Date) -> Mortgage {
        Mortgage::new(
            self.mortgage_principal(),
            self.amortization_months,
            self.term_months,
            self.rate_convention,
            origination,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    fn p(amount: i64) -> Currency<CAD> {
        Currency::<CAD>::new(Decimal::from(amount))
    }

    fn purchase(down_frac: f64) -> HomePurchase {
        HomePurchase {
            phase: HousingPhase::new("family"),
            rung: 1,
            purchase_month_offset: 36,
            sale_month_offset: None,
            selling_cost_fraction: 0.05,
            price: p(2_000_000),
            down_payment_fraction: down_frac,
            amortization_months: 300,
            term_months: 60,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual: 0.015,
            imputed_rent_monthly: p(6_000),
            carrying_cost_monthly: p(2_500),
            transaction_cost_fraction: 0.05,
            purchase_window: None,
        }
    }

    #[test]
    fn down_payment_and_principal_split_the_price() {
        let h = purchase(0.20);
        assert_eq!(h.down_payment().to_f64_lossy(), 400_000.0);
        assert_eq!(h.mortgage_principal().to_f64_lossy(), 1_600_000.0);
        // 5% of $2M = $100k closing costs.
        assert_eq!(h.transaction_cost().to_f64_lossy(), 100_000.0);
    }

    #[test]
    fn all_cash_purchase_has_no_mortgage() {
        let h = purchase(1.0);
        assert_eq!(h.down_payment().to_f64_lossy(), 2_000_000.0);
        assert_eq!(h.mortgage_principal().to_f64_lossy(), 0.0);
        let sched = h
            .mortgage(domain::time::Date::from_ymd(2029, 1, 1).unwrap())
            .schedule(&[0.05]);
        assert_eq!(sched.balance_at(0), Currency::<CAD>::zero());
    }
}

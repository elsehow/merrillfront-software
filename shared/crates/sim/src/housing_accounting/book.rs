//! A quoted housing month and its funded settlement. The controller selects a
//! home; this book executes that selection and retains every remaining debt.
//! Preparing a quote is side-effect free. Consuming it creates the next book,
//! which is committed only with the ordinary account cash fold.
use super::{HousingPrices, HousingReceipt, HousingValuation};
use crate::mortgage::{HousingLedger, Mortgage, MortgageLedger};
use std::collections::BTreeMap;

pub mod archive;

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HomeChoice {
    pub key: String,
    pub price_cad: f64,
    pub carrying_cad: f64,
    pub closing_cad: f64,
    pub selling_fraction: f64,
    pub service_cad: f64,
    pub mortgage: Mortgage,
    pub rate_spread: f64,
}

#[derive(Clone, Copy, Debug)]
pub struct World {
    pub cad_to_usd: f64,
    pub house_return: f64,
    pub government_annual_rate: f64,
}

#[derive(Clone, Debug, PartialEq)]
struct Position {
    ledger: HousingLedger,
    terms: HomeChoice,
    opened: usize,
    /// Unfunded carrying bills are liabilities, not forgiven consumption.
    /// No late fees, foreclosure or default discharge are modeled.
    unpaid_costs_cad: f64,
    purchase_fx: f64,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Book {
    positions: BTreeMap<String, Position>,
    last_month: Option<usize>,
    closing_prices: Option<HousingPrices>,
}

/// A capital/spending quote. It cannot itself move money or change the book.
#[derive(Clone, Debug)]
pub struct Month {
    opening: Book,
    next: Book,
    world: World,
    valuation: Option<HousingValuation>,
    month: usize,
    opening_cash_cad: f64,
    upfront_cad: f64,
    service_cad: f64,
    bills: Vec<(String, f64, f64)>, // key, carrying/arrears, debt payment
    observation: Option<super::HousingObservation>,
    sales: Vec<super::HomeSale>,
    acquisitions: Vec<super::HomeAcquisition>,
    valuations: BTreeMap<String, f64>,
    sale_tax: Vec<super::HomeSaleTax>,
}

impl Book {
    /// Complete accounting boundary and currently owned home identities. Tax
    /// history restoration must agree with this funded ledger, not a quote.
    pub fn last_settled_month(&self) -> Option<usize> {
        self.last_month
    }
    pub fn owned_homes(&self) -> impl Iterator<Item = (&str, usize)> {
        self.positions
            .iter()
            .filter_map(|(key, p)| p.ledger.is_owned().then_some((key.as_str(), p.opened)))
    }

    /// Sell the former home before a move, then quote the chosen home and this
    /// month's actual loan payment. A sale deficiency remains in its own entry
    /// when a later home is purchased; changing phases cannot overwrite debt.
    pub fn prepare(&self, month: usize, world: World, chosen: Option<HomeChoice>) -> Month {
        self.prepare_at(month, world, chosen, None)
    }

    /// Authoring amounts are today's CAD. Originate nominal CAD principal;
    /// preserve it between renewals. Opening purchases/sales occur BEFORE this
    /// month's house return; closing prices value the retained home/debt.
    pub fn prepare_nominal(
        &self,
        month: usize,
        world: World,
        chosen: Option<HomeChoice>,
        valuation: HousingValuation,
    ) -> Month {
        assert!(valuation.valid(), "invalid housing valuation");
        assert_eq!(world.cad_to_usd, valuation.opening.cad_to_usd());
        self.prepare_at(month, world, chosen, Some(valuation))
    }

    fn prepare_at(
        &self,
        month: usize,
        world: World,
        chosen: Option<HomeChoice>,
        valuation: Option<HousingValuation>,
    ) -> Month {
        if self.last_month.is_some() {
            assert_eq!(
                self.closing_prices.is_some(),
                valuation.is_some(),
                "housing accounting mode changed"
            );
        }
        if let (Some(prior), Some(current)) = (self.closing_prices, valuation) {
            assert_eq!(
                prior.usd_price_level(),
                current.opening.usd_price_level(),
                "housing USD price clock changed"
            );
            assert_eq!(
                prior.cad_price_level(),
                current.opening.cad_price_level(),
                "housing CAD price clock changed"
            );
        }
        let cad_price = valuation.map_or(1., |v| v.opening.cad_price_level());
        assert!(
            self.last_month.map_or(month == 0, |m| month == m + 1),
            "nonconsecutive housing month"
        );
        assert!(world.cad_to_usd.is_finite() && world.cad_to_usd > 0.0);
        assert!(world.house_return.is_finite() && world.house_return >= -1.0);
        assert!(world.government_annual_rate.is_finite());
        let mut next = self.clone();
        let mut opening_cash_cad = 0.;
        let mut payments = BTreeMap::new();
        let mut sales = Vec::new();
        let mut valuations = BTreeMap::new();
        let mut acquisitions = Vec::new();
        for (key, p) in &mut next.positions {
            if p.ledger.renewal_due() {
                p.ledger
                    .renew(world.government_annual_rate + p.terms.rate_spread);
            }
            payments.insert(key.clone(), p.ledger.payment_due());
            // Accrue once on the opening debt BEFORE paying or selling. A sale
            // cannot forgive the final period's interest or accrue it twice.
            // The home stands at its value at the month's opening: the month
            // marks it at its close, with what it brought (`settle`).
            let _accrual = p.ledger.accrue_month();
            if p.ledger.is_owned() {
                valuations.insert(key.clone(), p.ledger.value() * world.cad_to_usd);
            }
            if p.ledger.is_owned() && chosen.as_ref().is_none_or(|c| c.key != *key) {
                sales.push(super::HomeSale {
                    key: key.clone(),
                    months_owned: month - p.opened,
                    amount_realized_usd: p.ledger.value()
                        * (1. - p.terms.selling_fraction)
                        * world.cad_to_usd,
                    purchase_price_usd: p.terms.price_cad * p.purchase_fx,
                    purchase_costs_usd: p.terms.closing_cad * p.purchase_fx,
                });
                let sale = p.ledger.sell(p.terms.selling_fraction);
                opening_cash_cad += sale.cash_to_owner;
            }
        }
        let mut upfront_cad = 0.;
        let mut service_cad = 0.;
        if let Some(mut choice) = chosen {
            assert!(
                [
                    choice.price_cad,
                    choice.carrying_cad,
                    choice.closing_cad,
                    choice.service_cad
                ]
                .iter()
                .all(|v| v.is_finite() && *v >= 0.)
            );
            assert!(
                choice.selling_fraction.is_finite()
                    && (0.0..=1.0).contains(&choice.selling_fraction)
            );
            assert!(choice.rate_spread.is_finite());
            service_cad = choice.service_cad * cad_price;
            if let Some(existing) = next.positions.get(&choice.key) {
                assert!(
                    existing.ledger.is_owned(),
                    "a sold home cannot be silently repurchased"
                );
            } else {
                choice.price_cad *= cad_price;
                choice.closing_cad *= cad_price;
                let principal = choice.mortgage.principal().to_f64_lossy() * cad_price;
                choice.mortgage = choice
                    .mortgage
                    .with_principal(domain::currency::Currency::from_f64(principal));
                valuations.insert(choice.key.clone(), choice.price_cad * world.cad_to_usd);
                acquisitions.push(super::HomeAcquisition {
                    key: choice.key.clone(),
                    purchase_price_usd: choice.price_cad * world.cad_to_usd,
                    purchase_costs_usd: choice.closing_cad * world.cad_to_usd,
                });
                let down = choice.price_cad - choice.mortgage.principal().to_f64_lossy();
                assert!(down >= 0.0, "loan exceeds purchase price");
                upfront_cad = down + choice.closing_cad;
                let ledger = HousingLedger::purchased(
                    choice.price_cad,
                    MortgageLedger::new(
                        choice.mortgage.clone(),
                        world.government_annual_rate + choice.rate_spread,
                    ),
                    down,
                );
                next.positions.insert(
                    choice.key.clone(),
                    Position {
                        ledger,
                        terms: choice,
                        opened: month,
                        unpaid_costs_cad: 0.,
                        purchase_fx: world.cad_to_usd,
                    },
                );
            }
        }
        let mut bills = Vec::new();
        for (key, p) in &mut next.positions {
            let carrying = p.unpaid_costs_cad
                + if p.ledger.is_owned() {
                    p.terms.carrying_cad * cad_price
                } else {
                    0.
                };
            let loan = if p.opened == month {
                0.
            } else {
                if p.ledger.is_owned() {
                    payments[key].min(p.ledger.debt())
                } else {
                    p.ledger.debt()
                }
            };
            bills.push((key.clone(), carrying, loan));
        }
        Month {
            opening: self.clone(),
            next,
            world,
            valuation,
            month,
            opening_cash_cad,
            upfront_cad,
            service_cad,
            bills,
            observation: None,
            sales,
            acquisitions,
            valuations,
            sale_tax: vec![],
        }
    }
}

impl Month {
    /// What the month brought, known after its draws: the house's return
    /// over it and the prices it closed at. A quote is prepared when the month
    /// is decided, at its opening, with only what was known then; the month
    /// marks its homes at what it brought. The exchange rate stays the one the
    /// month opened at.
    #[must_use]
    pub fn with_outcome(mut self, house_return: f64, closing: Option<HousingPrices>) -> Self {
        assert!(house_return.is_finite() && house_return >= -1.0);
        self.world.house_return = house_return;
        if let (Some(valuation), Some(closing)) = (&mut self.valuation, closing) {
            valuation.closing = closing;
            assert!(valuation.valid(), "a month closes at the rate it opened at");
        }
        self
    }

    fn cad_to_real_usd(&self) -> f64 {
        self.world.cad_to_usd / self.valuation.map_or(1., |v| v.opening.usd_price_level())
    }

    pub fn valuation(&self) -> Option<HousingValuation> {
        self.valuation
    }

    pub fn essential_demand_usd(&self) -> Option<f64> {
        self.observation.as_ref().map(|o| o.essential_demand_usd)
    }
    pub fn acquisitions(&self) -> &[super::HomeAcquisition] {
        &self.acquisitions
    }
    pub fn valuations(&self) -> &BTreeMap<String, f64> {
        &self.valuations
    }
    pub fn with_sale_tax(mut self, observations: Vec<super::HomeSaleTax>) -> Self {
        assert!(
            self.sale_tax.is_empty(),
            "duplicate home sale tax assessment"
        );
        let keys: std::collections::BTreeSet<_> = observations.iter().map(|a| &a.key).collect();
        assert_eq!(
            keys.len(),
            observations.len(),
            "duplicate home sale tax key"
        );
        assert_eq!(
            keys,
            self.sales.iter().map(|s| &s.key).collect(),
            "incomplete home sale tax assessment"
        );
        assert!(
            observations.iter().all(|a| [
                a.adjusted_basis_usd,
                a.exclusion_used_usd,
                a.us_short_term_usd,
                a.us_long_term_usd
            ]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)),
            "invalid home sale tax assessment"
        );
        self.sale_tax = observations;
        self
    }
    pub fn sales(&self) -> &[super::HomeSale] {
        &self.sales
    }
    pub fn with_observation(mut self, observation: super::HousingObservation) -> Self {
        assert!(observation.valid(), "invalid housing decision observation");
        let owned_key = self
            .next
            .positions
            .iter()
            .find_map(|(key, p)| p.ledger.is_owned().then_some(key.as_str()));
        let reported_key = observation
            .occupancy
            .as_ref()
            .filter(|o| o.owned)
            .map(|o| format!("{}:r{}", o.phase, o.rung));
        assert_eq!(
            owned_key,
            reported_key.as_deref(),
            "occupancy differs from actual home"
        );
        assert!(
            observation.essential_demand_usd + 0.01 >= self.cash_due_usd(),
            "housing costs missing from essential demand"
        );
        self.observation = Some(observation);
        self
    }
    /// Commit this quote only alongside its actually funded account cash. The
    /// same account fold is used by native spending and the tax-funding preview;
    /// housing never gets a second debit or an independent lot-sale algorithm.
    pub fn fold(
        self,
        prior: crate::PortfolioState,
        withdrawal: &crate::action::WithdrawalDecision,
        allocation: &crate::action::AllocationDecision,
        at: domain::time::Timestamp,
        cash_income_usd: f64,
        funded_housing_usd: f64,
    ) -> crate::PortfolioState {
        assert_eq!(
            prior.housing_book().cloned().unwrap_or_default(),
            self.opening,
            "housing quote no longer matches the funded book"
        );
        let fx = prior
            .cad_to_usd()
            .map(|rate| {
                domain::currency::Currency::<domain::currency::USD>::new(rate.rate()).to_f64_lossy()
            })
            .unwrap_or(1.);
        assert!(
            (fx - self.world.cad_to_usd).abs() < 1e-12,
            "housing cash and estate must use the same FX"
        );
        if let Some(prices) = self.valuation {
            assert_eq!(
                prior.basis_price_level(),
                prices.opening.usd_price_level(),
                "housing and investment accounting price clocks differ"
            );
        }
        let (book, receipt) = self.settle(funded_housing_usd);
        let mut next = super::fold(prior, withdrawal, allocation, at, cash_income_usd, receipt);
        next.housing_book = Some(book);
        next
    }

    pub fn sale_proceeds_usd(&self) -> f64 {
        self.opening_cash_cad * self.cad_to_real_usd()
    }
    pub fn upfront_usd(&self) -> f64 {
        self.upfront_cad * self.cad_to_real_usd()
    }
    pub fn cash_due_usd(&self) -> f64 {
        (self.upfront_cad + self.bills.iter().map(|(_, c, p)| c + p).sum::<f64>())
            * self.cad_to_real_usd()
    }
    /// `funded_usd` is the ownership slice of actual funded essential spending.
    /// Purchases require fully funded upfront cash. Other unpaid bills/debt
    /// survive; cash is allocated proportionally across those due amounts.
    pub fn settle(mut self, funded_usd: f64) -> (Book, HousingReceipt) {
        let due = self.cash_due_usd();
        let sale_proceeds_usd = self.sale_proceeds_usd();
        assert!(funded_usd.is_finite() && funded_usd >= 0. && funded_usd <= due + 0.01);
        assert!(
            funded_usd + 0.01 >= self.upfront_usd(),
            "unfunded home purchase"
        );
        let cad_to_real_usd = self.cad_to_real_usd();
        let funded_cad = funded_usd.min(due) / cad_to_real_usd;
        let ongoing = self.bills.iter().map(|(_, c, p)| c + p).sum::<f64>();
        let fraction = if ongoing > 0. {
            ((funded_cad - self.upfront_cad) / ongoing).clamp(0., 1.)
        } else {
            0.
        };
        let mut paid = self.upfront_cad;
        for (key, carrying, loan) in self.bills {
            let p = self.next.positions.get_mut(&key).unwrap();
            let cost_paid = carrying * fraction;
            p.unpaid_costs_cad = carrying - cost_paid;
            paid += cost_paid;
            if p.opened != self.month {
                paid += p.ledger.repay_principal(loan * fraction);
            }
        }
        assert!(
            (paid - funded_cad).abs() * cad_to_real_usd < 0.01,
            "housing funding must conserve cash"
        );
        if let Some(valuation) = self.valuation {
            let nominal_return = (1. + self.world.house_return)
                * valuation.closing.cad_price_level()
                / valuation.opening.cad_price_level()
                - 1.;
            for position in self.next.positions.values_mut() {
                position.ledger.mark(nominal_return);
            }
            self.next.closing_prices = Some(valuation.closing);
        } else {
            for position in self.next.positions.values_mut() {
                position.ledger.mark(self.world.house_return);
            }
        }
        self.next.last_month = Some(self.month);
        let home_value_cad = self.next.positions.values().map(|p| p.ledger.value()).sum();
        let mortgage_balance_cad = self.next.positions.values().map(|p| p.ledger.debt()).sum();
        let unpaid_costs_cad = self
            .next
            .positions
            .values()
            .map(|p| p.unpaid_costs_cad)
            .sum();
        let receipt = HousingReceipt {
            valuation: self.valuation,
            acquisitions: self.acquisitions,
            sale_tax: self.sale_tax,
            sales: self.sales,
            observation: self.observation,
            cash_cost_usd: paid * cad_to_real_usd,
            sale_proceeds_usd,
            service_usd: self.service_cad * cad_to_real_usd,
            home_value_cad,
            mortgage_balance_cad,
            unpaid_costs_cad,
        };
        (self.next, receipt)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        PortfolioState,
        action::{AllocationDecision, WithdrawalDecision},
        mortgage::RateConvention,
    };
    use domain::{
        currency::Currency,
        time::{Date, Timestamp},
    };

    fn world() -> World {
        World {
            cad_to_usd: 0.75,
            house_return: 0.,
            government_annual_rate: 0.,
        }
    }
    fn choice(key: &str) -> HomeChoice {
        HomeChoice {
            key: key.into(),
            price_cad: 100_000.,
            carrying_cad: 100.,
            closing_cad: 2000.,
            selling_fraction: 0.05,
            service_cad: 500.,
            rate_spread: 0.,
            mortgage: Mortgage::new(
                Currency::from_f64(80_000.),
                200,
                100,
                RateConvention::Monthly,
                Date::from_ymd(2026, 1, 1).unwrap(),
            ),
        }
    }

    #[test]
    fn quote_does_not_buy_or_debit_and_purchase_funding_is_atomic() {
        let book = Book::default();
        let quote = book.prepare(0, world(), Some(choice("family")));
        assert_eq!(quote.upfront_usd(), 16_500.);
        assert_eq!(quote.cash_due_usd(), 16_575.);
        assert!(book.positions.is_empty());
        let (home, receipt) = quote.settle(16_575.);
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(16_675.),
            Currency::zero(),
            Currency::zero(),
        );
        let allocation = AllocationDecision {
            stock_fraction: 0.6,
            per_account: BTreeMap::new(),
        };
        let accounts = super::super::fold(
            PortfolioState::new(50_000., 0.6),
            &w,
            &allocation,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            0.,
            receipt,
        );
        assert!((accounts.total_balance() - 33_325.).abs() < 1e-6);
        assert_eq!(home.positions["family"].ledger.debt(), 80_000.);
        let next = home.prepare(1, world(), Some(choice("family")));
        assert_eq!(next.upfront_usd(), 0.);
        assert_eq!(next.cash_due_usd(), 375.); // carrying 100 + loan 400, in USD
    }

    #[test]
    fn deficiency_and_unpaid_bills_survive_move_and_partial_funding() {
        let mut old = choice("family");
        old.rate_spread = 0.12;
        let first = Book::default().prepare(0, world(), Some(old.clone()));
        let due = first.cash_due_usd();
        let (book, _) = first.settle(due);
        // The home loses half its value over month 1: it closes the month,
        // and opens month 2, at $50,000.
        let mut observed = world();
        observed.house_return = -0.5;
        let month = book.prepare(1, observed, Some(old));
        let (book, receipt) = month.settle(0.);
        assert_eq!(receipt.mortgage_balance_cad, 80_800.);
        assert_eq!(receipt.unpaid_costs_cad, 100.); // 800 interest + 100 unpaid costs
        assert_eq!(receipt.home_value_cad, 50_000.);
        let moved = book.prepare(2, world(), Some(choice("empty-nest")));
        assert_eq!(moved.sale_proceeds_usd(), 0.);
        let upfront = moved.upfront_usd();
        let (book, receipt) = moved.settle(upfront);
        assert_eq!(book.positions.len(), 2);
        assert!(!book.positions["family"].ledger.is_owned());
        assert_eq!(book.positions["family"].ledger.debt(), 34_108.); // 80800*1.01 - 47500
        assert_eq!(receipt.mortgage_balance_cad, 114_108.);
        assert_eq!(receipt.unpaid_costs_cad, 200.); // both loans + both unpaid cost bills
        assert_eq!(receipt.home_value_cad, 100_000.);
        assert_eq!(receipt.cash_cost_usd, upfront);
        let month = book.prepare(3, world(), None);
        let all_due = month.cash_due_usd();
        let (book, receipt) = month.settle(all_due);
        assert_eq!(receipt.home_value_cad, 0.);
        assert_eq!(receipt.mortgage_balance_cad, 0.);
        assert!(
            book.positions
                .values()
                .all(|p| p.ledger.debt() == 0. && p.unpaid_costs_cad == 0.)
        );
    }

    #[test]
    #[should_panic(expected = "unfunded home purchase")]
    fn insufficient_down_payment_cannot_mint_a_house() {
        Book::default()
            .prepare(0, world(), Some(choice("family")))
            .settle(100.);
    }

    #[test]
    fn sale_pays_accrued_interest_once_even_if_no_regular_payment_is_made() {
        let mut home = choice("family");
        home.rate_spread = 0.12;
        let first = Book::default().prepare(0, world(), Some(home));
        let due = first.cash_due_usd();
        let (book, _) = first.settle(due);
        let sale = book.prepare(1, world(), None);
        // Net price 95k repays 80k principal plus 800 accrued interest.
        assert_eq!(sale.sale_proceeds_usd(), 14_200. * 0.75);
        assert_eq!(sale.cash_due_usd(), 0.);
        let (_, receipt) = sale.settle(0.);
        assert_eq!(receipt.mortgage_balance_cad, 0.);
        assert_eq!(receipt.home_value_cad, 0.);
    }
}

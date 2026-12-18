//! `Mortgage` — the pure amortization core of the buy side (ADR 0074 Decision 3).
//!
//! A fixed/variable-rate amortizing mortgage. Per ADR 0074 Decision 3 the
//! mortgage is the system's **first signed position**: a named domain type that
//! *projects to* a single negative-quantity CAD bond. THIS module is only the
//! amortization arithmetic — given an origination principal, an amortization
//! period, a renewal term, and the realized annual rate for each term, it
//! produces the per-month payment + outstanding-balance schedule. No I/O, no
//! sampler, no portfolio: the realized per-term rates are an explicit input so
//! the schedule is a pure function of `(principal, amortization, term, rates)`.
//! The rate-sampler wiring and the net-worth projection land in later inc3 steps.
//!
//! **Net-worth convention (ADR 0074 Decision 3, refined here).** The mortgage's
//! contribution to net worth is the **amortized outstanding principal** — the
//! actual discharge/payoff amount, and the USD cost-basis anchor §988 threads at
//! sale (inc5). It is deliberately NOT marked to market: a literal short-bond PV
//! would need a discount-rate/duration knob, a free parameter that swings the
//! verdict (the codebase's "no tunable params in the objective" discipline). The
//! rate hedge owning provides still surfaces correctly without it — the fixed
//! payment stays LOCKED when rates rise (financing cost does not move), and the
//! payment **re-strikes at each renewal** to the then-current market rate
//! (financing-side sequence risk). Both are visible in [`MortgageSchedule`].
//!
//! **Canadian rate convention.** A Canadian fixed-rate mortgage quotes a nominal
//! annual rate compounded **semi-annually, not in advance**, so the effective
//! monthly rate is `(1 + r/2)^(1/6) − 1` — NOT `r/12`. Variable-rate products
//! compound monthly (`r/12`). [`RateConvention`] carries the choice; fixed-vs-
//! variable is a configured term on the product (ADR 0074 Decision 3).

use domain::currency::{CAD, Currency};
use domain::time::Date;
use rust_decimal::Decimal;

pub(crate) mod archive;

/// How a quoted nominal annual rate becomes an effective monthly rate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RateConvention {
    /// Canadian fixed-rate convention: nominal annual rate compounded
    /// **semi-annually, not in advance** — `i_monthly = (1 + r/2)^(1/6) − 1`.
    CanadianFixed,
    /// Simple monthly compounding — `i_monthly = r / 12` (variable-rate / generic).
    Monthly,
}

impl RateConvention {
    /// The effective MONTHLY rate for a nominal ANNUAL rate `r` (as a decimal,
    /// e.g. `0.05` for 5%). A non-positive `r` yields a non-positive monthly rate
    /// (the zero-rate amortization branch handles `0`); both conventions agree at
    /// `r = 0`.
    pub fn monthly_rate(self, annual_nominal: f64) -> f64 {
        match self {
            // (1 + r/2)^(1/6) − 1. Valid for r > −2 (always, for real rates).
            RateConvention::CanadianFixed => (1.0 + annual_nominal / 2.0).powf(1.0 / 6.0) - 1.0,
            RateConvention::Monthly => annual_nominal / 12.0,
        }
    }
}

/// Below this the monthly rate is treated as zero (straight-line amortization),
/// avoiding a `0/0` in the level-payment formula.
const ZERO_RATE_EPS: f64 = 1e-12;

/// The level monthly payment that fully amortizes `balance` over `n` months at
/// effective monthly rate `i`: `B · i / (1 − (1+i)^−n)`. At `i ≈ 0` this is the
/// straight-line `B / n`. Returns `0.0` for a non-positive balance or `n == 0`
/// (a fully-paid or zero-length loan owes nothing).
pub fn level_payment(balance: f64, monthly_rate: f64, n: u32) -> f64 {
    if balance <= 0.0 || n == 0 {
        return 0.0;
    }
    if monthly_rate.abs() < ZERO_RATE_EPS {
        return balance / n as f64;
    }
    let n = n as f64;
    balance * monthly_rate / (1.0 - (1.0 + monthly_rate).powf(-n))
}

/// An actual payment receipt. Amounts use one consistent currency and price
/// basis supplied by the caller. The nominal housing book supplies nominal CAD.
/// Unpaid interest stays in the debt; there are no modeled late fees or debt
/// discharge. Cash offered above payoff remains with the borrower.
#[derive(Debug, Clone, Copy, PartialEq)]
#[must_use]
pub struct PaymentReceipt {
    pub opening_balance: f64,
    pub interest: f64,
    pub cash_paid: f64,
    pub closing_balance: f64,
}

pub fn settle_payment(balance: f64, monthly_rate: f64, cash_available: f64) -> PaymentReceipt {
    assert!(balance.is_finite() && balance >= 0.0);
    assert!(monthly_rate.is_finite() && monthly_rate > -1.0);
    assert!(cash_available.is_finite() && cash_available >= 0.0);
    let interest = balance * monthly_rate;
    let owed = balance + interest;
    let cash_paid = cash_available.min(owed);
    PaymentReceipt {
        opening_balance: balance,
        interest,
        cash_paid,
        closing_balance: (owed - cash_paid).max(0.0),
    }
}

/// Live loan state advances ONLY from funded payments. Renewal re-amortizes
/// the actual outstanding balance over the remaining contractual period.
#[derive(Debug, Clone, PartialEq)]
pub struct MortgageLedger {
    contract: Mortgage,
    balance: f64,
    monthly_rate: f64,
    payment: f64,
    elapsed: u32,
}
impl MortgageLedger {
    pub fn new(contract: Mortgage, annual_rate: f64) -> Self {
        let mut ledger = Self {
            balance: contract.principal.to_f64_lossy(),
            contract,
            monthly_rate: 0.0,
            payment: 0.0,
            elapsed: 0,
        };
        ledger.renew(annual_rate);
        ledger
    }
    pub fn balance(&self) -> f64 {
        self.balance
    }
    pub fn renewal_due(&self) -> bool {
        self.elapsed > 0
            && self.elapsed < self.contract.amortization_months
            && self.elapsed % self.contract.term_months == 0
    }
    pub fn payment_due(&self) -> f64 {
        let payoff = self.balance * (1.0 + self.monthly_rate);
        if self.elapsed >= self.contract.amortization_months {
            payoff // an unpaid balance at maturity is due, never erased
        } else {
            self.payment.min(payoff)
        }
    }
    pub fn renew(&mut self, annual_rate: f64) {
        let monthly = self.contract.convention.monthly_rate(annual_rate);
        assert!(
            monthly.is_finite() && monthly > -1.0,
            "invalid mortgage rate"
        );
        self.monthly_rate = monthly;
        self.payment = level_payment(
            self.balance,
            monthly,
            self.contract
                .amortization_months
                .saturating_sub(self.elapsed),
        );
    }
    /// Apply sale proceeds or an extra principal payment at the current date.
    /// This is not another month and cannot accrue interest a second time.
    pub fn repay_principal(&mut self, cash_available: f64) -> f64 {
        assert!(cash_available.is_finite() && cash_available >= 0.0);
        let paid = cash_available.min(self.balance);
        self.balance -= paid;
        paid
    }

    /// The caller already allocated this much cash to the debt. The receipt
    /// determines the exact debit, so paying off never destroys excess cash.
    pub fn settle(&mut self, cash_available: f64) -> PaymentReceipt {
        let receipt = settle_payment(self.balance, self.monthly_rate, cash_available);
        self.balance = receipt.closing_balance;
        self.elapsed = self
            .elapsed
            .checked_add(1)
            .expect("mortgage horizon overflow");
        receipt
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
#[must_use]
pub struct SaleReceipt {
    pub selling_cost: f64,
    pub loan_repaid: f64,
    pub cash_to_owner: f64,
    /// A sale does not forgive the remaining loan. The caller must fund this
    /// amount separately or preserve it as a liability.
    pub shortfall: f64,
}

pub fn settle_sale(value: f64, selling_fraction: f64, loan_balance: f64) -> SaleReceipt {
    assert!(value.is_finite() && value >= 0.0);
    assert!(selling_fraction.is_finite() && (0.0..=1.0).contains(&selling_fraction));
    assert!(loan_balance.is_finite() && loan_balance >= 0.0);
    let selling_cost = value * selling_fraction;
    let net = value - selling_cost;
    let loan_repaid = net.min(loan_balance);
    SaleReceipt {
        selling_cost,
        loan_repaid,
        cash_to_owner: net - loan_repaid,
        shortfall: loan_balance - loan_repaid,
    }
}

/// Home and financing ledger. A sale removes the asset; any unfunded payoff
/// remains on the loan rather than disappearing with the home. The simulator
/// must fund returned payment receipts and convert their common price/currency
/// frame only at its cash boundary.
#[derive(Debug, Clone, PartialEq)]
pub struct HousingLedger {
    value: f64,
    owned: bool,
    mortgage: MortgageLedger,
}
impl HousingLedger {
    pub fn purchased(value: f64, mortgage: MortgageLedger, down_payment_paid: f64) -> Self {
        assert!(value.is_finite() && value >= 0.0);
        assert!(down_payment_paid.is_finite() && down_payment_paid >= 0.0);
        assert!(
            (value - mortgage.balance() - down_payment_paid).abs() < 0.01,
            "a home requires its actual funded down payment"
        );
        Self {
            value,
            owned: true,
            mortgage,
        }
    }
    pub fn value(&self) -> f64 {
        self.value
    }
    pub fn is_owned(&self) -> bool {
        self.owned
    }
    pub fn debt(&self) -> f64 {
        self.mortgage.balance()
    }
    pub fn payment_due(&self) -> f64 {
        self.mortgage.payment_due()
    }
    pub fn renewal_due(&self) -> bool {
        self.mortgage.renewal_due()
    }
    pub fn renew(&mut self, rate: f64) {
        self.mortgage.renew(rate);
    }
    pub fn mark(&mut self, return_fraction: f64) {
        assert!(return_fraction.is_finite() && return_fraction >= -1.0);
        if self.owned {
            self.value *= 1.0 + return_fraction;
        }
    }
    /// A transaction at this month's boundary first owes the interest accrued
    /// since the last boundary. Quote the scheduled payment before calling this,
    /// then apply either that cash or a sale payoff with `repay_principal`.
    pub fn accrue_month(&mut self) -> PaymentReceipt {
        self.mortgage.settle(0.)
    }
    pub fn repay_principal(&mut self, paid: f64) -> f64 {
        self.mortgage.repay_principal(paid)
    }
    pub fn sell(&mut self, selling_fraction: f64) -> SaleReceipt {
        assert!(self.owned, "a home cannot be sold twice");
        let receipt = settle_sale(self.value, selling_fraction, self.debt());
        self.mortgage.repay_principal(receipt.loan_repaid);
        self.value = 0.0;
        self.owned = false;
        receipt
    }
}

/// A fixed/variable-rate amortizing mortgage (ADR 0074 Decision 3) — the pure
/// amortization core. The realized per-term rate is supplied to
/// [`Mortgage::schedule`]; this struct carries only the contractual shape.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(try_from = "archive::Contract")]
pub struct Mortgage {
    principal: Currency<CAD>,
    amortization_months: u32,
    /// Renewal term in months (Canadian fixed terms are typically 60 = 5 years).
    /// The coupon is fixed within a term and re-strikes from the rate sampler at
    /// each renewal (ADR 0074 Decision 3).
    term_months: u32,
    convention: RateConvention,
    /// Origination date — the schedule's month-0 anchor (consumed by the
    /// net-worth projection in a later inc3 step).
    origination: Date,
}

impl Mortgage {
    /// Construct a mortgage. `amortization_months` and `term_months` must be
    /// positive; a non-positive `principal` yields an all-zero schedule (a
    /// degenerate, fully-funded purchase — no loan).
    pub fn new(
        principal: Currency<CAD>,
        amortization_months: u32,
        term_months: u32,
        convention: RateConvention,
        origination: Date,
    ) -> Self {
        assert!(
            amortization_months > 0,
            "amortization period must be positive"
        );
        assert!(term_months > 0, "renewal term must be positive");
        Self {
            principal,
            amortization_months,
            term_months,
            convention,
            origination,
        }
    }

    /// The origination CAD principal.
    pub fn principal(&self) -> Currency<CAD> {
        self.principal
    }

    /// Re-express the origination principal without changing loan terms. This
    /// is for pricing a new contract, never for indexing an existing loan.
    pub fn with_principal(mut self, principal: Currency<CAD>) -> Self {
        self.principal = principal;
        self
    }

    /// The amortization period in months.
    pub fn amortization_months(&self) -> u32 {
        self.amortization_months
    }

    /// The renewal term in months.
    pub fn term_months(&self) -> u32 {
        self.term_months
    }

    /// The origination date (schedule month-0 anchor).
    pub fn origination(&self) -> Date {
        self.origination
    }

    /// Build the realized amortization schedule given the nominal ANNUAL rate for
    /// each term: `term_rates[0]` is the origination rate, `term_rates[k]` the
    /// rate locked at renewal `k`. At each term boundary the outstanding balance
    /// is **re-amortized over the remaining amortization period** at the new rate
    /// — so the payment re-strikes (sequence risk) while the loan still pays off
    /// by the original amortization end.
    ///
    /// Fewer rates than [`Self::term_count`] reuses the LAST supplied rate for the
    /// remaining terms (a total function — a short rate vector never panics); an
    /// empty `term_rates` treats every term as zero-rate.
    pub fn schedule(&self, term_rates: &[f64]) -> MortgageSchedule {
        let amort = self.amortization_months;
        let mut payments: Vec<Currency<CAD>> = Vec::with_capacity(amort as usize);
        let mut balances: Vec<Currency<CAD>> = Vec::with_capacity(amort as usize + 1);

        let mut balance = self.principal.to_f64_lossy().max(0.0);
        balances.push(cad(balance));

        let mut remaining = amort;
        let mut term_idx = 0usize;
        while remaining > 0 {
            let annual = term_rates
                .get(term_idx)
                .copied()
                .or_else(|| term_rates.last().copied())
                .unwrap_or(0.0);
            let i = self.convention.monthly_rate(annual);
            // Re-amortize over the FULL remaining amortization (not just this
            // term) — the Canadian renewal: same payoff horizon, new rate.
            let payment = level_payment(balance, i, remaining);
            let months_this_term = self.term_months.min(remaining);
            for _ in 0..months_this_term {
                // B_{k+1} = B_k·(1+i) − M.
                balance = settle_payment(balance, i, payment).closing_balance;
                payments.push(cad(payment));
                // Clamp f64 dust at the final payment so the loan closes at 0.
                let shown = if balance.abs() < 1e-6 { 0.0 } else { balance };
                balances.push(cad(shown.max(0.0)));
                remaining -= 1;
            }
            term_idx += 1;
        }

        MortgageSchedule { payments, balances }
    }
}

/// The realized monthly amortization path. `balances[m]` is the outstanding CAD
/// principal at the START of month offset `m` (before month `m`'s payment), so
/// `balances[0]` is the origination principal and the final entry is ≈ 0;
/// `payments[m]` is the CAD payment due in month `m`. `balances.len() ==
/// payments.len() + 1`.
#[derive(Debug, Clone, PartialEq)]
pub struct MortgageSchedule {
    payments: Vec<Currency<CAD>>,
    balances: Vec<Currency<CAD>>,
}

impl MortgageSchedule {
    /// The amortization length in months (number of scheduled payments).
    pub fn len_months(&self) -> u32 {
        self.payments.len() as u32
    }
}

/// f64 → `Currency<CAD>`, mirroring the annuity policy's `from_f64_retain` idiom
/// (`Decimal::ZERO` on a non-finite value rather than a panic).
fn cad(x: f64) -> Currency<CAD> {
    Currency::<CAD>::new(Decimal::from_f64_retain(x).unwrap_or(Decimal::ZERO))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(year: i32, month: u32) -> Date {
        Date::from_ymd(year, month, 1).unwrap()
    }

    fn p(amount: i64) -> Currency<CAD> {
        Currency::<CAD>::new(Decimal::from(amount))
    }

    #[test]
    fn missed_payments_and_maturity_do_not_forgive_debt() {
        let contract = Mortgage::new(p(1200), 2, 1, RateConvention::Monthly, d(2026, 1));
        let mut ledger = MortgageLedger::new(contract, 0.12);
        let first = ledger.settle(0.0);
        assert_eq!(first.interest, 12.0);
        assert_eq!(first.closing_balance, 1212.0);
        ledger.renew(0.12);
        let second = ledger.settle(100.0);
        assert!((second.closing_balance - 1124.12).abs() < 1e-8);
        assert!(ledger.payment_due() > ledger.balance());
        let third = ledger.settle(10_000.0);
        assert_eq!(third.closing_balance, 0.0);
        assert!(third.cash_paid < 10_000.0);
        assert_eq!(ledger.payment_due(), 0.0);
    }

    #[test]
    fn canadian_semiannual_monthly_rate_is_below_simple_monthly() {
        // 5% nominal: semi-annual compounding gives a slightly LOWER effective
        // monthly rate than naive r/12 (compounding frequency < 12).
        let semi = RateConvention::CanadianFixed.monthly_rate(0.05);
        let monthly = RateConvention::Monthly.monthly_rate(0.05);
        assert!(semi < monthly, "semi {semi} should be < monthly {monthly}");
        // (1 + 0.025)^(1/6) − 1 ≈ 0.0041239.
        assert!(
            (semi - 0.004123_9).abs() < 1e-6,
            "semi monthly rate = {semi}"
        );
        // Both agree at zero.
        assert_eq!(RateConvention::CanadianFixed.monthly_rate(0.0), 0.0);
        assert_eq!(RateConvention::Monthly.monthly_rate(0.0), 0.0);
    }

    #[test]
    fn level_payment_matches_textbook_value() {
        // $500k over 25y (300mo) at i = 0.005/mo: M = B·i/(1−(1+i)^−n).
        // = 500000·0.005 / (1 − 1.005^−300) = 2500 / 0.77624… ≈ 3221.51.
        let m = level_payment(500_000.0, 0.005, 300);
        assert!((m - 3221.51).abs() < 0.5, "payment = {m}");
    }

    #[test]
    fn zero_rate_payment_is_straight_line() {
        // No interest ⇒ payment is principal / n exactly.
        assert!((level_payment(360_000.0, 0.0, 360) - 1000.0).abs() < 1e-9);
    }
}

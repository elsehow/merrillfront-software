//! `CashflowEvent` family per arch doc §622–648.
//!
//! Three orthogonal axes:
//!
//! - **Direction:** income or expense.
//! - **Cadence:** observed (already happened), planned (single future
//!   occurrence), or recurring stream.
//! - **Lifecycle (recurring only):** `Started`, `Modified`, `Stopped`.
//!
//! Ten variants total. `RecurringIncomeStarted`/`RecurringExpenseStarted`
//! carry the stream's facets; `Modified`/`Stopped` reference the stream
//! by `RecurringId`. Facets are not present on `Modified`/`Stopped`
//! because the stream's facets don't change mid-flight — only the amount
//! and end date can change.

use crate::condition::Condition;
use crate::facet::FacetBag;
use domain::currency::{CAD, Currency, USD};
use domain::id::{MemberId, RecurringId};
use domain::time::Date;
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;
use std::collections::BTreeMap;

/// Tax-year income already reflected in opening wealth. Both native return
/// amounts are recorded explicitly so a future FX draw cannot retranslate the
/// past. This is a tax fact/assumption, never a spendable cash receipt.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OpeningTaxIncome {
    pub member: MemberId,
    pub usd: Currency<USD>,
    pub cad: Currency<CAD>,
    pub facets: FacetBag,
}

/// Fraction of the opening calendar month still ahead, including `as_of`.
/// Recurring cashflows use this accrual convention; known one-shots keep their
/// actual dates. A first-of-month opening is exactly one full month.
pub fn remaining_month_fraction(as_of: Date) -> f64 {
    let first = Date::from_ymd(as_of.year(), as_of.month(), 1).unwrap();
    let next = if as_of.month() == 12 {
        Date::from_ymd(as_of.year() + 1, 1, 1).unwrap()
    } else {
        Date::from_ymd(as_of.year(), as_of.month() + 1, 1).unwrap()
    };
    as_of.days_until(&next) as f64 / first.days_until(&next) as f64
}

/// Jurisdiction a tax payment settles against. Mirrors
/// `tax::annual::Jurisdiction` but lives here so the `cashflow` crate
/// (which does not depend on `tax`) can carry it on the `TaxPaid` event
/// payload. The variant set is intentionally identical; the
/// `tax-optimize` settlement step maps `tax::annual::Jurisdiction` →
/// this at the event-emission boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TaxJurisdiction {
    Us,
    Ca,
    Bc,
}

/// A tax year, expressed as the calendar year the return covers. Mirrors
/// `tax::annual::TaxYear`; carried here so `TaxPaid` stays a typed event
/// without `cashflow` depending on `tax`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TaxYear(pub i32);

/// Recurring stream cadence. Phase 2a is monthly-only — upstream TPAW
/// emits monthly streams and the projection's `to_monthly_amount` is
/// trivial. Other periods (Weekly, Quarterly, Annual, …) will land when a
/// consumer needs them; the conversion-rate question is then real.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Period {
    Monthly,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum RecurringChange {
    /// Absolute reset to a new amount.
    AmountSet(Currency<USD>),
    /// Multiplicative bump from current. e.g., 0.03 = +3%.
    PercentIncrease(f64),
    /// Additive bump to current.
    AmountIncrease(Currency<USD>),
    /// A planned multiplicative baseline change (factor, not percentage).
    /// Unlike a negative PercentIncrease, a pay cut is not disability onset.
    ScheduledScale(f64),
}

/// Why a recurring stream stopped. Phase 2a constructed only `UserDirected`;
/// `EmploymentEnded` lands with the unemployment sampler (bead `nvf`), which
/// stops a member's salary stream on a stochastic, market-conditioned
/// separation. Richer reasons (retirement, death, annuity-matured) will land
/// alongside the samplers that actually emit those stop events.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum StopReason {
    UserDirected,
    /// Income stream stopped because the member's employment/contract ended
    /// (a job-loss separation). Emitted by the `UnemploymentSampler`; carries
    /// no behavioral difference from `UserDirected` for `schedule_from_log`
    /// (both truncate the stream at `at`), but records the cause for audit and
    /// downstream consumers that distinguish a planned stop from a hazard.
    EmploymentEnded,
    /// A disability-insurance benefit stream stopped because the insured
    /// RECOVERED from the disability (the loss cleared on-schedule), or the
    /// benefit otherwise reached its contractual end (benefit-end age / death /
    /// lapse while on claim). Emitted by the `DisabilityInsurancePolicy` via
    /// `Action::StopCashflowStream` (mlmh / ADR 0095): the forward benefit
    /// stream registered at on-claim onset is truncated on the actual recovery
    /// turn. No behavioral difference from `UserDirected` for `schedule_from_log`
    /// (both truncate at `at`), but records the cause for audit — a typed
    /// "ended on recovery", not a $0 amount-set (ADR 0095 §"Why a stop verb").
    RecoveredFromDisability,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CashflowEvent {
    IncomeObserved {
        id: SmolStr,
        category: SmolStr,
        member: MemberId,
        amount: Currency<USD>,
        at: Date,
        facets: FacetBag,
    },
    ExpenseObserved {
        id: SmolStr,
        category: SmolStr,
        payer: MemberId,
        amount: Currency<USD>,
        at: Date,
        facets: FacetBag,
    },
    IncomePlanned {
        id: SmolStr,
        category: SmolStr,
        member: MemberId,
        amount: Currency<USD>,
        planned_for: Date,
        facets: FacetBag,
    },
    ExpensePlanned {
        id: SmolStr,
        category: SmolStr,
        payer: MemberId,
        amount: Currency<USD>,
        planned_for: Date,
        facets: FacetBag,
    },
    RecurringIncomeStarted {
        id: RecurringId,
        category: SmolStr,
        member: MemberId,
        amount_per_period: Currency<USD>,
        period: Period,
        start: Date,
        end: Option<Date>,
        facets: FacetBag,
    },
    RecurringIncomeModified {
        id: RecurringId,
        change: RecurringChange,
        at: Date,
    },
    RecurringIncomeStopped {
        id: RecurringId,
        at: Date,
        reason: StopReason,
    },
    RecurringExpenseStarted {
        id: RecurringId,
        category: SmolStr,
        payer: MemberId,
        amount_per_period: Currency<USD>,
        period: Period,
        start: Date,
        end: Option<Date>,
        facets: FacetBag,
        /// The aliveness precondition for this expense (tmkt, interim slice
        /// of ADR 0048). `MemberAlive(payer)` = a personal expense that dies
        /// with the payer (the pre-tmkt implicit semantics);
        /// `AnyMemberAlive(adults)` = a shared household expense that
        /// continues until the LAST listed member dies (survivor-phase
        /// consumption). The projection's death-truncation is driven by this
        /// condition, not by `payer`; `payer` remains the routing/attribution
        /// member. Income streams stay implicitly `MemberAlive(member)` —
        /// earned income always dies with the earner.
        condition: Condition,
    },
    RecurringExpenseModified {
        id: RecurringId,
        change: RecurringChange,
        at: Date,
    },
    RecurringExpenseStopped {
        id: RecurringId,
        at: Date,
        reason: StopReason,
    },
    /// A disability-insurance policy held by `member`, as a CONFIGURED
    /// per-owner product (merrillfront-izio / ADR 0070). Emitted once at
    /// plan-compile time from the `household.yaml` `disability_insurance:`
    /// block; carries the vendored product terms the
    /// `DisabilityInsurancePolicy` strategy component reads at construction
    /// (the premium is no longer derived — ADR 0070 supersedes the b4su
    /// pricing).
    ///
    /// **Not a cashflow.** Like [`TaxPaid`](CashflowEvent::TaxPaid), this is an
    /// administrative record carried on the `CashflowEvent` family (the DI
    /// component already reads this family via the codec); it moves no money.
    /// It GOVERNS the premium (`Out`, essential) + benefit (`In`) streams the
    /// component registers per-turn at runtime, but is itself inert in every
    /// cashflow projection (`CashflowState::fold`, `schedule_from_log`,
    /// `TaxReturnProjection` all ignore it) — only the DI build decodes it.
    /// `monthly_premium` / `monthly_benefit` are the policy's NATIVE-currency
    /// amounts (per `currency`); the component tags its registrations with
    /// `currency` and the read-time FX converts (pjhu / ADR 0054).
    DisabilityInsuranceConfigured {
        member: MemberId,
        /// The configured monthly premium (the vendored price). `0` ⇒
        /// employer-paid (e.g. group LTD) — no household premium.
        monthly_premium: Currency<USD>,
        /// The configured monthly benefit (the vendored coverage amount).
        monthly_benefit: Currency<USD>,
        /// Elimination period in months (benefit starts after this many months
        /// disabled).
        elimination_months: u32,
        /// Benefit + premium stop at this age.
        benefit_to_age: u32,
        /// Own-occ + residual rider on. Drives the residual-rider benefit
        /// mechanic (partial loss WITH rider pays ∝ loss; WITHOUT pays nothing).
        own_occ: bool,
        /// Whether the benefit is taxable income (employer-paid group LTD,
        /// ITA 6(1)(f)) vs tax-free (self-paid individual own-occ IDI).
        benefit_taxable: bool,
        /// Native denomination of the premium/benefit amounts. Tags the
        /// component's registrations; the
        /// read-time CAD→USD conversion does the FX.
        currency: crate::facet::CurrencyFacet,
    },
    /// A buyable home derived from a `housing_needs` phase spec (ADR 0074 v4
    /// inc4) — the BUY-side analogue of
    /// [`DisabilityInsuranceConfigured`](CashflowEvent::DisabilityInsuranceConfigured).
    /// Emitted once per (phase × quality tier) at plan-compile time: the
    /// plan-loader resolves the spec through `home-cost` (price + comparable-unit
    /// market rent) and the data-anchored carrying / financing assumptions, and
    /// stamps the fully-derived `HomePurchase` parameters here so the `strategy`
    /// crate — which cannot depend on `home-cost` — reads them via the codec,
    /// exactly as `di_policies_from_log` reads DI.
    ///
    /// **Not a cashflow.** Like [`DisabilityInsuranceConfigured`] /
    /// [`TaxPaid`](CashflowEvent::TaxPaid) this is an administrative record; it
    /// moves no money and is inert in every projection. It is a CATALOGUE entry:
    /// a buy arm is engaged only when the housing composition's tenure×tier
    /// SELECTION names this `(phase, tier)`. An unselected entry — and the
    /// all-rent arm, which selects none — is byte-identical to wearing no housing
    /// overlay (the `fraction == 0` discipline from the annuity/DI overlays).
    /// `price` / `imputed_rent_monthly` / `carrying_cost_monthly` are NATIVE CAD
    /// magnitudes; the housing component tags its registrations `Cad` and the
    /// read-time FX converts (the inc3 denomination convention).
    HousingPurchaseConfigured {
        /// The `housing_needs` phase this home serves (selection key).
        phase: SmolStr,
        /// Ladder rung (ADR 0117): 1-based position of the `buy` flex tier
        /// this entry derives from, in YAML order — the third selection-key
        /// dimension alongside `(phase, tier)`. Rungs are a SCENARIO axis
        /// (the affordable rung is read off per-rung scenario results),
        /// never an in-sim choice policy and never a goal row.
        #[serde(default = "default_rung")]
        rung: u8,
        /// Quality tier — the niceness-percentile axis (ADR 0074 Dec 4): the
        /// schedule's floor percentile vs a higher upgrade percentile of the
        /// SAME spec. An enumeration axis, never a goal row.
        tier: HousingTier,
        /// The niceness percentile this `(phase, tier)` resolved at — audit /
        /// provenance for the derived dollars.
        niceness_percentile: u16,
        /// Buyable but NOT rentable (`home-cost` `NoRentAnchor`; ADR 0074
        /// Dec 1) — the World-B signal threaded for the buy-vs-rent verdict. The
        /// home still buys; the all-rent counterpart cannot rent this phase.
        world_b: bool,
        /// Months from the path start (evaluation date) to purchase = the phase
        /// start.
        purchase_month_offset: u32,
        /// Months from the path start to the SALE of this home (ADR 0074 inc5):
        /// `Some(next phase's start)` for a non-terminal owned phase — the home
        /// is held for its phase and sold at the downsize — and `None` for the
        /// terminal phase (held to death: PRE + §1014 step-up, no sale tax).
        /// The loader derives it from the schedule; `None` reproduces inc4
        /// buy-and-hold byte-identically.
        #[serde(default)]
        sale_month_offset: Option<u32>,
        /// Sale-side round-trip transaction-cost fraction (realtor + legal on
        /// disposition, ~0.05) — the disposition analogue of
        /// `transaction_cost_fraction` (BC PTT at purchase). Charged at the sale.
        #[serde(default)]
        selling_cost_fraction: f64,
        /// `home-cost` t=0 price.
        price: Currency<CAD>,
        /// `home-cost` comparable-unit market rent — the `ImputedRentDividend`
        /// amount and the universal-rent offset (ADR 0074 Dec 2).
        imputed_rent_monthly: Currency<CAD>,
        /// Data-anchored carrying cost (property tax + maintenance + insurance +
        /// strata) per month.
        carrying_cost_monthly: Currency<CAD>,
        /// Down-payment fraction in `(0, 1]`; the financed remainder is the
        /// mortgage principal.
        down_payment_fraction: f64,
        /// Mortgage amortization (months).
        amortization_months: u32,
        /// Renewal term (months) — Canadian fixed, semi-annual compounding
        /// (ADR 0074 Dec 3). The payment re-strikes at each term from the
        /// sampled rate.
        term_months: u32,
        /// Annual rate spread over the sampled government rate (empirical,
        /// ADR 0074 Dec 3).
        rate_spread_annual: f64,
        /// Round-trip transaction-cost fraction (BC PTT + legal + closing).
        transaction_cost_fraction: f64,
        /// ADR 0074 Stage B: a flexible-START purchase window `(start_offset,
        /// end_offset)` in months from the evaluation date, set ONLY on the `Floor`
        /// entry of a phase carrying a `flex_tiers` `buy` rung. `Some` ⇒ this home
        /// AUTO-ENGAGES when configured and fires at
        /// the earliest affordable month in the window. `None` (every pre-Stage-B
        /// entry + the Upgrade tier) ⇒ a fixed-timing arm selected explicitly —
        /// byte-identical, `#[serde(default)]`.
        #[serde(default)]
        flex_buy_window: Option<(u32, u32)>,
    },
    /// Tax owed for a tax year, settled against household wealth
    /// (merrillfront-klt / ADR 0042). Emitted by the `tax-optimize`
    /// tax-settlement step at a tax-year boundary, after the treaty FTC is
    /// applied; `amount` is the post-FTC dollars actually paid to
    /// `jurisdiction` for `year`.
    ///
    /// **Not income, not a deductible expense.** A `TaxPaid` is the
    /// settlement of a liability the tax engine already computed from the
    /// year's income/realization events — re-folding it as either income
    /// or expense would double-count. `TaxReturnProjection` therefore
    /// ignores this variant (it moves no taxable line item), and
    /// `schedule_from_log` ignores it (it is the realization of the tax
    /// liability, not a planning cashflow). The wealth debit is carried by
    /// a separate cash withdrawal; this event is the durable record of the
    /// payment.
    TaxPaid {
        jurisdiction: TaxJurisdiction,
        year: TaxYear,
        amount: Currency<USD>,
        paid_at: Date,
    },
    /// Opening tax-year ledger plus the forward cashflow cutoff. Income and
    /// payments here are already included in the account valuation. Payments
    /// include income-tax withholding/installments and mandatory payroll
    /// contributions represented in the engine's total liability.
    TaxYearOpening {
        as_of: Date,
        income: Vec<OpeningTaxIncome>,
        tax_paid_usd: Currency<USD>,
        tax_paid_cad: BTreeMap<MemberId, Currency<CAD>>,
        provenance: SmolStr,
    },
    /// Cash actually credited by a nominal settlement refund, in real USD at
    /// `refunded_at`. Paired with a source valuation by the accounting codec.
    /// This records an already-applied credit; it is neither new scheduled
    /// income nor a taxable receipt. The household withholding model does not
    /// attribute combined overpayments to a particular government.
    TaxRefunded {
        year: TaxYear,
        amount: Currency<USD>,
        refunded_at: Date,
    },
}

/// The default ladder rung for a
/// [`HousingPurchaseConfigured`](CashflowEvent::HousingPurchaseConfigured)
/// entry — rung 1, the sole rung of a single-buy phase (ADR 0117).
fn default_rung() -> u8 {
    1
}

/// The quality tier of a [`HousingPurchaseConfigured`](CashflowEvent::HousingPurchaseConfigured)
/// catalogue entry — the niceness-percentile enumeration axis (ADR 0074 Dec 4).
/// `Floor` is the `housing_needs` schedule's stated percentile; `Upgrade` is a
/// higher percentile of the SAME spec (the old `family_home` vs `family_home_luxe`
/// pair collapsed to one spec at two percentiles). The tier a buy arm targets is
/// chosen by the housing composition's selection — it is never a leximin goal row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HousingTier {
    Floor,
    Upgrade,
}

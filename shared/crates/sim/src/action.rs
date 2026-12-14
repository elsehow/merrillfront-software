//! `Action` — typed decision emitted by a `Strategy`; payload of a
//! materialized event envelope.
//!
//! Per [ADR 0002](../../../docs/architecture/decisions/0002-sampler-strategy-per-turn-unbundle-tpaw.md),
//! strategies return `Vec<Action>` from `act()`. The `MCRunner` calls
//! `materialize(action, t, actor)` on each emitted Action to wrap it in
//! an `EventEnvelope` with the strategy's `Actor::System(Strategy(...))`
//! provenance, then appends to the path log.
//!
//! **Open enum.** New `Action` variants are added as new decision domains
//! arrive; never edit existing variants in place when production data
//! lives on disk. Greenfield discipline applies to the current rewrite:
//! `Action` envelopes are runtime-only, so when a variant's shape changes
//! we bump `SCHEMA_VERSION` and audit every construction site in lockstep
//! (no frozen shadow struct, no upcaster). See
//! `docs/conventions/codec-and-schema-evolution.md`.
//!
//! Phase 1d.6 adds `Allocation` alongside `Withdrawal`. v2.0.0 adds
//! `Trade(TradeDecision)` for per-account / per-lot buy & sell decisions
//! consumed by the multi-account portfolio runtime + tax engine. Further
//! variants (`Tax`, `Rebalance`, `Insurance`) land when their consumers
//! earn them.
//!
//! v1.3.2 adds `AllocationByWeights(AllocationWeights)`: per-`Symbol`
//! fractional weights for strategies (Deguest) that need to address
//! distinct asset classes the binary `AllocationDecision` cannot encode
//! (e.g. STOCKS-vs-SYNTH_TIPS instead of stocks-vs-non-stocks). It is an
//! addition, not a replacement — TPAW/SPAW continue to emit
//! `AllocationDecision`.
//!
//! **`Eq` dropped:** `AllocationDecision.stock_fraction` is `f32`, which is
//! not `Eq`. Consumers compare via `PartialEq`.

use cashflow::{Condition, StopReason, TaxJurisdiction, TaxYear};
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, LotId, MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::Date;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A single per-jurisdiction tax obligation settled by an
/// [`Action::ExogenousDebit`]. The debit dollars live on the action's
/// `per_account_attribution` as a proposed funding estimate. The obligation is
/// assessed once; the runner emits [`cashflow::CashflowEvent::TaxPaid`] only for
/// actual funded amounts and carries the remainder as a liability.
/// `amount` is in real USD at the payment stage. The unpaid ledger preserves
/// its nominal principal and re-expresses it at each later payment stage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaxObligation {
    pub jurisdiction: TaxJurisdiction,
    pub year: TaxYear,
    pub amount: Currency<USD>,
}

/// A fixed nominal USD liability carried from assessment to payment. Native
/// currency CA liability/FX risk is not represented by this USD contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NominalTaxObligation {
    pub jurisdiction: TaxJurisdiction,
    pub year: TaxYear,
    pub amount_nominal_usd: Currency<USD>,
}

impl NominalTaxObligation {
    pub fn at_payment_valuation(
        &self,
        valuation: cashflow::accounting::AccountingValuation,
    ) -> TaxObligation {
        TaxObligation {
            jurisdiction: self.jurisdiction,
            year: self.year,
            amount: Currency::new(self.amount_nominal_usd.amount() / valuation.usd_price_level()),
        }
    }
}

/// Why an [`Action::ExogenousDebit`] is taking money out of the portfolio.
/// `Tax` and `InsurancePremium` are the wired kinds; penalties / forced RMDs
/// are future kinds and slot in here without a new `Action` variant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExogenousDebitKind {
    Tax {
        payments: Vec<TaxObligation>,
    },
    /// A recurring life-insurance premium (zrxu, ADR 0058). A fixed external
    /// charge — economically like tax (ADR 0051 §2 L3), so it is applied
    /// post-fold and the strategy's frictionless wealth math never sees it.
    /// Unlike [`ExogenousDebitKind::Tax`] it emits **no** `CashflowEvent::TaxPaid`
    /// (it is not a tax payment); the `coverage` it funds is recorded for audit.
    /// The attribution names the account the policy picked. What that account
    /// cannot pay comes from the others the funding policy lets pay, and what
    /// none can is reported (`PortfolioState::unpaid_premiums_usd`).
    InsurancePremium {
        coverage: Currency<USD>,
    },
    /// A whole-life cash-value drawdown (7iky measurement spike). Emitted by the
    /// permanent-life overlay (`cash_value: true`) when the level premium no
    /// longer covers the rising cost-of-insurance (`net < 0`, so the CV is drawn
    /// to self-fund the term cost), and to absorb the residual CV at the
    /// insured's death (drained to zero — the beneficiary gets the face, never
    /// face + CV). A **pure dollar movement on the CV account** — like
    /// `InsurancePremium` it realizes NO capital gain and emits NO
    /// `CashflowEvent::TaxPaid`. A DEDICATED kind (not a reused `InsurancePremium`)
    /// so a per-kind log audit never miscounts CV drawdown as a premium paid.
    CashValueDraw,
    /// Nominal obligations are converted at the book's actual payment stage,
    /// then use the same payment, realization and arrears implementation.
    /// Attribution is only a proposed account preference, as for Tax.
    NominalTax {
        payments: Vec<NominalTaxObligation>,
    },
}

/// Why an [`Action::ExogenousCredit`] is putting money into the portfolio.
/// `InsuranceProceeds` is the only kind today — the death-benefit windfall at
/// the insured member's death (zrxu, ADR 0058). The inflow mirror of
/// [`ExogenousDebitKind`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExogenousCreditKind {
    /// A life-insurance death benefit paid at the insured's `MemberDeceased`
    /// turn (zrxu, ADR 0058). Tax-free in CA → a pure dollar inflow with no
    /// realization / no embedded gain; applied post-fold at ADR 0051 step 5,
    /// **before** the tax debit on the last-death turn (ADR 0051 §4).
    InsuranceProceeds,
    /// A whole-life cash-value accretion (7iky measurement spike). Emitted by
    /// the permanent-life overlay (`cash_value: true`) each in-force month while
    /// the insured is alive, crediting the CV account by `net = savings +
    /// interest` (the level premium less the cost-of-insurance, plus credited
    /// interest on the live CV balance) when `net >= 0`. A pure tax-deferred
    /// dollar inflow with no embedded gain — like `InsuranceProceeds` it is
    /// applied as a scalar movement with no realization. A DEDICATED kind (not a
    /// reused `InsuranceProceeds`) so a per-kind log audit never miscounts the
    /// monthly CV accretion as a death benefit.
    CashValueAccretion,
    /// Net cash proceeds from a lifetime principal-residence SALE (ADR 0074
    /// inc5): `home value − selling cost − mortgage balance`, FX-converted to
    /// USD. The freed home equity returns to the portfolio as WEALTH (corpus) —
    /// a pure dollar inflow with no lot realization (the §121 gain is a separate
    /// tax line), drawn down by the normal withdrawal rule rather than treated as
    /// that-year income. A dedicated kind so a per-kind audit never miscounts the
    /// downsize proceeds as a death benefit.
    HomeSaleProceeds,
    /// Refund of opening-year tax prepayments in excess of the final liability.
    /// Pure return of cash already paid, not taxable income.
    TaxRefund { year: cashflow::event::TaxYear },
    /// Attribution amounts are reductions in this year's combined nominal-USD
    /// tax contract. Cancel outstanding principal first; only the excess is
    /// refunded, converted at the actual credit stage. Ordinary overpayments
    /// have no matching arrears and therefore return the entire amount.
    NominalTaxRefund { year: cashflow::event::TaxYear },
}

/// The ledger side a [`CashflowStreamRegistration`] writes — the direction
/// generalization (b4su, ADR 0057 amendment). `In` synthesizes a
/// `RecurringIncomeStarted` (the annuity payout, the disability-insurance
/// benefit); `Out` synthesizes a `RecurringExpenseStarted` (the
/// disability-insurance premium). One enum so the single L1 registration seam
/// writes either side of the cashflow ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CashflowDirection {
    /// An inflow — synthesized as `CashflowEvent::RecurringIncomeStarted`,
    /// reaching the score through `net_income_at_mfn` (ADR 0055).
    In,
    /// An outflow — synthesized as `CashflowEvent::RecurringExpenseStarted`.
    /// When `essential` is set, it carries `CategoryFacet::Essential` and so
    /// raises the scorer's per-month essential target (essential-CVaR).
    Out,
}

/// A one-time registration of a member-survivorship-gated cashflow stream
/// (income OR essential expense) that begins at a purchase month `t*` — the
/// payload of [`Action::RegisterCashflowStream`].
///
/// **Why an Action and not a direct cashflow write (ADR 0057).** A path-
/// dependent L1 stream (the annuity payout — its level depends on the realized
/// wealth at `t*`; the disability-insurance benefit — its level + timing depend
/// on the run-time `Disabled` state + `residual_loss_fraction`) cannot be
/// pre-baked into the plan log at construction. The strategy decides it at
/// run-time; the runner synthesizes the `CashflowEvent::Recurring{Income,
/// Expense}Started` from this registration and folds it into the live
/// `cashflow_state` the SAME turn (the L1 mirror of ADR 0051 step 4a's pre-fold
/// `Trade` seam). Once registered, the *ongoing* stream emits no further
/// `Action` — it lives in the cashflow ledger and reaches the score through
/// `net_income_at_mfn` / `essential_per_month` (ADR 0055), exactly like salary /
/// CPP / a planned essential.
///
/// **Direction generalization (b4su).** Originally income-only
/// (`IncomeStreamRegistration`, n7b/ADR 0057). The disability-insurance overlay
/// (b4su) reaches L1 with both a benefit (`In`) and an essential premium
/// (`Out`); the `direction` + `essential` fields generalize the single seam to
/// either ledger side. The annuity (n7b) always registers `direction: In`,
/// `essential: false` — behavior-preserving.
///
/// **Survivorship.** `condition` records the aliveness precondition (J&S-100 =
/// `AnyMemberAlive([a, b])`) for audit / future PV consumers, but the LIVE
/// schedule gates survivorship by the per-member `MemberDeceased` truncation in
/// `schedule_from_log`: the synthesized stream is tagged `member`, and on that
/// member's death the runner re-registers the residual to the survivor (J&S-100
/// "stop at last death" via the existing truncation; see ADR 0057). The
/// survivorship re-registration path is income-only (`In`) — a premium/benefit
/// is gated per-active-month by the disability state, not survivorship-projected.
///
/// **Nominal→real (ADR 0057, expected-inflation cut).** The registration
/// carries a NOMINAL description — the level `nominal_at_purchase` (the solved
/// constant `c` for the SPIA; the residual-scaled benefit / premium for DI), the
/// annual `escalator` (0.0 NominalSpia / 0.03 GradedSpia; 0.0 for the DI
/// one-month segments), and `purchase_month` `t*`. The runner deflates to REAL
/// by the bootstrap-mean expected inflation `expected_inflation_annual` (π̄),
/// consistent with the pricing discount `r̄_nom = r̄_real + π̄`, and expands the
/// stream into one constant-real `Recurring{Income,Expense}Started` PER YEAR
/// (real amount for year `k` after purchase = `c·((1+escalator)/(1+π̄))^k`). For
/// a one-month DI segment (`payout_months == 1`, `escalator == 0`,
/// `expected_inflation == 0`) this collapses to a single flat real segment.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CashflowStreamRegistration {
    /// The ledger side this registration writes (`In` = income, `Out` = expense).
    pub direction: CashflowDirection,
    /// Whether an `Out` (expense) stream is ESSENTIAL (`CategoryFacet::Essential`,
    /// so it raises the scorer's essential target). Ignored for `In` (income is
    /// always `CategoryFacet::Income`). The DI premium is essential.
    pub essential: bool,
    /// The member the synthesized streams are tagged with — the truncation key
    /// for the LIVE schedule (`schedule_from_log` stops a stream at this member's
    /// death). For J&S-100 this is a member assumed alive now; the runner
    /// re-registers to the survivor on this member's death (income only).
    pub member: MemberId,
    /// The aliveness precondition (audit + future PV consumers). The live
    /// schedule's survivorship is enforced by member truncation, not by this
    /// field (the projection currently defaults realized flows to
    /// `Condition::Always`).
    pub condition: Condition,
    /// The purchase month `t*` (its first-of-month). The first payout lands the
    /// month AFTER `t*` (the pricing sum runs over `t > t*`), so the runner
    /// starts the stream at `purchase_month + 1 month`.
    pub purchase_month: Date,
    /// The solved constant nominal monthly amount `c` at purchase.
    pub nominal_at_purchase: Currency<USD>,
    /// Annual nominal escalator: 0.0 for NominalSpia, 0.03 for GradedSpia, 0.0
    /// for the DI one-month segments.
    pub escalator_annual: f64,
    /// Bootstrap-mean expected annual inflation π̄ used to deflate to real (the
    /// same π̄ that fed `r̄_nom` in pricing). One scalar per registration; 0.0 for
    /// the DI one-month segments (the amount is already real per month).
    pub expected_inflation_annual: f64,
    /// Number of monthly payouts to expand (bounded by the remaining horizon at
    /// `t*`). The runner expands `ceil(payout_months / 12)` annual segments; the
    /// DI overlay registers one-month segments (`payout_months == 1`).
    pub payout_months: u32,
    /// Free-form category label for the synthesized events (e.g.
    /// `annuity_payout`, `di_benefit`, `di_premium`). `String` here (not
    /// `SmolStr`) to avoid a `smol_str` dep on `sim`; the runner converts when it
    /// builds the events.
    pub category: String,
    /// Investment in the contract (IRC §72(c)(1)) — the single premium actually
    /// funded into a non-qualified SPIA (n4fo / ADR 0062 §2). The basis-recovery
    /// cap (§72(b)(2)): once cumulative return-of-basis reaches this amount, every
    /// later payment is fully taxable. `Currency::ZERO` for any non-annuity
    /// registration (the DI benefit/premium): zero basis ⇒ no return-of-basis
    /// segment ⇒ no taxable split, so those streams stay byte-identical.
    pub investment_in_contract: Currency<USD>,
    /// Level (CA prescribed) exclusion fraction (n4fo / ADR 0062 §2/§3): the
    /// constant fraction of each payment that is tax-free return-of-basis,
    /// `investment_in_contract / total_expected_payments`, computed at PRICING
    /// from the household's OWN survival curve (the same `conditional_survival`
    /// the pricing uses). The taxable (ordinary) portion of each payment is
    /// `payment × (1 − exclusion_fraction)`, tagged `NonQualifiedAnnuityPayout`.
    /// `0.0` for any non-annuity registration ⇒ NO taxable split (the whole
    /// payment keeps its prior single `TaxFree` segment), preserving byte-identity
    /// for the DI overlay and every golden.
    pub exclusion_fraction: f64,
    /// Settlement currency of the contract (7l0y / ADR 0068 §5). The synthesized
    /// `Recurring{Income,Expense}Started` carries this on its `FacetBag`, so a
    /// `Cad`-denominated annuity payout is converted CAD→USD at the realized path
    /// FX rate (`SYNTH_CADUSD`) at the view's read boundary (ADR 0054 native-
    /// magnitude pattern) instead of importing phantom FX risk via a USD-fixed
    /// payout. Defaults to [`CurrencyFacet::Usd`]; `#[serde(default)]` keeps
    /// every prior serialized registration (and every golden) byte-identical.
    #[serde(default)]
    pub currency: domain::currency::CurrencyFacet,
    /// Caller-supplied stable handle for the synthesized stream, so a later
    /// [`Action::StopCashflowStream`] can reference it on schedule (ADR 0095).
    /// `None` ⇒ the runner mints a path-local id as before (every annuity /
    /// per-active-month registration) — byte-identical to the pre-0095 path.
    ///
    /// **Single-segment only.** A registration that spans multiple year-segments
    /// (the annuity) synthesizes one `RecurringId` per segment and cannot be
    /// stopped via a single handle; `stream_id` is intended for the
    /// single-segment forward streams that the DI benefit (mlmh) registers.
    /// `#[serde(default)]` keeps every prior serialized registration (and every
    /// golden) byte-identical.
    #[serde(default)]
    pub stream_id: Option<RecurringId>,
}

/// Stop a previously-registered L1 cashflow stream ON SCHEDULE — the payload of
/// [`Action::StopCashflowStream`] (ADR 0095). The runner synthesizes one
/// `CashflowEvent::RecurringIncomeStopped` (or `RecurringExpenseStopped`, per
/// `direction`) for `stream_id` at the turn's date and folds + logs it exactly
/// like [`Action::RegisterCashflowStream`], so the live schedule + scorer/tax
/// re-projection truncate the stream from this turn onward via the existing
/// `schedule_from_log` stop-truncation.
///
/// **Why a stop verb (ADR 0095 §"Why a stop verb").** A previously-registered
/// stream can only be ended on schedule by emitting the matching
/// `Recurring*Stopped` envelope; there was no `Action` that produced it. The
/// stop is the missing *verb* in the existing `Recurring*Stopped` vocabulary —
/// a `RecurringIncomeModified { AmountSet(zero) }` does NOT truncate the stream
/// (`schedule_from_log` truncates only on `Recurring*Stopped`), and would
/// misreport "set to $0" rather than "ended" in the audit trail.
///
/// **The clairvoyance discipline (the mlmh consumer).** The DI benefit registers
/// ONE forward stream at on-claim onset (so TPAW capitalizes the full benefit)
/// and fires this stop on the actual recovery turn — the recovery date NEVER
/// enters the forward registration (no `payout_months = months_to_recovery`).
/// **`Eq` dropped:** `cashflow::StopReason` derives only `PartialEq`; consumers
/// compare via `PartialEq`.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct CashflowStreamStop {
    /// The handle of the stream to stop — the `stream_id` the matching
    /// [`CashflowStreamRegistration`] was registered with.
    pub stream_id: RecurringId,
    /// The ledger side of the stopped stream (`In` ⇒ synthesize
    /// `RecurringIncomeStopped`; `Out` ⇒ `RecurringExpenseStopped`), mirroring
    /// how `CashflowDirection` selects the started side.
    pub direction: CashflowDirection,
    /// The audit cause of the stop (e.g. [`StopReason::RecoveredFromDisability`]).
    pub reason: StopReason,
}

/// A typed decision emitted by a `Strategy`.
///
/// Open enum: add variants for new decision domains; never edit existing
/// variants in place (would break on-disk envelopes from prior runs).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Action {
    Withdrawal(WithdrawalDecision),
    Allocation(AllocationDecision),
    /// Per-`Symbol` allocation weights. Used by strategies (Deguest) that
    /// distinguish more than two asset classes; co-exists with
    /// `Allocation(AllocationDecision)`.
    AllocationByWeights(AllocationWeights),
    /// Buy or sell on a specific account, optionally referencing a lot
    /// (Sells must; Buys leave `lot_id = None` and the runtime mints one).
    Trade(TradeDecision),
    /// A debit the strategy did NOT plan: tax owed, and later penalties /
    /// premiums / forced distributions. Applied by the runner *after*
    /// `fold_portfolio` (never enters the strategy's f64 wealth math), so the
    /// frictionless path stays byte-identical when no debit is present.
    ExogenousDebit {
        per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
        kind: ExogenousDebitKind,
    },
    /// A credit the strategy did NOT plan: a life-insurance death benefit
    /// (zrxu, ADR 0058) — the inflow mirror of [`Action::ExogenousDebit`].
    /// Applied by the runner *after* `fold_portfolio` (ADR 0051 step 5),
    /// **before** the tax debit on the last-death turn (ADR 0051 §4), as a pure
    /// dollar movement (no lot realization — the proceeds are tax-free cash with
    /// no embedded gain). With no `ExogenousCredit` present the runner's credit
    /// step is a no-op, so the frictionless path stays byte-identical.
    ExogenousCredit {
        per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
        kind: ExogenousCreditKind,
    },
    /// A one-time registration of an L1 cashflow stream (income OR essential
    /// expense) beginning at a purchase month `t*` (ADR 0057 + b4su amendment).
    /// The runner synthesizes the `CashflowEvent::Recurring{Income,Expense}Started`
    /// from the payload (by `direction`) and folds it into the live
    /// `cashflow_state` the same turn (the L1 mirror of the pre-fold `Trade`
    /// seam). Consumers: the annuity payout (n7b, `In`); the disability-insurance
    /// benefit (b4su, `In`) + premium (b4su, `Out`, essential). With no
    /// registration emitted (every frictionless TPAW/SPAW path; any
    /// `fraction == 0` annuity / no-configured-owner DI composition), the
    /// runner's registration step is a no-op and goldens stay byte-identical.
    RegisterCashflowStream(CashflowStreamRegistration),
    /// Stop a previously-registered L1 cashflow stream ON SCHEDULE at this turn
    /// (ADR 0095). The runner synthesizes one
    /// `CashflowEvent::Recurring{Income,Expense}Stopped` for the payload's
    /// `stream_id` (by `direction`) at this turn's date and folds + logs it
    /// exactly like [`Action::RegisterCashflowStream`], so the live schedule +
    /// scorer/tax re-projection truncate the stream from this turn onward. The
    /// consumer is the disability-insurance benefit (mlmh): a forward stream
    /// registered at on-claim onset, stopped on the actual recovery turn (the
    /// recovery date never enters the forward registration — no clairvoyance).
    /// With no `StopCashflowStream` present the runner's stop step is a no-op and
    /// every golden stays byte-identical.
    StopCashflowStream(CashflowStreamStop),
    /// Set/refresh the owned-home net-worth position (ADR 0074 Decision 3, v4
    /// inc3). Emitted EACH TURN by the housing overlay with the projected CAD
    /// home value (its t=0 anchor compounded by `SYNTH_HOUSE_CAPGAIN`) and the
    /// outstanding mortgage balance (the realized-rate amortization schedule), so
    /// `PortfolioState::net_worth_f64` — and thus terminal wealth / bequest / the
    /// net-worth snapshot — reflects the home. The runner applies it just BEFORE
    /// the net-worth snapshot (post-fold, post-debit), via
    /// `PortfolioState::set_housing_position`; it touches NO investable account,
    /// so the spendable balance TPAW plans against is unchanged. With no housing
    /// overlay present (the all-rent arm) this Action is never emitted and every
    /// golden stays byte-identical.
    SetHousingPosition {
        /// Current market value of the owned home, CAD (≥ 0).
        home_value: Currency<CAD>,
        /// Outstanding mortgage principal owed, CAD (≥ 0 magnitude).
        mortgage_balance: Currency<CAD>,
    },
    /// Realize the US-taxable gain on a lifetime principal-residence SALE
    /// (ADR 0074 inc5). Emitted ONCE by the housing overlay at the sale turn,
    /// carrying the gain NET of the US §121 $500k MFJ exclusion (the overlay
    /// applies the exclusion). The runner appends a
    /// `CashflowEvent::IncomeObserved` tagged `TaxFacet::PrincipalResidenceGainUS`
    /// — a US long-term capital gain that the CA/BC return ignores (the §40(2)(b)
    /// principal-residence exemption), settled at the year's tax boundary exactly
    /// like the death-year deemed disposition. It moves NO cash (the sale proceeds
    /// ride a separate one-month tax-free credit stream); it is a tax-only line.
    /// With no sale (the terminal home, or buy-and-hold) this Action is never
    /// emitted and every golden stays byte-identical.
    RealizeHomeSaleGain {
        /// The member the gain is attributed to (US MFJ folds all members, so
        /// any adult; the overlay tags the first).
        member: MemberId,
        /// The US-taxable gain NET of the §121 exclusion, USD (≥ 0). Zero when
        /// the whole gain fits inside the exclusion ⇒ the runner emits no line.
        taxable_gain: Currency<USD>,
    },
    /// Re-strike an existing recurring stream's amount (ADR 0074 inc6) — the
    /// strategy-side mirror of the forced-move sampler's `RecurringExpenseModified`
    /// `AmountSet`, the modify verb the sibling of `RegisterCashflowStream` /
    /// `StopCashflowStream`. The runner synthesizes a `RecurringIncomeModified`
    /// (or `RecurringExpenseModified`, per `direction`) `AmountSet` at the turn's
    /// date and folds it into the live schedule. Sole consumer: the housing
    /// overlay's imputed-rent dividend, re-struck each held turn to mirror the
    /// re-struck universal-rent debit so the owner stays net-hedged against forced
    /// moves. `amount` carries the magnitude in the stream's native currency (the
    /// CAD-in-USD-field convention). With no `ModifyCashflowStream` present the
    /// runner's modify step is a no-op and goldens stay byte-identical.
    ModifyCashflowStream {
        /// The recurring stream to re-strike (a stable id assigned at registration).
        stream_id: RecurringId,
        /// Which ledger the stream is on (`In` ⇒ income, `Out` ⇒ expense).
        direction: CashflowDirection,
        /// The new per-period magnitude (native-currency magnitude in the
        /// USD-typed field).
        amount: Currency<USD>,
    },
}

impl Action {
    /// Return this Action's discriminator (variant tag without payload).
    /// Used by `Strategy::emits()` to declare which kinds a strategy may
    /// produce; consumed by future `CoherentStrategy::compose` for
    /// conflict-detection.
    pub fn kind(&self) -> ActionKind {
        match self {
            Action::Withdrawal(_) => ActionKind::Withdrawal,
            Action::Allocation(_) => ActionKind::Allocation,
            Action::AllocationByWeights(_) => ActionKind::AllocationByWeights,
            Action::Trade(_) => ActionKind::Trade,
            Action::ExogenousDebit { .. } => ActionKind::ExogenousDebit,
            Action::ExogenousCredit { .. } => ActionKind::ExogenousCredit,
            Action::RegisterCashflowStream(_) => ActionKind::RegisterCashflowStream,
            Action::StopCashflowStream(_) => ActionKind::StopCashflowStream,
            Action::SetHousingPosition { .. } => ActionKind::SetHousingPosition,
            Action::RealizeHomeSaleGain { .. } => ActionKind::RealizeHomeSaleGain,
            Action::ModifyCashflowStream { .. } => ActionKind::ModifyCashflowStream,
        }
    }
}

/// The discriminator tag for `Action`. One variant per `Action` variant,
/// payload-less. Used by `Strategy::emits()` and `CoherentStrategy`
/// compose-time conflict checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ActionKind {
    Withdrawal,
    Allocation,
    AllocationByWeights,
    Trade,
    ExogenousDebit,
    ExogenousCredit,
    RegisterCashflowStream,
    StopCashflowStream,
    SetHousingPosition,
    RealizeHomeSaleGain,
    ModifyCashflowStream,
}

impl ActionKind {
    /// Whether a month's own events may bring an action of this kind
    /// ([`crate::strategy::Strategy::events_bring`]): a payment in or out,
    /// a stream starting, stopping or re-struck, or a home's net-worth
    /// position marked at the month's close. A trade, an allocation or
    /// spending is a decision, made before the month is drawn.
    pub fn is_brought_by_events(self) -> bool {
        matches!(
            self,
            ActionKind::ExogenousCredit
                | ActionKind::ExogenousDebit
                | ActionKind::RegisterCashflowStream
                | ActionKind::StopCashflowStream
                | ActionKind::ModifyCashflowStream
                | ActionKind::SetHousingPosition
        )
    }
}

/// A withdrawal decision — three typed amounts.
///
/// **Vocabulary** (load-bearing; differs from upstream TPAW):
/// - `essential` — must-spend, fixed input
/// - `flexible` — cuttable wants, scaled by wealth elasticity
///   (= upstream TPAW's `discretionary`)
/// - `discretionary` — policy-derived bonus, the NPV-scan leftover at the
///   user's discretion (= upstream TPAW's `general`)
///
/// Total withdrawal = `essential + flexible + discretionary` (derived).
///
/// Naming follows the Python alpha (see `merrillfront` Python tree on
/// `main`, plan.py + report.py just before commit 8455f04). Cross-check
/// against upstream TPAW handles the rename at the boundary.
///
/// `Currency<USD>` is Decimal-backed; conversion from `f64` (the simulator
/// hot-path form) happens at the construction site inside the strategy's
/// `act()` (per [ADR 0006](../../../docs/architecture/decisions/0006-decimal-at-edges-f64-in-hot-path.md)).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WithdrawalDecision {
    pub essential: Currency<USD>,
    pub flexible: Currency<USD>,
    pub discretionary: Currency<USD>,
    /// The discretionary spend the strategy *prescribed* — the NPV-constrained
    /// target BEFORE the floor/ceiling clamp (and before any funding shortfall)
    /// adjusted it to the realized [`discretionary`](Self::discretionary) above
    /// (uvzl.11 / Big-Study Design §5.2/§9).
    ///
    /// For TPAW this is the NPV-constrained discretionary collapsed by the
    /// `(1 + spending_tilt)/(1 + r)` schedule — the *pre-clamp* target. A
    /// binding `discretionary_spending_ceiling` makes the prescribed value
    /// exceed the realized `discretionary` (the surplus-spend capacity the cap
    /// hides); a binding `discretionary_spending_floor` makes it fall below
    /// `discretionary` (the floor spends above the NPV-sustainable target). The
    /// upside surplus-capacity axis reads the prescribed (NPV-sustainable) value
    /// so an intervention (e.g. an annuity) can register a *benefit* — more
    /// sustainable lifetime spend — not only its cost.
    ///
    /// **Telemetry, not a cashflow.** It is NOT part of the total withdrawal
    /// (`essential + flexible + discretionary`) and so is excluded from the
    /// `per_account_attribution` invariant below. For strategies with no
    /// discretionary clamp (and any well-funded month) it equals the realized
    /// `discretionary`; [`WithdrawalDecision::new`] defaults it to exactly that,
    /// and a strategy with a clamp opts into the true pre-clamp value via
    /// [`WithdrawalDecision::with_prescribed_discretionary`].
    pub prescribed_discretionary: Currency<USD>,
    /// Income available this turn to fund consumption *before* any portfolio
    /// sale (rtc6sq). A real household funds spending from its paycheck and only
    /// liquidates investments for the shortfall; the simulator credits income to
    /// the portfolio balance but the realization layer must NOT sell appreciated
    /// lots to fund consumption a paycheck already covers (that manufactures
    /// capital gains — and the lumpy tax that starves goal funding). The
    /// realization channel (`runner::realize_net_flow`) nets this offset against
    /// the gross withdrawal so only `max(0, total − income_offset)` is sourced
    /// from the portfolio.
    ///
    /// **Telemetry, not a cashflow.** Like `prescribed_discretionary`, it is NOT
    /// part of the total withdrawal and so is excluded from the
    /// `per_account_attribution` invariant — `essential`/`flexible`/
    /// `discretionary` stay GROSS (the consumption signal the per-path record
    /// reads). [`WithdrawalDecision::new`] defaults it to zero (no offset →
    /// pre-rtc6sq behavior); the strategy opts in via
    /// [`WithdrawalDecision::with_income_offset`].
    pub income_offset: Currency<USD>,
    /// Per-account source attribution of the total withdrawal.
    ///
    /// **Invariant:** when non-empty,
    /// `sum(per_account_attribution.values()) <= essential + flexible + discretionary`
    /// to within ADR 0006 epsilon (1e-6 Decimal absolute). Enforced by
    /// [`WithdrawalDecision::new`] via `debug_assert!`. Every strategy names
    /// the whole total. What an attribution names no account for no account
    /// may pay, and the fold reports it unpaid
    /// (`PortfolioState::unpaid_spending_usd`): a sequencer that ranks none of
    /// the accounts it is offered names them with nothing.
    ///
    /// **Empty map semantics:** "use the runtime's default-account routing".
    /// This is the back-compat construction path during the v2.0.0 portfolio
    /// migration window — call sites that don't yet emit real per-account
    /// attribution use [`WithdrawalDecision::single_account_default`] and
    /// leave this empty. Strategies populate it in tasks 15–17.
    pub per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
    /// Portion of this turn's `flexible` spend funded as an IN-KIND charitable
    /// gift of appreciated securities (ADR 0094) rather than a cash sale. The
    /// realization layer (`runner::realize_attribution`) transfers this FMV from
    /// the taxable equity sleeve's highest-gain lots with NO realized gain and
    /// emits the `CharitableContribution` deduction base; the remaining
    /// withdrawal sells normally. Default zero (no in-kind gift) → byte-identical
    /// to the pre-0094 realization. Telemetry, not part of the
    /// `per_account_attribution` invariant (it is a slice of `flexible`, already
    /// counted in the total).
    pub charitable_inkind: Currency<USD>,
}

impl WithdrawalDecision {
    /// Construct with per-account attribution; validates the invariant.
    ///
    /// Empty `per_account_attribution` is allowed (single-account default
    /// routing). When populated, the sum must be at most
    /// `essential + flexible + discretionary`, to within ADR 0006 epsilon.
    pub fn new(
        essential: Currency<USD>,
        flexible: Currency<USD>,
        discretionary: Currency<USD>,
        per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
    ) -> Self {
        if !per_account_attribution.is_empty() {
            let total = essential + flexible + discretionary;
            let attrib_sum: Currency<USD> = per_account_attribution
                .values()
                .copied()
                .fold(Currency::zero(), |acc, x| acc + x);
            let diff = attrib_sum.amount() - total.amount();
            debug_assert!(
                diff <= rust_decimal::Decimal::new(1, 6),
                "per_account_attribution sum {:?} exceeds total {:?} by {:?}",
                attrib_sum,
                total,
                diff
            );
        }
        Self {
            essential,
            flexible,
            // Default: prescribed == realized. Correct for any strategy with no
            // discretionary clamp; a clamping strategy (TPAW/SPAW) overrides via
            // `with_prescribed_discretionary`.
            prescribed_discretionary: discretionary,
            discretionary,
            // Default: no income offset → realization sources the full gross
            // withdrawal (pre-rtc6sq behavior). Strategies that fund consumption
            // from income opt in via `with_income_offset`.
            income_offset: Currency::zero(),
            per_account_attribution,
            // Default: no in-kind charitable gift (ADR 0094). The runner sets
            // this from the funded charitable-tagged flex via
            // `with_charitable_inkind` before realization.
            charitable_inkind: Currency::zero(),
        }
    }

    /// Set the [`charitable_inkind`](Self::charitable_inkind) FMV — the funded
    /// portion of `flexible` to gift in-kind (ADR 0094). Builder, so the common
    /// path keeps the zero default from [`new`](Self::new). Does not touch the
    /// `per_account_attribution` invariant (it is a slice of `flexible`).
    pub fn with_charitable_inkind(mut self, charitable_inkind: Currency<USD>) -> Self {
        self.charitable_inkind = charitable_inkind;
        self
    }

    /// Set the [`income_offset`](Self::income_offset) — income available this
    /// turn to fund consumption before any portfolio sale (rtc6sq). Builder, so
    /// the common path keeps the zero default from [`new`](Self::new). Does not
    /// touch the `per_account_attribution` invariant — the offset is telemetry
    /// the realization layer reads, not a cashflow.
    pub fn with_income_offset(mut self, income_offset: Currency<USD>) -> Self {
        self.income_offset = income_offset;
        self
    }

    /// Set the pre-clamp [`prescribed_discretionary`](Self::prescribed_discretionary)
    /// (uvzl.11). Builder, so the common no-clamp path keeps the
    /// `prescribed == realized` default from [`new`](Self::new); only TPAW/SPAW
    /// (and any sequencer that *rebuilds* a decision) need call this. Does not
    /// touch the `per_account_attribution` invariant — prescribed is telemetry,
    /// not a cashflow.
    pub fn with_prescribed_discretionary(
        mut self,
        prescribed_discretionary: Currency<USD>,
    ) -> Self {
        self.prescribed_discretionary = prescribed_discretionary;
        self
    }

    /// Convenience constructor — empty attribution map; the runtime picks the
    /// default account. Used during the v2.0.0 migration window for call
    /// sites that don't yet emit real per-account attribution.
    pub fn single_account_default(
        essential: Currency<USD>,
        flexible: Currency<USD>,
        discretionary: Currency<USD>,
    ) -> Self {
        Self::new(essential, flexible, discretionary, BTreeMap::new())
    }

    /// Total withdrawal across all three categories.
    pub fn total(&self) -> Currency<USD> {
        self.essential + self.flexible + self.discretionary
    }

    /// What was spent when `unpaid` of this withdrawal could not be paid
    /// (`crate::unpaid_spending`). Spending is paid essential first, then
    /// flexible, then discretionary, so what is unpaid comes off discretionary
    /// first, then flexible, then essential. An in-kind gift is a slice of
    /// flexible, so it is kept within what flexible paid. The attribution and
    /// the telemetry fields are the decision's, unchanged.
    pub fn less_unpaid(&self, unpaid: Currency<USD>) -> Self {
        let mut left = unpaid.amount().max(rust_decimal::Decimal::ZERO);
        let mut paid = self.clone();
        for bucket in [
            &mut paid.discretionary,
            &mut paid.flexible,
            &mut paid.essential,
        ] {
            let cut = left.min(bucket.amount().max(rust_decimal::Decimal::ZERO));
            *bucket = Currency::new(bucket.amount() - cut);
            left -= cut;
        }
        paid.charitable_inkind = paid.charitable_inkind.min(paid.flexible);
        paid
    }
}

/// An allocation decision — sets the total-portfolio stock fraction
/// effective immediately after this turn's withdrawals are applied.
///
/// Phase 1d.6 ships the minimum-viable shape: a single f32 fraction.
/// `merrillfront-eo6` extends it with an optional per-account override map
/// so strategies can express asset location (e.g. RothIra → 100% equities,
/// Taxable → balance to hit global target). Absent a per-account entry the
/// global `stock_fraction` applies uniformly to that account.
///
/// `stock_fraction` and per-account values are f32 native (no Decimal
/// roundtrip) per the walkthrough's Decimal/f64-boundary table: allocation
/// fractions are dimensionless ratios on the hot path. ADR 0006's "Decimal
/// at boundaries" applies to *monetary amounts*; fractions stay native.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AllocationDecision {
    /// Total-portfolio stock allocation fraction, 0..1.
    pub stock_fraction: f32,
    /// Optional per-account stock fraction overrides.
    ///
    /// When non-empty, accounts whose `AccountId` appears here use the
    /// mapped fraction instead of the global `stock_fraction`. Accounts not
    /// present in this map fall back to `stock_fraction`.
    ///
    /// **Empty map semantics:** "apply `stock_fraction` uniformly to every
    /// account." This is the migration-window default — existing strategies
    /// (TPAW/SPAW/DasDP) emit `BTreeMap::new()` and behaviour is unchanged.
    pub per_account: BTreeMap<AccountId, f32>,
}

/// Per-`Symbol` allocation weights — a fractional split across an
/// arbitrary set of asset symbols. Used by strategies (e.g. Deguest's
/// PSP/GHP split into STOCKS + SYNTH_TIPS) that distinguish more than two
/// asset classes and so cannot use the binary `AllocationDecision`.
///
/// This is an **addition**, not a replacement: TPAW / SPAW continue to
/// emit `AllocationDecision`, and the binary `PortfolioState` keeps the
/// existing stocks-vs-non-stocks model. Consumers that already match
/// `Action::Allocation` get `Action::AllocationByWeights(_) => None` (or
/// `_ => None`) and ignore the new variant for now.
///
/// **Storage:** `BTreeMap<Symbol, f32>` for deterministic serialization
/// order — bincode + the live serde shape are stable across runs only if
/// iteration order is. `f32` fractions are native per ADR 0006 (Decimal at
/// boundaries, f64 in hot path; fractions are dimensionless and stay
/// native).
///
/// **`Eq` dropped:** mirrors `AllocationDecision` — f32 is not `Eq`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AllocationWeights {
    weights: BTreeMap<Symbol, f32>,
}

impl AllocationWeights {
    /// Construct from any iterable of `(Symbol, f32)`. Later entries
    /// overwrite earlier ones with the same symbol; storage is sorted
    /// by symbol for deterministic serialization.
    pub fn new(weights: impl IntoIterator<Item = (Symbol, f32)>) -> Self {
        Self {
            weights: weights.into_iter().collect(),
        }
    }

    /// Look up the weight for `symbol`. Returns `None` if absent.
    pub fn weight_for(&self, symbol: &Symbol) -> Option<f32> {
        self.weights.get(symbol).copied()
    }

    /// Iterator over symbols with a recorded weight. Order is the
    /// deterministic `BTreeMap` order (sorted by `Symbol`).
    pub fn symbols(&self) -> impl Iterator<Item = &Symbol> {
        self.weights.keys()
    }

    /// Iterator over `(Symbol, weight)` pairs in deterministic order.
    pub fn iter(&self) -> impl Iterator<Item = (&Symbol, f32)> {
        self.weights.iter().map(|(s, w)| (s, *w))
    }

    /// Sum of all recorded weights — used by callers to debug_assert that
    /// the weights are normalized (≈ 1.0).
    pub fn total_weight(&self) -> f32 {
        self.weights.values().sum()
    }
}

/// The side of a `Trade` action — buy or sell.
///
/// `Eq + Hash` are fine here: payload-less discriminator with no float
/// fields. Mirrors `ActionKind` in derive set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TradeSide {
    Buy,
    Sell,
}

/// A trade decision — buy or sell `quantity` units of `symbol` on `account`.
///
/// **Lot semantics.** `lot_id` is `Some(_)` only on `Sell` (identifies the
/// lot being disposed of, load-bearing for cost-basis / tax-engine
/// consumers). On `Buy`, `lot_id` is `None`: the runtime mints a fresh
/// `LotId` when the buy materializes into a position. Strategies that emit
/// `Buy { lot_id: Some(_) }` are misusing the API; this is checked at the
/// consumer (runtime), not in the constructor — `TradeDecision` is a plain
/// data carrier so it can be deserialized from envelopes verbatim.
///
/// **`Eq` dropped:** `quantity` is `f64` per ADR 0006 (f64 in hot path for
/// share counts; Decimal is reserved for monetary amounts at boundaries).
/// Float quantity precludes `Eq`; consumers use `PartialEq`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TradeDecision {
    pub account: AccountId,
    pub symbol: Symbol,
    pub side: TradeSide,
    pub quantity: f64,
    pub lot_id: Option<LotId>,
}

// ---- Codec ----------------------------------------------------------------

/// Codec for `Action` ↔ `EventEnvelope`.
///
/// **Greenfield discipline** (per `feedback_no_backcompat_in_greenfield` and
/// ADR 0007 / arch-doc Section 3): `Action` envelopes are runtime-only — no
/// production data lives on disk — so when the live shape of any variant
/// changes, we bump `SCHEMA_VERSION` in lockstep and audit/migrate every
/// construction site in the same commit. No frozen shadow struct, no
/// upcaster. The decode arm matches only the current `SCHEMA_VERSION`.
///
/// **v2:** `WithdrawalDecision` gains
/// `per_account_attribution: BTreeMap<AccountId, Currency<USD>>` for the
/// v2.0.0 multi-account portfolio refactor. `Allocation` and
/// `AllocationByWeights` are byte-shape-unchanged but share the bumped
/// version (one schema per codec module).
///
/// **v3 (this commit, n7b / ADR 0057):** adds the
/// `Action::RegisterIncomeStream(IncomeStreamRegistration)` variant (the
/// strategy→cashflow-ledger registration channel for path-dependent L1
/// streams). The other variants are byte-shape-unchanged but share the bumped
/// version (one schema per codec module); per greenfield discipline the v2
/// decode arm is removed in the same commit.
///
/// **v4 (zrxu / ADR 0058):** adds the
/// `Action::ExogenousCredit { per_account_attribution, kind }` variant (the
/// life-insurance death-benefit inflow, the post-fold mirror of
/// `ExogenousDebit`) and the `ExogenousDebitKind::InsurancePremium` kind (the
/// recurring life-insurance premium). The other variants are
/// byte-shape-unchanged but share the bumped version (one schema per codec
/// module); per greenfield discipline the v3 decode arm is removed in the same
/// commit.
///
/// **v5 (b4su / ADR 0057 amendment):** renames
/// `Action::RegisterIncomeStream(IncomeStreamRegistration)` →
/// `Action::RegisterCashflowStream(CashflowStreamRegistration)` and adds the
/// `direction: CashflowDirection` + `essential: bool` fields (the income→
/// either-ledger-side generalization for the disability-insurance premium +
/// benefit). The annuity (n7b) registers `direction: In, essential: false` —
/// behavior-preserving. The other variants are byte-shape-unchanged but share
/// the bumped version; per greenfield discipline the v4 decode arm is removed in
/// the same commit.
///
/// **v6 (7iky / cash-value spike):** adds the dedicated
/// `ExogenousDebitKind::CashValueDraw` and `ExogenousCreditKind::CashValueAccretion`
/// kinds (the whole-life cash-value accumulation seam — distinct from the death
/// benefit / premium so a per-kind log audit never miscounts CV movement). The
/// `Action` variants are byte-shape-unchanged but share the bumped version.
///
/// **v7 (n4fo / ADR 0062 §2):** adds
/// `investment_in_contract: Currency<USD>` + `exclusion_fraction: f64` to
/// `CashflowStreamRegistration` so the runner can split a non-qualified SPIA
/// payout into a tax-free return-of-basis segment and a taxable
/// (`NonQualifiedAnnuityPayout`) segment under the basis-recovery cap (§72(b)(2)).
/// Non-annuity registrations carry `ZERO`/`0.0` ⇒ no split, byte-identical. The
/// other variants are byte-shape-unchanged but share the bumped version; per
/// greenfield discipline the prior decode arm is removed in the same commit.
///
/// **v8 (uvzl.11 / Big-Study Design §5.2):** adds
/// `prescribed_discretionary: Currency<USD>` to `WithdrawalDecision` — the
/// pre-clamp discretionary the strategy prescribed, surfaced so the upside
/// surplus-capacity axis can read sustainable-spend capacity the ceiling hides.
/// The other variants are byte-shape-unchanged but share the bumped version; per
/// greenfield discipline the v7 decode arm is removed in the same commit.
///
/// **v9 (mlmh / ADR 0095):** adds the
/// `Action::StopCashflowStream(CashflowStreamStop)` variant (the on-schedule
/// stop verb for a previously-registered L1 stream) and the optional
/// `stream_id: Option<RecurringId>` on `CashflowStreamRegistration` (the
/// caller-controlled handle a stop references). `stream_id` is
/// `#[serde(default)]` (`None` ⇒ runner-minted, byte-identical); the other
/// variants are byte-shape-unchanged but share the bumped version. Per
/// greenfield discipline the v8 decode arm is removed in the same commit.
pub mod codec {
    use super::Action;
    use domain::id::EventId;
    use domain::time::Timestamp;
    pub use events::CodecError;
    use events::{Actor, EventEnvelope};

    /// Schema version currently written by `encode`. Bumped 1 → 2 in the
    /// `feat/v2.0.0-portfolio` series when `WithdrawalDecision` gained
    /// `per_account_attribution`; 2 → 3 in the v3.0.0 hazards/interventions
    /// series (n7b / ADR 0057) when `Action::RegisterIncomeStream` landed; 3 → 4
    /// in the same series (zrxu / ADR 0058) when `Action::ExogenousCredit` +
    /// `ExogenousDebitKind::InsurancePremium` landed; 4 → 5 in the same series
    /// (b4su / ADR 0057 amendment) when `RegisterIncomeStream` generalized to
    /// `Action::RegisterCashflowStream` (direction + essential); 5 → 6 in the
    /// 7iky cash-value spike when the dedicated `CashValueDraw` (debit) and
    /// `CashValueAccretion` (credit) kinds landed; 6 → 7 (n4fo / ADR 0062 §2)
    /// when `CashflowStreamRegistration` gained `investment_in_contract` +
    /// `exclusion_fraction` for the non-qualified annuity payout's
    /// basis/exclusion split; 7 → 8 (uvzl.11 / Big-Study Design §5.2) when
    /// `WithdrawalDecision` gained `prescribed_discretionary` (the pre-clamp
    /// discretionary surfaced for the upside surplus-capacity axis); 8 → 9
    /// (mlmh / ADR 0095) when `Action::StopCashflowStream` (the on-schedule
    /// stop verb) + the optional `stream_id` handle on
    /// `CashflowStreamRegistration` landed. Per greenfield discipline, the prior
    /// version's decode arm is removed in the same commit. 9 → 10 (ADR 0074
    /// inc5) when `Action::RealizeHomeSaleGain` (the lifetime principal-residence
    /// sale's US §121 tax line) landed. 10 → 11 (ADR 0074 inc6) when
    /// `Action::ModifyCashflowStream` (the imputed-dividend re-strike) landed.
    /// 11 → 12 adds explicit nominal tax obligations and refunds. Historical
    /// actions require their bound engine; no silent reinterpretation of units.
    const SCHEMA_VERSION: u32 = 12;

    pub fn encode(
        action: &Action,
        id: EventId,
        occurred_at: Timestamp,
        recorded_at: Timestamp,
        actor: Actor,
    ) -> EventEnvelope {
        events::encode_payload(
            action,
            variant_string(action),
            SCHEMA_VERSION,
            id,
            occurred_at,
            recorded_at,
            actor,
        )
    }

    fn variant_string(action: &Action) -> String {
        match action {
            Action::Withdrawal(_) => "Action::Withdrawal".to_string(),
            Action::Allocation(_) => "Action::Allocation".to_string(),
            Action::AllocationByWeights(_) => "Action::AllocationByWeights".to_string(),
            Action::Trade(_) => "Action::Trade".to_string(),
            Action::ExogenousDebit { .. } => "Action::ExogenousDebit".to_string(),
            Action::ExogenousCredit { .. } => "Action::ExogenousCredit".to_string(),
            Action::RegisterCashflowStream(_) => "Action::RegisterCashflowStream".to_string(),
            Action::StopCashflowStream(_) => "Action::StopCashflowStream".to_string(),
            Action::SetHousingPosition { .. } => "Action::SetHousingPosition".to_string(),
            Action::RealizeHomeSaleGain { .. } => "Action::RealizeHomeSaleGain".to_string(),
            Action::ModifyCashflowStream { .. } => "Action::ModifyCashflowStream".to_string(),
        }
    }

    pub fn decode(env: &EventEnvelope) -> Result<Action, CodecError> {
        events::decode_payload(env, "Action::", SCHEMA_VERSION)
    }
}

// ---- Materialize ----------------------------------------------------------

use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

/// Wrap an `Action` as an `EventEnvelope` ready for the path log.
///
/// `occurred_at` and `recorded_at` are both set to the turn's timestamp;
/// the `Actor` is supplied by the caller (typically `MCRunner`, which
/// constructs `Actor::System(SystemActor::Strategy(strategy.id()))` once
/// per path and reuses it across turns).
///
/// `seed` is the per-path seed, packed with `event_id_counter` (which this
/// function post-increments) into the envelope's `EventId` via
/// `EventId::from_path_local`. Cheap (no entropy syscall) and globally
/// unique across paths so long as seeds are.
pub fn materialize(
    action: &Action,
    occurred_at: Timestamp,
    actor: Actor,
    seed: u64,
    event_id_counter: &mut u64,
) -> EventEnvelope {
    let id = EventId::from_path_local(seed, *event_id_counter);
    *event_id_counter += 1;
    codec::encode(action, id, occurred_at, occurred_at, actor)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::time::Date;
    use events::{Actor, StrategyId, SystemActor};
    use rust_decimal::Decimal;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::Strategy(StrategyId("test".into())))
    }

    fn sample_withdrawal() -> Action {
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::new(Decimal::new(100, 0)),
            Currency::new(Decimal::new(50, 0)),
            Currency::new(Decimal::new(25, 0)),
        ))
    }

    fn sample_allocation() -> Action {
        Action::Allocation(AllocationDecision {
            stock_fraction: 0.65,
            per_account: BTreeMap::new(),
        })
    }

    fn sample_allocation_by_weights() -> Action {
        Action::AllocationByWeights(AllocationWeights::new([
            (Symbol::new("STOCKS"), 0.6),
            (Symbol::new("SYNTH_TIPS"), 0.4),
        ]))
    }

    fn sample_trade() -> Action {
        Action::Trade(TradeDecision {
            account: AccountId::new(),
            symbol: Symbol::new("STOCKS"),
            side: TradeSide::Sell,
            quantity: 12.5,
            lot_id: Some(LotId::new()),
        })
    }

    #[test]
    fn action_kind_returns_correct_discriminator() {
        let action = sample_withdrawal();
        assert_eq!(action.kind(), ActionKind::Withdrawal);
    }

    #[test]
    fn withdrawal_action_serde_roundtrip() {
        let action = sample_withdrawal();
        let json = serde_json::to_string(&action).unwrap();
        let back: Action = serde_json::from_str(&json).unwrap();
        assert_eq!(action, back);
    }

    #[test]
    fn codec_encode_decode_roundtrip() {
        let action = sample_withdrawal();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn codec_variant_string_is_namespaced() {
        let action = sample_withdrawal();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::Withdrawal");
        assert_eq!(env.schema_version, 12);
    }

    #[test]
    fn codec_decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "MarketEvent::ReturnsObserved".into(),
            schema_version: 1,
            payload: vec![],
        };
        assert!(matches!(
            codec::decode(&env).unwrap_err(),
            codec::CodecError::UnknownVariant(_)
        ));
    }

    #[test]
    fn codec_decode_unsupported_schema_version_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "Action::Withdrawal".into(),
            schema_version: 999,
            payload: vec![],
        };
        assert!(matches!(
            codec::decode(&env).unwrap_err(),
            codec::CodecError::UnsupportedSchemaVersion { .. }
        ));
    }

    #[test]
    fn materialize_stamps_envelope_fields() {
        let action = sample_withdrawal();
        let t = ts();
        let a = actor();
        let mut counter = 0u64;
        let env = materialize(&action, t, a.clone(), 0, &mut counter);

        assert_eq!(env.occurred_at, t);
        assert_eq!(env.recorded_at, t);
        assert_eq!(env.actor, a);
        assert_eq!(env.variant, "Action::Withdrawal");
        assert_eq!(env.schema_version, 12);

        // Payload decodes back to the original Action.
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn materialize_increments_counter_per_call() {
        let action = sample_withdrawal();
        let t = ts();
        let a = actor();
        let mut counter = 0u64;
        let env1 = materialize(&action, t, a.clone(), 0, &mut counter);
        let env2 = materialize(&action, t, a, 0, &mut counter);
        assert_ne!(
            env1.id, env2.id,
            "consecutive materialize calls get distinct EventIds via counter"
        );
        assert_eq!(counter, 2, "counter incremented once per call");
    }

    #[test]
    fn allocation_action_kind_returns_correct_discriminator() {
        assert_eq!(sample_allocation().kind(), ActionKind::Allocation);
    }

    #[test]
    fn allocation_action_serde_roundtrip() {
        let action = sample_allocation();
        let json = serde_json::to_string(&action).unwrap();
        let back: Action = serde_json::from_str(&json).unwrap();
        assert_eq!(action, back);
    }

    #[test]
    fn allocation_codec_roundtrip() {
        let action = sample_allocation();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn allocation_codec_variant_string_is_namespaced() {
        let action = sample_allocation();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::Allocation");
        assert_eq!(env.schema_version, 12);
    }

    #[test]
    fn allocation_by_weights_kind_returns_correct_discriminator() {
        assert_eq!(
            sample_allocation_by_weights().kind(),
            ActionKind::AllocationByWeights
        );
    }

    #[test]
    fn allocation_by_weights_action_serde_roundtrip() {
        let action = sample_allocation_by_weights();
        let json = serde_json::to_string(&action).unwrap();
        let back: Action = serde_json::from_str(&json).unwrap();
        assert_eq!(action, back);
    }

    #[test]
    fn allocation_by_weights_codec_roundtrip() {
        let action = sample_allocation_by_weights();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn allocation_by_weights_codec_variant_string_is_namespaced() {
        let action = sample_allocation_by_weights();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::AllocationByWeights");
        assert_eq!(env.schema_version, 12);
    }

    #[test]
    fn trade_action_kind_returns_correct_discriminator() {
        assert_eq!(sample_trade().kind(), ActionKind::Trade);
    }

    #[test]
    fn trade_codec_roundtrip() {
        let action = sample_trade();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn trade_codec_variant_string_is_namespaced() {
        let action = sample_trade();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::Trade");
        assert_eq!(env.schema_version, 12);
    }

    fn sample_register_income_stream() -> Action {
        use crate::action::{CashflowDirection, CashflowStreamRegistration};
        use cashflow::Condition;
        use domain::id::MemberId;
        Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction: CashflowDirection::In,
            essential: false,
            member: MemberId::new(),
            condition: Condition::AnyMemberAlive(vec![MemberId::new(), MemberId::new()]),
            purchase_month: Date::from_ymd(2030, 1, 1).unwrap(),
            nominal_at_purchase: Currency::<USD>::new(Decimal::new(2_500, 0)),
            escalator_annual: 0.03,
            expected_inflation_annual: 0.02,
            payout_months: 360,
            category: "annuity_payout".to_string(),
            investment_in_contract: Currency::<USD>::new(Decimal::new(500_000, 0)),
            exclusion_fraction: 0.6,
            currency: domain::currency::CurrencyFacet::Usd,
            stream_id: None,
        })
    }

    /// An `Out` (essential expense) registration — the disability-insurance
    /// premium shape (b4su). Confirms the generalized seam carries either side.
    fn sample_register_expense_stream() -> Action {
        use crate::action::{CashflowDirection, CashflowStreamRegistration};
        use cashflow::Condition;
        use domain::id::MemberId;
        let m = MemberId::new();
        Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction: CashflowDirection::Out,
            essential: true,
            member: m,
            condition: Condition::MemberAlive(m),
            purchase_month: Date::from_ymd(2030, 1, 1).unwrap(),
            nominal_at_purchase: Currency::<USD>::new(Decimal::new(110, 0)),
            escalator_annual: 0.0,
            expected_inflation_annual: 0.0,
            payout_months: 1,
            category: "di_premium".to_string(),
            // Non-annuity (DI premium): no basis, no exclusion ⇒ no taxable split.
            investment_in_contract: Currency::<USD>::new(Decimal::ZERO),
            exclusion_fraction: 0.0,
            currency: domain::currency::CurrencyFacet::Usd,
            stream_id: None,
        })
    }

    /// A stream registration carrying a caller-supplied `stream_id` handle
    /// (ADR 0095) — the DI benefit shape, so the stop verb has a target.
    fn sample_register_with_stream_id() -> Action {
        use crate::action::{CashflowDirection, CashflowStreamRegistration};
        use cashflow::Condition;
        use domain::id::{MemberId, RecurringId};
        let m = MemberId::new();
        Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction: CashflowDirection::In,
            essential: false,
            member: m,
            condition: Condition::MemberAlive(m),
            purchase_month: Date::from_ymd(2030, 1, 1).unwrap(),
            nominal_at_purchase: Currency::<USD>::new(Decimal::new(6_750, 0)),
            escalator_annual: 0.0,
            expected_inflation_annual: 0.0,
            payout_months: 240,
            category: "di_benefit".to_string(),
            investment_in_contract: Currency::<USD>::new(Decimal::ZERO),
            exclusion_fraction: 0.0,
            currency: domain::currency::CurrencyFacet::Usd,
            stream_id: Some(RecurringId::from_path_local(7, 12)),
        })
    }

    /// A `StopCashflowStream` action (ADR 0095) — the on-schedule recovery stop.
    fn sample_stop_cashflow_stream() -> Action {
        use crate::action::{CashflowDirection, CashflowStreamStop};
        use domain::id::RecurringId;
        Action::StopCashflowStream(CashflowStreamStop {
            stream_id: RecurringId::from_path_local(7, 12),
            direction: CashflowDirection::In,
            reason: cashflow::StopReason::RecoveredFromDisability,
        })
    }

    #[test]
    fn stop_cashflow_stream_reports_its_action_kind() {
        assert_eq!(
            sample_stop_cashflow_stream().kind(),
            ActionKind::StopCashflowStream
        );
    }

    fn sample_set_housing_position() -> Action {
        Action::SetHousingPosition {
            home_value: Currency::<CAD>::new(Decimal::new(2_000_000, 0)),
            mortgage_balance: Currency::<CAD>::new(Decimal::new(1_200_000, 0)),
        }
    }

    #[test]
    fn set_housing_position_reports_its_action_kind() {
        assert_eq!(
            sample_set_housing_position().kind(),
            ActionKind::SetHousingPosition
        );
    }

    #[test]
    fn set_housing_position_round_trips_through_codec() {
        let action = sample_set_housing_position();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::SetHousingPosition");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    fn sample_realize_home_sale_gain() -> Action {
        Action::RealizeHomeSaleGain {
            member: MemberId::new(),
            taxable_gain: Currency::<USD>::new(Decimal::new(200_000, 0)),
        }
    }

    #[test]
    fn realize_home_sale_gain_reports_its_action_kind() {
        assert_eq!(
            sample_realize_home_sale_gain().kind(),
            ActionKind::RealizeHomeSaleGain
        );
    }

    #[test]
    fn realize_home_sale_gain_round_trips_through_codec() {
        let action = sample_realize_home_sale_gain();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::RealizeHomeSaleGain");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    fn sample_modify_cashflow_stream() -> Action {
        Action::ModifyCashflowStream {
            stream_id: RecurringId::from_path_local(7, 12),
            direction: CashflowDirection::In,
            amount: Currency::<USD>::new(Decimal::new(7_500, 0)),
        }
    }

    #[test]
    fn modify_cashflow_stream_reports_its_action_kind() {
        assert_eq!(
            sample_modify_cashflow_stream().kind(),
            ActionKind::ModifyCashflowStream
        );
    }

    #[test]
    fn modify_cashflow_stream_round_trips_through_codec() {
        let action = sample_modify_cashflow_stream();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ModifyCashflowStream");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn stop_cashflow_stream_round_trips_through_codec() {
        let action = sample_stop_cashflow_stream();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::StopCashflowStream");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn register_with_stream_id_round_trips_through_codec() {
        // The optional caller-supplied handle survives the codec round-trip
        // (so the runner can synthesize the started stream under that id and a
        // later stop can name it). The `None` default is exercised by the other
        // registration samples (byte-identity bar).
        let action = sample_register_with_stream_id();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::RegisterCashflowStream");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
        if let Action::RegisterCashflowStream(reg) = back {
            assert!(reg.stream_id.is_some(), "the handle must survive the codec");
        } else {
            panic!("expected a RegisterCashflowStream");
        }
    }

    #[test]
    fn register_cashflow_stream_reports_its_action_kind() {
        assert_eq!(
            sample_register_income_stream().kind(),
            ActionKind::RegisterCashflowStream
        );
        assert_eq!(
            sample_register_expense_stream().kind(),
            ActionKind::RegisterCashflowStream
        );
    }

    #[test]
    fn register_cashflow_stream_round_trips_through_codec() {
        for action in [
            sample_register_income_stream(),
            sample_register_expense_stream(),
        ] {
            let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
            assert_eq!(env.variant, "Action::RegisterCashflowStream");
            assert_eq!(env.schema_version, 12);
            let back = codec::decode(&env).expect("decode succeeds");
            assert_eq!(action, back);
        }
    }

    #[test]
    fn exogenous_debit_reports_its_action_kind() {
        use crate::action::{ExogenousDebitKind, TaxObligation};
        use cashflow::{TaxJurisdiction, TaxYear};

        let mut attribution = BTreeMap::new();
        attribution.insert(
            AccountId::new(),
            Currency::<USD>::new(Decimal::new(1_000, 0)),
        );
        let action = Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::Tax {
                payments: vec![TaxObligation {
                    jurisdiction: TaxJurisdiction::Us,
                    year: TaxYear(2027),
                    amount: Currency::<USD>::new(Decimal::new(1_000, 0)),
                }],
            },
        };
        assert_eq!(action.kind(), ActionKind::ExogenousDebit);
    }

    fn sample_exogenous_debit() -> Action {
        use crate::action::{ExogenousDebitKind, TaxObligation};
        use cashflow::{TaxJurisdiction, TaxYear};

        let mut attribution = BTreeMap::new();
        attribution.insert(
            AccountId::new(),
            Currency::<USD>::new(Decimal::new(4_200, 0)),
        );
        Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::Tax {
                payments: vec![TaxObligation {
                    jurisdiction: TaxJurisdiction::Ca,
                    year: TaxYear(2027),
                    amount: Currency::<USD>::new(Decimal::new(4_200, 0)),
                }],
            },
        }
    }

    #[test]
    fn exogenous_debit_round_trips_through_codec() {
        let action = sample_exogenous_debit();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ExogenousDebit");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    // ---- zrxu / ADR 0058: ExogenousCredit + InsurancePremium kind ----------

    fn sample_insurance_premium_debit() -> Action {
        use crate::action::ExogenousDebitKind;
        let mut attribution = BTreeMap::new();
        attribution.insert(
            AccountId::new(),
            Currency::<USD>::new(Decimal::new(1_200, 0)),
        );
        Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::InsurancePremium {
                coverage: Currency::<USD>::new(Decimal::new(1_000_000, 0)),
            },
        }
    }

    fn sample_exogenous_credit() -> Action {
        use crate::action::ExogenousCreditKind;
        let mut attribution = BTreeMap::new();
        attribution.insert(
            AccountId::new(),
            Currency::<USD>::new(Decimal::new(1_000_000, 0)),
        );
        Action::ExogenousCredit {
            per_account_attribution: attribution,
            kind: ExogenousCreditKind::InsuranceProceeds,
        }
    }

    #[test]
    fn exogenous_credit_reports_its_action_kind() {
        assert_eq!(
            sample_exogenous_credit().kind(),
            ActionKind::ExogenousCredit
        );
    }

    #[test]
    fn exogenous_credit_round_trips_through_codec() {
        let action = sample_exogenous_credit();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ExogenousCredit");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
    }

    #[test]
    fn insurance_premium_debit_round_trips_through_codec() {
        let action = sample_insurance_premium_debit();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ExogenousDebit");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
        assert_eq!(action.kind(), ActionKind::ExogenousDebit);
    }

    // ---- 7iky cash-value spike: CashValueDraw + CashValueAccretion kinds -----

    fn sample_cash_value_draw_debit() -> Action {
        use crate::action::ExogenousDebitKind;
        let mut attribution = BTreeMap::new();
        attribution.insert(AccountId::new(), Currency::<USD>::new(Decimal::new(900, 0)));
        Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::CashValueDraw,
        }
    }

    fn sample_cash_value_accretion_credit() -> Action {
        use crate::action::ExogenousCreditKind;
        let mut attribution = BTreeMap::new();
        attribution.insert(AccountId::new(), Currency::<USD>::new(Decimal::new(750, 0)));
        Action::ExogenousCredit {
            per_account_attribution: attribution,
            kind: ExogenousCreditKind::CashValueAccretion,
        }
    }

    #[test]
    fn cash_value_draw_debit_round_trips_through_codec() {
        let action = sample_cash_value_draw_debit();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ExogenousDebit");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
        assert_eq!(action.kind(), ActionKind::ExogenousDebit);
    }

    #[test]
    fn cash_value_accretion_credit_round_trips_through_codec() {
        let action = sample_cash_value_accretion_credit();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "Action::ExogenousCredit");
        assert_eq!(env.schema_version, 12);
        let back = codec::decode(&env).expect("decode succeeds");
        assert_eq!(action, back);
        assert_eq!(action.kind(), ActionKind::ExogenousCredit);
    }

    #[test]
    fn allocation_weights_helpers_round_trip_symbols_and_total() {
        let w = AllocationWeights::new([
            (Symbol::new("STOCKS"), 0.6),
            (Symbol::new("SYNTH_TIPS"), 0.4),
        ]);
        assert_eq!(w.weight_for(&Symbol::new("STOCKS")), Some(0.6));
        assert_eq!(w.weight_for(&Symbol::new("SYNTH_TIPS")), Some(0.4));
        assert_eq!(w.weight_for(&Symbol::new("BONDS")), None);
        let total = w.total_weight();
        assert!((total - 1.0).abs() < 1e-6, "total={total}");
        let symbols: Vec<&Symbol> = w.symbols().collect();
        assert_eq!(symbols.len(), 2);
    }

    /// Asserts the payload is binary (bincode), not JSON. A JSON payload would
    /// start with `{` (0x7b); bincode of a Withdrawal variant starts with the
    /// little-endian u32 variant tag (0x00). This guards against accidental
    /// reintroduction of `serde_json::to_vec` in this hot-path codec.
    #[test]
    fn codec_payload_is_bincode_not_json() {
        let action = sample_withdrawal();
        let env = codec::encode(&action, EventId::new(), ts(), ts(), actor());
        assert!(!env.payload.is_empty(), "bincode payload must be non-empty");
        assert_ne!(
            env.payload[0], b'{',
            "payload must not be JSON-encoded (would start with '{{')"
        );
        let back = codec::decode(&env).expect("bincode decode succeeds");
        assert_eq!(action, back);
    }
}

#[cfg(test)]
mod invariant_tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    proptest! {
        /// `single_account_default` leaves the attribution map empty (runtime
        /// picks the default account) and `total()` is the sum of the three
        /// categories.
        #[test]
        fn invariant_holds_for_single_account_default(
            e in 0i64..1_000_000,
            f in 0i64..1_000_000,
            d in 0i64..1_000_000,
        ) {
            let wd = WithdrawalDecision::single_account_default(
                Currency::new(Decimal::from(e)),
                Currency::new(Decimal::from(f)),
                Currency::new(Decimal::from(d)),
            );
            prop_assert!(wd.per_account_attribution.is_empty());
            prop_assert_eq!(wd.total(), Currency::new(Decimal::from(e + f + d)));
        }

        /// When `per_account_attribution` is populated to exactly the total,
        /// `WithdrawalDecision::new` accepts it (no debug_assert! fires) — the
        /// happy-path branch of the invariant check.
        #[test]
        fn invariant_holds_with_explicit_attribution(
            e in 0i64..1_000_000,
            f in 0i64..1_000_000,
            d in 0i64..1_000_000,
        ) {
            let acct = AccountId::new();
            let total = e + f + d;
            let mut attrib = BTreeMap::new();
            attrib.insert(acct, Currency::new(Decimal::from(total)));
            let _wd = WithdrawalDecision::new(
                Currency::new(Decimal::from(e)),
                Currency::new(Decimal::from(f)),
                Currency::new(Decimal::from(d)),
                attrib,
            );
        }
    }
}

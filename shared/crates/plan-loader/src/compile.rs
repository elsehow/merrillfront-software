//! Schema → EventLog compilation.
//!
//! Emits one `HouseholdEvent::Founded`, one `PersonEvent::Birthed`
//! per member, one `CashflowEvent::RecurringIncomeStarted` per income
//! stream, one `CashflowEvent::RecurringExpenseStarted` per
//! essential/flexible expense, and `IncomePlanned`/`ExpensePlanned`
//! per lump sum.
//!
//! All events are stamped with `Actor::System(SystemActor::InitialPlanIngest)`.
//! `occurred_at` = `evaluation_date` for `Founded` / `Birthed` (the
//! moment-of-record), the cashflow's `start_year` for recurring streams,
//! and the lump-sum `date` for one-off events.
//!
//! **Growth note (merrillfront-3yzi):** `real_growth_rate` on a recurring
//! cashflow is encoded as a `Recurring{Income,Expense}Modified` stream — one
//! `RecurringChange::PercentIncrease(rate)` at Jan 1 of every plan year after
//! the stream's first, through `end_year`. The projection splits the stream
//! into per-year segments at each step (`cashflow::projection::modify_stream`)
//! and the la2k guards apply: steps inherit the declared end cap and no-op on
//! a stopped stream, so a hazard stop is never resurrected by a growth step.
//! Multiplicative encoding composes with the hazard samplers' modifications
//! (`sim::income_seam` applies a positive `PercentIncrease` to both the
//! current and the unimpaired wage — a disability recovery restores the GROWN
//! wage). Negative growth is rejected on INCOME streams: a negative
//! `PercentIncrease` on a salary stream is the income seam's
//! disability-reduction signature, so a loader-emitted one would corrupt
//! hazard state. Expense growth may be negative (but > -1.0).
//!
//! ## Lot seeding (merrillfront-teq)
//!
//! When an `AccountSpec` declares `lots_file:`, the CSV is parsed at
//! compile time and each STK row is seeded as a `TradeEvent::Buy`.
//! The `Contributed` amount is inflated by `sum(CostBasisMoney)` so
//! that the per-Buy cash deduction (`unit_cost × quantity`) leaves the
//! account balance exactly equal to the declared `balance:` field
//! (the market-value source of truth). Without `lots_file`, one
//! synthetic lot (`basis_per_unit = 1.0`, acquired 2 years before
//! evaluation date) is seeded via the same mechanism, yielding zero
//! realized gain on withdrawal.

use crate::schema::{
    AccountTypeYaml, CadenceYaml, CurrencyYaml, EmployerYaml, GoalSpec, GoalUnitYaml,
    LumpSumCategory, Plan, SexYaml, TaxCharacterYaml,
};
use cashflow::CashflowEvent;
use cashflow::event::{HousingTier, Period};
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::account_type::AccountType;
use domain::asset_class::AssetClass;
use domain::country::CountryCode;
use domain::currency::{CAD, Currency, CurrencyFacet, USD};
use domain::household::HouseholdRole;
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId, RecurringId};
use domain::quantity::{Quantity, Share};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use smol_str::SmolStr;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum CompileError {
    #[error("known current rent: {0}")]
    KnownRent(String),
    #[error("invalid opening basis: {0}")]
    OpeningBasis(String),
    #[error("invalid opening tax-year state: {0}")]
    OpeningTaxYear(String),
    #[error("plan must declare at least one member")]
    NoMembers,
    #[error("lump_sum or income references unknown member '{0}'")]
    UnknownMember(String),
    #[error("invalid date in plan")]
    InvalidDate,
    #[error("invalid amount '{0}' (NaN, Inf, or out of Decimal range)")]
    InvalidAmount(f64),
    #[error("top-level plan must declare `evaluation_date`")]
    MissingEvaluationDate,
    #[error(
        "plan declares both `accounts:` and a non-zero `initial_wealth:`; \
         these are mutually exclusive — `accounts:` describes the portfolio \
         per-account, `initial_wealth:` synthesizes a single Taxable account"
    )]
    AccountsAndInitialWealthConflict,
    #[error("account '{account}' references unknown owner '{owner}'")]
    UnknownAccountOwner { account: String, owner: String },
    /// CSV lots file could not be opened or read.
    #[error("account '{account}': cannot read lots_file '{path}': {source}")]
    LotsFileIo {
        account: String,
        path: String,
        source: std::io::Error,
    },
    /// CSV lots file is malformed or missing required columns.
    #[error("account '{account}': lots_file '{path}': {message}")]
    LotsFileParse {
        account: String,
        path: String,
        message: String,
    },
    /// Sum of PositionValue in lots CSV differs from declared balance by more
    /// than $1.00.
    #[error(
        "account '{account}': lots_file position-value sum {sum:.2} differs \
         from declared balance {balance:.2} by more than $1.00"
    )]
    LotsBalanceMismatch {
        account: String,
        sum: f64,
        balance: f64,
    },
    /// `equity_fraction` on an account is outside the valid `[0, 1]` range
    /// (ADR 0043).
    #[error(
        "account '{account}': equity_fraction {value} is out of range; \
         must be between 0.0 and 1.0 inclusive"
    )]
    EquityFractionOutOfRange { account: String, value: f64 },
    /// A lots-free account declares no `balance:` (ADR 0107). `balance:` is
    /// optional only when a `lots_file:` supplies the account's value.
    #[error(
        "account '{account}': no balance — `balance:` is required unless a \
         `lots_file:` supplies the account's value"
    )]
    MissingBalance { account: String },
    #[error(
        "cash account '{account}': balance must be finite and nonnegative; borrowing needs an explicit liability"
    )]
    InvalidCashBalance { account: String },
    /// Income stream's `employer` regime contradicts its `tax_character`.
    /// `SelfEmployed` requires `self_employment_net`; `Canadian`/`Us`
    /// require `employment_salary`. See merrillfront-9zk.61.
    #[error(
        "income '{stream}': employer {employer:?} is inconsistent with \
         tax_character {tax_character:?}; self_employed requires \
         self_employment_net, canadian/us require employment_salary"
    )]
    EmployerTaxCharacterMismatch {
        stream: String,
        employer: crate::schema::EmployerYaml,
        tax_character: Option<TaxCharacterYaml>,
    },
    /// More than two adults declared at the household level. Auto-marriage
    /// (ADR 0046 spousal rollover keys off `MarriageRecorded`) supports
    /// exactly two adults; emitting nothing would be a silent correctness
    /// hole, so reject rather than guess who is married to whom.
    #[error(
        "unsupported household shape: {count} adults declared; auto-marriage supports exactly two"
    )]
    UnsupportedAdultCount { count: usize },
    /// `real_growth_rate` is non-finite, or ≤ -1.0 (a step factor `1 + rate`
    /// of zero or below would zero / sign-flip the stream).
    #[error("'{stream}': real_growth_rate {rate} is invalid; must be finite and > -1.0")]
    InvalidGrowthRate { stream: String, rate: f64 },
    /// Negative growth on an INCOME stream. The income seam
    /// (`sim::income_seam`) treats a negative `PercentIncrease` on a salary
    /// stream as a disability reduction (records an in-force loss the
    /// recovery later clears), so loader-emitted negative steps would corrupt
    /// hazard state. Encode a planned income decline as separate streams.
    #[error(
        "income '{stream}': negative real_growth_rate {rate} is unsupported — \
         a negative PercentIncrease on a salary stream is the income seam's \
         disability-reduction signature; encode planned decline as separate \
         streams with distinct amounts instead"
    )]
    NegativeIncomeGrowth { stream: String, rate: f64 },
    /// Two goals (ADR 0076) share an `id`; ids must be unique — they tag the
    /// per-goal `NativeScore` and the leximin comparison.
    #[error("duplicate goal id '{0}'")]
    GoalDuplicateId(String),
    /// A goal declares a `jnd` outside `[0,1]`; it lives on the native [0,1]
    /// fraction-of-goal-achieved scale (ADR 0076 Decision 4).
    #[error("goal '{goal}': jnd {jnd} is out of range; must be in [0,1]")]
    GoalJndOutOfRange { goal: String, jnd: f64 },
    /// Two goals share a `priority`; the leximin walk needs a total order over
    /// the ordinal priority (ADR 0076 Decision 2).
    #[error("goals '{a}' and '{b}' share priority {priority}; priorities must be distinct")]
    GoalDuplicatePriority { a: String, b: String, priority: u32 },
    /// A goal binds a `line` that is not a declared `expenses.flexible` cashflow.
    /// Goals bind the market-contingent PREMIUM (flexible); the essential floor
    /// is the always-funded guarantee and is never a goal (ADR 0076
    /// pool-provenance — the waterfall pool is flexible-only).
    #[error(
        "goal '{goal}' binds line '{line}', which is not a declared expenses.flexible \
         cashflow (goals bind flexible premium lines, never essential/income/unknown)"
    )]
    GoalLineNotFlexible { goal: String, line: String },
    /// A flexible line is bound more than once; the waterfall would double-count
    /// its funding.
    #[error("line '{line}' is bound more than once (by '{a}' and '{b}')")]
    GoalLineBoundTwice { line: String, a: String, b: String },
    /// A declared `expenses.flexible` line is bound by **no** goal. When a plan
    /// declares any goals it opts into goal-scoring, so the flexible pool must be
    /// a TOTAL partition over goals — every premium recorded as a goal, none
    /// "disappearing into unbound flex" (funded by the sim, yet never scored). A
    /// plan that declares no goals is exempt (it does not goal-score).
    #[error(
        "flexible line '{line}' is not bound to any goal; when a plan declares goals, \
         every expenses.flexible line must be bound to exactly one goal \
         (no unbound flex — bind it to a goal, or move it to essential)"
    )]
    FlexLineUnbound { line: String },
    /// A goal binding group lists no lines.
    #[error("goal '{goal}' has a binding group with no lines")]
    GoalEmptyBinding { goal: String },
    /// A `fraction_of_claimants_cleared` goal's bindings do not tag exactly the
    /// claimants `0..claimants`, once each. Without correct per-claimant tags the
    /// scorer degenerates to a constant 1.0 (the always-cleared bug) — so this is
    /// a hard compile error, not a silent misscore (ADR 0076 inc 2 finding).
    #[error(
        "goal '{goal}' is fraction_of_claimants_cleared with claimants={claimants}, but its \
         bindings do not tag exactly claimants 0..{claimants} once each \
         (each claimant needs its own binding group, or the goal scores a constant 1.0)"
    )]
    GoalClaimantBindingMismatch { goal: String, claimants: u32 },
    /// A `housing_needs:` phase failed to resolve against the home-cost anchor
    /// table — unknown neighbourhood/type, bad percentile, or a World-B spec with
    /// no rent comp. The loader fails loudly rather than imputing (ADR 0074 Dec 1).
    #[error("housing_needs: {0}")]
    HomeCost(#[from] home_cost::HomeCostError),
    /// A `housing_needs:` FLEX tier (ADR 0074 tiered-ladder) could not desugar:
    /// the essential floor or a `rent` rung is World-B (not rentable), or a `rent`
    /// rung is no costlier than the floor (no premium to fund).
    #[error("housing_needs flex_tier: {0}")]
    HousingFlexTier(String),
    /// Appending a compiled event to the log failed. The compile path builds an
    /// `EventLog::in_memory()` (whose append is I/O-free), so this is
    /// unreachable in practice — but the compile path returns `Result`, so it
    /// propagates rather than panics.
    #[error("event log append failed: {0}")]
    EventLog(#[from] events::EventLogError),
}

/// Convert a schema-level `chrono::NaiveDate` into the domain [`Date`],
/// mapping any failure onto [`CompileError::InvalidDate`].
fn to_domain_date(d: chrono::NaiveDate) -> Result<Date, CompileError> {
    use chrono::Datelike;
    Date::from_ymd(d.year(), d.month(), d.day()).map_err(|_| CompileError::InvalidDate)
}

/// Validate an income stream's `employer` ⇔ `tax_character` consistency.
/// Absent `employer` (non-payroll income) skips validation. When present:
/// `SelfEmployed` requires `tax_character: SelfEmploymentNet`;
/// `Canadian`/`Us` require `EmploymentSalary`. Mirrors the decompose-and-
/// derive design (merrillfront-9zk.61): the YAML can't be self-contradictory.
fn validate_employer_consistency(
    inc: &crate::schema::RecurringCashflow,
) -> Result<(), CompileError> {
    use crate::schema::EmployerYaml;
    let Some(employer) = inc.employer else {
        return Ok(());
    };
    let consistent = match employer {
        EmployerYaml::SelfEmployed => {
            matches!(inc.tax_character, Some(TaxCharacterYaml::SelfEmploymentNet))
        }
        EmployerYaml::Canadian | EmployerYaml::Us => {
            matches!(inc.tax_character, Some(TaxCharacterYaml::EmploymentSalary))
        }
    };
    if consistent {
        Ok(())
    } else {
        Err(CompileError::EmployerTaxCharacterMismatch {
            stream: inc.name.clone(),
            employer,
            tax_character: inc.tax_character,
        })
    }
}

/// Per-month compiled data from a child plan, evaluated over the
/// parent's horizon. Month index 0 = parent's evaluation_date.
///
/// All values in real USD per month (annual ÷ 12, flat — same
/// limitation as the parent plan loader: growth rates are ignored
/// for the spike; a follow-up can add real growth encoding).
#[derive(Debug, Clone)]
pub struct ChildPlanData {
    pub name: String,
    pub birth_year: i32,
    pub hr_delta: f64,
    /// essential + flexible combined, per month, real USD.
    pub plan_target_per_month: Vec<f64>,
    /// child's own income, per month, real USD.
    pub income_per_month: Vec<f64>,
}

/// Per-account-type default equity fraction for synthetic sleeve seeding
/// (ADR 0043), used when an account declares neither `lots_file` nor an
/// explicit `equity_fraction`. Taxable / Roth / TFSA / 529 / CA-non-registered
/// default to all-equity (1.0); tax-deferred and cash accounts default to
/// all-bond (0.0), reflecting asset-located fixed income.
fn default_equity_fraction(t: AccountType) -> f64 {
    use AccountType::*;
    match t {
        Taxable | CaNonRegistered | RothIra | Tfsa | Plan529 { .. } => 1.0,
        // Non-market: cash value has no market sleeve, so seed it all-bond
        // (no equity) — it is never rebalanced (merrillfront-7iky).
        Plan457b | Ucrp | Rrsp | TraditionalIra | Plan401k | Hsa | Cash | InsuranceCashValue => 0.0,
    }
}

#[cfg(test)]
mod account_allocation_tests {
    use super::account_allocation;
    use crate::schema::{AccountSpec, AccountTypeYaml, CurrencyYaml};

    fn acct(account_type: AccountTypeYaml, equity_fraction: Option<f64>) -> AccountSpec {
        AccountSpec {
            name: "acct".into(),
            owner: "example_primary".into(),
            retirement_facts: None,
            account_type,
            balance: Some(1000.0),
            lots_file: None,
            opening_basis_file: None,
            opening_basis: None,
            allocation: None,
            equity_fraction,
            currency: CurrencyYaml::Usd,
            native_balance: None,
        }
    }

    #[test]
    fn cash_type_account_is_all_cash() {
        // A cash-type account is entirely cash, even with a stray equity_fraction.
        let a = account_allocation(&acct(AccountTypeYaml::Cash, Some(1.0)), None).unwrap();
        assert_eq!((a.equity_usd, a.bond_usd, a.cash_usd), (0.0, 0.0, 1000.0));
    }

    #[test]
    fn explicit_equity_fraction_splits_equity_bond() {
        let a = account_allocation(&acct(AccountTypeYaml::Taxable, Some(0.6)), None).unwrap();
        assert_eq!(a.equity_usd, 600.0);
        assert_eq!(a.bond_usd, 400.0);
        assert_eq!(a.cash_usd, 0.0);
    }

    #[test]
    fn falls_back_to_per_type_default() {
        // ADR 0043 defaults: taxable/Roth all-equity, tax-deferred all-bond.
        let tx = account_allocation(&acct(AccountTypeYaml::Taxable, None), None).unwrap();
        assert_eq!((tx.equity_usd, tx.bond_usd), (1000.0, 0.0));
        let roth = account_allocation(&acct(AccountTypeYaml::RothIra, None), None).unwrap();
        assert_eq!((roth.equity_usd, roth.bond_usd), (1000.0, 0.0));
        let p457 = account_allocation(&acct(AccountTypeYaml::Plan457b, None), None).unwrap();
        assert_eq!((p457.equity_usd, p457.bond_usd), (0.0, 1000.0));
    }
}

#[cfg(test)]
mod ending_cash_tests {
    use super::read_ending_cash_usd;
    use std::io::Write;

    fn write_tmp(name: &str, body: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!("mf_ending_cash_{name}.csv"));
        let mut f = std::fs::File::create(&path).unwrap();
        f.write_all(body.as_bytes()).unwrap();
        path
    }

    #[test]
    fn prefers_base_summary_so_foreign_cash_is_included() {
        // BASE_SUMMARY is the total cash in base (USD) — it folds in the CAD row,
        // so reading it (not the USD row alone) keeps foreign cash from vanishing.
        let path = write_tmp(
            "base_summary",
            "\"CurrencyPrimary\",\"EndingCash\",\"EndingCashSecurities\"\n\
             \"BASE_SUMMARY\",\"94165.54\",\"94165.54\"\n\
             \"CAD\",\"100000\",\"100000\"\n\
             \"USD\",\"23726.54\",\"23726.54\"\n\
             \"Symbol\",\"PositionValue\"\n\
             \"VTI\",\"1000\"\n",
        );
        assert_eq!(read_ending_cash_usd(&path), 94165.54);
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn falls_back_to_usd_row_when_no_summary() {
        let path = write_tmp(
            "usd_only",
            "\"CurrencyPrimary\",\"EndingCash\"\n\
             \"USD\",\"1241.66\"\n\
             \"Symbol\",\"PositionValue\"\n",
        );
        assert_eq!(read_ending_cash_usd(&path), 1241.66);
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn zero_when_unreadable_or_absent() {
        assert_eq!(
            read_ending_cash_usd(std::path::Path::new("/nope/x.csv")),
            0.0
        );
    }
}

/// Hurd-Rohwedder annual decline rate derived from household structure.
/// 0.024 for couples (2+ members), 0.017 for singles (1 member). Source:
/// Hurd & Rohwedder 2023, Table 3.1.
pub fn hr_delta_from_members(plan: &crate::schema::Plan) -> f64 {
    if plan.members.len() >= 2 {
        0.024
    } else {
        0.017
    }
}

/// Project a `Plan` (used as a child plan / beneficiary's lifecycle
/// forecast) into per-month vectors over the parent's horizon.
///
/// The primary (first-listed) member's `name` and `birth_year` define
/// the beneficiary identity. Additional members contribute only to the
/// H-R household-type derivation. `parent_eval_date` overrides any
/// `evaluation_date` declared in the child plan's YAML — when scoring
/// gift adequacy, the parent's time origin is authoritative.
pub fn compile_child_plan(
    plan: crate::schema::Plan,
    parent_eval_date: chrono::NaiveDate,
    horizon_months: u32,
) -> Result<ChildPlanData, CompileError> {
    use chrono::Datelike;
    if plan.members.is_empty() {
        return Err(CompileError::NoMembers);
    }
    let primary = &plan.members[0];
    let name = primary.name.clone();
    let birth_year = primary.birth_year;
    let hr_delta = hr_delta_from_members(&plan);

    let eval_year = parent_eval_date.year();
    let eval_month = parent_eval_date.month() as i32;

    let monthly_amount = |cf: &crate::schema::RecurringCashflow, m: u32| -> f64 {
        let cur_year = eval_year + (eval_month - 1 + m as i32) / 12;
        let start = cf.start_year.unwrap_or(i32::MIN);
        if cur_year < start || cur_year > cf.end_year {
            return 0.0;
        }
        cf.amount_per_yr / 12.0
    };

    let mut plan_target_per_month = vec![0.0_f64; horizon_months as usize];
    let mut income_per_month = vec![0.0_f64; horizon_months as usize];

    // Outbound gifts (`beneficiary: Some(_)`) are this member's
    // obligations TO others, not consumption needs. Excluding them
    // from `plan_target` avoids triple-counting at d>=2: a child→
    // grandkid gift would otherwise inflate the child's plan_target
    // (here), the grandkid's `gift_target_per_month` (extract_gift_
    // targets_by_donor), AND root's flex envelope (parent.plan.
    // expenses.flexible via expand_descendants propagation).
    let is_own_consumption = |cf: &crate::schema::RecurringCashflow| cf.beneficiary.is_none();

    for m in 0..horizon_months {
        let mut target = 0.0_f64;
        for cf in plan
            .expenses
            .essential
            .iter()
            .filter(|cf| is_own_consumption(cf))
        {
            target += monthly_amount(cf, m);
        }
        for cf in plan
            .expenses
            .flexible
            .iter()
            .filter(|cf| is_own_consumption(cf))
        {
            target += monthly_amount(cf, m);
        }
        plan_target_per_month[m as usize] = target;

        let mut income = 0.0_f64;
        for cf in &plan.income {
            income += monthly_amount(cf, m);
        }
        income_per_month[m as usize] = income;
    }

    Ok(ChildPlanData {
        name,
        birth_year,
        hr_delta,
        plan_target_per_month,
        income_per_month,
    })
}

#[cfg(test)]
mod child_tests {
    use super::*;
    use crate::schema::{Expenses, Member, Plan, SexYaml};
    use chrono::NaiveDate;

    fn minimal_child_plan() -> Plan {
        Plan {
            evaluation_date: None,
            opening_tax_year: None,
            initial_wealth: 0.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![Member {
                name: "child1".to_string(),
                birth_year: 2027,
                sex: SexYaml::Male,
                descendants: vec![],
            }],
            income: vec![crate::schema::RecurringCashflow {
                name: "career".to_string(),
                member: None,
                amount_per_yr: 72000.0,
                start_year: Some(2050),
                end_year: 2092,
                real_growth_rate: 0.0,
                priority: 0,
                beneficiary: None,
                tax_character: None,
                employer: None,
                currency: None,
                label: None,
                description: None,
                cadence: None,
            }],
            expenses: Expenses {
                essential: vec![crate::schema::RecurringCashflow {
                    name: "housing".to_string(),
                    member: None,
                    amount_per_yr: 36000.0,
                    start_year: None,
                    end_year: 2100,
                    real_growth_rate: 0.0,
                    priority: 0,
                    beneficiary: None,
                    tax_character: None,
                    employer: None,
                    currency: None,
                    label: None,
                    description: None,
                    cadence: None,
                }],
                flexible: vec![],
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![],
        }
    }

    #[test]
    fn compile_child_plan_correct_hr_delta_single_when_one_member() {
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let data = compile_child_plan(minimal_child_plan(), eval, 12).unwrap();
        // One member → single → 0.017.
        assert!((data.hr_delta - 0.017).abs() < 1e-12);
    }

    #[test]
    fn compile_child_plan_hr_delta_couple_when_two_members() {
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let mut plan = minimal_child_plan();
        plan.members.push(Member {
            name: "child1_partner".to_string(),
            birth_year: 2029,
            sex: SexYaml::Female,
            descendants: vec![],
        });
        let data = compile_child_plan(plan, eval, 12).unwrap();
        assert!((data.hr_delta - 0.024).abs() < 1e-12);
    }

    #[test]
    fn compile_child_plan_income_zero_before_career_starts() {
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let data = compile_child_plan(minimal_child_plan(), eval, 12).unwrap();
        assert_eq!(data.income_per_month.len(), 12);
        for m in 0..12 {
            assert!((data.income_per_month[m]).abs() < 1e-9, "month {m}");
        }
    }

    #[test]
    fn compile_child_plan_essential_target_active_before_child_earns() {
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let data = compile_child_plan(minimal_child_plan(), eval, 12).unwrap();
        for m in 0..12 {
            assert!(
                (data.plan_target_per_month[m] - 3000.0).abs() < 1.0,
                "month {m}: expected ~3000, got {}",
                data.plan_target_per_month[m]
            );
        }
    }

    #[test]
    fn compile_child_plan_derives_name_from_first_member() {
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let data = compile_child_plan(minimal_child_plan(), eval, 12).unwrap();
        assert_eq!(data.name, "child1");
    }

    #[test]
    fn compile_child_plan_excludes_outbound_gifts_from_target() {
        // Outbound gifts (`beneficiary: Some(_)`) are obligations TO
        // others, not own consumption needs — they must be excluded
        // from plan_target_per_month to avoid double-counting at d>=2
        // (where the recursion adds gift cashflows into the donor's
        // standalone plan).
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        let mut plan = minimal_child_plan();
        // $36k/yr essentials = $3000/mo own consumption.
        // Add a $24k/yr outbound gift (= $2000/mo) tagged with a beneficiary.
        plan.expenses
            .flexible
            .push(crate::schema::RecurringCashflow {
                name: "gift_to_recipient".to_string(),
                member: Some("child1".to_string()),
                amount_per_yr: 24000.0,
                start_year: None,
                end_year: 2100,
                real_growth_rate: 0.0,
                priority: 1,
                beneficiary: Some("recipient".to_string()),
                tax_character: None,
                employer: None,
                currency: None,
                label: None,
                description: None,
                cadence: None,
            });
        let data = compile_child_plan(plan, eval, 12).unwrap();
        // plan_target should be $3000/mo (only essentials),
        // NOT $5000/mo (essentials + outbound gift).
        for m in 0..12 {
            assert!(
                (data.plan_target_per_month[m] - 3000.0).abs() < 1.0,
                "month {m}: outbound gifts must be excluded from plan_target; expected ~3000, got {}",
                data.plan_target_per_month[m]
            );
        }
    }
}

#[cfg(test)]
mod employer_validation_tests {
    use super::*;
    use crate::schema::{EmployerYaml, Expenses, Member, Plan, SexYaml};
    use chrono::NaiveDate;

    /// A plan with a single income stream whose employer/tax_character can be
    /// set by the caller. Used to exercise the consistency validator.
    fn plan_with_income(
        employer: Option<EmployerYaml>,
        tax_character: Option<TaxCharacterYaml>,
    ) -> Plan {
        Plan {
            evaluation_date: Some(NaiveDate::from_ymd_opt(2026, 5, 1).unwrap()),
            opening_tax_year: None,
            initial_wealth: 0.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![Member {
                name: "example_primary".to_string(),
                birth_year: 1985,
                sex: SexYaml::Male,
                descendants: vec![],
            }],
            income: vec![crate::schema::RecurringCashflow {
                name: "salary".to_string(),
                member: Some("example_primary".to_string()),
                amount_per_yr: 32000.0,
                start_year: None,
                end_year: 2039,
                real_growth_rate: 0.0,
                priority: 0,
                beneficiary: None,
                tax_character,
                employer,
                currency: None,
                label: None,
                description: None,
                cadence: None,
            }],
            expenses: Expenses {
                essential: vec![],
                flexible: vec![],
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![],
        }
    }

    #[test]
    fn rejects_canadian_employer_with_self_employment_tax_character() {
        // employer: canadian must pair with employment_salary, not
        // self_employment_net — this combination is self-contradictory.
        let plan = plan_with_income(
            Some(EmployerYaml::Canadian),
            Some(TaxCharacterYaml::SelfEmploymentNet),
        );
        let err = compile(plan).unwrap_err();
        assert!(
            matches!(err, CompileError::EmployerTaxCharacterMismatch { .. }),
            "expected EmployerTaxCharacterMismatch, got {err:?}"
        );
    }

    #[test]
    fn accepts_self_employed_employer_with_self_employment_tax_character() {
        let plan = plan_with_income(
            Some(EmployerYaml::SelfEmployed),
            Some(TaxCharacterYaml::SelfEmploymentNet),
        );
        assert!(compile(plan).is_ok());
    }

    #[test]
    fn accepts_canadian_employer_with_employment_salary() {
        let plan = plan_with_income(
            Some(EmployerYaml::Canadian),
            Some(TaxCharacterYaml::EmploymentSalary),
        );
        assert!(compile(plan).is_ok());
    }

    #[test]
    fn accepts_absent_employer() {
        // Non-payroll income (dividends, etc.): no employer, no validation.
        let plan = plan_with_income(None, Some(TaxCharacterYaml::OrdinaryInterest));
        assert!(compile(plan).is_ok());
    }
}

/// The equity / bond / cash split of one account's market value, in real USD at
/// the evaluation date (ADR 0107). Feeds the read-model's OPTIMIZE view. `equity`
/// and `bond` come from the holdings (lots classified by [`AssetClass::classify_symbol`],
/// or the account's `equity_fraction` / per-type default); `cash` is the account's
/// broker `EndingCash` (lots-backed accounts) or the whole balance of a cash-type
/// account. The three sum to the account's total market value.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AccountAllocation {
    pub equity_usd: f64,
    pub bond_usd: f64,
    pub cash_usd: f64,
}

impl AccountAllocation {
    /// Total market value across the three classes.
    pub fn total_usd(&self) -> f64 {
        self.equity_usd + self.bond_usd + self.cash_usd
    }
}

/// Resolve an account's `lots_file` against the plan directory, applying the same
/// path-traversal guard the seeding path uses (a `lots_file` must stay within the
/// plan dir). With no `plan_dir` (in-memory plans) the relative path is returned
/// as-is. Factored out so seeding and the read-model resolve identically.
fn resolve_lots_path(
    account_name: &str,
    lots_file_rel: &str,
    plan_dir: Option<&Path>,
) -> Result<std::path::PathBuf, CompileError> {
    let csv_path = match plan_dir {
        Some(base) => base.join(lots_file_rel),
        None => std::path::PathBuf::from(lots_file_rel),
    };
    if let Some(base) = plan_dir {
        let canonical_csv = csv_path.canonicalize().unwrap_or_else(|_| csv_path.clone());
        let canonical_base = base.canonicalize().unwrap_or_else(|_| base.to_path_buf());
        if !canonical_csv.starts_with(&canonical_base) {
            return Err(CompileError::LotsFileParse {
                account: account_name.to_string(),
                path: lots_file_rel.to_string(),
                message: "lots_file must be a relative path within the plan directory".to_string(),
            });
        }
    }
    Ok(csv_path)
}

/// Read the account's total `EndingCash` in the base currency (USD) from an IBKR
/// export's cash-summary preamble (the `CurrencyPrimary,EndingCash,…` section
/// before the positions). Prefers the `BASE_SUMMARY` row — the broker's total
/// cash across every currency expressed in the account base (USD), so foreign
/// cash (e.g. a CAD balance) is included at the broker's snapshot FX rate rather
/// than dropped. Falls back to the `USD` row when there is no summary row. Cash
/// is additive and best-effort — returns `0.0` if unreadable — never a
/// load-bearing balance input.
///
/// (Foreign cash is folded to USD-equivalent here, not currency-tagged; the sim
/// then holds it on the USD safe sleeve. Fine for an eval-date snapshot; a
/// per-currency cash model would be a separate change.)
fn read_ending_cash_usd(csv_path: &Path) -> f64 {
    let Ok(raw) = std::fs::read_to_string(csv_path) else {
        return 0.0;
    };
    let mut header: Option<Vec<String>> = None;
    let mut base_summary: Option<f64> = None;
    let mut usd: Option<f64> = None;
    let ending_cash = |h: &[String], fields: &[String]| -> Option<f64> {
        let idx = h.iter().position(|c| c == "EndingCash")?;
        fields.get(idx)?.parse::<f64>().ok()
    };
    for line in raw.lines() {
        let fields: Vec<String> = line
            .split(',')
            .map(|f| f.trim().trim_matches('"').to_string())
            .collect();
        match fields.first().map(String::as_str) {
            Some("CurrencyPrimary") => header = Some(fields),
            Some("BASE_SUMMARY") => {
                if let Some(h) = &header {
                    base_summary = ending_cash(h, &fields);
                }
            }
            Some("USD") => {
                if let Some(h) = &header {
                    usd = ending_cash(h, &fields);
                }
            }
            // The positions section has begun; the cash preamble is done.
            Some("Symbol") => break,
            _ => {}
        }
    }
    base_summary.or(usd).unwrap_or(0.0)
}

/// The equity / bond / cash breakdown of an account (ADR 0107), for the
/// read-model. Precedence mirrors the sim's seeding:
/// - **Cash-type account** → the whole balance is cash.
/// - **`lots_file`** → classify each STK lot via [`AssetClass::classify_symbol`]
///   (BSV → bond, broad equity ETFs / single names → equity), plus the account's
///   `EndingCash` as cash.
/// - **`equity_fraction`** → split the balance equity/bond by that fraction.
/// - **neither** → the per-account-type default (taxable/Roth all-equity;
///   tax-deferred all-bond), the same defaults `compile` seeds.
pub fn account_allocation(
    spec: &crate::schema::AccountSpec,
    plan_dir: Option<&Path>,
) -> Result<AccountAllocation, CompileError> {
    let compiled_type = AccountType::from(spec.account_type);
    // Lots-backed accounts derive their value from the lots (balance optional);
    // every other account needs a declared `balance:`.
    let require_balance = || {
        spec.balance.ok_or_else(|| CompileError::MissingBalance {
            account: spec.name.clone(),
        })
    };
    // A cash-type account is entirely cash, regardless of any equity_fraction.
    if compiled_type == AccountType::Cash {
        return Ok(AccountAllocation {
            equity_usd: 0.0,
            bond_usd: 0.0,
            cash_usd: require_balance()?,
        });
    }
    if let Some(lots_file_rel) = &spec.lots_file {
        let csv_path = resolve_lots_path(&spec.name, lots_file_rel, plan_dir)?;
        let rows = parse_lots_csv(&spec.name, lots_file_rel, &csv_path)?;
        let mut equity_usd = 0.0;
        let mut bond_usd = 0.0;
        for row in &rows {
            match AssetClass::classify_symbol(&Symbol::new(row.symbol.as_str())) {
                AssetClass::Bond => bond_usd += row.position_value,
                _ => equity_usd += row.position_value,
            }
        }
        return Ok(AccountAllocation {
            equity_usd,
            bond_usd,
            cash_usd: read_ending_cash_usd(&csv_path),
        });
    }
    let balance = require_balance()?;
    let eqf = spec
        .equity_fraction
        .unwrap_or_else(|| default_equity_fraction(compiled_type));
    Ok(AccountAllocation {
        equity_usd: eqf * balance,
        bond_usd: (1.0 - eqf) * balance,
        cash_usd: 0.0,
    })
}

/// One parsed row from an IBKR CSV lots export that passes the STK filter.
#[derive(Debug, Clone)]
struct CsvLotRow {
    symbol: String,
    quantity: Decimal,
    position_value: f64,
    cost_basis: f64,
    /// Acquisition date parsed from `HoldingPeriodDateTime` (YYYYMMDD).
    acquired_at: Date,
    /// Actual OpenDateTime, never inferred from the adjusted holding period.
    purchased_at: Option<Date>,
    source: portfolio::events::ReportedLotSource,
}

/// Project the canonical sleeve classification for each reported security.
/// Consumers must not carry another bond-symbol list.
pub fn account_security_classes(
    spec: &crate::schema::AccountSpec,
    plan_dir: Option<&Path>,
) -> Result<std::collections::BTreeMap<String, String>, CompileError> {
    let Some(relative) = &spec.lots_file else {
        return Ok(Default::default());
    };
    let path = resolve_lots_path(&spec.name, relative, plan_dir)?;
    Ok(parse_lots_csv(&spec.name, relative, &path)?
        .into_iter()
        .map(|row| {
            let class = AssetClass::classify_symbol(&Symbol::new(&row.symbol));
            (row.symbol, format!("{class:?}"))
        })
        .collect())
}

/// Parse an IBKR `Portfolio_Positions_With_Cash.csv` (or similar export)
/// into a vec of [`CsvLotRow`]. Only rows with `AssetClass == "STK"` are
/// returned; cash summary rows, FX rows, and blank lines are silently
/// skipped. Returns `CompileError::LotsFileParse` for structural issues
/// (bad header, unparseable numeric field, malformed date).
fn parse_lots_csv(
    account_name: &str,
    path: &str,
    csv_path: &Path,
) -> Result<Vec<CsvLotRow>, CompileError> {
    // Every structural failure in this parser wraps the same account/path
    // context — build the variant in one place.
    let parse_err = |message: String| CompileError::LotsFileParse {
        account: account_name.to_string(),
        path: path.to_string(),
        message,
    };

    let raw = std::fs::read_to_string(csv_path).map_err(|e| CompileError::LotsFileIo {
        account: account_name.to_string(),
        path: path.to_string(),
        source: e,
    })?;
    crate::broker_evidence::inputs(csv_path).map_err(parse_err)?;
    // Hash the exact bytes parsed below. Quote refreshes use opening-trade
    // valuation requests and do not replace this historical source identity.
    let positions_sha256 = {
        use sha2::{Digest, Sha256};
        format!("{:x}", Sha256::digest(raw.as_bytes()))
    };
    // IBKR exports have a multi-section preamble (currency summary rows)
    // before the actual position header. Scan forward to the line whose
    // first field is "Symbol" — that is the real header row.
    let start = raw
        .lines()
        .position(|l| {
            let first = l.split(',').next().unwrap_or("").trim().trim_matches('"');
            first == "Symbol"
        })
        .map(|idx| raw.lines().take(idx).map(|l| l.len() + 1).sum::<usize>())
        .unwrap_or(0);
    let mut rdr = csv::ReaderBuilder::new()
        .has_headers(true)
        .flexible(true)
        .trim(csv::Trim::All)
        .from_reader(&raw.as_bytes()[start..]);

    // Locate required column indices.
    let headers = rdr
        .headers()
        .map_err(|e| parse_err(format!("cannot read CSV headers: {e}")))?;

    let find_col = |name: &str| -> Result<usize, CompileError> {
        headers
            .iter()
            .position(|h| h.trim_matches('"') == name)
            .ok_or_else(|| parse_err(format!("required column '{name}' not found in headers")))
    };

    let col_symbol = find_col("Symbol")?;
    let col_quantity = find_col("Quantity")?;
    let col_position_value = find_col("PositionValue")?;
    let col_cost_basis = find_col("CostBasisMoney")?;
    let col_asset_class = find_col("AssetClass")?;
    let col_holding_period = find_col("HoldingPeriodDateTime")?;
    let col_open_datetime = find_col("OpenDateTime")?;
    let col_transaction = headers.iter().position(|h| h == "OriginatingTransactionID");
    let col_order = headers.iter().position(|h| h == "OriginatingOrderID");

    let mut rows = Vec::new();
    let mut security_row = 0;
    for (row_idx, result) in rdr.records().enumerate() {
        let record =
            result.map_err(|e| parse_err(format!("row {row_idx}: CSV read error: {e}")))?;

        // Skip non-STK rows (cash, FX, header continuation lines, etc.).
        let asset_class = record
            .get(col_asset_class)
            .unwrap_or("")
            .trim_matches('"')
            .trim();
        if asset_class != "STK" {
            continue;
        }
        let position_row = security_row;
        security_row += 1;

        let parse_f64 = |col: usize, field: &str| -> Result<f64, CompileError> {
            let raw = record
                .get(col)
                .unwrap_or("")
                .trim_matches('"')
                .trim()
                .replace(',', "");
            raw.parse::<f64>().map_err(|_| {
                parse_err(format!(
                    "row {row_idx}: field '{field}' is not a valid number: '{raw}'"
                ))
            })
        };

        let symbol = record
            .get(col_symbol)
            .unwrap_or("")
            .trim_matches('"')
            .trim()
            .to_string();
        let position_value = parse_f64(col_position_value, "PositionValue")?;
        let cost_basis = parse_f64(col_cost_basis, "CostBasisMoney")?;

        // Skip zero-value STK rows (expired options, warrants, etc.).
        // Their CostBasisMoney would inflate Contributed without a matching
        // Buy deduction (0 × 0 = 0), overstating the account balance.
        if position_value == 0.0 {
            eprintln!(
                "plan-loader: debug: account '{}': row {row_idx}: skipping zero-PositionValue \
                 STK row for symbol '{symbol}' (expired option or warrant)",
                account_name
            );
            continue;
        }

        let raw_quantity = record
            .get(col_quantity)
            .unwrap_or("")
            .trim_matches('"')
            .trim()
            .replace(',', "");
        let quantity = domain::decimal_serde::parse_exact(&raw_quantity).map_err(|_| {
            parse_err(format!(
                "row {row_idx}: Quantity is not an exact supported decimal"
            ))
        })?;
        if quantity <= Decimal::ZERO
            || !position_value.is_finite()
            || position_value <= 0.0
            || !cost_basis.is_finite()
            || cost_basis < 0.0
        {
            return Err(parse_err(format!(
                "row {row_idx}: invalid long-only quantity, value or cost"
            )));
        }

        // Keep actual acquisition and adjusted tax holding dates separate.
        // A missing holding date can use OpenDateTime; the reverse is not
        // evidence of an actual purchase and must remain unknown.
        let parse_yyyymmdd = |raw: &str, field: &str| -> Result<Date, CompileError> {
            // IBKR sometimes appends a time component (e.g. "20260501;141206").
            // Take only the first 8 chars — the YYYYMMDD portion.
            let raw = raw.get(..8).ok_or_else(|| {
                parse_err(format!("row {row_idx}: {field} '{raw}' is not YYYYMMDD"))
            })?;
            if !raw.bytes().all(|b| b.is_ascii_digit()) {
                return Err(parse_err(format!(
                    "row {row_idx}: {field} '{raw}' is not YYYYMMDD"
                )));
            }
            let y: i32 = raw[0..4]
                .parse()
                .map_err(|_| parse_err(format!("row {row_idx}: {field} year is not numeric")))?;
            let m: u32 = raw[4..6]
                .parse()
                .map_err(|_| parse_err(format!("row {row_idx}: {field} month is not numeric")))?;
            let d: u32 = raw[6..8]
                .parse()
                .map_err(|_| parse_err(format!("row {row_idx}: {field} day is not numeric")))?;
            Date::from_ymd(y, m, d).map_err(|_| {
                parse_err(format!(
                    "row {row_idx}: {field} '{raw}' is not a valid date"
                ))
            })
        };

        let raw_holding = record
            .get(col_holding_period)
            .unwrap_or("")
            .trim_matches('"')
            .trim()
            .to_string();

        let raw_open = record
            .get(col_open_datetime)
            .unwrap_or("")
            .trim_matches('"')
            .trim();
        let purchased_at = if raw_open.is_empty() {
            None
        } else {
            Some(parse_yyyymmdd(raw_open, "OpenDateTime")?)
        };
        let acquired_at = if raw_holding.is_empty() {
            purchased_at.ok_or_else(|| {
                parse_err(format!(
                    "row {row_idx}: both HoldingPeriodDateTime and OpenDateTime are empty"
                ))
            })?
        } else {
            parse_yyyymmdd(&raw_holding, "HoldingPeriodDateTime")?
        };

        let optional_id = |column: Option<usize>| {
            column
                .and_then(|col| record.get(col))
                .filter(|id| !id.trim().is_empty())
                .map(str::to_owned)
        };
        let source = portfolio::events::ReportedLotSource {
            positions_sha256: positions_sha256.clone(),
            position_row,
            originating_transaction_id: optional_id(col_transaction),
            originating_order_id: optional_id(col_order),
        };
        rows.push(CsvLotRow {
            source,
            symbol,
            quantity,
            position_value,
            cost_basis,
            acquired_at,
            purchased_at,
        });
    }

    Ok(rows)
}

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn cashflow_envelope(ev: &CashflowEvent, ts: Timestamp) -> EventEnvelope {
    cashflow::codec::encode(ev, EventId::new(), ts, ts, actor())
}

/// Validate a stream's `real_growth_rate` (merrillfront-3yzi). Non-finite or
/// ≤ -1.0 rates are always rejected; negative rates are additionally rejected
/// on income streams (the `sim::income_seam` disability-signature collision —
/// see the module header's growth note).
fn validate_growth_rate(name: &str, rate: f64, is_income: bool) -> Result<(), CompileError> {
    if !rate.is_finite() || rate <= -1.0 {
        return Err(CompileError::InvalidGrowthRate {
            stream: name.to_string(),
            rate,
        });
    }
    if is_income && rate < 0.0 {
        return Err(CompileError::NegativeIncomeGrowth {
            stream: name.to_string(),
            rate,
        });
    }
    Ok(())
}

/// Emit the growth-step `Modified` stream for a recurring cashflow
/// (merrillfront-3yzi): one `PercentIncrease(rate)` at Jan 1 of every plan
/// year after the first, through `end_year`, so the monthly amount in year
/// `start_year + k` is `base × (1 + rate)^k`. A zero rate emits nothing —
/// flat plans stay byte-identical to the pre-growth loader output.
fn append_growth_steps(
    log: &mut EventLog,
    stream_id: RecurringId,
    is_income: bool,
    rate: f64,
    start_year: i32,
    end_year: i32,
) -> Result<(), CompileError> {
    if rate == 0.0 {
        return Ok(());
    }
    for year in (start_year + 1)..=end_year {
        let at = Date::from_ymd(year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
        let change = cashflow::RecurringChange::PercentIncrease(rate);
        let ev = if is_income {
            CashflowEvent::RecurringIncomeModified {
                id: stream_id,
                change,
                at,
            }
        } else {
            CashflowEvent::RecurringExpenseModified {
                id: stream_id,
                change,
                at,
            }
        };
        log.append(cashflow_envelope(&ev, Timestamp::from_date(at)))?;
    }
    Ok(())
}

/// Build a `FacetBag` from a category + optional YAML-declared tax
/// character + optional settlement currency. When `tax_character` is
/// `None`, the tax facet defaults based on the category: income →
/// `EmploymentSalary`, everything else → `TaxFree`. When `currency` is
/// `None`, the cashflow is denominated in `Usd` (the ledger numéraire) —
/// keeping plans that don't declare currency byte-identical. Override at
/// the YAML level via the `tax_character:` / `currency:` fields on
/// `RecurringCashflow` / `LumpSum`. (bead 1th / ADR 0054)
fn facets_for(
    c: CategoryFacet,
    tax_character: Option<TaxCharacterYaml>,
    employer: Option<EmployerYaml>,
    currency: Option<CurrencyYaml>,
) -> FacetBag {
    let tax = match tax_character {
        Some(tc) => tc.to_facet(),
        None => match c {
            CategoryFacet::Income => TaxFacet::EmploymentSalary,
            _ => TaxFacet::TaxFree,
        },
    };
    FacetBag {
        category: c,
        path_dependence: PathDependenceFacet::Independent,
        tax,
        social_insurance: social_insurance_for(employer),
        // Default USD (the numéraire) when unspecified → byte-identical
        // goldens; CAD streams re-price per-path at the ledger boundary.
        currency: currency.unwrap_or_default().to_facet(),
    }
}

/// Derive the social-insurance regime from the stream's real-world
/// `employer` × the household's CA tax residency (a constant today — every
/// member is a CA resident, ADR 0045). 9zk.61.
///
/// - `SelfEmployed` → CA CPP both halves (CA-resident self-employed; US SE
///   tax is $0 under the totalization agreement).
/// - `Canadian` (T4) → employee CPP + EI.
/// - `Us` (W-2) → FICA, employer-withheld and off the income-tax return.
/// - absent → no payroll regime (non-payroll income).
fn social_insurance_for(employer: Option<EmployerYaml>) -> SocialInsuranceFacet {
    match employer {
        Some(EmployerYaml::SelfEmployed) => SocialInsuranceFacet::CaCppSelfEmployed,
        Some(EmployerYaml::Canadian) => SocialInsuranceFacet::CaCppEiEmployee,
        Some(EmployerYaml::Us) => SocialInsuranceFacet::UsFica,
        None => SocialInsuranceFacet::None,
    }
}

fn to_currency(usd: f64) -> Result<Currency<USD>, CompileError> {
    if !usd.is_finite() {
        return Err(CompileError::InvalidAmount(usd));
    }
    Decimal::try_from(usd)
        .map(Currency::<USD>::new)
        .map_err(|_| CompileError::InvalidAmount(usd))
}

fn to_quantity(val: f64) -> Result<Quantity<Share>, CompileError> {
    if !val.is_finite() {
        return Err(CompileError::InvalidAmount(val));
    }
    Decimal::try_from(val)
        .map(Quantity::<Share>::new)
        .map_err(|_| CompileError::InvalidAmount(val))
}

/// Compile output: the projected `EventLog` plus the identity bindings
/// established during compilation. `members` maps each declared
/// member's `name` to their freshly-minted `MemberId` — needed by
/// downstream consumers (e.g., child-plan scoring) to look up
/// per-member events by name.
#[derive(Debug)]
pub struct CompiledPlan {
    pub log: EventLog,
    pub household: HouseholdId,
    pub primary: MemberId,
    pub members: HashMap<String, MemberId>,
    /// The plan's ADR 0076 goal stack (validated, priority order preserved as
    /// authored). Empty when the plan declares no `goals:`. Not compiled into
    /// events — goals are scoring metadata the scorer reads via
    /// `scoring::goal_plans_from_specs`, so they ride through here verbatim.
    pub goals: Vec<GoalSpec>,
    /// `housing_needs:` phases the home-cost table resolved as **World-B**:
    /// buyable but NOT rentable (no observable AND no imputable market rent —
    /// `HomeCostError::NoRentAnchor`; ADR 0074 Decision 1). A first-class signal,
    /// NOT a compile error: such a phase has no universal-rent stream (there is no
    /// anchor to derive), and this list threads the buyable-not-rentable fact to
    /// the buy-vs-rent verdict (inc4 [[f38gmr]]), which decides whether a World-B
    /// phase under the all-rent plan is INFEASIBLE (the rent strategy fails it) or
    /// carries an imputed SHADOW rent (ADR 0074 Decision 4). Empty for every plan
    /// whose phases all resolve a rent (every canonical plan today).
    pub world_b_phases: Vec<String>,
}

/// Compile a parsed `Plan` into a fresh in-memory `EventLog` and emit
/// the identity bindings (household id, primary member id, name→id
/// map). `evaluation_date` is required for top-level plans (it anchors
/// the founding timestamp); child plans skip this step.
///
/// `plan_dir` is the directory of the YAML file, used to resolve
/// relative `lots_file:` paths. Pass `None` when compiling from an
/// in-memory plan literal (no `lots_file:` fields supported in that
/// case — any `lots_file:` spec will error at the `open` call).
/// Validate the plan's `goals:` block (ADR 0076 increment 2b). Enforces the
/// invariants the leximin scorer and the strict-priority waterfall rely on:
///
/// - goal `id`s and `priority`s are each distinct (the leximin walk needs a
///   total order and per-goal score tags);
/// - `jnd` is on the native `[0,1]` scale;
/// - every bound line is a declared `expenses.flexible` cashflow, bound by
///   exactly one goal (the **pool-provenance** rule: the waterfall pool is
///   flexible-only, so binding an essential/income line would fabricate
///   funding the pool never contained; double-binding would double-count);
/// - a `fraction_of_claimants_cleared` goal tags exactly claimants
///   `0..claimants`, once each — otherwise the scorer is vacuously `1.0`
///   (the always-cleared college bug; ADR 0076 inc 2 review finding).
fn validate_goals(plan: &Plan) -> Result<(), CompileError> {
    use std::collections::{HashMap, HashSet};

    let flexible: HashSet<&str> = plan
        .expenses
        .flexible
        .iter()
        .map(|c| c.name.as_str())
        .collect();

    let mut seen_ids: HashSet<&str> = HashSet::new();
    let mut priority_owner: HashMap<u32, &str> = HashMap::new();
    let mut line_owner: HashMap<&str, &str> = HashMap::new();

    for goal in &plan.goals {
        if !seen_ids.insert(goal.id.as_str()) {
            return Err(CompileError::GoalDuplicateId(goal.id.clone()));
        }
        if !(0.0..=1.0).contains(&goal.jnd) {
            return Err(CompileError::GoalJndOutOfRange {
                goal: goal.id.clone(),
                jnd: goal.jnd,
            });
        }
        if let Some(prev) = priority_owner.insert(goal.priority, goal.id.as_str()) {
            return Err(CompileError::GoalDuplicatePriority {
                a: prev.to_string(),
                b: goal.id.clone(),
                priority: goal.priority,
            });
        }
        // `own_and_hold` (ADR 0074 Stage B, tk 215qsp) scores from sim STATE — the
        // per-path home-ownership trajectory — not from flexible-spending funding,
        // so it deliberately binds NO flexible line. Skip the bind checks (empty
        // binds is correct here; no claimant split to validate either).
        if matches!(goal.unit, GoalUnitYaml::OwnAndHold { .. }) {
            continue;
        }
        for bind in &goal.binds {
            if bind.lines.is_empty() {
                return Err(CompileError::GoalEmptyBinding {
                    goal: goal.id.clone(),
                });
            }
            for line in &bind.lines {
                if !flexible.contains(line.as_str()) {
                    return Err(CompileError::GoalLineNotFlexible {
                        goal: goal.id.clone(),
                        line: line.clone(),
                    });
                }
                if let Some(prev) = line_owner.insert(line.as_str(), goal.id.as_str()) {
                    return Err(CompileError::GoalLineBoundTwice {
                        line: line.clone(),
                        a: prev.to_string(),
                        b: goal.id.clone(),
                    });
                }
            }
        }
        // A claimant-split goal must tag exactly claimants 0..N once each, or the
        // scorer's per-claimant filter degenerates to always-cleared (= 1.0).
        if let GoalUnitYaml::FractionOfClaimantsCleared { claimants, .. } = &goal.unit {
            let mut tags: Vec<u32> = goal.binds.iter().filter_map(|b| b.claimant).collect();
            tags.sort_unstable();
            let expected: Vec<u32> = (0..*claimants).collect();
            if tags != expected {
                return Err(CompileError::GoalClaimantBindingMismatch {
                    goal: goal.id.clone(),
                    claimants: *claimants,
                });
            }
        }
    }
    Ok(())
}

/// Completeness check for an **authored** plan: when goals are declared, every
/// `expenses.flexible` line must be bound to a goal — no premium "disappearing
/// into unbound flex" (funded by the sim, yet never scored). With the
/// double-bind guard in [`validate_goals`] ("at most one goal per line"), this
/// makes flex ↔ goals a TOTAL partition. A plan that declares no goals opts out
/// of goal-scoring and is exempt.
///
/// Deliberately NOT part of [`validate_goals`] (which runs inside [`compile`]):
/// descendant/dynasty expansion legitimately injects goal-blind flex — a
/// descendant's own adult-phase spending (e.g. `child1_luxe`) that the parent's
/// goals do not bind. So this runs at load time on the AUTHORED plan, before
/// expansion, never on the expanded plan.
pub fn validate_flex_coverage(plan: &Plan) -> Result<(), CompileError> {
    if plan.goals.is_empty() {
        return Ok(());
    }
    use std::collections::HashSet;
    let bound: HashSet<&str> = plan
        .goals
        .iter()
        .flat_map(|g| g.binds.iter())
        .flat_map(|b| b.lines.iter())
        .map(|s| s.as_str())
        .collect();
    let mut unbound: Vec<&str> = plan
        .expenses
        .flexible
        .iter()
        .map(|c| c.name.as_str())
        .filter(|line| !bound.contains(line))
        .collect();
    unbound.sort_unstable();
    if let Some(line) = unbound.first() {
        return Err(CompileError::FlexLineUnbound {
            line: line.to_string(),
        });
    }
    Ok(())
}

pub fn compile(plan: Plan) -> Result<CompiledPlan, CompileError> {
    compile_with_base(plan, None)
}

/// Like [`compile`] but resolves relative `lots_file:` paths against
/// `plan_dir`. Called by [`crate::load_plan`] with the YAML file's
/// parent directory; `compile` delegates here with `plan_dir = None`.
pub fn compile_with_base(
    mut plan: Plan,
    plan_dir: Option<&Path>,
) -> Result<CompiledPlan, CompileError> {
    if plan.members.is_empty() {
        return Err(CompileError::NoMembers);
    }
    validate_known_rents(&plan)?;
    // ADR 0074 tiered-ladder (tk 2z5brx): expand `housing_needs` flex rungs into
    // synthesized flexible lines + goals (rent premiums DERIVED from home-cost)
    // BEFORE validation, so the rest of the pipeline treats them as ordinary flex.
    desugar_housing_flex_tiers(&mut plan)?;
    validate_goals(&plan)?;
    let evaluation_date = plan
        .evaluation_date
        .ok_or(CompileError::MissingEvaluationDate)?;

    let mut log = EventLog::in_memory();
    let plan_open_date = to_domain_date(evaluation_date)?;
    let founding_ts = Timestamp::from_date(plan_open_date);

    let hh_id = HouseholdId::new();
    let primary_id = MemberId::new();

    let member_ids = emit_identity(&mut log, &plan, hh_id, primary_id, founding_ts)?;
    let adult_ids =
        register_adults_and_marriage(&mut log, &plan, &member_ids, hh_id, primary_id, founding_ts)?;
    emit_accounts(
        &mut log,
        &plan,
        &member_ids,
        primary_id,
        plan_dir,
        plan_open_date,
        founding_ts,
    )?;
    let eval_year = plan_open_date.year();
    emit_opening_tax_year(&mut log, &plan, &member_ids, primary_id, plan_open_date)?;
    emit_income_streams(&mut log, &plan, &member_ids, primary_id, eval_year)?;
    emit_disability_insurance(&mut log, &plan, &member_ids, primary_id, founding_ts)?;

    // Essentials (essential expenses).
    emit_expenses(
        &mut log,
        &plan.expenses.essential,
        CategoryFacet::Essential,
        &member_ids,
        &adult_ids,
        primary_id,
        eval_year,
    )?;

    // Flexible = upstream's discretionary in our facets.
    emit_expenses(
        &mut log,
        &plan.expenses.flexible,
        CategoryFacet::Discretionary,
        &member_ids,
        &adult_ids,
        primary_id,
        eval_year,
    )?;

    let world_b_phases = emit_housing(
        &mut log,
        &plan,
        &adult_ids,
        primary_id,
        evaluation_date,
        eval_year,
    )?;
    emit_lump_sums(&mut log, &plan, &member_ids, primary_id)?;

    Ok(CompiledPlan {
        log,
        household: hh_id,
        primary: primary_id,
        members: member_ids,
        goals: plan.goals.clone(),
        world_b_phases,
    })
}

/// Emit the household identity events: one `HouseholdEvent::Founded` (for the
/// primary, `plan.members[0]`) plus one `PersonEvent::Birthed` per declared
/// member, all at the founding timestamp. Returns the `name → MemberId` map
/// the rest of compilation uses for cashflow / account attribution.
fn emit_identity(
    log: &mut EventLog,
    plan: &Plan,
    hh_id: HouseholdId,
    primary_id: MemberId,
    founding_ts: Timestamp,
) -> Result<HashMap<String, MemberId>, CompileError> {
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh_id,
            founding_member: primary_id,
        },
        EventId::new(),
        founding_ts,
        actor(),
    ))?;

    // Map "name" → MemberId for cashflow attribution.
    let mut member_ids: HashMap<String, MemberId> = HashMap::new();
    for (i, m) in plan.members.iter().enumerate() {
        let id = if i == 0 { primary_id } else { MemberId::new() };
        member_ids.insert(m.name.clone(), id);
        let dob = Date::from_ymd(m.birth_year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
        let sex = match m.sex {
            SexYaml::Male => Sex::Male,
            SexYaml::Female => Sex::Female,
        };
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id,
                dob,
                citizenship: vec![CountryCode::CA],
                sex,
            },
            EventId::new(),
            founding_ts,
            actor(),
        ))?;
    }
    Ok(member_ids)
}

/// Household structure: register non-founder ADULTS and marry the couple.
/// CHILDREN (members named in the household-level `descendants:` block) are
/// intentionally NOT registered here — child membership is deferred to v4.0.0
/// dynastic mode (merrillfront-f77). Children's cashflows still flow: keyed by
/// member-STRING, independent of membership.
///
/// Classification: a member is a CHILD iff its name appears in any
/// household-level `descendants:` decl's `members:` list; otherwise ADULT.
/// Returns the adult ids in declaration order (founder first).
fn register_adults_and_marriage(
    log: &mut EventLog,
    plan: &Plan,
    member_ids: &HashMap<String, MemberId>,
    hh_id: HouseholdId,
    primary_id: MemberId,
    founding_ts: Timestamp,
) -> Result<Vec<MemberId>, CompileError> {
    let child_names: HashSet<&str> = plan
        .descendants
        .iter()
        .flat_map(|d| d.members.iter())
        .map(|s| s.as_str())
        .collect();

    let adult_ids: Vec<MemberId> = plan
        .members
        .iter()
        .filter(|m| !child_names.contains(m.name.as_str()))
        .map(|m| member_ids[&m.name])
        .collect();

    // `skip(1)` below relies on members[0] (the founder) being the first
    // adult. members[0] is never a child (it's the primary member, not a
    // descendant ref), so it always survives the child filter at index 0.
    debug_assert_eq!(
        adult_ids.first().copied(),
        Some(primary_id),
        "founder (members[0]) must be the first adult"
    );

    // members[0] is the founder, already registered by `Founded`. Every other
    // adult joins as `Partner`.
    for &adult_id in adult_ids.iter().skip(1) {
        log.append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh_id,
                member: adult_id,
                role: HouseholdRole::Partner,
            },
            EventId::new(),
            founding_ts,
            actor(),
        ))?;
    }

    // Exactly two adults → record their marriage (a36 / ADR 0046 spousal
    // rollover keys off this). One adult → no marriage. >2 adults is not a
    // supported top-level config today; reject with a hard error rather than
    // silently emit nothing (which would leave spousal rollover broken) or
    // guess who is married to whom.
    match adult_ids.as_slice() {
        [a, b] => {
            log.append(build_event(
                &HouseholdEvent::MarriageRecorded {
                    household: hh_id,
                    members: (*a, *b),
                },
                EventId::new(),
                founding_ts,
                actor(),
            ))?;
        }
        [] | [_] => {}
        _ => {
            return Err(CompileError::UnsupportedAdultCount {
                count: adult_ids.len(),
            });
        }
    }
    Ok(adult_ids)
}

/// Bootstrap the portfolio. Two paths:
///
/// 1. `accounts:` present → synthesize one `Opened` + one `Contributed`
///    per declared account. `owner` resolves to a `MemberId` from the
///    `member_ids` map; `account_type` maps via `From<AccountTypeYaml>`;
///    `balance` becomes the `Contributed` amount. Each account gets a
///    fresh `AccountId`. Zero-balance entries still emit `Opened` (the
///    account exists; it's just empty) but skip `Contributed`.
///
///    When `lots_file:` is present on an account, each STK row from the
///    CSV is seeded as a `TradeEvent::Buy` ([`seed_lots_from_csv`]).
///    Without `lots_file:`, synthetic sleeves (`basis_per_unit = 1.0`,
///    acquired 2 years before evaluation date) are seeded the same way,
///    yielding zero realized gain on withdrawal
///    ([`seed_synthetic_sleeves`]).
///
/// 2. `initial_wealth:` only → synthesize ONE Taxable account
///    (sole-owned by the primary member) + one `Contributed` seeding
///    the cash balance. Single-account-equivalence fallback for plans
///    that haven't migrated to the per-account shape yet.
///
/// Both fields together is a compile error — they describe the same
/// thing two different ways and there's no sensible merge.
fn emit_accounts(
    log: &mut EventLog,
    plan: &Plan,
    member_ids: &HashMap<String, MemberId>,
    primary_id: MemberId,
    plan_dir: Option<&Path>,
    plan_open_date: Date,
    founding_ts: Timestamp,
) -> Result<(), CompileError> {
    // Synthetic-lot acquisition date: 2 years before evaluation date.
    // Ensures the lot is LTCG-eligible (>1 year) from day one, giving
    // zero-gain withdrawals for accounts without real lot data.
    let synthetic_acquired_at = {
        let y = plan_open_date.year() - 2;
        // Use same month/day as eval date, falling back to last day of Feb
        // for the extremely rare case of eval_date = Feb 29 on a non-leap year.
        Date::from_ymd(y, plan_open_date.month(), plan_open_date.day())
            .or_else(|_| Date::from_ymd(y, plan_open_date.month(), 28))
            .map_err(|_| CompileError::InvalidDate)?
    };

    // Any `Some(_)` — including an empty Vec — counts as "accounts mode
    // declared." Treating empty as absent here would silently let
    // `accounts: []` + non-zero `initial_wealth:` fall through to the
    // single-Taxable fallback, swallowing the user's intent. Empty list
    // alone (no initial_wealth) is still valid: zero accounts, zero
    // bootstrap balance.
    let has_accounts = plan.accounts.is_some();
    if has_accounts && plan.initial_wealth != 0.0 {
        return Err(CompileError::AccountsAndInitialWealthConflict);
    }
    if let Some(accounts) = plan.accounts.as_ref() {
        for spec in accounts {
            let owner_id = member_ids.get(&spec.owner).copied().ok_or_else(|| {
                CompileError::UnknownAccountOwner {
                    account: spec.name.clone(),
                    owner: spec.owner.clone(),
                }
            })?;

            crate::opening_basis::validate(spec, plan_open_date)?;

            // Warn (not error) if lots_file is set on a non-taxable account.
            if spec.lots_file.is_some()
                && !matches!(
                    spec.account_type,
                    AccountTypeYaml::Taxable | AccountTypeYaml::CaNonRegistered
                )
            {
                eprintln!(
                    "plan-loader: warning: account '{}' (type {:?}) declares lots_file: \
                     but is not a taxable account type; lots will be loaded but may not \
                     produce meaningful realized-gain events",
                    spec.name, spec.account_type
                );
            }

            let acct_id = AccountId::new();
            let opened = AccountEvent::Opened {
                id: acct_id,
                legal_owners: BTreeSet::from([owner_id]),
                tax_attribution: TaxAttribution::SoleOwner(owner_id),
                account_type: AccountType::from(spec.account_type),
                brokerage: None,
                opened_at: plan_open_date,
                currency: CurrencyFacet::Usd,
            };
            log.append(build_account_event(
                &opened,
                EventId::new(),
                founding_ts,
                actor(),
            ))?;

            // Seed holdings (ADR 0043 §3 / ADR 0107). Lots are authoritative for
            // value: a `lots_file` account derives its balance from the summed lot
            // value, so `balance:` is optional in the config there (validated as a
            // stale-CSV guard when present). A lots-free account requires
            // `balance:` — its value has no other source.
            if let Some(lots_file_rel) = &spec.lots_file {
                seed_lots_from_csv(
                    log,
                    spec,
                    lots_file_rel,
                    acct_id,
                    plan_dir,
                    synthetic_acquired_at,
                    founding_ts,
                )?;
            } else {
                seed_synthetic_sleeves(log, spec, acct_id, synthetic_acquired_at, founding_ts)?;
            }
        }
    } else if plan.initial_wealth > 0.0 {
        let acct_id = AccountId::new();
        let opened = AccountEvent::Opened {
            id: acct_id,
            legal_owners: BTreeSet::from([primary_id]),
            tax_attribution: TaxAttribution::SoleOwner(primary_id),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: plan_open_date,
            currency: CurrencyFacet::Usd,
        };
        log.append(build_account_event(
            &opened,
            EventId::new(),
            founding_ts,
            actor(),
        ))?;

        let amount = to_currency(plan.initial_wealth)?;
        let contributed = AccountEvent::Contributed {
            id: acct_id,
            amount,
            source: None,
        };
        log.append(build_account_event(
            &contributed,
            EventId::new(),
            founding_ts,
            actor(),
        ))?;
    }
    Ok(())
}

/// Seed an account's holdings from its `lots_file:` CSV — one
/// `TradeEvent::Buy` per STK row plus the broker `EndingCash` as a synthetic
/// bond lot (ADR 0107). The `Contributed` amount is inflated by
/// `sum(CostBasisMoney)` so that the per-Buy cash deduction
/// (`unit_cost × quantity`) leaves the account balance exactly equal to the
/// summed lot value (the market-value source of truth).
fn seed_lots_from_csv(
    log: &mut EventLog,
    spec: &crate::schema::AccountSpec,
    lots_file_rel: &str,
    acct_id: AccountId,
    plan_dir: Option<&Path>,
    synthetic_acquired_at: Date,
    founding_ts: Timestamp,
) -> Result<(), CompileError> {
    // Resolve lots_file relative to the plan directory (with the
    // path-traversal guard); shared with the read-model so both
    // resolve identically.
    let csv_path = resolve_lots_path(&spec.name, lots_file_rel, plan_dir)?;
    let rows = parse_lots_csv(&spec.name, lots_file_rel, &csv_path)?;
    crate::opening_basis::validate_import(spec, &csv_path, rows.len())?;

    // Lots define the securities value; the declared `balance:` is
    // optional and, when present, validated against them as a guard.
    let pos_sum: f64 = rows.iter().map(|r| r.position_value).sum();
    if let Some(declared) = spec.balance {
        if (pos_sum - declared).abs() > 1.0 {
            return Err(CompileError::LotsBalanceMismatch {
                account: spec.name.clone(),
                sum: pos_sum,
                balance: declared,
            });
        }
    }

    if pos_sum > 0.0 {
        // Contributed amount = market value + total cost basis.
        // TradeEvent::Buy deducts cost_basis per lot, leaving the
        // account balance equal to the market value.
        let total_cost_basis: f64 = rows.iter().map(|r| r.cost_basis).sum();
        let contributed_amount = to_currency(pos_sum + total_cost_basis)?;
        let contributed = AccountEvent::Contributed {
            id: acct_id,
            amount: contributed_amount,
            source: None,
        };
        log.append(build_account_event(
            &contributed,
            EventId::new(),
            founding_ts,
            actor(),
        ))?;

        // Emit one TradeEvent::Buy per STK row.
        // Preserve reported shares and price each share independently of cost.
        // acquired_at is derived from occurred_at by the
        //   HoldingsProjection, so we stamp the buy with the
        //   holding-period date from the CSV.
        for (index, row) in rows.iter().enumerate() {
            let shares = row
                .quantity
                .to_f64()
                .expect("validated Decimal quantity fits f64");
            let basis_per_unit = row.cost_basis / shares;
            let market_unit_price = row.position_value / shares;
            let quantity = Quantity::new(row.quantity);
            let unit_cost = to_currency(basis_per_unit)?;
            let acquired_ts = Timestamp::from_date(row.acquired_at);
            let lot_id = LotId::new();
            let buy = TradeEvent::Buy {
                account: acct_id,
                symbol: Symbol::new(&row.symbol),
                lot_id,
                quantity,
                unit_cost,
            };
            log.append(build_trade_event(
                &buy,
                EventId::new(),
                acquired_ts,
                actor(),
            ))?;
            let ca_per_usd = crate::opening_basis::imported_cost(
                spec,
                index,
                &row.symbol,
                row.cost_basis / row.position_value,
            )?;
            let ca = ca_per_usd * market_unit_price;
            emit_opening_lot_basis(log, acct_id, lot_id, basis_per_unit, ca, market_unit_price, row.purchased_at,
                spec.opening_basis.as_ref().map(|b| b.provenance.as_str())
                    .unwrap_or("Reported shares and value; imported US cost; legacy CAD cost at reference FX"), founding_ts)?;
            log.append(build_trade_event(
                &TradeEvent::OpeningLotSource {
                    account: acct_id,
                    lot_id,
                    source: row.source.clone(),
                },
                EventId::new(),
                founding_ts,
                actor(),
            ))?;
        }
    }

    // Seed the account's broker cash (`EndingCash`) on TOP of the STK
    // book (ADR 0107) so it isn't dropped. Cash rides the safe (bond)
    // sleeve — economically it IS the T-bill leg the sim's safe asset
    // already carries — as a basis==value SYNTH_BONDS lot (zero
    // embedded gain, never realizes). Additive to the STK value; the
    // read-model labels this cash a distinct class for display/tax.
    let cash = read_ending_cash_usd(&csv_path);
    if cash > 0.0 {
        let contributed_cash = AccountEvent::Contributed {
            id: acct_id,
            amount: to_currency(cash * 2.0)?,
            source: None,
        };
        log.append(build_account_event(
            &contributed_cash,
            EventId::new(),
            founding_ts,
            actor(),
        ))?;
        let buy = TradeEvent::Buy {
            account: acct_id,
            symbol: Symbol::new("SYNTH_BONDS"),
            lot_id: LotId::new(),
            quantity: to_quantity(cash)?,
            unit_cost: to_currency(1.0)?,
        };
        log.append(build_trade_event(
            &buy,
            EventId::new(),
            Timestamp::from_date(synthetic_acquired_at),
            actor(),
        ))?;
    }
    Ok(())
}

/// Validate a lots-free account's seed inputs as one paired step — the
/// required `balance:` and the `[0, 1]` `equity_fraction` range (ADR 0043) —
/// and return the `(balance, equity_value, bond_value)` sleeve split.
/// `Ok(None)` when the balance is not strictly positive: nothing to seed, and
/// (as before extraction) the equity fraction of an empty account is not
/// validated.
fn validated_sleeve_split(
    spec: &crate::schema::AccountSpec,
) -> Result<Option<(f64, f64, f64)>, CompileError> {
    // No lots ⇒ the config `balance:` is required (no other source for
    // the account's value).
    let balance = spec.balance.ok_or_else(|| CompileError::MissingBalance {
        account: spec.name.clone(),
    })?;
    if balance > 0.0 {
        let compiled_type = AccountType::from(spec.account_type);
        let eqf = spec
            .equity_fraction
            .unwrap_or_else(|| default_equity_fraction(compiled_type));
        if !(0.0..=1.0).contains(&eqf) {
            return Err(CompileError::EquityFractionOutOfRange {
                account: spec.name.clone(),
                value: eqf,
            });
        }
        Ok(Some((balance, eqf * balance, (1.0 - eqf) * balance)))
    } else {
        Ok(None)
    }
}

/// Seed a lots-free account: split its declared `balance:` into an equity
/// sleeve (SYNTH_STOCKS) and a bond sleeve (SYNTH_BONDS) per the account's
/// `equity_fraction` or the per-account-type default (ADR 0043, via
/// [`validated_sleeve_split`]). Each synthetic lot has
/// `basis_per_unit = 1.0` (basis == market value, zero embedded gain).
fn seed_synthetic_sleeves(
    log: &mut EventLog,
    spec: &crate::schema::AccountSpec,
    acct_id: AccountId,
    synthetic_acquired_at: Date,
    founding_ts: Timestamp,
) -> Result<(), CompileError> {
    // A declared cash balance is currency custody, not a fabricated bond lot.
    // Keep the loader's USD numeraire convention; native foreign-currency
    // accounting must separately admit the authored currency and its tax cost.
    if AccountType::from(spec.account_type) == AccountType::Cash {
        let balance = spec.balance.ok_or_else(|| CompileError::MissingBalance {
            account: spec.name.clone(),
        })?;
        if !balance.is_finite() || balance < 0. {
            return Err(CompileError::InvalidCashBalance {
                account: spec.name.clone(),
            });
        }
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id: acct_id,
                amount: to_currency(balance)?,
                source: None,
            },
            EventId::new(),
            founding_ts,
            actor(),
        ))?;
        return Ok(());
    }
    let Some((balance, equity_value, bond_value)) = validated_sleeve_split(spec)? else {
        return Ok(());
    };

    // Contributed = 2 × balance so that after the per-lot Buy
    // deductions (unit_cost=1.0 × quantity=value = value), the
    // account balance remains the declared market value.
    let contributed = AccountEvent::Contributed {
        id: acct_id,
        amount: to_currency(balance * 2.0)?,
        source: None,
    };
    log.append(build_account_event(
        &contributed,
        EventId::new(),
        founding_ts,
        actor(),
    ))?;

    let unit_cost = to_currency(1.0)?;
    // Emit each sleeve, skipping a zero-value sleeve.
    for (symbol, value) in [("SYNTH_STOCKS", equity_value), ("SYNTH_BONDS", bond_value)] {
        if value > 0.0 {
            let lot_id = LotId::new();
            let buy = TradeEvent::Buy {
                account: acct_id,
                symbol: Symbol::new(symbol),
                lot_id,
                quantity: to_quantity(value)?,
                unit_cost,
            };
            log.append(build_trade_event(
                &buy,
                EventId::new(),
                Timestamp::from_date(synthetic_acquired_at),
                actor(),
            ))?;
            if let Some(opening) = &spec.opening_basis {
                let basis = if symbol == "SYNTH_STOCKS" {
                    opening.equity.as_ref()
                } else {
                    opening.bond.as_ref()
                }
                .ok_or_else(|| {
                    CompileError::OpeningBasis(format!("{}: missing {symbol} cost", spec.name))
                })?;
                emit_opening_lot_basis(
                    log,
                    acct_id,
                    lot_id,
                    basis.us_per_usd.value,
                    basis.cad_per_usd.value,
                    1.0,
                    None,
                    &opening.provenance,
                    founding_ts,
                )?;
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_planning_amount(
    amount: &crate::schema::PlanningAmount,
    signed: bool,
) -> Result<f64, CompileError> {
    if ![amount.value, amount.low, amount.high]
        .iter()
        .all(|v| v.is_finite())
        || amount.low > amount.value
        || amount.value > amount.high
        || (!signed && amount.low < 0.0)
        || amount.provenance.trim().is_empty()
    {
        return Err(CompileError::OpeningTaxYear(
            "amounts need finite low <= value <= high, valid sign, and provenance".into(),
        ));
    }
    Ok(amount.value)
}

fn emit_opening_tax_year(
    log: &mut EventLog,
    plan: &Plan,
    members: &HashMap<String, MemberId>,
    primary: MemberId,
    as_of: Date,
) -> Result<(), CompileError> {
    let Some(opening) = &plan.opening_tax_year else {
        return Ok(());
    };
    if to_domain_date(opening.as_of)? != as_of || opening.provenance.trim().is_empty() {
        return Err(CompileError::OpeningTaxYear(
            "as_of must equal evaluation_date and provenance must be stated".into(),
        ));
    }
    for (name, amount) in &opening.remaining_income {
        validate_planning_amount(amount, false)?;
        if !plan.income.iter().any(|inc| {
            inc.name == *name
                && inc.start_year.unwrap_or(as_of.year()) <= as_of.year()
                && inc.end_year >= as_of.year()
        }) {
            return Err(CompileError::OpeningTaxYear(format!(
                "remaining_income names inactive or unknown stream {name}"
            )));
        }
    }
    let mut income = Vec::new();
    for item in &opening.income {
        let signed = matches!(
            item.tax_character,
            TaxCharacterYaml::Ltcg | TaxCharacterYaml::Stcg
        );
        income.push(cashflow::event::OpeningTaxIncome {
            member: resolve_member(Some(&item.member), members, primary)?,
            usd: to_currency(validate_planning_amount(&item.usd, signed)?)?,
            cad: Currency::<CAD>::new(
                to_currency(validate_planning_amount(&item.cad, signed)?)?.amount(),
            ),
            facets: facets_for(
                CategoryFacet::Income,
                Some(item.tax_character),
                item.employer,
                Some(CurrencyYaml::Usd),
            ),
        });
    }
    let mut paid_cad = std::collections::BTreeMap::new();
    for (member, amount) in &opening.tax_paid_cad {
        paid_cad.insert(
            resolve_member(Some(member), members, primary)?,
            Currency::<CAD>::new(to_currency(validate_planning_amount(amount, false)?)?.amount()),
        );
    }
    let event = CashflowEvent::TaxYearOpening {
        as_of,
        income,
        tax_paid_usd: to_currency(validate_planning_amount(&opening.tax_paid_usd, false)?)?,
        tax_paid_cad: paid_cad,
        provenance: SmolStr::new(&opening.provenance),
    };
    log.append(cashflow_envelope(&event, Timestamp::from_date(as_of)))?;
    Ok(())
}

/// Emit one `CashflowEvent::RecurringIncomeStarted` per declared income
/// stream (plus its growth-step `Modified` stream — merrillfront-3yzi),
/// after validating employer ⇔ tax-character consistency and the growth
/// rate.
fn emit_income_streams(
    log: &mut EventLog,
    plan: &Plan,
    member_ids: &HashMap<String, MemberId>,
    primary_id: MemberId,
    eval_year: i32,
) -> Result<(), CompileError> {
    for inc in &plan.income {
        validate_employer_consistency(inc)?;
        to_currency(inc.amount_per_yr)?;
        validate_growth_rate(&inc.name, inc.real_growth_rate, true)?;
        let member = resolve_member(inc.member.as_deref(), member_ids, primary_id)?;
        let start_year = inc.start_year.unwrap_or(eval_year);
        if plan.opening_tax_year.is_some() && inc.end_year < eval_year {
            continue;
        }
        let start = Date::from_ymd(start_year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
        let end = Date::from_ymd(inc.end_year, 12, 31).map_err(|_| CompileError::InvalidDate)?;
        let id = RecurringId::new();
        let opening = plan
            .opening_tax_year
            .as_ref()
            .filter(|_| start_year <= eval_year);
        let opening_monthly = if let Some(opening) = opening {
            let forecast = opening.remaining_income.get(&inc.name).ok_or_else(|| {
                CompileError::OpeningTaxYear(format!(
                    "missing remaining_income forecast for {}",
                    inc.name
                ))
            })?;
            let remaining = validate_planning_amount(forecast, false)?;
            if remaining == 0.0 && inc.end_year > eval_year && inc.amount_per_yr > 0.0 {
                return Err(CompileError::OpeningTaxYear(format!(
                    "{} has zero remaining pay but resumes later; declare separate income streams for the unpaid and future periods",
                    inc.name
                )));
            }
            let as_of = to_domain_date(opening.as_of)?;
            let months =
                f64::from(12 - as_of.month()) + cashflow::event::remaining_month_fraction(as_of);
            Some(remaining / months)
        } else {
            None
        };
        let ev = CashflowEvent::RecurringIncomeStarted {
            id,
            category: SmolStr::new(&inc.name),
            member,
            amount_per_period: to_currency(opening_monthly.unwrap_or(inc.amount_per_yr / 12.0))?,
            period: Period::Monthly,
            start,
            end: Some(end),
            facets: facets_for(
                CategoryFacet::Income,
                inc.tax_character,
                inc.employer,
                inc.currency,
            ),
        };
        log.append(cashflow_envelope(&ev, Timestamp::from_date(start)))?;
        if let Some(monthly) = opening_monthly {
            if inc.end_year > eval_year {
                let next =
                    Date::from_ymd(eval_year + 1, 1, 1).map_err(|_| CompileError::InvalidDate)?;
                let annual = inc.amount_per_yr
                    * (1.0 + inc.real_growth_rate).powi(eval_year + 1 - start_year);
                let factor = if monthly > 0.0 {
                    annual / 12.0 / monthly
                } else {
                    1.0
                };
                if !factor.is_finite() || factor < 0.0 {
                    return Err(CompileError::OpeningTaxYear(format!(
                        "invalid next-year pay scale for {}",
                        inc.name
                    )));
                }
                let restore = CashflowEvent::RecurringIncomeModified {
                    id,
                    change: cashflow::event::RecurringChange::ScheduledScale(factor),
                    at: next,
                };
                log.append(cashflow_envelope(&restore, Timestamp::from_date(next)))?;
                append_growth_steps(
                    log,
                    id,
                    true,
                    inc.real_growth_rate,
                    eval_year + 1,
                    inc.end_year,
                )?;
            }
        } else {
            append_growth_steps(
                log,
                id,
                true,
                inc.real_growth_rate,
                start_year,
                inc.end_year,
            )?;
        }
    }
    Ok(())
}

/// Emit configured disability-insurance products (ADR 0070). One
/// `CashflowEvent::DisabilityInsuranceConfigured` per insured owner, recorded
/// at the founding timestamp; the `DisabilityInsurancePolicy` strategy
/// component reads these from the log at construction (the premium is
/// configured, not derived). Inert for the bare base + every non-DI strategy
/// (the cashflow projections ignore the variant).
fn emit_disability_insurance(
    log: &mut EventLog,
    plan: &Plan,
    member_ids: &HashMap<String, MemberId>,
    primary_id: MemberId,
    founding_ts: Timestamp,
) -> Result<(), CompileError> {
    for (owner, di) in &plan.disability_insurance {
        let member = resolve_member(Some(owner.as_str()), member_ids, primary_id)?;
        let ev = CashflowEvent::DisabilityInsuranceConfigured {
            member,
            monthly_premium: to_currency(di.monthly_premium)?,
            monthly_benefit: to_currency(di.monthly_benefit)?,
            elimination_months: di.elimination_months,
            benefit_to_age: di.benefit_to_age,
            own_occ: di.own_occ,
            benefit_taxable: di.benefit_taxable,
            currency: di.currency.to_facet(),
        };
        log.append(cashflow_envelope(&ev, founding_ts))?;
    }
    Ok(())
}

/// Housing demand schedule (ADR 0074): derive rent from the home-cost anchor
/// table and compile to the universal-rent essential `Out`
/// ([`emit_housing_needs`]) plus the buyable-home catalogue
/// ([`emit_housing_buy_catalogue`]). The anchor table is loaded only when a
/// plan actually declares `housing_needs:`, so every existing plan stays
/// byte-identical (no table read, no events emitted). Returns the World-B
/// phase labels for [`CompiledPlan::world_b_phases`].
fn emit_housing(
    log: &mut EventLog,
    plan: &Plan,
    adult_ids: &[MemberId],
    primary_id: MemberId,
    evaluation_date: chrono::NaiveDate,
    eval_year: i32,
) -> Result<Vec<String>, CompileError> {
    if plan.housing_needs.is_empty() {
        return Ok(Vec::new());
    }
    let anchors = home_cost::AnchorTable::embedded()?;
    let world_b_phases = emit_housing_needs(
        log,
        &plan.housing_needs,
        &anchors,
        adult_ids,
        primary_id,
        eval_year,
    )?;
    // Buy side (inc4 Step B): the buyable-home catalogue. One inert
    // `HousingPurchaseConfigured` per (phase × rung × tier); a buy arm
    // activates an entry via its selection or `--housing_buy_rung`, the
    // all-rent BASE CASE activates none (ADR 0117).
    emit_housing_buy_catalogue(
        log,
        &plan.housing_needs,
        &anchors,
        &crate::housing_assumptions::HousingAssumptions::default(),
        plan.housing_whole_house_rent_edge,
        evaluation_date,
        eval_year,
    )?;
    Ok(world_b_phases)
}

/// Emit one `IncomePlanned` / `ExpensePlanned` per declared lump sum.
fn emit_lump_sums(
    log: &mut EventLog,
    plan: &Plan,
    member_ids: &HashMap<String, MemberId>,
    primary_id: MemberId,
) -> Result<(), CompileError> {
    for ls in &plan.lump_sums {
        if plan
            .opening_tax_year
            .as_ref()
            .is_some_and(|opening| ls.date < opening.as_of)
        {
            continue;
        }
        let member = resolve_member(ls.member.as_deref(), member_ids, primary_id)?;
        let date = to_domain_date(ls.date)?;
        let amount = to_currency(ls.amount)?;
        let ev = match ls.category {
            LumpSumCategory::Income => CashflowEvent::IncomePlanned {
                id: SmolStr::new(&ls.name),
                category: SmolStr::new(&ls.name),
                member,
                amount,
                planned_for: date,
                facets: facets_for(CategoryFacet::Income, ls.tax_character, None, ls.currency),
            },
            LumpSumCategory::Essential => CashflowEvent::ExpensePlanned {
                id: SmolStr::new(&ls.name),
                category: SmolStr::new(&ls.name),
                payer: member,
                amount,
                planned_for: date,
                facets: facets_for(
                    CategoryFacet::Essential,
                    ls.tax_character,
                    None,
                    ls.currency,
                ),
            },
            LumpSumCategory::Flexible => CashflowEvent::ExpensePlanned {
                id: SmolStr::new(&ls.name),
                category: SmolStr::new(&ls.name),
                payer: member,
                amount,
                planned_for: date,
                facets: facets_for(
                    CategoryFacet::Discretionary,
                    ls.tax_character,
                    None,
                    ls.currency,
                ),
            },
        };
        log.append(cashflow_envelope(&ev, Timestamp::from_date(date)))?;
    }
    Ok(())
}

fn resolve_member(
    name: Option<&str>,
    members: &HashMap<String, MemberId>,
    primary: MemberId,
) -> Result<MemberId, CompileError> {
    match name {
        None => Ok(primary),
        Some(n) => members
            .get(n)
            .copied()
            .ok_or_else(|| CompileError::UnknownMember(n.to_string())),
    }
}

fn emit_expenses(
    log: &mut EventLog,
    exps: &[crate::schema::RecurringCashflow],
    category: CategoryFacet,
    member_ids: &HashMap<String, MemberId>,
    adult_ids: &[MemberId],
    primary: MemberId,
    eval_year: i32,
) -> Result<(), CompileError> {
    for e in exps {
        let member = resolve_member(e.member.as_deref(), member_ids, primary)?;
        // Expense aliveness condition (tmkt, interim slice of ADR 0048):
        // no `member:` key = a SHARED household expense that continues
        // until the LAST adult dies (`AnyMemberAlive`, declaration order
        // for byte-determinism); an explicit `member:` = a personal
        // expense that dies with that member. `payer` stays the resolved
        // member (primary for shared) — routing/attribution, not the
        // death gate. Pre-tmkt, unset-member expenses implicitly died
        // with the primary: on primary-first death the survivor consumed
        // ~$0 for decades, inflating bequest and erasing survivor
        // essential risk.
        let condition = match e.member.as_deref() {
            None => cashflow::Condition::AnyMemberAlive(adult_ids.to_vec()),
            Some(_) => cashflow::Condition::MemberAlive(member),
        };
        validate_growth_rate(&e.name, e.real_growth_rate, false)?;
        let start_year = e.start_year.unwrap_or(eval_year);
        let start = Date::from_ymd(start_year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
        let end = Date::from_ymd(e.end_year, 12, 31).map_err(|_| CompileError::InvalidDate)?;
        let id = RecurringId::new();
        let ev = CashflowEvent::RecurringExpenseStarted {
            id,
            category: SmolStr::new(&e.name),
            payer: member,
            amount_per_period: to_currency(e.amount_per_yr / 12.0)?,
            period: Period::Monthly,
            start,
            end: Some(end),
            facets: facets_for(category, e.tax_character, None, e.currency),
            condition,
        };
        log.append(cashflow_envelope(&ev, Timestamp::from_date(start)))?;
        append_growth_steps(log, id, false, e.real_growth_rate, start_year, e.end_year)?;
    }
    Ok(())
}

/// A housing phase's resolved rent state (ADR 0074 Decision 1).
#[derive(Debug)]
enum PhaseRent {
    /// An observable or imputable monthly market rent (CAD) — the t=0 anchor for
    /// the universal-rent stream.
    Market(Decimal),
    /// **World-B**: buyable but not rentable. The home-cost table found no rent
    /// comp (`NoRentAnchor`) — neither observed nor imputable. Not an error: a
    /// first-class signal threaded to the buy-vs-rent verdict (inc4).
    WorldB,
}

/// Resolve a housing phase's rent against the home-cost anchor table (ADR 0074
/// Decision 1). A `NoRentAnchor` (thin/absent rental market) is the **World-B**
/// signal — `Ok(PhaseRent::WorldB)`, NOT a crash. Every OTHER resolution failure
/// (unknown neighbourhood/type, bad percentile, empty curve) stays a loud
/// `CompileError`, never an imputation — the World-B carve-out is precise.
fn phase_rent(
    anchors: &home_cost::AnchorTable,
    spec: &crate::schema::HousingSpec,
) -> Result<PhaseRent, CompileError> {
    // Closed-set gate: an unknown neighbourhood KEY is a config typo — loud,
    // never World-B (a missing stratum under a KNOWN key is the thin-market
    // signal below).
    if !anchors.knows_neighbourhood(&spec.neighbourhood) {
        return Err(CompileError::from(
            home_cost::HomeCostError::UnknownNeighbourhood(spec.neighbourhood.clone()),
        ));
    }
    // A phase floor is a CONCRETE rental — it must name a type (type-free specs
    // exist only on rent rungs, ADR 0117 § 1).
    let Some(property_type) = spec.property_type else {
        return Err(CompileError::HousingFlexTier(format!(
            "housing spec `{}` {}br has no `type` — a phase floor must name one \
             (type-free specs are for rent rungs only, ADR 0117)",
            spec.neighbourhood, spec.beds
        )));
    };
    let pct = home_cost::Percentile::new(spec.niceness_percentile)?;
    match anchors.rent(&spec.neighbourhood, property_type, spec.beds, pct) {
        Ok(est) => Ok(PhaseRent::Market(est.mid.amount())),
        // Buyable-but-not-rentable: representable state, not a load failure.
        // (Detached rental specs are World-B BY DESIGN — the vendor's House rent
        // is per-unit, not a whole-house lease; ADR 0116 § 5.)
        Err(home_cost::HomeCostError::NoRentAnchor(_, _, _)) => Ok(PhaseRent::WorldB),
        // Any other home-cost failure is a genuine, loud config error.
        Err(e) => Err(CompileError::from(e)),
    }
}

/// Resolve a GRADE's rent-side monthly rent (CAD) per its pricing mode (ADR
/// 0117 § 2 pricing, ADR 0119 grade shape): `rent_whole_house` grades read the
/// committed listings band at the plan's bracket `edge`; type-free rent specs
/// read the pooled spec-rent stratum at the spec's niceness percentile; typed
/// specs read the typed stratum. A grade's rent side must be priceable —
/// every miss is a loud `CompileError`, never World-B (the grade is a flex
/// goal the household wants funded, not a tenure verdict).
fn rent_rung_rent(
    anchors: &home_cost::AnchorTable,
    phase: &str,
    tier: &crate::schema::HousingFlexTier,
    edge: home_cost::BandEdge,
) -> Result<Decimal, CompileError> {
    let spec = &tier.rent_spec;
    if !anchors.knows_neighbourhood(&spec.neighbourhood) {
        return Err(CompileError::from(
            home_cost::HomeCostError::UnknownNeighbourhood(spec.neighbourhood.clone()),
        ));
    }
    if tier.rent_whole_house {
        // ADR 0121: a whole-house rent side is YIELD-IMPUTED — its own price
        // stratum × the listings-band-calibrated gross yield at the plan's
        // bracket `edge`. The band fixes the level; the price carries the
        // beds × type × niceness structure the raw band (pre-0121 read)
        // could not. A priceable spec needs a type.
        let Some(pt) = spec.property_type else {
            return Err(CompileError::HousingFlexTier(format!(
                "phase '{phase}' whole_house rent rung needs a `type:` — its rent \
                 is yield-imputed from the spec's PRICE stratum (ADR 0121), and \
                 prices are typed"
            )));
        };
        let pct = home_cost::Percentile::new(spec.niceness_percentile)?;
        return match anchors.imputed_house_rent(&spec.neighbourhood, pt, spec.beds, pct, edge) {
            Ok(rent) => Ok(rent.amount()),
            Err(e @ home_cost::HomeCostError::NoPriceAnchor(_, _, _)) => {
                Err(CompileError::HousingFlexTier(format!(
                    "phase '{phase}' whole_house rent rung is unpriceable ({e}) — \
                     the yield-imputed rent needs the spec's price stratum"
                )))
            }
            Err(e) => Err(CompileError::from(e)),
        };
    }
    let pct = home_cost::Percentile::new(spec.niceness_percentile)?;
    let resolved = match spec.property_type {
        // Typed rung: the (neighbourhood × type × beds) stratum.
        Some(pt) => anchors.rent(&spec.neighbourhood, pt, spec.beds, pct),
        // Type-free rung (ADR 0117 § 1): the pooled (neighbourhood × beds)
        // spec-rent stratum — "N bedrooms here, delivered by whatever exists".
        None => anchors.spec_rent(&spec.neighbourhood, spec.beds, pct),
    };
    match resolved {
        Ok(est) => Ok(est.mid.amount()),
        Err(home_cost::HomeCostError::NoRentAnchor(_, _, _)) => Err(CompileError::HousingFlexTier(
            format!("phase '{phase}' rent rung spec is World-B (not rentable)"),
        )),
        Err(e) => Err(CompileError::from(e)),
    }
}

/// Desugar `housing_needs` FLEX rungs (ADR 0074 tiered-ladder, tk 2z5brx) into the
/// existing primitives BEFORE the rest of compile runs. Each grade contributes
/// one marginal rental expense and a cumulative shared funding target (ADR 0132),
/// derived from home-cost. Its buy side re-specs the purchase catalogue in
/// [`emit_housing_buy_catalogue`], with ownership merged into the grade's score.
/// A plan with no flex rungs is untouched — no anchor table is loaded.
/// `pub(crate)` for [`crate::load_for_scoring`], which applies the SAME
/// tiered-ladder desugar to the schema views it returns, keeping their goal
/// lists consistent with the compiled plan. Single-shot per plan object — NOT
/// idempotent (a second call double-adds), so apply once to each freshly-loaded plan.
pub(crate) fn desugar_housing_flex_tiers(plan: &mut Plan) -> Result<(), CompileError> {
    // Fast path: no flex rungs ⇒ no anchor load, byte-identical to the pre-ladder
    // model. Only when a rung exists do we pull the embedded home-cost table.
    if plan
        .housing_needs
        .iter()
        .all(|p| p.flex_tiers.is_empty() && p.own_priority.is_none())
    {
        return Ok(());
    }
    let anchors = home_cost::AnchorTable::embedded()?;
    desugar_housing_flex_tiers_with(plan, &anchors)
}

/// Title-case a `neighbourhood` anchor key (`riley_park` → `Riley Park`) for the
/// self-describing label on a desugared housing goal (ADR 0101). The viewer's
/// floor labels derive the same way; doing it here keeps housing-goal naming in
/// one structured place instead of a viewer-side lookup.
fn humanize_hood(key: &str) -> String {
    key.split('_')
        .map(|w| {
            let mut c = w.chars();
            match c.next() {
                Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
                None => String::new(),
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// Anchor-injecting core of [`desugar_housing_flex_tiers`] — tests drive it with a
/// SYNTHETIC anchor table (ADR 0078: tests are math tests; the real anchor data is
/// never loaded in a unit test).
fn desugar_housing_flex_tiers_with(
    plan: &mut Plan,
    anchors: &home_cost::AnchorTable,
) -> Result<(), CompileError> {
    use crate::schema::{CurrencyYaml, GoalBinding, GoalSpec, GoalUnitYaml, RecurringCashflow};
    use rust_decimal::prelude::ToPrimitive;

    let mut new_lines: Vec<RecurringCashflow> = Vec::new();
    let mut new_goals: Vec<GoalSpec> = Vec::new();
    let edge = plan.housing_whole_house_rent_edge;
    for ph in &plan.housing_needs {
        if ph.flex_tiers.is_empty() {
            // A gradeless phase declaring the tenure preference has nothing to
            // buy — loud, not silent (ADR 0119).
            if ph.own_priority.is_some() {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' declares own_priority but no grades — there is \
                     nothing to buy",
                    ph.phase
                )));
            }
            continue;
        }
        let floor_rent = match phase_rent(anchors, &ph.spec)? {
            PhaseRent::Market(r) => r,
            PhaseRent::WorldB => {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' floor spec is World-B (not rentable); a tiered phase needs a \
                     rentable essential floor",
                    ph.phase
                )));
            }
        };
        // GRADE goals (ADR 0119): each flex tier is ONE tenure-agnostic home
        // class — funded by the derived rent premium in a rent regime, or by
        // ownership at >= its ladder rung in a buy regime (the `grade_own`
        // merge). Each grade carries its own ordinal priority — validated
        // DISTINCT, loud (each grade is its own goal).
        {
            let mut seen_priorities = std::collections::HashSet::new();
            if let Some(dup) = ph
                .flex_tiers
                .iter()
                .find(|t| !seen_priorities.insert(t.priority))
            {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' grades share priority {} — each grade is its \
                     own goal (ADR 0119), so every grade must declare a \
                     DISTINCT priority",
                    ph.phase, dup.priority
                )));
            }
        }
        // The planned downsize sells the home at the next phase boundary;
        // `end_year + 1` is that sale year (this phase ends the year before
        // the downsize). Ownership windows run `[window_start_year, sale_year)`.
        let sale_year = ph.end_year + 1;
        let quoted_rents = ph
            .flex_tiers
            .iter()
            .map(|t| rent_rung_rent(anchors, &ph.phase, t, edge))
            .collect::<Result<Vec<_>, _>>()?;
        // Grades mean AT LEAST this home class. A cheaper higher option can
        // deliver a lower grade too. Suffix minima preserve the market quotes
        // while making cumulative fulfillment targets nondecreasing (ADR 0132).
        let mut effective_rents = quoted_rents.clone();
        for i in (0..effective_rents.len() - 1).rev() {
            effective_rents[i] = effective_rents[i].min(effective_rents[i + 1]);
        }
        let mut previous_rent = floor_rent;
        let mut cumulative_lines = Vec::new();
        for (i, tier) in ph.flex_tiers.iter().enumerate() {
            let rung = (i + 1) as u8;
            // The grade-equivalence claim: both sides deliver "this many
            // bedrooms in this neighbourhood" — validated loud. Type and
            // niceness MAY differ per regime (the market shapes each side).
            if tier.rent_spec.neighbourhood != tier.buy_spec.neighbourhood {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' grade {rung}: rent_spec ({}) and buy_spec ({}) \
                     name different neighbourhoods — one grade is one place",
                    ph.phase, tier.rent_spec.neighbourhood, tier.buy_spec.neighbourhood
                )));
            }
            if tier.rent_spec.beds != tier.buy_spec.beds {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' grade {rung}: rent_spec ({}br) and buy_spec \
                     ({}br) disagree on bedrooms — beds ARE the grade",
                    ph.phase, tier.rent_spec.beds, tier.buy_spec.beds
                )));
            }
            let window_start_year = tier
                .window_start_year
                .or(ph.start_year)
                .unwrap_or(ph.end_year);
            let rung_rent = quoted_rents[i];
            if rung_rent <= floor_rent {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' grade {rung} rent side (${rung_rent}/mo) is no costlier than its \
                     floor (${floor_rent}/mo); a grade must be a premium ABOVE the floor",
                    ph.phase
                )));
            }
            let premium_monthly = effective_rents[i] - previous_rent;
            previous_rent = effective_rents[i];
            let amount_per_yr = (premium_monthly * Decimal::from(12))
                .to_f64()
                .unwrap_or(0.0);
            // What the rent side IS, for labels: a typed dwelling, a type-free
            // bedroom spec, or a whole-house lease.
            let rent_kind_label = if tier.rent_whole_house {
                "whole-house".to_owned()
            } else {
                match tier.rent_spec.property_type {
                    Some(pt) => pt.to_string(),
                    None => "spec".to_owned(),
                }
            };
            let buy_type_word = tier
                .buy_spec
                .property_type
                .map(|pt| pt.to_string())
                .unwrap_or_else(|| "home".to_owned());
            // Same line name the pre-0119 rent rungs used — the HousingPolicy
            // suppresses every line under the `housing_<phase>_flex_rent`
            // prefix at purchase, unchanged.
            let line_name = format!("housing_{}_flex_rent_r{rung}", ph.phase);
            cumulative_lines.push(line_name.clone());
            new_lines.push(RecurringCashflow {
                name: line_name.clone(),
                member: None,
                amount_per_yr,
                start_year: ph.start_year,
                end_year: ph.end_year,
                real_growth_rate: 0.0,
                priority: 0,
                beneficiary: None,
                tax_character: None,
                employer: None,
                currency: Some(CurrencyYaml::Cad),
                label: Some(format!(
                    "{} {}br {} rent premium",
                    humanize_hood(&tier.rent_spec.neighbourhood),
                    tier.rent_spec.beds,
                    rent_kind_label
                )),
                description: Some(format!(
                    "Additional rent for this housing upgrade in the {} phase. \
                     Earlier upgrades are paid once; a cheaper higher-grade home \
                     can also meet this target.",
                    ph.phase
                )),
                cadence: Some(CadenceYaml::Monthly),
            });
            let unit = tier
                .unit
                .clone()
                .unwrap_or(GoalUnitYaml::PNoSustainedBreach {
                    short_threshold: 0.80,
                    sustained_periods: 1,
                });
            new_goals.push(GoalSpec {
                rent_grade: Some(crate::schema::RentGradeYaml {
                    phase: ph.phase.clone(),
                    cumulative_lines: cumulative_lines.clone(),
                }),
                natural_unit: None,
                // `_r<n>` (1-based ladder order) — stable under repricing, and
                // the id the priority editor addresses (ADR 0108). The same
                // index `--housing_buy_rung` selects.
                id: format!("{}_grade_r{rung}", ph.phase),
                priority: tier.priority,
                jnd: tier.jnd,
                unit,
                binds: vec![GoalBinding {
                    claimant: None,
                    lines: vec![line_name],
                    ..Default::default()
                }],
                // Presentation-only (ADR 0077): the grades + own goal of one
                // housing phase share a group so plan-view brackets them.
                group: Some(format!("housing_{}", ph.phase)),
                // Mechanical label: the grade is the lived outcome — place,
                // bedrooms, niceness. Tenure is a regime, so no tenure word
                // here. When the two sides agree on the percentile (the
                // canonical shape since 2026-07-08: a grade IS a beds ×
                // niceness pair) show it once; when they differ, show both.
                label: Some(format!(
                    "Home: {} — {}BR {}",
                    humanize_hood(&tier.rent_spec.neighbourhood),
                    tier.rent_spec.beds,
                    if tier.rent_spec.niceness_percentile == tier.buy_spec.niceness_percentile {
                        format!("(p{})", tier.rent_spec.niceness_percentile)
                    } else {
                        format!(
                            "(rent p{} / buy p{})",
                            tier.rent_spec.niceness_percentile, tier.buy_spec.niceness_percentile
                        )
                    },
                )),
                description: Some(format!(
                    "Live in at least a {}BR-class home in {} through the {} phase — \
                     renting ({} p{}) or owning ({buy_type_word} p{}, ladder \
                     rung {rung}, `--housing_buy_rung {rung}`). A year counts \
                     if the rent premium held OR the household owned at rung \
                     >= {rung} (ADR 0119). Rental targets include earlier upgrades, \
                     paid once across housing goals.",
                    tier.rent_spec.beds,
                    humanize_hood(&tier.rent_spec.neighbourhood),
                    ph.phase,
                    rent_kind_label,
                    tier.rent_spec.niceness_percentile,
                    tier.buy_spec.niceness_percentile,
                )),
                grade_own: Some(crate::schema::GradeOwnYaml {
                    window_start_year,
                    sale_year,
                    min_rung: rung,
                }),
            });
        }
        // The single tenure-preference goal (ADR 0119): "own our home", any
        // grade — `own_and_hold` state-scored, credited by ANY purchase
        // (min_rung 1). This is what makes buying count for something beyond
        // its consequences; without it rent-vs-buy is decided purely by the
        // other goals.
        if let Some(own_priority) = ph.own_priority {
            if ph.flex_tiers.is_empty() {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' declares own_priority but no grades — there is \
                     nothing to buy",
                    ph.phase
                )));
            }
            let window_start_year = ph
                .flex_tiers
                .iter()
                .map(|t| t.window_start_year.or(ph.start_year).unwrap_or(ph.end_year))
                .min()
                .unwrap_or(ph.end_year);
            new_goals.push(GoalSpec {
                natural_unit: None,
                id: format!("{}_own", ph.phase),
                priority: own_priority,
                jnd: ph.own_jnd,
                unit: GoalUnitYaml::OwnAndHold {
                    window_start_year,
                    sale_year,
                    min_rung: 1,
                },
                binds: vec![],
                group: Some(format!("housing_{}", ph.phase)),
                // The ownership goal is place-independent:
                // owning WHATEVER home we live in — where and at what grade
                // is the grade rows' business.
                label: Some("Own our home".to_string()),
                description: Some(format!(
                    "Own whatever home we live in through the {} phase rather \
                     than renting — ANY ladder rung counts (the tenure \
                     preference; which grade we live at is the grade goals' \
                     business, ADR 0119).",
                    ph.phase,
                )),
                grade_own: None,
                rent_grade: None,
            });
        }
    }
    plan.expenses.flexible.extend(new_lines);
    plan.goals.extend(new_goals);
    // Synthesized goals are appended; restore the by-priority order the rest of the
    // pipeline (and the load_household invariant) expects. Priorities are distinct
    // (validate_goals enforces the leximin total order), so this is a stable sort.
    plan.goals.sort_by_key(|g| g.priority);
    Ok(())
}

/// Validate the bounded current-lease override before any housing desugaring.
fn validate_known_rents(plan: &Plan) -> Result<(), CompileError> {
    use chrono::Datelike;
    let eval = plan
        .evaluation_date
        .ok_or(CompileError::MissingEvaluationDate)?;
    for ph in &plan.housing_needs {
        let Some(rent) = &ph.known_rent else { continue };
        let invalid =
            |reason: &str| CompileError::KnownRent(format!("phase '{}': {reason}", ph.phase));
        if !rent.monthly_cad.is_finite()
            || rent.monthly_cad <= 0.0
            || Decimal::from_f64_retain(rent.monthly_cad).is_none_or(|v| v <= Decimal::ZERO)
        {
            return Err(invalid(
                "monthly_cad must be positive, finite and representable",
            ));
        }
        if rent.provenance.trim().is_empty() {
            return Err(invalid("provenance must be nonempty"));
        }
        let start = ph.start_year.unwrap_or(eval.year());
        if start > eval.year() || ph.end_year < eval.year() {
            return Err(invalid(
                "only the phase active at evaluation may use a known lease",
            ));
        }
        if !(start..=ph.end_year).contains(&rent.reported_on.year()) {
            return Err(invalid(
                "reported_on must fall within the lease's planning phase",
            ));
        }
        if !ph.rent_only || !ph.flex_tiers.is_empty() || ph.own_priority.is_some() {
            return Err(invalid(
                "requires rent_only: true, no flex_tiers and no own_priority",
            ));
        }
    }
    Ok(())
}

/// Compile the `housing_needs:` schedule into the **universal-rent essential `Out`
/// stream** (ADR 0074 Decision 2): every phase pays its known lease or derived market rent
/// unconditionally, as a shared household essential that runs until the last adult
/// dies. CAD-denominated (re-priced per path at the ledger boundary); flat-real in
/// inc1. No tenure conditionals — that bug class (ADR 0048) stays unrepresentable.
/// Returns the labels of any **World-B** phases (buyable-not-rentable; no
/// universal-rent stream emitted for them — there is no anchor to derive). The
/// caller threads these onto [`CompiledPlan::world_b_phases`].
fn emit_housing_needs(
    log: &mut EventLog,
    phases: &[crate::schema::HousingNeedPhase],
    anchors: &home_cost::AnchorTable,
    adult_ids: &[MemberId],
    primary: MemberId,
    eval_year: i32,
) -> Result<Vec<String>, CompileError> {
    let mut world_b_phases = Vec::new();
    for ph in phases {
        let rent = match &ph.known_rent {
            Some(known) => PhaseRent::Market(
                Decimal::from_f64_retain(known.monthly_cad)
                    .ok_or_else(|| CompileError::KnownRent("invalid known rent".into()))?,
            ),
            None => phase_rent(anchors, &ph.spec)?,
        };
        let monthly_rent_cad = match rent {
            PhaseRent::Market(rent) => rent,
            PhaseRent::WorldB => {
                // No rent anchor ⇒ no universal-rent stream (there is nothing to
                // derive). Record the phase as buyable-not-rentable and move on;
                // inc4 decides infeasible-vs-shadow from this flag.
                world_b_phases.push(ph.phase.clone());
                continue;
            }
        };
        let start_year = ph.start_year.unwrap_or(eval_year);
        let start = Date::from_ymd(start_year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
        let end = Date::from_ymd(ph.end_year, 12, 31).map_err(|_| CompileError::InvalidDate)?;
        let ev = CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: SmolStr::new(format!("housing_{}", ph.phase)),
            payer: primary,
            amount_per_period: Currency::<USD>::new(monthly_rent_cad),
            period: Period::Monthly,
            start,
            end: Some(end),
            facets: facets_for(
                CategoryFacet::Essential,
                None,
                None,
                Some(crate::schema::CurrencyYaml::Cad),
            ),
            condition: cashflow::Condition::AnyMemberAlive(adult_ids.to_vec()),
        };
        log.append(cashflow_envelope(&ev, Timestamp::from_date(start)))?;
    }
    Ok(world_b_phases)
}

/// Months from the evaluation date to the start of a housing phase (Jan 1 of
/// `start_year`) — the `purchase_month_offset` an arm that buys this phase pays
/// its down payment at. Saturates at 0 (a phase whose start precedes evaluation
/// is bought immediately).
fn months_from_eval(evaluation_date: chrono::NaiveDate, start_year: i32) -> u32 {
    use chrono::Datelike;
    let eval_month = evaluation_date.month() as i32;
    let months = (start_year - evaluation_date.year()) * 12 + (1 - eval_month);
    months.max(0) as u32
}

/// Compile the `housing_needs:` schedule into the **buyable-home catalogue**
/// (ADR 0074 v4 inc4 Step B; per-rung LADDER per ADR 0117): one
/// [`CashflowEvent::HousingPurchaseConfigured`] per
/// `(phase × buy rung × {Floor, Upgrade} tier)`, carrying the fully-derived
/// `HomePurchase` parameters so the `strategy` crate — which cannot see
/// `home-cost` — reads them via the codec (the DI precedent).
///
/// Every entry is emitted unconditionally; a buy arm engages one only when its
/// selection names that `(phase, tier, rung)` or its `buy_rung` scenario
/// selector matches (the rent BASE CASE selects none ⇒ the catalogue is inert,
/// byte-identical). `home-cost` supplies price + the owned home's imputed-rent
/// counterfactual — the **whole-house listings band at the plan's bracket
/// `edge`** for a detached (house-form) home (ADR 0117 § 2: the owner-occupier
/// of the whole structure avoids a whole-house rent, an object the vendor
/// snapshot cannot price), and the pooled **spec rent** for every other type
/// (ADR 0116 § 5). [`HousingAssumptions`] supplies the carrying + financing
/// terms it does not carry. A **World-B** entry (no rent counterfactual for
/// the buyable home) carries the price/financing but a ZERO imputed-rent
/// dividend, with `world_b: true` threaded for the verdict.
///
/// A missing PRICE stratum is a loud `CompileError` (a buyable home you cannot
/// price is a genuine config error), as is a missing `type` on a buy rung.
fn emit_housing_buy_catalogue(
    log: &mut EventLog,
    phases: &[crate::schema::HousingNeedPhase],
    anchors: &home_cost::AnchorTable,
    assumptions: &crate::housing_assumptions::HousingAssumptions,
    edge: home_cost::BandEdge,
    evaluation_date: chrono::NaiveDate,
    eval_year: i32,
) -> Result<(), CompileError> {
    for (i, ph) in phases.iter().enumerate() {
        // A known current lease is a rented commitment, with no purchasable
        // counterfactual. Future phases retain their market-priced catalogue.
        if ph.known_rent.is_some() {
            continue;
        }
        // ADR 0119: EVERY grade's buy side re-specs a buyable home — the
        // ladder, rung k = grade k. No grades ⇒ the phase floor spec is the
        // sole (rung-1) buyable home (pre-ladder behaviour).
        let buy_tiers: Vec<Option<&crate::schema::HousingFlexTier>> = {
            let tiers: Vec<_> = ph.flex_tiers.iter().map(Some).collect();
            if tiers.is_empty() { vec![None] } else { tiers }
        };
        let start_year = ph.start_year.unwrap_or(eval_year);
        let purchase_month_offset = months_from_eval(evaluation_date, start_year);
        // ADR 0074 inc5: an owned phase is held for its phase and SOLD at the
        // downsize — the start of the NEXT need phase. The terminal phase has no
        // next phase ⇒ `None` ⇒ held to death (PRE + §1014 step-up, no sale tax),
        // reproducing inc4 buy-and-hold byte-identically.
        let sale_month_offset = phases
            .get(i + 1)
            .map(|next| months_from_eval(evaluation_date, next.start_year.unwrap_or(eval_year)));
        // ADR 0123: the imputed-rent dividend = this phase's universal-rent
        // debit level, for EVERY rung and tier — the cash the owner actually
        // stops paying (net 0 against the debit by construction). A World-B
        // phase has no universal-rent stream ⇒ zero dividend (nothing was
        // being paid). Sizing the dividend to the BOUGHT home minted the
        // rung-vs-essential spread as phantom investable cash (tk 4acv1e);
        // the owned home's niceness is priced by the grade goals (ADR 0119
        // merge scores owned rungs 1.0), never as cash.
        let phase_dividend = match phase_rent(anchors, &ph.spec)? {
            PhaseRent::Market(rent) => rent,
            PhaseRent::WorldB => Decimal::ZERO,
        };
        for (rung_idx, buy_tier) in buy_tiers.iter().enumerate() {
            let rung = (rung_idx + 1) as u8;
            let buy_spec = buy_tier.map(|t| &t.buy_spec).unwrap_or(&ph.spec);
            // A buyable home is a CONCRETE dwelling — its spec must name a type
            // (the price stratum and carrying rate are typed).
            let Some(property_type) = buy_spec.property_type else {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' buy rung {rung} spec has no `type` — a buyable home \
                     must name one (type-free specs are for rent rungs only)",
                    ph.phase
                )));
            };
            let base_pct = home_cost::Percentile::new(buy_spec.niceness_percentile)?;
            // The owned home's rent counterfactual — the World-B key ONLY
            // (buyable-not-rentable when the home can't be priced as a
            // rental): a DETACHED home is a whole-house lease — YIELD-IMPUTED
            // from the home's own price stratum at the bracket `edge`
            // (ADR 0121); any other type the ADR 0116 § 5 pooled spec rent.
            // It is deliberately NOT the imputed-rent dividend: the dividend
            // mirrors the universal-rent DEBIT (net 0, ADR 0123) — an
            // owner-occupier stops paying rent, they don't earn their home's
            // rental value (tk 4acv1e: sizing the dividend to the bought rung
            // minted the rung-vs-essential spread as phantom investable cash).
            let counterfactual = |pct: home_cost::Percentile| {
                anchors
                    .owned_home_rent(
                        &buy_spec.neighbourhood,
                        property_type,
                        buy_spec.beds,
                        pct,
                        edge,
                    )
                    .map(|rent| rent.amount())
            };
            let world_b = match counterfactual(base_pct) {
                Ok(_) => false,
                Err(home_cost::HomeCostError::NoRentAnchor(_, _, _)) => true,
                // No listings file merged ⇒ no yield ⇒ no honest whole-house
                // counterfactual exists — the same World-B meaning (ADR 0121).
                Err(home_cost::HomeCostError::NoYieldAnchor) => true,
                Err(e) => return Err(CompileError::from(e)),
            };
            let carrying_rate = assumptions.carrying_rate(property_type);
            // ADR 0074 Stage B: a `buy` flex rung AUTO-ENGAGES a flexible-start
            // purchase on its FLOOR entry when the scenario selects its rung
            // (`--housing_buy_rung`, ADR 0117; rent is the base case). The window
            // `[window_start_year, window_end_year]` defaults to the phase span;
            // offsets are months-from-eval (the `end` runs through the whole
            // final year, +11). `None` ⇒ a fixed-timing arm selected explicitly.
            // A `rent_only` phase is ALWAYS rented (ADR 0120 tenure-is-a-world
            // property, EXCEPTED here): suppress the flex-buy window so no
            // purchase auto-engages in any world, and the grade is credited
            // solely through the rent-premium waterfall. The downsize/empty-nest
            // home is the canonical case — we do not model owning it.
            let flex_buy_window_offsets = if ph.rent_only {
                None
            } else {
                buy_tier.map(|t| {
                    let ws = t.window_start_year.unwrap_or(start_year);
                    let we = t.window_end_year.unwrap_or(ph.end_year);
                    (
                        months_from_eval(evaluation_date, ws),
                        months_from_eval(evaluation_date, we) + 11,
                    )
                })
            };
            for tier in [HousingTier::Floor, HousingTier::Upgrade] {
                let niceness_percentile = match tier {
                    HousingTier::Floor => buy_spec.niceness_percentile,
                    HousingTier::Upgrade => (buy_spec.niceness_percentile
                        + assumptions.upgrade_percentile_delta)
                        .min(99),
                };
                let pct = home_cost::Percentile::new(niceness_percentile)?;
                // Price MUST resolve — a buyable home with no price stratum is a loud
                // config error, never a silent skip.
                let price = anchors
                    .price(&buy_spec.neighbourhood, property_type, buy_spec.beds, pct)?
                    .mid
                    .amount();
                // Imputed rent: the phase dividend (ADR 0123, derived above) —
                // independent of the ENTRY's `world_b` flag, which keys
                // verdict semantics, not cash: the owner of an unpriceable
                // home still stops paying the phase's rent.
                let imputed_rent = phase_dividend;
                let carrying_monthly = (price
                    * Decimal::from_f64_retain(carrying_rate).unwrap_or(Decimal::ZERO)
                    / Decimal::from(12))
                .round_dp(2);
                let ev = CashflowEvent::HousingPurchaseConfigured {
                    phase: SmolStr::new(&ph.phase),
                    rung,
                    tier,
                    niceness_percentile,
                    world_b,
                    purchase_month_offset,
                    sale_month_offset,
                    selling_cost_fraction: assumptions.selling_cost_fraction,
                    price: Currency::<CAD>::new(price),
                    imputed_rent_monthly: Currency::<CAD>::new(imputed_rent),
                    carrying_cost_monthly: Currency::<CAD>::new(carrying_monthly),
                    down_payment_fraction: assumptions.down_payment_fraction,
                    amortization_months: assumptions.amortization_months,
                    term_months: assumptions.term_months,
                    rate_spread_annual: assumptions.rate_spread_annual,
                    transaction_cost_fraction: assumptions.transaction_cost_fraction,
                    // Only the FLOOR entry of a flex_buy rung auto-engages; the
                    // Upgrade tier stays a fixed-timing explicit arm.
                    flex_buy_window: match tier {
                        HousingTier::Floor => flex_buy_window_offsets,
                        HousingTier::Upgrade => None,
                    },
                };
                // The catalogue entry occurs at the phase start (purchase time).
                let occurred =
                    Date::from_ymd(start_year, 1, 1).map_err(|_| CompileError::InvalidDate)?;
                log.append(cashflow_envelope(&ev, Timestamp::from_date(occurred)))?;
            }
        }
    }
    Ok(())
}

/// One buy-ladder rung priced for DISPLAY (plan-view itemization, ADR 0117).
/// The same vendor-snapshot read the catalogue emission performs — spec pct,
/// Floor tier — without touching the event log.
#[derive(Debug, Clone, PartialEq)]
pub struct BuyRungDisplay {
    /// 1-based rung order (the `--housing_buy_rung` selector value).
    pub rung: u8,
    /// Mechanical spec label, e.g. `3BR condo (p50)`.
    pub label: String,
    /// Purchase price (CAD, snapshot mid) at the rung's spec percentile.
    pub price_cad: f64,
    /// The grade's RENT side (CAD/month, same snapshot read the desugar
    /// prices the rung with): the full lease cost of this home, NOT the
    /// premium over the phase floor.
    pub rent_month_cad: f64,
}

/// Price each phase's BUY rungs for display, keyed by phase name. Phases with
/// no explicit `buy` flex rung are omitted — this is a presentation read for
/// the `own_and_hold` goal row, not the simulation catalogue (which also
/// covers rung-less phases and the Upgrade tier).
pub fn buy_rung_display_catalogue(
    plan: &Plan,
) -> Result<HashMap<String, Vec<BuyRungDisplay>>, CompileError> {
    if plan.housing_needs.is_empty() {
        return Ok(HashMap::new());
    }
    let anchors = home_cost::AnchorTable::embedded()?;
    buy_rung_display_catalogue_with(plan, &anchors)
}

/// Anchor-injecting core of [`buy_rung_display_catalogue`] — tests drive it
/// with a synthetic table.
fn buy_rung_display_catalogue_with(
    plan: &Plan,
    anchors: &home_cost::AnchorTable,
) -> Result<HashMap<String, Vec<BuyRungDisplay>>, CompileError> {
    use rust_decimal::prelude::ToPrimitive;
    let mut out: HashMap<String, Vec<BuyRungDisplay>> = HashMap::new();
    for ph in &plan.housing_needs {
        let mut rungs = Vec::new();
        for (rung_idx, tier) in ph.flex_tiers.iter().enumerate() {
            let spec = &tier.buy_spec;
            let Some(property_type) = spec.property_type else {
                return Err(CompileError::HousingFlexTier(format!(
                    "phase '{}' grade {} buy_spec has no `type` — a buyable home \
                     must name one (type-free specs are rent-side only)",
                    ph.phase,
                    rung_idx + 1
                )));
            };
            let pct = home_cost::Percentile::new(spec.niceness_percentile)?;
            let price = anchors
                .price(&spec.neighbourhood, property_type, spec.beds, pct)?
                .mid
                .amount();
            let rent =
                rent_rung_rent(anchors, &ph.phase, tier, plan.housing_whole_house_rent_edge)?;
            rungs.push(BuyRungDisplay {
                rung: (rung_idx + 1) as u8,
                label: format!(
                    "{}BR {property_type} (p{})",
                    spec.beds, spec.niceness_percentile
                ),
                price_cad: price.to_f64().unwrap_or(0.0),
                rent_month_cad: rent.to_f64().unwrap_or(0.0),
            });
        }
        if !rungs.is_empty() {
            out.insert(ph.phase.clone(), rungs);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::{
        DescendantDecl, Expenses, HousingNeedPhase, HousingSpec, Member, Plan, SexYaml,
    };
    use chrono::NaiveDate;

    fn top_level_couple_with_kids() -> Plan {
        let member = |name: &str, by: i32, sex: SexYaml| Member {
            name: name.to_string(),
            birth_year: by,
            sex,
            descendants: vec![],
        };
        Plan {
            evaluation_date: Some(NaiveDate::from_ymd_opt(2026, 5, 8).unwrap()),
            opening_tax_year: None,
            initial_wealth: 1_000_000.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![
                member("example_primary", 1990, SexYaml::Male),
                member("example_partner", 1992, SexYaml::Female),
                member("child1", 2027, SexYaml::Male),
                member("child2", 2028, SexYaml::Female),
            ],
            income: vec![],
            expenses: Expenses {
                essential: vec![],
                flexible: vec![],
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![DescendantDecl {
                members: vec!["child1".to_string(), "child2".to_string()],
                count: 0,
                lifecycle: None,
                overrides: vec![],
            }],
        }
    }

    fn top_level_single_adult() -> Plan {
        let mut p = top_level_couple_with_kids();
        p.members = vec![Member {
            name: "example_primary".to_string(),
            birth_year: 1990,
            sex: SexYaml::Male,
            descendants: vec![],
        }];
        p.descendants = vec![];
        p
    }

    fn variant_count(compiled: &CompiledPlan, variant: &str) -> usize {
        compiled.log.iter().filter(|e| e.variant == variant).count()
    }

    #[test]
    fn compile_adds_spouse_as_member_and_marries_the_couple() {
        let compiled = compile(top_level_couple_with_kids()).unwrap();
        assert_eq!(
            variant_count(&compiled, "HouseholdEvent::MemberAdded"),
            1,
            "exactly one non-founder adult (example_partner) is added"
        );
        assert_eq!(
            variant_count(&compiled, "HouseholdEvent::MarriageRecorded"),
            1,
            "the two adults are married"
        );
        assert_eq!(
            variant_count(&compiled, "HouseholdEvent::ChildBorn"),
            0,
            "children are NOT registered in bq4"
        );
    }

    #[test]
    fn compile_couple_projects_both_adults_married_children_absent() {
        use domain::household::RelationshipKind;
        use events::Projection;
        use plan::HouseholdProjection;
        let compiled = compile(top_level_couple_with_kids()).unwrap();
        let mut hh = None;
        for env in compiled.log.iter() {
            HouseholdProjection.apply(&mut hh, env).unwrap();
        }
        let hh = hh.expect("household founded");
        let example_primary = compiled.members["example_primary"];
        let example_partner = compiled.members["example_partner"];
        let child1 = compiled.members["child1"];
        assert!(
            hh.members.contains_key(&example_primary),
            "founder is a member"
        );
        assert!(
            hh.members.contains_key(&example_partner),
            "spouse is a member"
        );
        assert!(!hh.members.contains_key(&child1), "child is NOT a member");
        assert_eq!(hh.members.len(), 2, "exactly the two adults");
        assert!(
            hh.relationships
                .iter()
                .any(|r| r.kind == RelationshipKind::SpouseOf
                    && r.members.contains(&example_primary)
                    && r.members.contains(&example_partner)),
            "example_primary and example_partner are recorded as spouses"
        );
    }

    #[test]
    fn compile_single_adult_emits_no_membership_or_marriage_events() {
        let compiled = compile(top_level_single_adult()).unwrap();
        assert_eq!(variant_count(&compiled, "HouseholdEvent::MemberAdded"), 0);
        assert_eq!(
            variant_count(&compiled, "HouseholdEvent::MarriageRecorded"),
            0
        );
    }

    // --- housing_needs (ADR 0074 inc1) ---
    //
    // SYNTHETIC snapshot data only ("tests are math tests, not the household",
    // ADR 0078): hand-built stratum quantile curves with round numbers so the
    // arithmetic is hand-verifiable, never `data/snapshot.toml`.

    /// A condo stratum with typed rent AND a spec-rent pool (ADR 0116): price
    /// curve p50 $1.0M → p80 $1.25M; rent curve p50 $2,000 → p80 $2,500/mo (the
    /// spec-rent pool matches the typed curve, so owned-home imputed rent at
    /// p80 is also **$2,500/mo**).
    fn synthetic_anchors() -> home_cost::AnchorTable {
        home_cost::AnchorTable::from_toml_str(
            r#"
[meta]
source = "synthetic"
source_url = "test://"
price_vintage = "2026-01"
rent_vintage = "2026-01"

[[price]]
neighbourhood = "testville"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 1000000.0 }, { p = 80, cad = 1250000.0 }]

[[rent]]
neighbourhood = "testville"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 2000.0 }, { p = 80, cad = 2500.0 }]

[[spec_rent]]
neighbourhood = "testville"
bedrooms = 2
n = 200
quantiles = [{ p = 50, cad = 2000.0 }, { p = 80, cad = 2500.0 }]
"#,
        )
        .expect("synthetic snapshot parses")
    }

    fn housing_phase(neighbourhood: &str, pct: u16, start: i32, end: i32) -> HousingNeedPhase {
        HousingNeedPhase {
            phase: "family".to_string(),
            spec: HousingSpec {
                neighbourhood: neighbourhood.to_string(),
                property_type: Some(home_cost::PropertyType::Condo),
                beds: 2,
                baths: 1,
                niceness_percentile: pct,
            },
            start_year: Some(start),
            end_year: end,
            flex_tiers: vec![],
            own_priority: None,
            own_jnd: 0.03,
            rent_only: false,
            known_rent: None,
        }
    }

    #[test]
    fn housing_phase_rent_is_imputed_from_the_anchor_table() {
        let anchors = synthetic_anchors();
        let spec = housing_phase("testville", 80, 2029, 2050).spec;
        let rent = match phase_rent(&anchors, &spec).unwrap() {
            PhaseRent::Market(r) => r,
            PhaseRent::WorldB => panic!("testville has a rent anchor — not World-B"),
        };
        // The typed rent curve read at p80 = $2,500/mo.
        assert_eq!(rent, Decimal::from(2500));
    }

    fn known_lease() -> HousingNeedPhase {
        let mut phase = housing_phase("testville", 80, 2026, 2028);
        phase.phase = "current".into();
        phase.rent_only = true;
        phase.known_rent = Some(crate::schema::KnownRent {
            monthly_cad: 3000.0,
            reported_on: NaiveDate::from_ymd_opt(2026, 9, 5).unwrap(),
            provenance: "synthetic household report".into(),
            projection: crate::schema::KnownRentProjection::FlatReal,
        });
        phase
    }

    #[test]
    fn known_rent_expires_at_move_and_leaves_future_buy_dividend_market_priced() {
        let phases = vec![known_lease(), housing_phase("testville", 80, 2029, 2050)];
        let mut log = EventLog::in_memory();
        let primary = MemberId::new();
        let anchors = synthetic_anchors();
        emit_housing_needs(&mut log, &phases, &anchors, &[primary], primary, 2026).unwrap();
        let state = cashflow::CashflowState::from_log(&log);
        let view = cashflow::CashflowView::new(&state);
        let window =
            cashflow::MfnWindow::from_origin(cashflow::YearMonth::new(2028, 12).unwrap(), 2);
        let cad = view.sum_by_mfn(window, |f| {
            f.facets.currency == cashflow::facet::CurrencyFacet::Cad
        });
        assert_eq!(cad, vec![3000.0, 2500.0]);
        emit_housing_buy_catalogue(
            &mut log,
            &phases,
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 9, 4).unwrap(),
            2026,
        )
        .unwrap();
        let entries = catalogue(&log);
        assert_eq!(entries.len(), 2, "only the future phase is buyable");
        for entry in entries {
            if let CashflowEvent::HousingPurchaseConfigured {
                phase,
                imputed_rent_monthly,
                ..
            } = entry
            {
                assert_eq!(phase.as_str(), "family");
                assert_eq!(imputed_rent_monthly.amount(), Decimal::from(2500));
            }
        }
    }

    #[test]
    fn known_rent_requires_sourced_positive_current_rental_without_grades() {
        let mut plan = top_level_single_adult();
        plan.housing_needs = vec![known_lease()];
        validate_known_rents(&plan).unwrap();
        for value in [0.0, -1.0, 1e-99, f64::NAN, f64::INFINITY, f64::MAX] {
            let mut invalid = plan.clone();
            invalid.housing_needs[0]
                .known_rent
                .as_mut()
                .unwrap()
                .monthly_cad = value;
            assert!(validate_known_rents(&invalid).is_err());
        }
        for case in 0..7 {
            let mut invalid = plan.clone();
            let ph = &mut invalid.housing_needs[0];
            match case {
                0 => ph.rent_only = false,
                1 => ph.own_priority = Some(1),
                2 => ph.flex_tiers.push(condo_grade("testville", 80, 1)),
                3 => ph.start_year = Some(2027),
                4 => ph.end_year = 2025,
                5 => ph.known_rent.as_mut().unwrap().provenance = "  ".into(),
                _ => {
                    ph.known_rent.as_mut().unwrap().reported_on =
                        NaiveDate::from_ymd_opt(2029, 1, 1).unwrap()
                }
            }
            // Entry-point check catches invalid known rent before grade desugaring.
            assert!(matches!(compile(invalid), Err(CompileError::KnownRent(_))));
        }
    }

    /// A condo price stratum whose rent stratum is a thin market (`thin_market
    /// = true`) and which has NO spec-rent pool ⇒ both `rent` and `spec_rent`
    /// return `NoRentAnchor` ⇒ the World-B signal (buyable, not rentable).
    fn world_b_anchors() -> home_cost::AnchorTable {
        home_cost::AnchorTable::from_toml_str(
            r#"
[meta]
source = "synthetic"
source_url = "test://"
price_vintage = "2026-01"
rent_vintage = "2026-01"

[[price]]
neighbourhood = "rileyparkesque"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 3000000.0 }, { p = 80, cad = 3750000.0 }]

[[rent]]
neighbourhood = "rileyparkesque"
property_type = "condo"
bedrooms = 2
n = 5
quantiles = [{ p = 50, cad = 0.0 }]
thin_market = true
"#,
        )
        .expect("world-b snapshot parses")
    }

    #[test]
    fn world_b_phase_resolves_to_the_buyable_not_rentable_signal_not_a_crash() {
        let anchors = world_b_anchors();
        let spec = housing_phase("rileyparkesque", 80, 2029, 2050).spec;
        // The defect being fixed: this used to be a hard CompileError. It is now
        // a representable first-class state.
        assert!(matches!(
            phase_rent(&anchors, &spec).unwrap(),
            PhaseRent::WorldB
        ));
    }

    #[test]
    fn emit_housing_needs_records_world_b_phases_and_emits_no_rent_stream_for_them() {
        let anchors = world_b_anchors();
        let primary = MemberId::new();
        let mut log = EventLog::in_memory();
        let phases = vec![housing_phase("rileyparkesque", 80, 2029, 2050)];
        let world_b = emit_housing_needs(&mut log, &phases, &anchors, &[primary], primary, 2026)
            .expect("a World-B phase compiles — it does not crash the load");
        // The phase is recorded as buyable-not-rentable …
        assert_eq!(world_b, vec!["family".to_string()]);
        // … and NO universal-rent stream is emitted (there is no anchor to derive).
        let any_housing_stream = log.iter().any(|env| {
            matches!(
                cashflow::codec::decode(env),
                Ok(CashflowEvent::RecurringExpenseStarted { category, .. })
                    if category.starts_with("housing_")
            )
        });
        assert!(
            !any_housing_stream,
            "a World-B phase must not emit a (bogus) universal-rent stream"
        );
    }

    #[test]
    fn emit_housing_needs_appends_one_essential_cad_stream_per_phase() {
        let anchors = synthetic_anchors();
        let primary = MemberId::new();
        let mut log = EventLog::in_memory();
        let phases = vec![housing_phase("testville", 80, 2029, 2050)];
        emit_housing_needs(&mut log, &phases, &anchors, &[primary], primary, 2026).unwrap();

        let mut started = log
            .iter()
            .filter_map(|env| match cashflow::codec::decode(env) {
                Ok(CashflowEvent::RecurringExpenseStarted {
                    category,
                    amount_per_period,
                    facets,
                    period,
                    start,
                    end,
                    ..
                }) => Some((category, amount_per_period, facets, period, start, end)),
                _ => None,
            });
        let (category, amount, facets, period, start, end) =
            started.next().expect("one housing stream emitted");
        assert!(started.next().is_none(), "exactly one stream for one phase");

        assert_eq!(category.as_str(), "housing_family");
        assert_eq!(amount.amount(), Decimal::from(2500)); // monthly, CAD-numbered
        assert_eq!(facets.category, CategoryFacet::Essential);
        assert_eq!(facets.currency, cashflow::facet::CurrencyFacet::Cad);
        assert_eq!(facets.tax, TaxFacet::TaxFree);
        assert_eq!(period, Period::Monthly);
        assert_eq!(start, Date::from_ymd(2029, 1, 1).unwrap());
        assert_eq!(end, Some(Date::from_ymd(2050, 12, 31).unwrap()));
    }

    #[test]
    fn housing_unknown_neighbourhood_is_a_loud_error_not_an_imputation() {
        let anchors = synthetic_anchors();
        let spec = housing_phase("nowhere", 80, 2029, 2050).spec;
        let err = phase_rent(&anchors, &spec).unwrap_err();
        assert!(
            matches!(
                err,
                CompileError::HomeCost(home_cost::HomeCostError::UnknownNeighbourhood(_))
            ),
            "unknown neighbourhood must fail loudly, got {err:?}"
        );
    }

    // ---- tiered-ladder flex_tiers desugar (ADR 0074 revision, tk 2z5brx) ----

    /// Two condo neighbourhoods for the desugar: `floorville` rents $2,000/mo (an
    /// essential floor), `nicetown` $2,500/mo (a flex rung). Premium at p50 =
    /// 2500 − 2000 = $500/mo ⇒ $6,000/yr (both read straight off their stratum
    /// rent curves).
    fn ladder_anchors() -> home_cost::AnchorTable {
        home_cost::AnchorTable::from_toml_str(
            r#"
[meta]
source = "synthetic"
source_url = "test://"
price_vintage = "2026-01"
rent_vintage = "2026-01"

[[price]]
neighbourhood = "floorville"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 800000.0 }]

[[price]]
neighbourhood = "nicetown"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 1000000.0 }]

[[rent]]
neighbourhood = "floorville"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 2000.0 }]

[[rent]]
neighbourhood = "nicetown"
property_type = "condo"
bedrooms = 2
n = 100
quantiles = [{ p = 50, cad = 2500.0 }]

[[spec_rent]]
neighbourhood = "floorville"
bedrooms = 2
n = 200
quantiles = [{ p = 50, cad = 2000.0 }]

[[spec_rent]]
neighbourhood = "nicetown"
bedrooms = 2
n = 200
quantiles = [{ p = 50, cad = 2500.0 }]

[[price]]
neighbourhood = "nicetown"
property_type = "detached"
bedrooms = 4
n = 100
quantiles = [{ p = 50, cad = 2000000.0 }, { p = 80, cad = 2400000.0 }]

[[spec_rent]]
neighbourhood = "nicetown"
bedrooms = 4
n = 200
quantiles = [{ p = 50, cad = 2600.0 }, { p = 80, cad = 2900.0 }]
"#,
        )
        .expect("ladder snapshot parses")
    }

    /// [`ladder_anchors`] + a whole-house listings band for nicetown 4+BR
    /// (ADR 0117): low/mid/high 3000/4000/5000 — clean values so edge-selection
    /// tests are exact.
    fn ladder_anchors_with_whole_house() -> home_cost::AnchorTable {
        let mut t = ladder_anchors();
        t.merge_whole_house_str(
            r#"
[meta]
source = "synthetic listings"
vintage = "2026-01"
vintage_ym = "2026-01"

# ADR 0121 yield anchor: nicetown detached 4BR p50 prices $2.0M in
# ladder_anchors(), so the band mid ($4,000/mo) implies a clean 2.4%/yr
# gross yield (low 1.8%, high 3.0%).
[anchor]
neighbourhood = "nicetown"
property_type = "detached"
bedrooms = 4
niceness_percentile = 50

[[whole_house]]
neighbourhood = "nicetown"
beds_min = 3
n = 6
low = 3000.0
mid = 4000.0
high = 5000.0
"#,
        )
        .expect("synthetic whole-house file parses");
        t
    }

    fn condo_tier_spec(neighbourhood: &str, pct: u16) -> HousingSpec {
        HousingSpec {
            neighbourhood: neighbourhood.to_string(),
            property_type: Some(home_cost::PropertyType::Condo),
            beds: 2,
            baths: 1,
            niceness_percentile: pct,
        }
    }

    fn family_phase_with_tiers(
        floor: &str,
        tiers: Vec<crate::schema::HousingFlexTier>,
    ) -> HousingNeedPhase {
        HousingNeedPhase {
            phase: "family".to_string(),
            spec: condo_tier_spec(floor, 50),
            start_year: Some(2029),
            end_year: 2050,
            flex_tiers: tiers,
            own_priority: None,
            own_jnd: 0.03,
            rent_only: false,
            known_rent: None,
        }
    }

    fn family_phase_with_own(
        floor: &str,
        tiers: Vec<crate::schema::HousingFlexTier>,
        own_priority: u32,
    ) -> HousingNeedPhase {
        let mut ph = family_phase_with_tiers(floor, tiers);
        ph.own_priority = Some(own_priority);
        ph
    }

    /// A valid base plan with flexible lines / goals / housing CLEARED, so a
    /// desugar test asserts on the exact synthesized delta.
    fn ladder_base_plan() -> Plan {
        let mut plan = top_level_couple_with_kids();
        plan.expenses.flexible = vec![];
        plan.goals = vec![];
        plan.housing_needs = vec![];
        plan
    }

    /// Grade builder (ADR 0119): one tenure-agnostic tier. `rent_type = None`
    /// is a type-free rent side; `whole_house` flips the listings-band pricing.
    #[allow(clippy::too_many_arguments)]
    fn grade_tier(
        neighbourhood: &str,
        rent_type: Option<home_cost::PropertyType>,
        rent_pct: u16,
        buy_type: home_cost::PropertyType,
        buy_pct: u16,
        beds: u8,
        priority: u32,
        whole_house: bool,
    ) -> crate::schema::HousingFlexTier {
        crate::schema::HousingFlexTier {
            priority,
            jnd: 0.03,
            unit: None,
            window_start_year: Some(2029),
            window_end_year: Some(2036),
            rent_whole_house: whole_house,
            rent_spec: HousingSpec {
                neighbourhood: neighbourhood.to_string(),
                property_type: rent_type,
                beds,
                baths: 1,
                niceness_percentile: rent_pct,
            },
            buy_spec: HousingSpec {
                neighbourhood: neighbourhood.to_string(),
                property_type: Some(buy_type),
                beds,
                baths: 2,
                niceness_percentile: buy_pct,
            },
        }
    }

    /// A same-spec condo grade (rents AND buys the same 2BR condo stratum).
    fn condo_grade(neighbourhood: &str, pct: u16, priority: u32) -> crate::schema::HousingFlexTier {
        grade_tier(
            neighbourhood,
            Some(home_cost::PropertyType::Condo),
            pct,
            home_cost::PropertyType::Condo,
            pct,
            2,
            priority,
            false,
        )
    }

    #[test]
    fn housing_grades_charge_one_home_not_each_absolute_premium() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![
                condo_grade("nicetown", 50, 5),
                grade_tier(
                    "nicetown",
                    None,
                    80,
                    home_cost::PropertyType::Detached,
                    80,
                    4,
                    9,
                    false,
                ),
            ],
        )];
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap();
        // Floor 2000, grades 2500 and 2900: one home costs 2900, not 3400.
        let total: f64 = plan.expenses.flexible.iter().map(|l| l.amount_per_yr).sum();
        assert_eq!(2000.0 + total / 12.0, 2900.0);
        assert_eq!(plan.expenses.flexible[1].amount_per_yr, 4800.0);
        assert_eq!(
            plan.goals[1].rent_grade.as_ref().unwrap().cumulative_lines,
            vec!["housing_family_flex_rent_r1", "housing_family_flex_rent_r2"]
        );
    }

    #[test]
    fn cheaper_higher_rental_delivers_lower_grade_without_negative_expense() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![
                condo_grade("nicetown", 50, 5),
                grade_tier(
                    "nicetown",
                    Some(home_cost::PropertyType::Detached),
                    50,
                    home_cost::PropertyType::Detached,
                    50,
                    4,
                    7,
                    true,
                ),
                grade_tier(
                    "nicetown",
                    None,
                    80,
                    home_cost::PropertyType::Detached,
                    80,
                    4,
                    9,
                    false,
                ),
            ],
        )];
        // Quotes 2500, 4000, 2900: the final option can deliver the middle
        // requirement for 2900. Cumulative targets 2500, 2900, 2900.
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors_with_whole_house()).unwrap();
        let increments: Vec<_> = plan
            .expenses
            .flexible
            .iter()
            .map(|l| l.amount_per_yr)
            .collect();
        assert_eq!(increments, vec![6000.0, 4800.0, 0.0]);
        assert_eq!(
            plan.goals[2]
                .rent_grade
                .as_ref()
                .unwrap()
                .cumulative_lines
                .len(),
            3
        );
        validate_goals(&plan).unwrap();
    }

    #[test]
    fn grade_desugars_to_premium_line_goal_and_own_overlay() {
        use crate::schema::CurrencyYaml;
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![condo_grade("nicetown", 50, 5)],
        )];
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap();

        // One synthesized flex line; premium DERIVED = (2500 − 2000) × 12 = $6,000/yr.
        assert_eq!(plan.expenses.flexible.len(), 1);
        let line = &plan.expenses.flexible[0];
        assert_eq!(line.name, "housing_family_flex_rent_r1");
        assert!(
            (line.amount_per_yr - 6000.0).abs() < 1e-6,
            "derived premium {}",
            line.amount_per_yr
        );
        assert!(matches!(line.currency, Some(CurrencyYaml::Cad)));

        // One synthesized GRADE goal at the tier priority, binding the line;
        // default unit is the p_no_sustained_breach commitment; the ownership
        // overlay (ADR 0119) carries the grade's ladder rung.
        assert_eq!(plan.goals.len(), 1);
        let goal = &plan.goals[0];
        assert_eq!(goal.id, "family_grade_r1");
        assert_eq!(goal.priority, 5);
        assert_eq!(goal.binds.len(), 1);
        assert_eq!(goal.binds[0].lines, vec!["housing_family_flex_rent_r1"]);
        assert!(matches!(goal.unit, GoalUnitYaml::PNoSustainedBreach { .. }));
        assert_eq!(goal.label.as_deref(), Some("Home: Nicetown — 2BR (p50)"));
        let overlay = goal.grade_own.expect("grade goal carries the own overlay");
        assert_eq!(overlay.window_start_year, 2029);
        assert_eq!(overlay.sale_year, 2051);
        assert_eq!(overlay.min_rung, 1);
    }

    #[test]
    fn empty_flex_tiers_synthesize_nothing() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers("floorville", vec![])];
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap();
        assert!(plan.expenses.flexible.is_empty());
        assert!(plan.goals.is_empty());
    }

    #[test]
    fn buy_rung_display_catalogue_prices_each_grade_buy_side() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![
                condo_grade("floorville", 50, 7),
                condo_grade("nicetown", 50, 9),
            ],
        )];
        let cat = buy_rung_display_catalogue_with(&plan, &ladder_anchors()).unwrap();
        let rungs = &cat["family"];
        assert_eq!(rungs.len(), 2);
        assert_eq!(
            rungs[0],
            BuyRungDisplay {
                rung: 1,
                label: "2BR condo (p50)".to_string(),
                price_cad: 800_000.0,
                rent_month_cad: 2_000.0,
            }
        );
        assert_eq!(rungs[1].rung, 2);
        assert_eq!(rungs[1].price_cad, 1_000_000.0);
        assert_eq!(rungs[1].rent_month_cad, 2_500.0);
    }

    #[test]
    fn buy_rung_display_catalogue_skips_gradeless_phases() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers("floorville", vec![])];
        let cat = buy_rung_display_catalogue_with(&plan, &ladder_anchors()).unwrap();
        assert!(cat.is_empty(), "a gradeless phase itemizes no buy rungs");
    }

    #[test]
    fn grade_rent_side_no_costlier_than_floor_is_a_loud_error() {
        // Floor = nicetown ($2,500), grade rents floorville ($2,000) ⇒ negative premium.
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "nicetown",
            vec![condo_grade("floorville", 50, 5)],
        )];
        let err = desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap_err();
        assert!(
            matches!(err, CompileError::HousingFlexTier(_)),
            "a grade renting no costlier than the floor must fail loudly, got {err:?}"
        );
    }

    #[test]
    fn type_free_rent_side_prices_off_the_pooled_spec_rent() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![grade_tier(
                "nicetown",
                None,
                80,
                home_cost::PropertyType::Detached,
                50,
                4,
                5,
                false,
            )],
        )];
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors_with_whole_house()).unwrap();
        // Pooled nicetown 4br spec rent at p80 ($2,900) − floor ($2,000) = $900/mo.
        assert_eq!(plan.expenses.flexible.len(), 1);
        assert!(
            (plan.expenses.flexible[0].amount_per_yr - 10_800.0).abs() < 1e-6,
            "type-free rent side must derive from spec_rent, got {}",
            plan.expenses.flexible[0].amount_per_yr
        );
    }

    #[test]
    fn whole_house_rent_side_is_yield_imputed_from_its_own_price() {
        // ADR 0121: rent(spec) = price(spec) × yield(edge) / 12. The anchor
        // (detached 4BR p50, $2.0M vs band mid $4,000) fixes y = 2.4%/yr; the
        // p80 spec ($2.4M) then rents at $4,800 — the niceness resolution the
        // raw band could not express.
        let anchors = ladder_anchors_with_whole_house();
        let wh_grade = || {
            grade_tier(
                "nicetown",
                Some(home_cost::PropertyType::Detached),
                80,
                home_cost::PropertyType::Detached,
                80,
                4,
                5,
                true,
            )
        };
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers("floorville", vec![wh_grade()])];
        desugar_housing_flex_tiers_with(&mut plan, &anchors).unwrap();
        // $2.4M × 2.4% / 12 = $4,800 − floor ($2,000) = $2,800/mo.
        assert!((plan.expenses.flexible[0].amount_per_yr - 33_600.0).abs() < 1e-6);
        assert_eq!(plan.goals[0].id, "family_grade_r1");

        // The bracket protocol (ADR 0117 § 4): the plan's edge slides the
        // YIELD (band high $5,000 ⇒ 3.0%/yr ⇒ p80 rents $6,000).
        let mut plan_hi = ladder_base_plan();
        plan_hi.housing_whole_house_rent_edge = home_cost::BandEdge::High;
        plan_hi.housing_needs = vec![family_phase_with_tiers("floorville", vec![wh_grade()])];
        desugar_housing_flex_tiers_with(&mut plan_hi, &anchors).unwrap();
        // $6,000 − floor ($2,000) = $4,000/mo.
        assert!((plan_hi.expenses.flexible[0].amount_per_yr - 48_000.0).abs() < 1e-6);
    }

    #[test]
    fn whole_house_rent_side_rejects_a_type_free_or_unpriceable_spec() {
        let anchors = ladder_anchors_with_whole_house();
        // Type-free whole-house rent side: unpriceable (ADR 0121 — the rent is
        // yield-imputed from the spec's PRICE stratum, and prices are typed).
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![grade_tier(
                "nicetown",
                None,
                80,
                home_cost::PropertyType::Detached,
                80,
                4,
                5,
                true,
            )],
        )];
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan, &anchors).unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
        // Typed but with NO price stratum (nicetown detached 2BR): no honest
        // imputation — loud (a grade is a flex goal, never World-B).
        let mut plan2 = ladder_base_plan();
        plan2.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![grade_tier(
                "nicetown",
                Some(home_cost::PropertyType::Detached),
                50,
                home_cost::PropertyType::Condo,
                50,
                2,
                5,
                true,
            )],
        )];
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan2, &anchors).unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
    }

    #[test]
    fn grade_ladder_synthesizes_one_goal_per_grade_plus_the_own_goal() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_own(
            "floorville",
            vec![
                condo_grade("nicetown", 50, 6),
                grade_tier(
                    "nicetown",
                    None,
                    80,
                    home_cost::PropertyType::Detached,
                    50,
                    4,
                    9,
                    false,
                ),
            ],
            7,
        )];
        desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors_with_whole_house()).unwrap();
        // One GRADE goal per tier + the single Own goal (ADR 0119), sorted by
        // priority: grade 1 (6), own (7), grade 2 (9).
        assert_eq!(plan.goals.len(), 3);
        assert_eq!(plan.goals[0].id, "family_grade_r1");
        assert_eq!(plan.goals[0].priority, 6);
        assert_eq!(plan.goals[0].grade_own.unwrap().min_rung, 1);
        assert_eq!(plan.goals[1].id, "family_own");
        assert_eq!(plan.goals[1].priority, 7);
        assert_eq!(plan.goals[1].label.as_deref(), Some("Own our home"));
        match plan.goals[1].unit {
            GoalUnitYaml::OwnAndHold { min_rung, .. } => {
                assert_eq!(min_rung, 1, "ANY purchase credits the own goal");
            }
            _ => panic!("the own goal must carry the own_and_hold unit"),
        }
        assert!(plan.goals[1].grade_own.is_none());
        assert!(plan.goals[1].binds.is_empty());
        assert_eq!(plan.goals[2].id, "family_grade_r2");
        assert_eq!(plan.goals[2].priority, 9);
        assert_eq!(plan.goals[2].grade_own.unwrap().min_rung, 2);
        // Every grade prices a rent premium line; the own goal prices none.
        assert_eq!(plan.expenses.flexible.len(), 2);
    }

    #[test]
    fn grades_with_shared_priorities_are_loud() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers(
            "floorville",
            vec![
                condo_grade("floorville", 50, 6),
                condo_grade("nicetown", 50, 6),
            ],
        )];
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors_with_whole_house())
                .unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
    }

    #[test]
    fn grade_sides_must_agree_on_neighbourhood_and_beds() {
        // One grade is one place: hood mismatch is loud.
        let mut hood_mismatch = condo_grade("nicetown", 50, 5);
        hood_mismatch.buy_spec.neighbourhood = "floorville".to_string();
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_tiers("floorville", vec![hood_mismatch])];
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
        // Beds ARE the grade: beds mismatch is loud.
        let mut beds_mismatch = condo_grade("nicetown", 50, 5);
        beds_mismatch.buy_spec.beds = 4;
        let mut plan2 = ladder_base_plan();
        plan2.housing_needs = vec![family_phase_with_tiers("floorville", vec![beds_mismatch])];
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan2, &ladder_anchors()).unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
    }

    #[test]
    fn own_priority_without_grades_is_loud() {
        let mut plan = ladder_base_plan();
        plan.housing_needs = vec![family_phase_with_own("floorville", vec![], 7)];
        // The phase has flex machinery to desugar only via own_priority — force
        // the anchor path with a sibling phase carrying a grade.
        plan.housing_needs.push(HousingNeedPhase {
            phase: "later".to_string(),
            spec: condo_tier_spec("floorville", 50),
            start_year: Some(2051),
            end_year: 2060,
            flex_tiers: vec![condo_grade("nicetown", 50, 3)],
            own_priority: None,
            own_jnd: 0.03,
            rent_only: false,
            known_rent: None,
        });
        assert!(matches!(
            desugar_housing_flex_tiers_with(&mut plan, &ladder_anchors()).unwrap_err(),
            CompileError::HousingFlexTier(_)
        ));
    }

    // ---- inc4 Step B: the buyable-home catalogue ---------------------------

    /// Synthetic carrying + financing assumptions (ADR 0078: never the real
    /// numbers). Clean values so the derived dollars are exact.
    fn test_assumptions() -> crate::housing_assumptions::HousingAssumptions {
        crate::housing_assumptions::HousingAssumptions {
            carrying_rate_detached: 0.012,
            carrying_rate_townhouse: 0.012,
            carrying_rate_condo: 0.012,
            down_payment_fraction: 0.25,
            amortization_months: 300,
            term_months: 60,
            rate_spread_annual: 0.02,
            transaction_cost_fraction: 0.04,
            selling_cost_fraction: 0.05,
            upgrade_percentile_delta: 15,
        }
    }

    /// Decode every `HousingPurchaseConfigured` catalogue entry from a log.
    fn catalogue(log: &EventLog) -> Vec<CashflowEvent> {
        log.iter()
            .filter_map(|env| match cashflow::codec::decode(env) {
                Ok(ev @ CashflowEvent::HousingPurchaseConfigured { .. }) => Some(ev),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn buy_catalogue_emits_floor_and_upgrade_tiers_with_derived_dollars() {
        let anchors = synthetic_anchors();
        let mut log = EventLog::in_memory();
        let phases = vec![housing_phase("testville", 80, 2029, 2050)];
        let eval = NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        emit_housing_buy_catalogue(
            &mut log,
            &phases,
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            eval,
            2026,
        )
        .unwrap();

        let cat = catalogue(&log);
        assert_eq!(cat.len(), 2, "one Floor + one Upgrade entry per phase");

        let floor = cat
            .iter()
            .find(|e| {
                matches!(
                    e,
                    CashflowEvent::HousingPurchaseConfigured {
                        tier: HousingTier::Floor,
                        ..
                    }
                )
            })
            .expect("a Floor entry");
        let CashflowEvent::HousingPurchaseConfigured {
            phase,
            niceness_percentile,
            world_b,
            purchase_month_offset,
            price,
            imputed_rent_monthly,
            carrying_cost_monthly,
            down_payment_fraction,
            amortization_months,
            term_months,
            rate_spread_annual,
            transaction_cost_fraction,
            ..
        } = floor
        else {
            unreachable!()
        };
        assert_eq!(phase.as_str(), "family");
        assert_eq!(*niceness_percentile, 80);
        assert!(!*world_b);
        // May 2026 → Jan 2029 = 32 months.
        assert_eq!(*purchase_month_offset, 32);
        // price = the stratum price curve read at p80 = 1_250_000 (CAD, mid).
        assert_eq!(price.amount(), Decimal::from(1_250_000));
        // imputed rent = the SPEC-RENT pool read at p80 = 2500 (ADR 0116 §5).
        assert_eq!(imputed_rent_monthly.amount(), Decimal::from(2500));
        // carrying = price × 0.012 / 12 = 1_250.
        assert_eq!(carrying_cost_monthly.amount(), Decimal::from(1250));
        // Financing terms passed through from the assumptions.
        assert_eq!(*down_payment_fraction, 0.25);
        assert_eq!(*amortization_months, 300);
        assert_eq!(*term_months, 60);
        assert_eq!(*rate_spread_annual, 0.02);
        assert_eq!(*transaction_cost_fraction, 0.04);

        // The Upgrade tier is the SAME spec at floor + delta, capped at 99.
        let upgrade_pct = cat
            .iter()
            .find_map(|e| match e {
                CashflowEvent::HousingPurchaseConfigured {
                    tier: HousingTier::Upgrade,
                    niceness_percentile,
                    ..
                } => Some(*niceness_percentile),
                _ => None,
            })
            .expect("an Upgrade entry");
        assert_eq!(upgrade_pct, 95, "80 + 15 = 95");
    }

    #[test]
    fn buy_catalogue_upgrade_percentile_caps_at_99() {
        let anchors = synthetic_anchors();
        let mut log = EventLog::in_memory();
        // Floor 90 + delta 15 = 105 → capped at 99.
        let phases = vec![housing_phase("testville", 90, 2029, 2050)];
        let eval = NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
        emit_housing_buy_catalogue(
            &mut log,
            &phases,
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            eval,
            2026,
        )
        .unwrap();
        let upgrade_pct = catalogue(&log)
            .iter()
            .find_map(|e| match e {
                CashflowEvent::HousingPurchaseConfigured {
                    tier: HousingTier::Upgrade,
                    niceness_percentile,
                    ..
                } => Some(*niceness_percentile),
                _ => None,
            })
            .unwrap();
        assert_eq!(upgrade_pct, 99);
    }

    #[test]
    fn world_b_catalogue_entry_still_buys_but_credits_zero_imputed_rent() {
        let anchors = world_b_anchors();
        let mut log = EventLog::in_memory();
        let phases = vec![housing_phase("rileyparkesque", 80, 2029, 2050)];
        let eval = NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
        // The phase is World-B (its rent market is thin); the buy side still
        // prices and finances it.
        emit_housing_buy_catalogue(
            &mut log,
            &phases,
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            eval,
            2026,
        )
        .unwrap();
        let cat = catalogue(&log);
        assert_eq!(cat.len(), 2);
        for e in &cat {
            let CashflowEvent::HousingPurchaseConfigured {
                world_b,
                price,
                imputed_rent_monthly,
                carrying_cost_monthly,
                ..
            } = e
            else {
                unreachable!()
            };
            assert!(*world_b, "a thin-market phase is buyable-not-rentable");
            assert!(price.amount() > Decimal::ZERO, "it still has a price");
            assert_eq!(
                imputed_rent_monthly.amount(),
                Decimal::ZERO,
                "no comparable market rent ⇒ zero imputed-rent dividend"
            );
            assert!(carrying_cost_monthly.amount() > Decimal::ZERO);
        }
    }

    #[test]
    fn no_housing_needs_emits_no_catalogue() {
        let anchors = synthetic_anchors();
        let mut log = EventLog::in_memory();
        emit_housing_buy_catalogue(
            &mut log,
            &[],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap();
        assert!(
            catalogue(&log).is_empty(),
            "no phases ⇒ inert (byte-identical)"
        );
    }

    #[test]
    fn buy_catalogue_missing_price_anchor_is_a_loud_error() {
        let anchors = synthetic_anchors();
        let mut log = EventLog::in_memory();
        let phases = vec![housing_phase("nowhere", 80, 2029, 2050)];
        let err = emit_housing_buy_catalogue(
            &mut log,
            &phases,
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap_err();
        assert!(
            // The phase-debit resolution (ADR 0123 dividend) hits the unknown
            // neighbourhood before the price lookup would — either way the
            // unpriceable config fails LOUDLY, never a silent skip.
            matches!(err, CompileError::HomeCost(_)),
            "a buyable home that cannot resolve must fail loudly, got {err:?}"
        );
    }

    /// Pull `(rung, tier, price, imputed_rent, world_b, flex_buy_window)` from a
    /// decoded catalogue entry for the ladder assertions.
    fn entry_key(
        ev: &CashflowEvent,
    ) -> (u8, HousingTier, Decimal, Decimal, bool, Option<(u32, u32)>) {
        match ev {
            CashflowEvent::HousingPurchaseConfigured {
                rung,
                tier,
                price,
                imputed_rent_monthly,
                world_b,
                flex_buy_window,
                ..
            } => (
                *rung,
                *tier,
                price.amount(),
                imputed_rent_monthly.amount(),
                *world_b,
                *flex_buy_window,
            ),
            other => panic!("not a catalogue entry: {other:?}"),
        }
    }

    #[test]
    fn buy_ladder_emits_per_rung_entries_with_per_rung_windows() {
        let anchors = ladder_anchors_with_whole_house();
        let mut log = EventLog::in_memory();
        let mut phase = family_phase_with_tiers("floorville", vec![]);
        phase.flex_tiers = vec![
            grade_tier(
                "nicetown",
                None,
                50,
                home_cost::PropertyType::Condo,
                50,
                2,
                6,
                false,
            ),
            grade_tier(
                "nicetown",
                None,
                50,
                home_cost::PropertyType::Detached,
                50,
                4,
                9,
                false,
            ),
        ];
        emit_housing_buy_catalogue(
            &mut log,
            &[phase],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap();
        let entries: Vec<_> = catalogue(&log).iter().map(entry_key).collect();
        // 2 rungs × {Floor, Upgrade} = 4 entries.
        assert_eq!(entries.len(), 4);

        let floor1 = entries
            .iter()
            .find(|e| e.0 == 1 && e.1 == HousingTier::Floor)
            .unwrap();
        // Rung 1 = nicetown condo 2br p50: price $1.0M; dividend = the PHASE's
        // universal-rent debit ($2,000, floorville essential — ADR 0123 net-0:
        // the owner stops paying the debit, never earns the bought home's own
        // rent); windowed.
        assert_eq!(floor1.2, Decimal::from(1_000_000));
        assert_eq!(floor1.3, Decimal::from(2_000));
        assert!(!floor1.4, "condo rung has a spec-rent comp — not World-B");
        assert!(
            floor1.5.is_some(),
            "buy rung Floor entries carry the window"
        );

        let floor2 = entries
            .iter()
            .find(|e| e.0 == 2 && e.1 == HousingTier::Floor)
            .unwrap();
        // Rung 2 = nicetown detached 4br p50: price $2.0M; dividend = the SAME
        // phase debit ($2,000) — NOT the whole-house band ($4,000) or the spec
        // rent ($2,600). Sizing it to the bought rung minted the spread as
        // phantom cash (tk 4acv1e).
        assert_eq!(floor2.2, Decimal::from(2_000_000));
        assert_eq!(floor2.3, Decimal::from(2_000));
        assert!(!floor2.4);
        assert!(floor2.5.is_some());

        // Upgrade entries never carry a window (fixed-timing explicit arms).
        assert!(
            entries
                .iter()
                .filter(|e| e.1 == HousingTier::Upgrade)
                .all(|e| e.5.is_none())
        );
    }

    #[test]
    fn rent_only_phase_suppresses_the_flex_buy_window() {
        // A `rent_only` phase is ALWAYS rented (the empty-nest downsize): NO
        // Floor entry may carry a flex-buy window, so no purchase auto-engages
        // in any world and the grade scores off the rent waterfall alone. The
        // catalogue entries are still emitted (pricing is unaffected).
        let anchors = ladder_anchors_with_whole_house();
        let mut log = EventLog::in_memory();
        let mut phase = family_phase_with_tiers("floorville", vec![]);
        phase.rent_only = true;
        phase.flex_tiers = vec![grade_tier(
            "nicetown",
            None,
            50,
            home_cost::PropertyType::Condo,
            50,
            2,
            6,
            false,
        )];
        emit_housing_buy_catalogue(
            &mut log,
            &[phase],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap();
        let entries: Vec<_> = catalogue(&log).iter().map(entry_key).collect();
        // Catalogue still priced (Floor + Upgrade for the one rung)...
        assert_eq!(entries.len(), 2);
        // ...but NOT ONE entry carries a window — nothing can auto-engage.
        assert!(
            entries.iter().all(|e| e.5.is_none()),
            "rent_only ⇒ every entry's flex_buy_window is None"
        );
    }

    #[test]
    fn dividend_ignores_the_bracket_edge_and_reads_the_phase_debit() {
        // ADR 0123: the bracket edge slides the whole-house RENT-RUNG lines,
        // never the dividend — the dividend is the phase's universal-rent
        // debit regardless of what home is bought or at which edge.
        let anchors = ladder_anchors_with_whole_house();
        let mut log = EventLog::in_memory();
        let mut phase = family_phase_with_tiers("floorville", vec![]);
        phase.flex_tiers = vec![grade_tier(
            "nicetown",
            None,
            50,
            home_cost::PropertyType::Detached,
            50,
            4,
            6,
            false,
        )];
        emit_housing_buy_catalogue(
            &mut log,
            &[phase],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::High,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap();
        let entries: Vec<_> = catalogue(&log).iter().map(entry_key).collect();
        let floor = entries.iter().find(|e| e.1 == HousingTier::Floor).unwrap();
        // NOT the band-high $5,000 — the floorville essential debit.
        assert_eq!(floor.3, Decimal::from(2_000));
    }

    #[test]
    fn detached_without_a_listings_band_is_world_b_but_still_credits_the_debit() {
        // ladder_anchors() has NO whole-house bands merged: a detached buy rung
        // has no whole-house rent counterfactual ⇒ World-B for the VERDICT —
        // but the owner still stops paying the phase's universal-rent debit,
        // so the dividend is the debit, not zero (ADR 0123: cash and verdict
        // semantics are independent).
        let anchors = ladder_anchors();
        let mut log = EventLog::in_memory();
        let mut phase = family_phase_with_tiers("floorville", vec![]);
        phase.flex_tiers = vec![grade_tier(
            "nicetown",
            None,
            50,
            home_cost::PropertyType::Detached,
            50,
            4,
            6,
            false,
        )];
        emit_housing_buy_catalogue(
            &mut log,
            &[phase],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap();
        let entries: Vec<_> = catalogue(&log).iter().map(entry_key).collect();
        assert!(entries.iter().all(|e| e.4), "no band ⇒ World-B");
        assert!(entries.iter().all(|e| e.3 == Decimal::from(2_000)));
    }

    #[test]
    fn buy_rung_spec_without_a_type_is_loud() {
        let anchors = ladder_anchors_with_whole_house();
        let mut log = EventLog::in_memory();
        let mut phase = family_phase_with_tiers("floorville", vec![]);
        let mut tier = condo_grade("nicetown", 50, 6);
        tier.buy_spec.property_type = None;
        phase.flex_tiers = vec![tier];
        let err = emit_housing_buy_catalogue(
            &mut log,
            &[phase],
            &anchors,
            &test_assumptions(),
            home_cost::BandEdge::Mid,
            NaiveDate::from_ymd_opt(2026, 1, 1).unwrap(),
            2026,
        )
        .unwrap_err();
        assert!(matches!(err, CompileError::HousingFlexTier(_)));
    }

    #[test]
    fn invented_household_registers_declared_adults_and_spousal_relationship() {
        use domain::household::RelationshipKind;
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/invented_integration.yaml");
        let compiled = crate::load_plan(path).unwrap();
        let hh = events::project(&compiled.log, &plan::HouseholdProjection, None)
            .unwrap()
            .unwrap();
        let alice = compiled.members["alice"];
        let bob = compiled.members["bob"];
        assert_eq!(hh.members.len(), 2);
        assert!(hh.members.contains_key(&alice) && hh.members.contains_key(&bob));
        assert!(
            hh.relationships
                .iter()
                .any(|r| r.kind == RelationshipKind::SpouseOf
                    && r.members.contains(&alice)
                    && r.members.contains(&bob))
        );
    }
}

#[cfg(test)]
mod goal_validation_tests {
    use super::*;
    use crate::schema::{Expenses, GoalBinding, GoalSpec, GoalUnitYaml, Member, Plan, SexYaml};

    fn rc(name: &str) -> crate::schema::RecurringCashflow {
        crate::schema::RecurringCashflow {
            name: name.to_string(),
            member: None,
            amount_per_yr: 1000.0,
            start_year: None,
            end_year: 2080,
            real_growth_rate: 0.0,
            priority: 0,
            beneficiary: None,
            tax_character: None,
            employer: None,
            currency: None,
            label: None,
            description: None,
            cadence: None,
        }
    }

    fn plan_with_flex(
        essential: &[&str],
        flexible: Vec<crate::schema::RecurringCashflow>,
        goals: Vec<GoalSpec>,
    ) -> Plan {
        Plan {
            evaluation_date: Some(chrono::NaiveDate::from_ymd_opt(2026, 5, 8).unwrap()),
            opening_tax_year: None,
            initial_wealth: 0.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals,
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![Member {
                name: "example_primary".to_string(),
                birth_year: 1990,
                sex: SexYaml::Male,
                descendants: vec![],
            }],
            income: vec![],
            expenses: Expenses {
                essential: essential.iter().map(|n| rc(n)).collect(),
                flexible,
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![],
        }
    }

    fn plan_with(essential: &[&str], flexible: &[&str], goals: Vec<GoalSpec>) -> Plan {
        plan_with_flex(essential, flexible.iter().map(|n| rc(n)).collect(), goals)
    }

    fn college(claimants: u32, binds: Vec<GoalBinding>) -> GoalSpec {
        GoalSpec {
            natural_unit: None,
            id: "college".to_string(),
            priority: 3,
            jnd: 0.5,
            unit: GoalUnitYaml::FractionOfClaimantsCleared {
                clear_threshold: 0.95,
                claimants,
            },
            binds,
            group: None,
            label: None,
            description: None,
            grade_own: None,
            rent_grade: None,
        }
    }

    fn bind(claimant: Option<u32>, lines: &[&str]) -> GoalBinding {
        GoalBinding {
            claimant,
            lines: lines.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        }
    }

    #[test]
    fn accepts_valid_college_and_housing_goals() {
        let goals = vec![
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "housing".to_string(),
                priority: 1,
                jnd: 0.03,
                unit: GoalUnitYaml::PNoSustainedBreach {
                    short_threshold: 0.8,
                    sustained_periods: 24,
                },
                binds: vec![bind(None, &["rent_premium"])],
                group: None,
                label: None,
                description: None,
            },
            college(
                2,
                vec![
                    bind(Some(0), &["child1_college_us_premium"]),
                    bind(Some(1), &["child2_college_us_premium"]),
                ],
            ),
        ];
        let plan = plan_with(
            &["rent_floor"],
            &[
                "rent_premium",
                "child1_college_us_premium",
                "child2_college_us_premium",
            ],
            goals,
        );
        assert!(validate_goals(&plan).is_ok());
    }

    #[test]
    fn rejects_unbound_flexible_line() {
        // Completeness: a flexible premium left unbound would be funded by the
        // sim but never scored ("disappearing into unbound flex"). With goals
        // declared, every flexible line must be bound to a goal.
        let goals = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "luxe".to_string(),
            priority: 1,
            jnd: 0.05,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![bind(None, &["luxe"])],
            group: None,
            label: None,
            description: None,
        }];
        let plan = plan_with(&[], &["luxe", "orphan_premium"], goals);
        assert!(matches!(
            validate_flex_coverage(&plan),
            Err(CompileError::FlexLineUnbound { line }) if line == "orphan_premium"
        ));
    }

    #[test]
    fn accepts_no_goals_with_unbound_flex() {
        // A plan that declares NO goals opts out of goal-scoring; its flexible
        // lines need no bindings (the partition rule applies only when goals exist).
        let plan = plan_with(&[], &["luxe", "trips"], vec![]);
        assert!(validate_flex_coverage(&plan).is_ok());
    }

    #[test]
    fn validate_goals_ignores_unbound_flex() {
        // Coverage is enforced at LOAD time (validate_flex_coverage), NOT inside
        // validate_goals/compile — so compiling a descendant-EXPANDED plan (which
        // injects goal-blind flex like `child1_luxe`) does not error.
        let goals = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "luxe".to_string(),
            priority: 1,
            jnd: 0.05,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![bind(None, &["luxe"])],
            group: None,
            label: None,
            description: None,
        }];
        let plan = plan_with(&[], &["luxe", "injected_descendant_luxe"], goals);
        assert!(validate_goals(&plan).is_ok());
    }

    #[test]
    fn rejects_binding_to_an_essential_line() {
        // The pool-provenance rule: a goal bound to an essential FLOOR draws
        // against the flexible-only waterfall pool that never held its dollars.
        let goals = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "housing".to_string(),
            priority: 1,
            jnd: 0.03,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![bind(None, &["rent_floor"])],
            group: None,
            label: None,
            description: None,
        }];
        let plan = plan_with(&["rent_floor"], &["rent_premium"], goals);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalLineNotFlexible { line, .. }) if line == "rent_floor"
        ));
    }

    #[test]
    fn rejects_claimant_split_goal_with_untagged_claimants() {
        // THE always-1.0 college guard: claimants=2 but a single untagged binding
        // → the scorer would score a constant 1.0; reject at compile time.
        let goals = vec![college(2, vec![bind(None, &["child1_college_us_premium"])])];
        let plan = plan_with(&[], &["child1_college_us_premium"], goals);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalClaimantBindingMismatch { claimants: 2, .. })
        ));
    }

    #[test]
    fn rejects_claimant_split_goal_missing_a_claimant() {
        // claimants=2 but only claimant 0 tagged (no kid-1 group) → reject.
        let goals = vec![college(
            2,
            vec![bind(Some(0), &["child1_college_us_premium"])],
        )];
        let plan = plan_with(&[], &["child1_college_us_premium"], goals);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalClaimantBindingMismatch { .. })
        ));
    }

    #[test]
    fn rejects_duplicate_priority_and_id() {
        let dup_prio = vec![
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "a".to_string(),
                priority: 1,
                jnd: 0.05,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![bind(None, &["luxe"])],
                group: None,
                label: None,
                description: None,
            },
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "b".to_string(),
                priority: 1,
                jnd: 0.05,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![bind(None, &["trips"])],
                group: None,
                label: None,
                description: None,
            },
        ];
        let plan = plan_with(&[], &["luxe", "trips"], dup_prio);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalDuplicatePriority { priority: 1, .. })
        ));
    }

    #[test]
    fn rejects_line_bound_by_two_goals() {
        let goals = vec![
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "a".to_string(),
                priority: 1,
                jnd: 0.05,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![bind(None, &["shared"])],
                group: None,
                label: None,
                description: None,
            },
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "b".to_string(),
                priority: 2,
                jnd: 0.05,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![bind(None, &["shared"])],
                group: None,
                label: None,
                description: None,
            },
        ];
        let plan = plan_with(&[], &["shared"], goals);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalLineBoundTwice { line, .. }) if line == "shared"
        ));
    }

    #[test]
    fn rejects_jnd_out_of_range_and_empty_binding() {
        let bad_jnd = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "a".to_string(),
            priority: 1,
            jnd: 1.5,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![bind(None, &["luxe"])],
            group: None,
            label: None,
            description: None,
        }];
        let plan = plan_with(&[], &["luxe"], bad_jnd);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalJndOutOfRange { .. })
        ));

        let empty = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "a".to_string(),
            priority: 1,
            jnd: 0.05,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![bind(None, &[])],
            group: None,
            label: None,
            description: None,
        }];
        let plan = plan_with(&[], &["luxe"], empty);
        assert!(matches!(
            validate_goals(&plan),
            Err(CompileError::GoalEmptyBinding { .. })
        ));
    }

    #[test]
    fn absent_goals_validate_trivially() {
        let plan = plan_with(&["rent_floor"], &["luxe"], vec![]);
        assert!(validate_goals(&plan).is_ok());
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_opening_lot_basis(
    log: &mut EventLog,
    account: AccountId,
    lot_id: LotId,
    us: f64,
    cad: f64,
    market_unit_price: f64,
    purchased_at: Option<Date>,
    provenance: &str,
    stamp: Timestamp,
) -> Result<(), CompileError> {
    let event = TradeEvent::OpeningLotBasis {
        account,
        lot_id,
        us_per_unit: to_currency(us)?,
        ca_per_unit: Currency::<CAD>::new(to_currency(cad)?.amount()),
        market_unit_price: to_currency(market_unit_price)?,
        provenance: portfolio::events::OpeningBasisProvenance(provenance.to_owned()),
    };
    log.append(build_trade_event(&event, EventId::new(), stamp, actor()))?;
    log.append(build_trade_event(
        &TradeEvent::OpeningLotAcquisition {
            account,
            lot_id,
            purchased_at,
        },
        EventId::new(),
        stamp,
        actor(),
    ))?;
    Ok(())
}

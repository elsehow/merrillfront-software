//! `HouseholdBuilder` — construct a synthetic household in code and compile it
//! through the **production** `plan_loader::compile()` path.
//!
//! This is the ADR 0078 / `docs/conventions/testing.md` Tier-2 tool: a test that
//! needs a realistic household (members, income, accounts, tax) but should NOT
//! couple to the real `config/household.yaml` builds the minimal household that
//! exercises its concern, inline, with the relevant numbers visible in the test
//! body. Because the builder assembles a [`schema::Plan`] and hands it to the
//! same `compile()` the real config uses, a synthetic household differs from the
//! real one only in its *values*, never in its *code path* — the loader →
//! compile → projection pipeline is identical.
//!
//! Contrast the lower-level event-log builders in [`crate::households`], which
//! append `EventLog` envelopes directly (bypassing `compile()`); use those for
//! event-level unit tests and this for behavioral tests that want the real
//! compile path.
//!
//! ```no_run
//! use testkit::{HouseholdBuilder, SexYaml, AccountTypeYaml};
//! use chrono::NaiveDate;
//!
//! let compiled = HouseholdBuilder::new(NaiveDate::from_ymd_opt(2026, 5, 8).unwrap())
//!     .member("alex", 1985, SexYaml::Female)
//!     .income("salary", "alex", 100_000.0, 2050)
//!     .essential_expense("rent", 36_000.0, 2060)
//!     .account("brokerage", "alex", AccountTypeYaml::Taxable, 1_000_000.0)
//!     .compile()
//!     .expect("compile synthetic household");
//! assert!(compiled.members.contains_key("alex"));
//! ```

use std::collections::BTreeMap;

use chrono::NaiveDate;
use plan_loader::compile;
use plan_loader::schema::{
    AccountSpec, CurrencyYaml, Expenses, Hazards, Member, Plan, RecurringCashflow, TaxMode,
};
use plan_loader::{CompileError, CompiledPlan};

// Re-export the schema enums a builder caller needs, so test sites can write
// `use testkit::{HouseholdBuilder, SexYaml, AccountTypeYaml, TaxMode}` without
// reaching into `plan_loader::schema::*` directly.
pub use plan_loader::schema::{AccountTypeYaml, EmployerYaml, SexYaml, TaxCharacterYaml};

/// Fluent builder for a synthetic household compiled through `plan_loader`.
///
/// Defaults mirror a fresh plan: no members/income/expenses/accounts, zero
/// initial wealth, `tax: off`, production-on hazards. Add only what the test
/// needs; every setter takes and returns `self`.
#[derive(Debug, Clone)]
pub struct HouseholdBuilder {
    evaluation_date: NaiveDate,
    members: Vec<Member>,
    income: Vec<RecurringCashflow>,
    essential: Vec<RecurringCashflow>,
    flexible: Vec<RecurringCashflow>,
    accounts: Vec<AccountSpec>,
    initial_wealth: f64,
    tax: TaxMode,
    hazards: Hazards,
    ca_loss: BTreeMap<String, f64>,
}

impl HouseholdBuilder {
    /// Start an empty household evaluated at `evaluation_date`.
    pub fn new(evaluation_date: NaiveDate) -> Self {
        Self {
            evaluation_date,
            members: Vec::new(),
            income: Vec::new(),
            essential: Vec::new(),
            flexible: Vec::new(),
            accounts: Vec::new(),
            initial_wealth: 0.0,
            tax: TaxMode::Off,
            hazards: Hazards::default(),
            ca_loss: BTreeMap::new(),
        }
    }

    /// Add a member. `name` is referenced by income/expense/account owners.
    pub fn member(mut self, name: &str, birth_year: i32, sex: SexYaml) -> Self {
        self.members.push(Member {
            name: name.into(),
            birth_year,
            sex,
            descendants: vec![],
            heirs: None,
            tax_facts: Default::default(),
        });
        self
    }

    /// Plain income for `member` (defaults to an employment-salary tax character,
    /// no employer regime → no social-insurance leg). Enough to realize ordinary
    /// income; use [`Self::self_employment_income`] / [`Self::employment_income`]
    /// when the social-insurance regime or SE-tax character matters.
    pub fn income(mut self, name: &str, member: &str, amount_per_yr: f64, end_year: i32) -> Self {
        self.income.push(recurring(
            name,
            Some(member),
            amount_per_yr,
            end_year,
            None,
            None,
        ));
        self
    }

    /// Self-employment income (`SelfEmploymentNet` ⇔ `SelfEmployed`, the pairing
    /// the compiler enforces). Drives the SE-CPP / SE-tax legs.
    pub fn self_employment_income(
        mut self,
        name: &str,
        member: &str,
        amount_per_yr: f64,
        end_year: i32,
    ) -> Self {
        self.income.push(recurring(
            name,
            Some(member),
            amount_per_yr,
            end_year,
            Some(TaxCharacterYaml::SelfEmploymentNet),
            Some(EmployerYaml::SelfEmployed),
        ));
        self
    }

    /// Payroll employment income (`EmploymentSalary` ⇔ the given `employer`
    /// regime — `Canadian` for T4/CPP+EI, `Us` for W-2/FICA).
    pub fn employment_income(
        mut self,
        name: &str,
        member: &str,
        amount_per_yr: f64,
        end_year: i32,
        employer: EmployerYaml,
    ) -> Self {
        self.income.push(recurring(
            name,
            Some(member),
            amount_per_yr,
            end_year,
            Some(TaxCharacterYaml::EmploymentSalary),
            Some(employer),
        ));
        self
    }

    /// Add a shared (household) essential expense — no member attribution, so it
    /// runs until the last adult dies.
    pub fn essential_expense(mut self, name: &str, amount_per_yr: f64, end_year: i32) -> Self {
        self.essential
            .push(recurring(name, None, amount_per_yr, end_year, None, None));
        self
    }

    /// Add a shared (household) flexible expense.
    pub fn flexible_expense(mut self, name: &str, amount_per_yr: f64, end_year: i32) -> Self {
        self.flexible
            .push(recurring(name, None, amount_per_yr, end_year, None, None));
        self
    }

    /// Declare a portfolio account. Mutually exclusive with
    /// [`Self::initial_wealth`]: once any account is added, `initial_wealth` is
    /// forced to 0 at build time (the loader errors if both are set).
    pub fn account(
        mut self,
        name: &str,
        owner: &str,
        account_type: AccountTypeYaml,
        balance: f64,
    ) -> Self {
        self.accounts.push(AccountSpec {
            name: name.into(),
            owner: Some(owner.into()),
            owners: None,
            holding: None,
            retirement_facts: None,
            account_type,
            balance: Some(balance),
            lots_file: None,
            opening_basis_file: None,
            opening_basis: None,
            allocation: None,
            equity_fraction: None,
            currency: CurrencyYaml::Usd,
            native_balance: None,
        });
        self
    }

    /// Seed a single synthesized Taxable account from a scalar wealth figure.
    /// Ignored once any [`Self::account`] is declared.
    pub fn initial_wealth(mut self, wealth: f64) -> Self {
        self.initial_wealth = wealth;
        self
    }

    /// Set the tax-engine mode (`off` / `proportional` / `tax-aware`).
    pub fn tax(mut self, mode: TaxMode) -> Self {
        self.tax = mode;
        self
    }

    /// Convenience: run the treaty-aware sequencer (`tax: tax-aware`).
    pub fn tax_aware(self) -> Self {
        self.tax(TaxMode::TaxAware)
    }

    /// Override the household hazard switches (default: production-on).
    pub fn hazards(mut self, hazards: Hazards) -> Self {
        self.hazards = hazards;
        self
    }

    /// Seed a member's CA net-capital-loss carryforward (allowable CAD).
    pub fn ca_loss_carryforward(mut self, member: &str, amount: f64) -> Self {
        self.ca_loss.insert(member.into(), amount);
        self
    }

    /// Assemble the [`schema::Plan`] without compiling — useful for tests that
    /// drive the schema-level helpers (`flex_tiers_by_month`, etc.) directly.
    pub fn build_plan(self) -> Plan {
        // `accounts:` and the scalar `initial_wealth` are mutually exclusive at
        // compile time; prefer per-account when any account was declared.
        let (accounts, initial_wealth) = if self.accounts.is_empty() {
            (None, self.initial_wealth)
        } else {
            (Some(self.accounts), 0.0)
        };
        Plan {
            evaluation_date: Some(self.evaluation_date),
            opening_tax_year: None,
            initial_wealth,
            members: self.members,
            income: self.income,
            expenses: Expenses {
                essential: self.essential,
                flexible: self.flexible,
            },
            lump_sums: vec![],
            accounts,
            ca_net_capital_loss_carryforward: self.ca_loss,
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            policy: None,
            descendants: vec![],
            hazards: self.hazards,
            tax: self.tax,
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            heirs: None,
        }
    }

    /// Compile the household through the production loader path — the same
    /// `validate_flex_coverage` + `compile` the real `config/household.yaml`
    /// flows through, so only the *values* are synthetic.
    pub fn compile(self) -> Result<CompiledPlan, CompileError> {
        let plan = self.build_plan();
        compile::validate_flex_coverage(&plan)?;
        compile::compile(plan)
    }
}

/// Build a `RecurringCashflow` with builder defaults (no growth, no priority,
/// no start-year bound, no currency tag).
fn recurring(
    name: &str,
    member: Option<&str>,
    amount_per_yr: f64,
    end_year: i32,
    tax_character: Option<TaxCharacterYaml>,
    employer: Option<EmployerYaml>,
) -> RecurringCashflow {
    RecurringCashflow {
        name: name.into(),
        member: member.map(Into::into),
        amount_per_yr,
        start_year: None,
        end_year,
        real_growth_rate: 0.0,
        priority: 0,
        beneficiary: None,
        tax_character,
        employer,
        currency: None,
        label: None,
        description: None,
        cadence: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval() -> NaiveDate {
        NaiveDate::from_ymd_opt(2026, 5, 8).unwrap()
    }

    #[test]
    fn compiles_minimal_single_member() {
        let cp = HouseholdBuilder::new(eval())
            .member("alex", 1985, SexYaml::Female)
            .income("salary", "alex", 100_000.0, 2050)
            .essential_expense("rent", 36_000.0, 2060)
            .initial_wealth(1_000_000.0)
            .compile()
            .expect("minimal household compiles");

        assert_eq!(cp.members.len(), 1);
        assert!(cp.members.contains_key("alex"));
        assert_eq!(cp.primary, cp.members["alex"]);
        assert!(cp.log.iter().count() > 0, "log must carry events");
    }

    #[test]
    fn compiles_dual_filer_multi_account_tax_aware() {
        // The shape the migrated CLI/dominance tests need: two filers, SE +
        // employment income, multiple account types, treaty-aware tax — all
        // synthetic values, real compile path.
        let cp = HouseholdBuilder::new(eval())
            .member("alex", 1985, SexYaml::Female)
            .member("blair", 1987, SexYaml::Male)
            .self_employment_income("alex_consulting", "alex", 180_000.0, 2050)
            .employment_income(
                "blair_salary",
                "blair",
                90_000.0,
                2050,
                EmployerYaml::Canadian,
            )
            .essential_expense("living", 60_000.0, 2080)
            .flexible_expense("travel", 20_000.0, 2080)
            .account("brokerage", "alex", AccountTypeYaml::Taxable, 4_000_000.0)
            .account("tfsa", "blair", AccountTypeYaml::Tfsa, 200_000.0)
            .account("roth", "alex", AccountTypeYaml::RothIra, 500_000.0)
            .tax_aware()
            .ca_loss_carryforward("alex", 250_000.0)
            .compile()
            .expect("dual-filer household compiles");

        assert_eq!(cp.members.len(), 2);
        assert!(cp.members.contains_key("alex") && cp.members.contains_key("blair"));
        assert!(cp.log.iter().count() > 0);
    }

    #[test]
    fn accounts_force_initial_wealth_to_zero() {
        // Declaring an account AND a scalar initial_wealth must not trip the
        // loader's mutual-exclusion error — the builder drops initial_wealth.
        let plan = HouseholdBuilder::new(eval())
            .member("alex", 1985, SexYaml::Female)
            .initial_wealth(1_000_000.0)
            .account("brokerage", "alex", AccountTypeYaml::Taxable, 2_000_000.0)
            .build_plan();
        assert_eq!(plan.initial_wealth, 0.0);
        assert!(plan.accounts.is_some());

        // And it compiles (no AccountsAndInitialWealth conflict).
        HouseholdBuilder::new(eval())
            .member("alex", 1985, SexYaml::Female)
            .initial_wealth(1_000_000.0)
            .account("brokerage", "alex", AccountTypeYaml::Taxable, 2_000_000.0)
            .essential_expense("rent", 24_000.0, 2060)
            .compile()
            .expect("accounts + dropped initial_wealth compiles");
    }
}

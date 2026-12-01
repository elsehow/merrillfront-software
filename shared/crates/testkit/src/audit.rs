//! Event-log audits: hazard-emitted event counts (P0 inertness / P2
//! fire-order) + intervention-emitted action counts (gr9g).

use events::EventLog;

/// Counts of the hazard-emitted event variants across one materialized path
/// log, used to prove a hazard genuinely fired (or genuinely did not).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct HazardEventCounts {
    /// `CashflowEvent::RecurringExpenseStarted` — the disability care expense.
    pub care_expense: usize,
    /// `CashflowEvent::RecurringIncomeModified` — disability income reduction
    /// (and recovery restore).
    pub income_modified: usize,
    /// `CashflowEvent::RecurringIncomeStopped` — an unemployment separation
    /// (`StopReason::EmploymentEnded`).
    pub income_stopped: usize,
    /// `HouseholdEvent::MemberDeceased` — a mortality death.
    pub member_deceased: usize,
}

/// Counts of the intervention-emitted `Action` variants across one materialized
/// path log. The runner materializes a strategy's `Action`s into the log at
/// step 3 (runner.rs:450-459) BEFORE the L1/L2/L3 seams apply them, tagged with
/// the strategy actor — so these are read straight off the result log by
/// variant string. P0 asserts all four are zero for an inert (`None`) overlay;
/// P1 asserts the right one fires at the right turn with the right sign.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct InterventionActionCounts {
    /// `Action::Trade` — the annuity premium sell at `t*` (L2 pre-fold).
    pub trade: usize,
    /// `Action::RegisterCashflowStream` — the annuity payout (`In`) + the DI
    /// premium (`Out`) / benefit (`In`) registrations (L1).
    pub register_cashflow: usize,
    /// `Action::ExogenousDebit` — the life-insurance premium (L3 post-fold).
    /// (Also the tax-settlement debit, but the canonical hazard fixtures are
    /// tax-blind at the scoring layer — see hazard_pipeline.rs P1-FX note — so
    /// in these tests an `ExogenousDebit` is the life premium.)
    pub exogenous_debit: usize,
    /// `Action::ExogenousCredit` — the life-insurance death benefit (L3
    /// post-fold).
    pub exogenous_credit: usize,
}

/// Count intervention-emitted `Action` envelopes in a result log by variant.
/// Pure read; the runner is deterministic in `(prior, seed)`.
pub fn count_intervention_actions(log: &EventLog) -> InterventionActionCounts {
    let mut c = InterventionActionCounts::default();
    for env in log.iter() {
        match env.variant.as_str() {
            "Action::Trade" => c.trade += 1,
            "Action::RegisterCashflowStream" => c.register_cashflow += 1,
            "Action::ExogenousDebit" => c.exogenous_debit += 1,
            "Action::ExogenousCredit" => c.exogenous_credit += 1,
            _ => {}
        }
    }
    c
}

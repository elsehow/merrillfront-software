# Rebalancer contract, deployment data and warnings

This describes the integrated implementation, not a second optimizer or a UI.

## The benchmark target is an input

`Target` is supplied separately from the current `Portfolio`. In the current
fund-based interface, select `target_fund`, `target_basis` and the sleeve
`allocation`. VT is the default benchmark and worked example; it is not
hard-coded, and the portfolio does not have to own VT or the chosen benchmark.
Another fund can be selected when its composition and identity evidence satisfy
the same input checks. This interface does not imply arbitrary custom benchmark
weights are accepted.

The pinned composition bundle must contain the selected benchmark's dated
holdings, even when it is not held or eligible for purchase. A ticker or price
alone is insufficient: missing target composition is rejected. Benchmark
selection and eligible purchases are separate inputs; choosing VT as a target
does not itself require buying VT. Set `target_fund` explicitly in saved policies
so the intended benchmark is visible rather than relying on the default.

## Deployment selects data explicitly

The normal broker/web path enables company constraints only when configuration
sets `composition_policy: /absolute/policy.json`. The selected policy embeds a
pinned composition bundle, direct-security observations, classifications,
allocation and matching tolerance; it may also select a dated security master,
unknown-stock budget and economic evidence. Without that policy, company/VT
constraints are not automatically enabled.

There is no workspace download discovery or fallback to the demonstration data
in this path. Public research captures and fictional analyses remain outside Git
and the installed application. The conditional approximation path requires demo
mode, is rejected by normal configured-policy loading and is blocked from order
export. Public downloaded facts could be deliberately imported into deployment,
but only through explicit registration, receipts, policy selection and validation;
fictional portfolios, bases and prices must never become deployment account data.

Composition maintenance has its own explicitly selected catalog/store. A deployment
can refresh registered sources automatically through that workflow; explicit
selection does not mean manually uploading every future update. Planning consumes
a pinned bundle and does not silently fetch or switch sources. Provider holdings
dates, refresh dates, hashes and policy thresholds remain separate.

## Abstract API

Conceptually, the existing input object groups as follows:

```rust
rebalance(
    portfolio: Portfolio,       // lots, cash, realized trades and account facts
    target: Target,             // sleeve allocation, company target and tolerance
    tax: TaxContext,            // profiles/jurisdictions, YTD, basis, loss assets
    market: MarketSnapshot,     // marked prices and exposure mappings
    policy: RebalancePolicy,    // eligible buys, costs, reserves, restrictions
) -> Result<RebalanceProposal, RebalanceError>

struct RebalanceProposal {
    sells: Vec<LotSale>,
    buys: Vec<ProposedBuy>,
    before_after: ExposureReview,
    tax_effects: TaxAssessment,
    estimated_costs: Money,
    solver_status: SolverStatus,
    warnings: Vec<Warning>,
}

finalize(proposal, frozen_buy_quotes, trading_constraints)
    -> Result<ReviewedTradePlan, ValidationError>
```

These are explanatory types. The literal Python API is
`compute_optimal_actions(OptimizerInputs) -> TradePlan`, with invalid/infeasible
inputs raising exceptions. It returns specific-lot sales and proposed buy amounts,
allocation and tax/cost metrics, solver verification and composition evidence.
`matched_buy_orders` / `compute_buy_orders` fit buy quantities; `finalize_buy_orders`
revalidates emitted trades. `composition_workflow.propose` wraps explicit readiness,
optimization, frozen quotes, share fitting and validation. `review_plan` adds the
broker execution checks. A solver proposal is not order authority.

Tax context is richer than a jurisdiction enum. The joint US/Canadian adapter
reports country effects before credits and retains assumptions; it is not a
complete household tax validation. Minimum-turnover mode minimizes dollars
bought and sold, not ticket count, and does not optimize tax cost.

## Unified warning schema

The shared Rust type is `tax_optimize::rebalance_warnings::Warning`:

```rust
struct Warning {
    code: WarningCode,              // stable snake_case JSON enum
    severity: Severity,             // information | caution | blocker
    scope: String,                  // fund:VT, actual, target, proposal, etc.
    message: String,
    next_action: String,
    evidence: BTreeMap<String, String>, // named dates, exact decimals, IDs, limits
}
struct WarningReport {
    schema_version: u32,
    warnings: Vec<Warning>,
    unassessed_domains: Vec<String>,
    execution_authority: bool,      // always false for this assessor
}
```

A blocker describes an existing unmet requirement in its scope. This report does
not create permissions, relax constraints, or replace admission/export gates.
An amount such as `amount_usd` is affected exposure, not necessarily loss, error,
or a probability. Intervals explicitly identify their subject and endpoints;
conditional bounds are not statistical confidence intervals. Missing quantities
remain absent/unassessed, never silently zero. Different scopes/evidence survive
deduplication; output ordering is stable.

`finplan rebalance-warnings --request /path/request.json` accepts an evaluation
date, optional native projection or review, source facts, identity basis,
analysis assumptions and external typed findings. Rust owns freshness comparisons
and quantitative warning generation, reusing native accounting results. Python
only transports source metadata and wraps findings from existing gates. Final
plan display reuses the retained native warning report; it does not invoke a
solver or binary merely to display legacy review findings.

The vector is exposed in projection wrappers, readiness reports and retained
`composition_review.warnings`. The existing plan-review payload exposes it as
`structured_warnings`, with `warning_assessment` for the full report. Its old
string `warnings` and `export_blockers` fields remain for compatibility. New
consumers should use the structured vector; they must continue respecting export
gates. No frontend changes are included.

## User-relevant warning inventory

The enum and `catalog()` enumerate the supported codes/messages/actions. The
following categories describe what consumers can surface:

| Category | User-relevant issues |
|---|---|
| Data selection/provenance | No selected data; missing or invalid source/receipt; material source changes awaiting review |
| Freshness | Holdings date and age even when acceptable; separate refresh age; missing/future dates; stale holdings/checks; mixed fund dates; failed refresh; unchanged publication |
| Identity | Estimated/unresolved matches and affected dollars; issuer vs security comparison groups; conflicting identifiers; share-class/ADR/corporate-action issues; expired evidence; cross-date assumptions |
| Coverage/economics | Missing stock weights; rounded zero weights; non-stock rows including zero-weight derivatives; outside-stock residuals; legacy coverage; stock-only normalization; vendor/NAV/FX valuation mismatch; unsupported exposure/leverage; arithmetic residue |
| Accuracy/mandate | Explicit unknown-stock budget and dollar bounds; improvement not certified; incomplete overall error bound; assumed stress vs measured evidence; missing policy; infeasible mandate; residual drift and band breaches |
| Account/tax assumptions | Incomplete household/sleeve scope; stale balances/quotes; provisional tax basis; omitted taxes; minimum-turnover objective; unverified household wash/superficial-loss and tax-credit scope |
| Trading/execution | Omitted costs; solver disagreement; fractional/specific-lot support; ambiguous lot matching; settled cash/FX uncertainty; stale retained review; conditional analysis; unverified recommendation; existing export blockers |
| Assessment coverage | Domains the warning assessor did not assess; absence of a warning is not a passed check |

Automatic composition generation currently covers native coverage flags/dollars,
source dates and thresholds, comparison-group identity basis, stock-only target,
conditional scenario, selected objective/zero-cost settings, native residual/band
results and uncertainty bounds. Readiness blockers and existing plan/export
findings are carried through with their original details.

Other codes are an explicit typed extension contract for the upstream checker that
actually knows the facts (for example corporate actions, settlement, provisional
basis or solver disagreements). They are not claims that every such detector has
been implemented. Legacy planner strings are retained under an external-finding
code rather than guessed from message text. The assessor explicitly leaves
household scope, full tax completeness, execution/settlement and total error bounds
unassessed; missing composition inputs add further unassessed domains.

## UI boundary

The standalone fictional-portfolio and evidence pages are analysis artifacts.
The application rebalance UI remains in `broker/src/components/rebalance`.
`CompanyDrift.jsx` is already mounted in `PlanDetails.jsx`; the existing optimizer
serves the company-constrained results. It is not a second solver awaiting a merge.

Remaining product plumbing includes selecting deployment composition data/policy
and rendering the unified warning contract. The warning work changes backend
results only. It does not build a UI or activate a private deployment.

## Proposed deployment workflow

```text
IBKR exports -> Portfolio (lots, cash, realized trades)
Registered fund sources -> FundCompositions + IdentityEvidence
Chosen benchmark and sleeve allocation -> Target
Tax documents + reviewed extraction -> TaxContext
Automated price/FX feeds -> MarketSnapshot
User preferences + broker/account constraints + data rules -> Policy

All inputs -> ReadinessReport { warnings, unmet_requirements }
           -> Rebalancer -> RebalanceProposal
           -> Share sizing + emitted-trade checks
           -> UI or CLI review
           -> Broker checks on the reviewed rebalance and settled cash
           -> IBKR basket CSV + specific-lot instructions
           -> Submit, reconcile fills, reimport
```

Fund data supplies the exposure model, not the user's investment target. A VT
equity target does not require liquidating the intended bond/cash sleeves.

Policy sources are explicit:

- User choices: matching tolerance, acceptable uncertainty, objective, reserve,
  eligible purchases, prohibited sales, and any authored tax/turnover constraints.
- Broker/account facts: allowed quantities, fees, trading and settlement limits.
- Data rules: holdings/check ages and which missing evidence prevents a proposal.

Named defaults can be offered, but their selection and effective values must be
visible and pinned to the proposal. Some of these policy controls are existing
configuration fields; the guided selection workflow remains application work.
The system must not silently choose an uncertainty tolerance or infer household
restrictions from a missing field.

Tax-document extraction is a proposed private-environment workflow with review
and provenance, not a capability implemented by this change. Automated market
and source acquisition likewise belongs upstream of a pinned rebalance request.
It must not silently update an already-reviewed proposal.

Merrillfront's shared Optimize route still exists in `shared/web/src/planning`,
including `JointRecommendation.jsx` for a published basket and its broker review.
The separate broker rebalance view and `CompanyDrift` display also exist. The
remaining work is to connect the guided input/policy/warning experience to these
surfaces; no replacement UI or second trade optimizer is required.

# Rebalancer contract, deployment data and warnings

The broker and shared commands use the same rebalancing rule.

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

The broker planner builds its composition policy from the rebalance workspace:
the confirmed mandate and the frozen composition bundle. The policy embeds the
pinned bundle, direct-security observations, classifications, allocation and
matching tolerance, and it may select an unknown-stock budget. Each saved proposal includes it as
`composition-policy.json`.

There is no workspace download discovery or fallback to the demonstration data
in this path. Public research captures and fictional analyses remain outside Git
and the installed application. Public downloaded facts can be imported into
deployment only through explicit registration, receipts, policy selection and validation;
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

```

These are explanatory types. The literal Python API is
`composition_workflow.propose(OptimizerInputs, prices=..., quote_dates=...)`, with
invalid inputs raising exceptions. It wraps explicit readiness, the rule's basket
and frozen quotes. `rule.propose` makes one `finplan-rebalance propose` call,
which chooses the basket, books its whole-share orders and revalidates the
emitted trades. The result carries specific-lot sales, whole-share buy orders,
allocation and cost metrics, the rounded verification receipt and composition
evidence. `review_plan` adds the broker execution checks. A proposal is not order
authority.

## Sheltered accounts

The request states every sheltered account in `sheltered`: one stock fund and
one bond fund with their values, cash, and the day each fund was last bought (or
null; both are required). The policy's `rebalancing_rule.sheltered` names, in
order, the accounts the rule may exchange: `sell_stock_order` above the band,
`buy_stock_order` below. Both empty, the default, exchanges nothing; accounts
in neither order are only counted.

A review exchanges inside those accounts before any taxable trade, by the proved
`postings::review_plan`, and the taxable steps act on what is left of the band's
shift. A consequence: an exchangeable account's cash is always invested, in its
stock fund as far as the band asks and otherwise in its bond fund. The basket
lists the exchanges for the household to carry out (`exchanges`, with
`measures.sheltered_usd`); the broker cannot make them. They are purchases and
acquisitions to the wash-sale checks of the rule and of the review, so the
policy's `replacements` must relate each sheltered fund to the taxable
securities it replaces. Sheltered purchases the household does not report, such
as payroll contributions, are not seen.

Each sheltered account also states `withholding_rate`, the share of a withdrawal
from it that is withheld (0 when its withdrawals are not taxed, at most 0.99).
The policy's `rebalancing_rule.cash_order` lists, in turn, the accounts that
give the cash to keep when the taxable account opens short of it: the reserved
name `taxable` exactly once, and sheltered accounts by name; an account it does
not name gives nothing, and `[taxable]` is the taxable account alone. Accounts
before `taxable` give first; the taxable account's turn raises what they leave;
accounts after it give what is still short. In a review each turn acts on what
the exchange left. A sheltered account's turn uses its cash, then sells its
bonds, then its stock, and withdraws the smallest gross whose net covers what is
still needed (or all it holds). The basket lists `withdrawals` (`account`,
`name`, `gross_usd`, `withheld_usd`, `net_usd`), the sales in the account's
`exchanges` row, and counts the net in `measures.cash_raised_usd`;
`measures.cash_short_usd` is what no account could give. A withdrawal never pays
for a purchase, and a sheltered sale for cash is not a wash-sale loss. The
receipt lists the withdrawals as stated.

Tax context is richer than a jurisdiction enum. The joint US/Canadian adapter
reports country effects before credits and retains assumptions; it is not a
complete household tax validation.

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
gates.

## User-relevant warning inventory

The `WarningCode` enum enumerates the supported codes, messages and actions. The
following categories describe what consumers can surface:

| Category | User-relevant issues |
|---|---|
| Data selection/provenance | No selected data; missing or invalid source/receipt; material source changes awaiting review |
| Freshness | Holdings date and age even when acceptable; separate refresh age; missing/future dates; stale holdings/checks; mixed fund dates; failed refresh; unchanged publication |
| Identity | Unresolved matches and affected dollars; conflicting identifiers; share-class/ADR/corporate-action issues; expired evidence; cross-date assumptions |
| Coverage/economics | Missing stock weights; rounded zero weights; non-stock rows including zero-weight derivatives; outside-stock residuals; legacy coverage; stock-only normalization; unsupported exposure/leverage; arithmetic residue |
| Accuracy/mandate | Explicit unknown-stock budget and dollar bounds; improvement not certified; incomplete overall error bound; assumed stress vs measured evidence; missing policy; infeasible mandate; residual drift and band breaches |
| Account/tax assumptions | Incomplete household/sleeve scope; stale balances/quotes; provisional tax basis; omitted taxes; unverified household wash/superficial-loss and tax-credit scope |
| Trading/execution | Omitted costs; solver disagreement; fractional/specific-lot support; ambiguous lot matching; settled cash/FX uncertainty; stale retained review; unverified recommendation; existing export blockers |
| Assessment coverage | Domains the warning assessor did not assess; absence of a warning is not a passed check |

Automatic composition generation currently covers native coverage flags/dollars,
source dates and thresholds, identifier identity basis, stock-only target,
selected objective/zero-cost settings, native residual/band
results and uncertainty bounds. Readiness blockers and existing plan/export
findings are carried through with their original details.

Other codes are an explicit typed extension contract for the upstream checker that
actually knows the facts (for example corporate actions, settlement, provisional
basis or solver disagreements). They are not claims that every such detector has
been implemented. Legacy planner strings are retained under an external-finding
code rather than guessed from message text. The assessor explicitly leaves
household scope, full tax completeness, execution/settlement and total error bounds
unassessed; missing composition inputs add further unassessed domains.

## Proposed deployment workflow

```text
IBKR exports -> Portfolio (lots, cash, realized trades)
Registered fund sources -> FundCompositions + IdentityEvidence
Chosen benchmark and sleeve allocation -> Target
Tax documents + reviewed extraction -> TaxContext
Frozen quote file -> MarketSnapshot
User preferences + broker/account constraints + data rules -> Policy

All inputs -> ReadinessReport { warnings, unmet_requirements }
           -> Rebalancer -> RebalanceProposal
           -> Share sizing + emitted-trade checks
           -> CLI review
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

Use the rebalance commands and their output packets to inspect an executable
proposal and its warnings. The guided input and policy selection workflow
described above remains application work.

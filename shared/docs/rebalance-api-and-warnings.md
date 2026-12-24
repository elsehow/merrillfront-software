# Rebalancer contract and deployment data

`finplan-rebalance` applies the rebalancing rule to the request it is given.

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

## The caller selects data explicitly

The caller builds the composition policy from its confirmed mandate and a frozen
composition bundle. The policy embeds the pinned bundle, direct-security
observations, classifications, allocation and matching tolerance, and it may
select an unknown-stock budget.

There is no download discovery or fallback to demonstration data in this path.
Public research captures and fictional analyses remain outside Git. Fictional
portfolios, bases and prices must never become account data. The rule consumes a
pinned bundle and does not fetch or switch sources. Provider holdings dates,
refresh dates, hashes and policy thresholds remain separate.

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
}
```

These are explanatory types. The literal interface is one `finplan-rebalance`
call with operation `propose`, which chooses the basket, books its whole-share
orders and revalidates the emitted trades. The result carries specific-lot
sales, whole-share buy orders, allocation and cost metrics, the rounded
verification receipt and composition evidence. A proposal is not order
authority.

## Sheltered accounts

The request states every sheltered account in `sheltered`: one stock fund and
one bond fund with their values, cash, and the day each fund was last bought (or
null; both are required). The policy's `rebalancing_rule.sheltered` names, in
order, the accounts the rule may exchange: `sell_stock_order` above the band,
`buy_stock_order` below. Both empty, the default, exchanges nothing; accounts
in neither order are only counted.

A review exchanges inside those accounts before any taxable trade, by the proved
`choice::exchange`, and the taxable steps act on what is left of the band's
shift. A consequence: an exchangeable account's cash is always invested, in its
stock fund as far as the band asks and otherwise in its bond fund. The basket
lists the exchanges for the household to carry out (`exchanges`, with
`measures.sheltered_usd`); the rule cannot make them. They are purchases and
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

## What the caller supplies

Fund data supplies the exposure model, not the user's investment target. A VT
equity target does not require liquidating the intended bond/cash sleeves.

Policy sources are explicit:

- User choices: matching tolerance, acceptable uncertainty, objective, reserve,
  eligible purchases, prohibited sales, and any authored tax/turnover constraints.
- Account facts: allowed quantities, fees, trading and settlement limits.
- Data rules: holdings/check ages and which missing evidence prevents a proposal.

The system must not silently choose an uncertainty tolerance or infer household
restrictions from a missing field. Acquiring tax documents, market data and
fund sources belongs upstream of a pinned rebalance request and must not silently
update an already-reviewed proposal.

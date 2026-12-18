# `portfolio rebalance`

Goal-oriented commands that lead from collected inputs to a valid rebalance
proposal. They add no accounting, tax or exposure logic: each check calls the
loader, composition store, issuer resolver or native readiness inspector that
already owns the rule. Nothing here exports or places orders.

The agent-facing instructions are in `operator/REBALANCE_AGENT.md`; `init`
copies them into each workspace as `AGENTS.md`.

The broker configuration accepts an optional `allowed_swap_funds` list.
Loss harvesting may introduce a replacement outside `eligible_funds` only
when that replacement appears in the list. An empty list limits purchases to
`eligible_funds`. Omitting the setting retains the configured equivalent pairs
as possible replacements. Existing holdings remain eligible for sale under
the normal lot rules.

## Starting

Set `IBKR_TRANSITION_CONFIG` and the applicable `MERRILLFRONT_*` locations
from the [runtime settings](../README.md#installed-runtime), then build the
native binaries before initializing a rebalance workspace.

```sh
portfolio rebalance --workspace /path/outside/the/software init --write
cd /path/outside/the/software && claude      # then say: start
```

Make a first pass with `status` and `check` only: it shows how far the real
data gets before anything is written. Composition stores made before this
version must be reimported (`tools.facts.composition_reimport`), because the
provider parser changed.

## Goals

| # | Goal (`check` name) | Satisfied when |
|---|---|---|
| 1 | `portfolio` | Selected report loads, passes source evidence, and is within `max_data_staleness_days` |
| 2 | `compositions` | Every held or eligible equity fund and the benchmark has an accepted, fresh composition; every other equity holding is a listed direct company or an explicitly accepted unsourced fund |
| 3 | `bundle` | A frozen bundle of those funds is pinned, still fresh, and not behind the store |
| 4 | `identity` | `identifiers_only_v1`: every direct company has a CUSIP or SEDOL (unmatched stock is measured in goal 10). `security_master_v1`: every bundle row and direct company resolves in the registry |
| 5 | `mandate` | Owner confirmed benchmark, target and identity basis, four sleeves, company band and any tolerances; the sleeves agree with `config.yaml`'s asset-class target within `tolerance` |
| 6 | `tax` | Tax profile and joint US/Canadian model load; owner confirmed the effective configuration |
| 7 | `market` | Frozen dated quotes exist for every eligible purchase |
| 8 | `policy` | Owner confirmed the effective trading policy; the rebalancing rule's settings are part of it |
| 10 | `readiness` | Native readiness accepts the assembled inputs with no blockers |
| 11 | `proposal` | A saved in-band, whole-share proposal from the rebalancing rule matches today's inputs exactly |

Goal 9 is an optional lifetime policy study. Goal 12 runs in the broker at export.
With `IBKR_REBALANCE_WORKSPACE` set, broker review and export restore the selected
proposal’s exact lots and whole-share orders against current inputs. Older bundles
without retained execution data require a new proposal. Buy instructions require
confirmed settled USD after the configured reserve. Pass the identifier shown by
`portfolio plan` to `portfolio export --plan-id ID --pretrade-accounting accounting.json` in this workspace.

Export requires dated opening evidence accepted by [native pretrade](../../shared/docs/pretrade.md).
Sales are checked at the supplied marks. Purchases are checked at their limits
against existing cash. When both files contain orders, a combined check also
records observed replacement effects. Any refusal blocks the bundle.
The bundle pairs `opening-trades.json` with its native receipt in `pretrade.json`. Actual
fills, tax-lot selection and replacement windows still need reconciliation.
A receipt grants no authority to submit orders.

A goal whose dependencies are unmet is `waiting`. A satisfied goal expires with
its inputs (`expires_on`). Confirmations (5, 6, 8) bind a fingerprint of what
was confirmed; any later change asks for a new confirmation. A proposal is
bound to its evaluation date and to every input fingerprint.

## Commands

All take `portfolio [--config-dir DIR] rebalance [--workspace DIR] [--as-of DATE]`,
and `--json` anywhere. The workspace may also come from `IBKR_REBALANCE_WORKSPACE`.
If `portfolio` is not on PATH, run `"$IBKR_TRANSITION_PYTHON" -m src.planner`
from `$IBKR_TRANSITION_APP_ROOT`.

| Command | Effect |
|---|---|
| `init` | Create the workspace |
| `status` | Check every goal; print the diagram or the full JSON |
| `check GOAL [--replay]` | One goal, by name or number; `--replay` runs the rule again on a proposal's pinned inputs and compares trades |
| `portfolio import REPORT.xml` | Validate a Flex XML; `--write` activates it via the shared importer |
| `compositions refresh \| import \| accept` | Maintain the composition store (network refresh: private runtime only) |
| `direct generate` | Write the direct-securities file from the report's own CUSIP/ISIN fields |
| `bundle freeze` | Freeze and pin the required funds |
| `mandate confirm`, `policy confirm`, `tax confirm` | Record an owner decision |
| `tax set` | Edit `tax_profile.yaml` after proving the planner loads it |
| `quotes freeze [--from FILE]` | Pin buy quotes from a file or the planner's price feed |
| `propose` | Readiness, the rule's basket, whole-share orders, emitted-trade review |

Every mutating command is a dry run without `--write`.
`policy confirm --confirmed-by NAME --write` records the tax-aware objective
and any explicit `--drift-band`. Existing `tax_aware` confirmations still apply
to the configuration they reviewed. If the selected confirmation records the
retired `minimum_turnover` objective, review and reconfirm the policy, then
generate a new proposal. Archived confirmations and proposals remain in the workspace.

Exit codes: `0` satisfied or done, `1` goal not satisfied, `2` could not run
(with `--json`, `{"error": …}`).

## Tolerances

All are optional flags of `mandate confirm`, absent unless the owner sets them,
enforced by the native engine and reported on every readiness check and proposal.

| Flag | Effect | Reported as |
|---|---|---|
| `--max-ignored-fund-weight W` | A fund whose share outside its published, weighted stocks (reserves, derivatives, weightless rows) is at most `W` is compared on its stocks alone. Above `W`, or with negative (financing) rows, it is not; a provider's cash, money-market and collateral rows count as one net amount. | `fund_normalized`, one per fund, with the share and dollars ignored |
| `--max-unidentified W` | Stock that cannot be matched to a company may total `W` of the portfolio. Each company's drift becomes an interval that must fit the band. | `uncertainty` intervals in the proposal |
| `--accept-unsourced SYMBOL` | A held fund with no usable holdings file counts wholly as unmatched stock (needs `--max-unidentified`). | `unsourced_accepted` |

`--target-basis`: `published_stock_only_v1` compares against the benchmark's
published stocks normalized to 100%; `reported_stock_market_values_v1` uses its
reported market values and needs every row valued; `published_fund` uses the
whole fund unnormalized. `--identity-basis`: `identifiers_only_v1` matches by
shared CUSIP issuer or SEDOL; `security_master_v1` needs a dated issuer registry.

Public iShares CSV files carry no CUSIP or SEDOL, so under identifier matching
those funds count wholly as unmatched stock unless an identifier-bearing file
is imported.

Observed on public provider files (2026-09 to 2026-11): the share outside
weighted stocks was 0.3% to 2.1% for broad developed-market funds and 4.3% for
an emerging-markets fund. Those are observations, not recommended limits.

## Result shape

`check --json` returns one object; `status --json` returns `goals` (a list of
them), `complete`, `met`, `assessed` and `next_actions`.

| Field | Meaning |
|---|---|
| `status` | `satisfied`, `blocked`, `needs_user`, `waiting` or `unassessed` |
| `findings[]` | `code`, `severity` (`information`/`caution`/`blocker`), `scope`, `message`, `evidence`, `next_action {actor, instruction, command?}` |
| `questions[]` | What only the owner can answer, with the command that records it |
| `unassessed[]` | Domains this check did not cover |
| `expires_on`, `fingerprint`, `depends_on`, `waiting_on`, `evidence`, `summary` | As named |

## Workspace

A directory outside both applications:

```
rebalance.json     manifest (below)
current.json       which record of each kind is selected
records/KIND/      immutable mandate, policy, tax, bundle, quotes, proposal records
proposals/NAME/    proposal.json, review.json, readiness.json, composition-policy.json, configuration.json
AGENTS.md          operator instructions
```

```json
{"schema_version": 1, "kind": "rebalance_workspace",
 "composition": {"catalog": "…/catalog.json", "store": "…/store",
                 "security_master": "…/registry.json", "direct_securities": "…/direct.json"},
 "additional_holdings": [{"symbol": "VTI", "asset_class": "Equity", "value_usd": "1000"},
                         {"symbol": "USD", "asset_class": "Cash", "value_usd": "500"}]}
```

Paths are absolute or relative to the workspace.

- `catalog`: registered fund sources and the owner's limits. Every field shown
  is required (background in `shared/docs/composition-maintenance.md`):

  ```json
  {"schema_version": 1,
   "sources": {"VT": {"provider": "vanguard", "page": "https://…", "url": "https://…",
                      "min_published_weight": 0.95, "max_turnover": 0.1}},
   "policy": {"max_checked_age_days": 7, "retry_after_days": 1,
              "max_holdings_age_days": {"vanguard": 40}}}
  ```

  Providers: `vanguard`, `ishares`, `schwab`. `page` is the provider page the
  file comes from. Use `"acquisition": "manual_file"` without `url` for a fund
  imported only from downloaded files. `min_published_weight` rejects a file
  whose weighted stocks total less; `max_turnover` quarantines a larger change
  between files; the `policy` ages decide when holdings lapse. All are owner
  decisions; the numbers above are placeholders, not recommendations.
- `store`: any directory; the first `compositions import --write` creates it.
- `security_master`: an immutable registry file from `shared/docs/security-master.md`;
  needed only for the `security_master_v1` identity basis.
- `direct_securities`: `[{"ticker": "…", "name": "…", "cusip": "…"}]` for companies
  held directly; `direct generate --write` creates it from the broker report.
- `additional_holdings`: other accounts included in exposure but never traded.
  `asset_class` is `Equity`, `Reit`, `Bond` or `Cash`; funds listed here need a composition too.
- Quote file for `quotes freeze --from`: `{"VTI": {"price": "100", "as_of": "2026-10-02"}}`.

Point the `composition_policy` setting in `config.yaml` to
`composition-policy.json` to use the same pinned inputs for broker planning.

New proposal directories use the evaluation date and full `run_id`. The run hash
covers the proposal and its evidence, including the effective configuration,
confirmations, frozen buy quotes, and software fingerprints. Older saved
directories keep their original names. A software change requires a fresh
proposal for the current-input check. `intended_buys` records the rule's dollar
purchases before whole-share fitting. `stats` reports the modeled company-risk cost on
identified exposures before and after the final orders, plus the net benefit
including that change. The risk cost is a modeled preference in dollars.

The stable identity for comparing trades across runs is `trades_id`. `plan_id` is the existing review
identifier. Restoring a selected proposal preserves that identifier across processes. Goal 11 certifies the
company band only; sleeves left off target raise a `sleeves_off_target` caution.

## The rebalancing rule

`propose` takes its basket from a rule that Rust decides (`finplan-rebalance
propose`); the broker only gathers its inputs. Every company has one target: its
weight in the benchmark fund times the household's stock. The rule sells what is
held above a target, starting with the lots closest to their cost, and buys
only the benchmark fund and the bond fund, in whole shares. It runs three steps:

1. Band. When stock is outside its band the household trades to the nearer
   destination: above the band it sells stock and buys the bond fund, below it
   sells bonds and buys the benchmark fund.
2. Company limit. A company further from its policy target than the mandate's
   company band, above or below, is brought back to the band whatever the gain:
   a company above is sold, and a company below is raised by selling what holds
   least of it for the benchmark fund. This is the company review's measure.
3. Excess. More of a holding above target is sold, and the benchmark fund
   bought, only while each dollar of excess removed carries a gain or loss of at
   most `max_gain_per_excess`.

A directly held stock waits for the long-term rate: a gain lot that is not yet
long-term is not sold, and none is sold while the stock's last gain lot turns
long-term by December 31. Funds do not wait. Held-back stocks appear in
`deferred_consolidations`. The rule offers no lot that cannot be sold: a
non-tradable or unclassified position, a lot of less than one share, a lot at a
loss in either country whose symbol or an equivalent was bought inside the
replacement window or is about to be bought, and a lot indistinguishable from an
identical twin that has no broker lot reference. A loss realized on the
benchmark or bond fund in the last 30 days stops the proposal.

The owner states the settings in a `rule:` block of `config.yaml`. All nine keys
are required, there are no defaults, and no other key is accepted:

```yaml
rule:
  lower_trigger: 0.75        # stock share of the household below which the band trades
  lower_destination: 0.78    # ... and the share it trades to
  upper_destination: 0.82    # share it trades to from above
  upper_trigger: 0.85        # stock share above which the band trades
  max_gain_per_excess: 0.05  # most gain or loss per dollar of excess removed
  min_excess_share: 0.5      # least share of each dollar sold that must be excess
  trading_cost: 0.002        # allowance per dollar sold for spread and commission
  min_order_usd: 100         # smallest sale worth an order, per symbol
  bond_fund: VGSH            # the bond fund the rule may buy
```

The benchmark fund must be classified as stock and `bond_fund` as bonds. Both
need a frozen quote and are added to the purchase candidates. The proposal's
`rule` field records the rule's measures, the companies it could not bring to
the limit and those below the minimum order. The company review still decides
whether the whole-share basket is inside the band; a basket outside it is
refused with the review's message.

## Not covered

- Tax-document intake and optional lifetime policy studies.
- Why a basket misses the company band: the review's message is passed through unchanged.
- Funds whose stock weights sum above 100% (financing) are rejected by the
  parser; hold-and-accept them with `--accept-unsourced`.
- Balanced or target-date funds, a separate REIT sleeve, and providers other
  than Vanguard, iShares and Schwab.
- Other accounts can be included only by symbol and value (`additional_holdings`).
- Economic-ledger reviews for derivative funds (`economic_reviews` policy fields).
- The required-fund set is derived (equity funds held or eligible, plus the
  benchmark); native readiness remains the authority on sufficiency.
- Tests use invented inputs only. Passing them is not model validation.

### Interpreting the two gaps

The search gap covers proposed sales and continuous dollar purchases.
After the independent order review, `diagnostics.closing_objective` prices
the fitted quantities on the same six terms at marks. Its gap uses a new
lower bound over the eligible model. The one-dollar search tolerance
applies only to the initial proposal. Check the closing status, any menu
restrictions and the reason if the gap is unavailable. Neither gap includes
the difference between modeled prices and the final tax assessment.

For finalized household comparisons the verified sale and purchase
commissions follow the orders into the opening books. The spread allowance
is a separate cash debit. Hypothetical stages priced at limits and older
requests without a fee breakdown retain the aggregate fee convention.
